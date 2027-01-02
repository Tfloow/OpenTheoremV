"""Three-way cocotb + Verilator differential validator for XiangShan Fudian FPU units (Phase 3, Step 3.3+).

Enforces the Phase 3 three-way soundness gate (all 0 mismatches, X/Z/U rejected):
  (a) RTL (cocotb + Verilator) <-> Compiled Lean 4 DUV (>= 10,000 post-reset cycles + IEEE-754 corners)
  (b) Native Berkeley SoftFloat 3e (RISCV, tininess after rounding) <-> Translated Lean 4 REF
      (full IEEE-754 corner matrix + 100,000 random/boundary vectors)
  (c) RTL (cocotb + Verilator) <-> Native Berkeley SoftFloat 3e
      (full IEEE-754 corner matrix + 10,000 random/boundary vectors)
"""

from __future__ import annotations

import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence

from agent.diff_filter import NATIVE_MODE_THRESHOLD, _run_native_diff_filter
from verification.c_ref_translator import (
    CRefDifferentialResult,
    CRefSpec,
    validate_lean_ref_against_native,
)
from verification.diff_validator import MIN_SOUNDNESS_CYCLES
from verification.proof_audit import lean_env
from verification.ref_translator import simulate_rtl_vectors
from verification.softfloat_oracle import (
    SoftFloatF32Op,
    eval_softfloat_batch,
    generate_f32_binary_test_vectors,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class ThreeWayValidationResult:
    """Complete three-way differential validation report for a Fudian FPU unit."""

    top: str
    op: SoftFloatF32Op
    rtl_vs_lean_duv_cycles: int
    rtl_vs_lean_duv_mismatches: int
    native_vs_lean_ref_vectors: int
    native_vs_lean_ref_mismatches: int
    rtl_vs_native_vectors: int
    rtl_vs_native_mismatches: int
    elapsed_s: float
    first_rtl_vs_duv_mismatch: Optional[Dict[str, object]] = None
    first_native_vs_ref_mismatch: Optional[Dict[str, object]] = None
    first_rtl_vs_native_mismatch: Optional[Dict[str, object]] = None

    @property
    def passed(self) -> bool:
        return (
            self.rtl_vs_lean_duv_cycles >= MIN_SOUNDNESS_CYCLES
            and self.rtl_vs_lean_duv_mismatches == 0
            and self.native_vs_lean_ref_vectors > 0
            and self.native_vs_lean_ref_mismatches == 0
            and self.rtl_vs_native_vectors > 0
            and self.rtl_vs_native_mismatches == 0
        )


def _eval_lean_comb_fpu_duv(
    *,
    lean_dir: Path,
    duv_module: str,
    duv_namespace: str,
    vectors: Sequence[Dict[str, int]],
    expected_outputs: Sequence[Dict[str, int]],
    timeout_s: float = 120.0,
) -> tuple[int, int, Optional[Dict[str, object]]]:
    """Compare compiled Lean 4 combinational Fudian DUV (`outputs init inp`) against RTL outputs."""
    if len(vectors) != len(expected_outputs):
        raise ValueError(
            f"Lean DUV input/output length mismatch: got {len(vectors)} vectors "
            f"and {len(expected_outputs)} expected outputs"
        )
    script_code = "\n".join([
        f"import {duv_module}",
        "",
        "def parseNat (s : String) : Nat := s.trimAscii.toString.toNat!",
        "",
        "def main (args : List String) : IO Unit := do",
        "  match args with",
        "  | [inPath, outPath] =>",
        "    let content ← IO.FS.readFile inPath",
        "    let mut idx : Nat := 0",
        "    let mut mismatches : Nat := 0",
        '    let mut firstMsg : String := ""',
        '    for line in content.splitOn "\\n" do',
        "      let trimmed := line.trimAscii.toString",
        "      if trimmed.isEmpty then continue",
        '      let parts := (trimmed.splitOn " ").toArray',
        f"      let inp : {duv_namespace}.Input := {{",
        "        clock := 0#1,",
        "        reset := 0#1,",
        "        io_a := BitVec.ofNat 32 (parseNat parts[0]!),",
        "        io_b := BitVec.ofNat 32 (parseNat parts[1]!),",
        "        io_rm := BitVec.ofNat 3 (parseNat parts[2]!),",
        "      }",
        f"      let got := {duv_namespace}.outputs {duv_namespace}.init inp",
        "      let expRes := BitVec.ofNat 32 (parseNat parts[3]!)",
        "      let expFlags := BitVec.ofNat 5 (parseNat parts[4]!)",
        "      if got.io_result != expRes || got.io_fflags != expFlags then",
        "        mismatches := mismatches + 1",
        "        if firstMsg.isEmpty then",
        '          firstMsg := s!"{idx}|{parts[0]!} {parts[1]!} {parts[2]!}|{got.io_result.toNat} {got.io_fflags.toNat}|{expRes.toNat} {expFlags.toNat}"',
        "      idx := idx + 1",
        '    IO.FS.writeFile outPath s!"{idx}\\n{mismatches}\\n{firstMsg}\\n"',
        '  | _ => throw (IO.userError "Usage: diff_filter <in.txt> <out.txt>")',
        "",
    ])

    with tempfile.TemporaryDirectory(prefix="theoremv_fudian_duv_diff_") as tmp:
        tmp_dir = Path(tmp)
        in_file = tmp_dir / "vectors.txt"
        out_file = tmp_dir / "result.txt"
        rows = [
            f"{v['a']} {v['b']} {v['rm']} {o['result']} {o['fflags']}"
            for v, o in zip(vectors, expected_outputs)
        ]
        in_file.write_text("\n".join(rows) + "\n", encoding="utf-8")

        if len(vectors) >= NATIVE_MODE_THRESHOLD:
            proc = _run_native_diff_filter(
                lean_dir=lean_dir,
                script_code=script_code,
                in_file=in_file,
                out_file=out_file,
                timeout_s=timeout_s,
            )
        else:
            script_file = tmp_dir / "FudianDuvDiff.lean"
            script_file.write_text(script_code, encoding="utf-8")
            proc = subprocess.run(
                ["lake", "env", "lean", "--run", str(script_file), str(in_file), str(out_file)],
                cwd=lean_dir,
                env=lean_env(),
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )

        if proc.returncode != 0:
            raise RuntimeError(
                f"Lean DUV differential runner failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
            )
        res_lines = out_file.read_text(encoding="utf-8").splitlines()
        tested = int(res_lines[0]) if len(res_lines) > 0 and res_lines[0].strip() else 0
        mismatches = int(res_lines[1]) if len(res_lines) > 1 and res_lines[1].strip() else 0
        first_raw = res_lines[2].strip() if len(res_lines) > 2 else ""

    first_mm: Optional[Dict[str, object]] = None
    if first_raw:
        parts = first_raw.split("|")
        if len(parts) == 4:
            in_vals = [int(x) for x in parts[1].split()]
            got_vals = [int(x) for x in parts[2].split()]
            exp_vals = [int(x) for x in parts[3].split()]
            first_mm = {
                "vector_index": int(parts[0]),
                "inputs": {"a": in_vals[0], "b": in_vals[1], "rm": in_vals[2]},
                "lean_duv_outputs": {"result": got_vals[0], "fflags": got_vals[1]},
                "rtl_outputs": {"result": exp_vals[0], "fflags": exp_vals[1]},
            }
    return tested, mismatches, first_mm


def validate_fudian_comb_three_way(
    *,
    rtl_file: Path,
    top: str,
    op: SoftFloatF32Op,
    ref_spec: CRefSpec,
    duv_module: str,
    duv_namespace: str,
    lean_dir: Path,
    rtl_random_vectors: int = 10_000,
    ref_random_vectors: int = 100_000,
    seed: int = 42,
) -> ThreeWayValidationResult:
    """Run the full three-way differential gate for a combinational Fudian FPU unit (`FADD`)."""
    t0 = time.perf_counter()

    # 1. Generate vectors: 1,445 IEEE-754 corners + rtl_random_vectors (>= 10,000)
    rtl_vectors = generate_f32_binary_test_vectors(num_random=rtl_random_vectors, seed=seed)

    # 2. Simulate unmodified RTL via cocotb + Verilator (X/Z/U rejected)
    sim_input_ports = ["clock", "reset", "io_a", "io_b", "io_rm"]
    sim_output_ports = ["io_result", "io_fflags"]
    sim_rows_in = [[0, 0, v["a"], v["b"], v["rm"]] for v in rtl_vectors]
    _sim_name, sim_rows_out, _sim_s = simulate_rtl_vectors(
        rtl_files=[rtl_file],
        top=top,
        input_ports=sim_input_ports,
        output_ports=sim_output_ports,
        clock_port=None,
        vectors=sim_rows_in,
        warmup_cycles=0,
    )
    if len(sim_rows_out) != len(rtl_vectors):
        raise RuntimeError(
            f"RTL simulator output count mismatch for `{top}`: "
            f"expected {len(rtl_vectors)} rows, got {len(sim_rows_out)}"
        )
    rtl_outputs = [{"result": r[0], "fflags": r[1]} for r in sim_rows_out]

    # 3. Check (a): RTL <-> Lean DUV
    duv_tested, duv_mm, first_duv_mm = _eval_lean_comb_fpu_duv(
        lean_dir=lean_dir,
        duv_module=duv_module,
        duv_namespace=duv_namespace,
        vectors=rtl_vectors,
        expected_outputs=rtl_outputs,
    )
    if duv_tested != len(rtl_vectors):
        raise RuntimeError(
            f"Lean DUV tested count mismatch for `{top}`: "
            f"expected {len(rtl_vectors)} vectors, got {duv_tested}"
        )

    # 4. Check (c): RTL <-> Native SoftFloat 3e
    native_rtl_outputs = eval_softfloat_batch(op, rtl_vectors)
    rtl_nat_mm = 0
    first_rtl_nat_mm: Optional[Dict[str, object]] = None
    for idx, (v, r_out, n_out) in enumerate(zip(rtl_vectors, rtl_outputs, native_rtl_outputs)):
        if r_out != n_out:
            rtl_nat_mm += 1
            if first_rtl_nat_mm is None:
                first_rtl_nat_mm = {
                    "vector_index": idx,
                    "inputs": v,
                    "rtl_outputs": r_out,
                    "native_outputs": n_out,
                }

    # 5. Check (b): Native SoftFloat 3e <-> Lean REF (corner matrix + ref_random_vectors)
    ref_vectors = generate_f32_binary_test_vectors(num_random=ref_random_vectors, seed=seed)
    native_ref_outputs = eval_softfloat_batch(op, ref_vectors)
    ref_diff: CRefDifferentialResult = validate_lean_ref_against_native(
        ref_spec,
        lean_dir,
        ref_vectors,
        native_ref_outputs,
    )

    return ThreeWayValidationResult(
        top=top,
        op=op,
        rtl_vs_lean_duv_cycles=duv_tested,
        rtl_vs_lean_duv_mismatches=duv_mm,
        native_vs_lean_ref_vectors=ref_diff.tested_vectors,
        native_vs_lean_ref_mismatches=ref_diff.mismatches,
        rtl_vs_native_vectors=len(rtl_vectors),
        rtl_vs_native_mismatches=rtl_nat_mm,
        elapsed_s=round(time.perf_counter() - t0, 3),
        first_rtl_vs_duv_mismatch=first_duv_mm,
        first_native_vs_ref_mismatch=ref_diff.first_mismatch,
        first_rtl_vs_native_mismatch=first_rtl_nat_mm,
    )
