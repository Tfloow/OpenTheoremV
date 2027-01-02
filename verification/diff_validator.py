"""End-to-end differential validator: compiled Lean 4 FSM vs. cocotb (Verilator / GHDL).

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Uses Python + cocotb (Verilator for Verilog/SV, GHDL for VHDL) for translator soundness
  validation in addition to native Verilog/C++ flows.
"""

from __future__ import annotations

import json
import os
import random
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, List, Optional, Sequence, Tuple, Union

from cocotb_tools.runner import get_runner

from compiler.dep_analysis import analyze_design
from compiler.ir import Design
from compiler.lean_emitter import (
    compile_rtl_to_lean,
    compile_rtl_to_lean_package,
    sanitize_ident,
    sanitize_mod_name,
)
from verification.proof_audit import lean_env


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
GEN_DIR = LEAN_DIR / "TheoremV" / "Generated"
MIN_SOUNDNESS_CYCLES = 10_000


@dataclass
class ValidationResult:
    top: str
    hdl_kind: str
    simulator: str
    num_cycles: int
    warmup_cycles: int
    total_cycles: int
    mismatches: int
    first_mismatch: Optional[dict]
    modules_preserved: List[str]
    compile_s: float
    lean_build_s: float
    lean_exec_s: float
    sim_exec_s: float
    lean_file: str

    @property
    def passed_soundness_gate(self) -> bool:
        """Enforce AGENTS.md Contract #3: 0 mismatches over >= MIN_SOUNDNESS_CYCLES post-reset cycles."""
        return self.mismatches == 0 and self.num_cycles >= MIN_SOUNDNESS_CYCLES


def _corner_values(width: int) -> List[int]:
    mask = (1 << width) - 1
    vals = [0, 1 & mask, mask]
    if width >= 2:
        vals.append(1 << (width - 1))
        vals.append((1 << (width - 1)) - 1)
        alt1 = int(("10" * ((width + 1) // 2))[:width], 2)
        alt2 = (~alt1) & mask
        vals.extend([alt1, alt2])
    return list(dict.fromkeys(vals))


def generate_vectors(
    input_widths: List[Tuple[str, int]],
    num_cycles: int,
    reset_port: Optional[str] = None,
    reset_active_high: bool = True,
    seed: int = 42,
) -> List[List[int]]:
    """Generate deterministic corner-case + randomized stimulus vectors."""
    rng = random.Random(seed)
    vectors: List[List[int]] = []
    corners = {pname: _corner_values(w) for pname, w in input_widths}

    for cycle in range(num_cycles):
        row: List[int] = []
        for pname, w in input_widths:
            mask = (1 << w) - 1
            if reset_port is not None and pname == reset_port:
                # Hold reset for first 2 cycles, then rare random resets (1%)
                if cycle < 2:
                    val = 1 if reset_active_high else 0
                elif rng.random() < 0.01:
                    val = 1 if reset_active_high else 0
                else:
                    val = 0 if reset_active_high else 1
            elif cycle < 64:
                # Corner-case sweep in early cycles
                val = rng.choice(corners[pname])
            else:
                val = rng.getrandbits(w) & mask
            row.append(val)
        vectors.append(row)
    return vectors


def _emit_lean_runner(
    top_mod_lean: str,
    root_ns: str,
    import_mod: str,
    input_ports: List[Tuple[str, int]],
    output_ports: List[Tuple[str, int]],
    is_sequential: bool,
) -> str:
    """Emit a Lean 4 script that executes the compiled FSM over a TSV vector file."""
    lines: List[str] = [
        f"import {import_mod}",
        f"open {root_ns}.{top_mod_lean}",
        "",
        "def parseNat (s : String) : Nat := s.trimAscii.toString.toNat!",
        "",
        "def main (args : List String) : IO Unit := do",
        "  match args with",
        "  | [inPath, outPath] =>",
        "    let content ← IO.FS.readFile inPath",
        "    let mut st := init",
        "    let mut outLines : Array String := #[]",
        "    for line in content.splitOn \"\\n\" do",
        "      let trimmed := line.trimAscii.toString",
        "      if trimmed.isEmpty then continue",
        "      let parts := (trimmed.splitOn \" \").toArray",
    ]
    # Parse each input field
    field_assigns: List[str] = []
    for idx, (pname, w) in enumerate(input_ports):
        fname = sanitize_ident(pname, prefix="in_")
        field_assigns.append(f"{fname} := BitVec.ofNat {w} (parseNat parts[{idx}]!)")
    inp_lit = "{ " + ", ".join(field_assigns) + " }" if field_assigns else "{}"
    lines.append(f"      let inp : Input := {inp_lit}")
    lines.append("      let out := outputs st inp")

    # Format output fields as space-separated decimal integers
    out_exprs = [
        f"toString out.{sanitize_ident(pname, prefix='out_')}.toNat"
        for pname, _ in output_ports
    ]
    if out_exprs:
        joined = " ++ \" \" ++ ".join(out_exprs)
        lines.append(f"      outLines := outLines.push ({joined})")
    else:
        lines.append("      outLines := outLines.push \"\"")

    if is_sequential:
        lines.append("      st := step st inp")

    lines.extend([
        "    IO.FS.writeFile outPath (String.intercalate \"\\n\" outLines.toList ++ \"\\n\")",
        "  | _ => throw (IO.userError \"Usage: runner <in.txt> <out.txt>\")",
        "",
    ])
    return "\n".join(lines)


def _lean_env() -> dict:
    return lean_env()


def validate_rtl_against_lean(
    rtl_files: Iterable[Union[str, Path]],
    top: str,
    num_cycles: int = 10_000,
    reset_port: Optional[str] = None,
    reset_active_high: bool = True,
    flatten: bool = False,
    seed: int = 42,
    *,
    lean_dir: Optional[Path] = None,
    lean_lib_name: str = "TheoremV",
    lean_module: Optional[str] = None,
    defines: Sequence[str] = (),
    include_dirs: Sequence[Path] = (),
    use_package: bool = False,
) -> ValidationResult:
    """Compile RTL to Lean 4 and run bit-exact differential validation against cocotb."""
    files = [Path(f).resolve() for f in rtl_files]
    is_vhdl = any(f.suffix.lower() in {".vhd", ".vhdl"} for f in files)
    hdl_kind = "VHDL" if is_vhdl else ("SystemVerilog" if any(f.suffix.lower() == ".sv" for f in files) else "Verilog")

    target_lean_dir = Path(lean_dir) if lean_dir is not None else LEAN_DIR
    mod_camel = sanitize_mod_name(top)
    root_ns = lean_module or f"{lean_lib_name}.Generated.{mod_camel}"
    rel_parts = root_ns.split(".")
    out_lean = target_lean_dir.joinpath(*rel_parts).with_suffix(".lean")

    # 1. Compile RTL -> Lean 4
    t0 = time.perf_counter()
    if use_package:
        out_pkg_dir = target_lean_dir.joinpath(*rel_parts)
        _, _, design = compile_rtl_to_lean_package(
            rtl_files=files,
            top=top,
            out_dir=out_pkg_dir,
            root_namespace=root_ns,
            flatten=flatten,
            defines=defines,
            include_dirs=include_dirs,
        )
    else:
        _, design = compile_rtl_to_lean(
            rtl_files=files,
            top=top,
            out_lean=out_lean,
            root_namespace=root_ns,
            flatten=flatten,
            defines=defines,
            include_dirs=include_dirs,
        )
    compile_s = time.perf_counter() - t0

    mod_order, analyses = analyze_design(design)
    top_mod = design.modules[design.top]
    top_ana = analyses[design.top]
    clock_ports = sorted(top_ana.clock_ports)
    clock_port = clock_ports[0] if clock_ports else None
    is_sequential = clock_port is not None

    input_ports = [
        (pname, top_mod.ports[pname].width)
        for pname in sorted(top_mod.input_ports().keys())
        if pname not in top_ana.clock_ports
    ]
    output_ports = [
        (pname, top_mod.ports[pname].width)
        for pname in sorted(top_mod.output_ports().keys())
    ]

    # 2. Build generated Lean module
    t1 = time.perf_counter()
    build_res = subprocess.run(
        ["lake", "build", root_ns],
        cwd=target_lean_dir,
        env=_lean_env(),
        capture_output=True,
        text=True,
    )
    lean_build_s = time.perf_counter() - t1
    if build_res.returncode != 0:
        raise RuntimeError(
            f"Lean build failed for {out_lean}:\nSTDOUT:\n{build_res.stdout}\nSTDERR:\n{build_res.stderr}"
        )

    # 3. Generate stimulus vectors (add warmup cycles so >= num_cycles post-reset cycles are compared)
    warmup_cycles = 2 if reset_port is not None else 0
    total_cycles = num_cycles + warmup_cycles
    vectors = generate_vectors(
        input_widths=input_ports,
        num_cycles=total_cycles,
        reset_port=reset_port,
        reset_active_high=reset_active_high,
        seed=seed,
    )

    with tempfile.TemporaryDirectory(prefix=f"theoremv_val_{top}_") as tmp:
        tmp_dir = Path(tmp)
        lean_in = tmp_dir / "vectors_in.txt"
        lean_out = tmp_dir / "lean_out.txt"
        runner_lean = tmp_dir / f"{mod_camel}Runner.lean"

        lean_in.write_text(
            "\n".join(" ".join(str(x) for x in row) for row in vectors) + "\n",
            encoding="utf-8",
        )
        runner_code = _emit_lean_runner(
            top_mod_lean=sanitize_mod_name(design.top),
            root_ns=root_ns,
            import_mod=root_ns,
            input_ports=input_ports,
            output_ports=output_ports,
            is_sequential=is_sequential,
        )
        runner_lean.write_text(runner_code, encoding="utf-8")

        # 4. Run Lean 4 FSM over all vectors
        t2 = time.perf_counter()
        exec_res = subprocess.run(
            ["lake", "env", "lean", "--run", str(runner_lean), str(lean_in), str(lean_out)],
            cwd=target_lean_dir,
            env=_lean_env(),
            capture_output=True,
            text=True,
        )
        lean_exec_s = time.perf_counter() - t2
        if exec_res.returncode != 0:
            raise RuntimeError(
                f"Lean execution failed:\nSTDOUT:\n{exec_res.stdout}\nSTDERR:\n{exec_res.stderr}"
            )

        lean_rows: List[List[int]] = []
        for line in lean_out.read_text(encoding="utf-8").splitlines():
            if line.strip():
                lean_rows.append([int(x) for x in line.strip().split()])

        # 5. Run cocotb + Verilator (Verilog/SV) or cocotb + GHDL (VHDL)
        sim_spec = tmp_dir / "sim_spec.json"
        sim_out = tmp_dir / "sim_out.json"
        sim_spec.write_text(
            json.dumps({
                "input_ports": [p for p, _ in input_ports],
                "output_ports": [p for p, _ in output_ports],
                "clock_port": clock_port,
                "warmup_cycles": warmup_cycles,
                "vectors": vectors,
            }),
            encoding="utf-8",
        )

        sim_name = "ghdl" if is_vhdl else "verilator"
        runner = get_runner(sim_name)
        build_dir = tmp_dir / f"sim_build_{sim_name}"

        t3 = time.perf_counter()
        if is_vhdl:
            runner.build(
                sources=files,
                hdl_toplevel=top,
                build_dir=build_dir,
                build_args=["--std=08"],
                always=True,
            )
            runner.test(
                hdl_toplevel=top,
                test_module="verification.cocotb_runner",
                build_dir=build_dir,
                test_args=["--std=08"],
                extra_env={
                    "THEOREMV_SIM_SPEC": str(sim_spec),
                    "THEOREMV_SIM_OUT": str(sim_out),
                    "PYTHONPATH": str(REPO_ROOT),
                },
            )
        else:
            runner.build(
                sources=files,
                hdl_toplevel=top,
                build_dir=build_dir,
                build_args=["--Wno-fatal", "--build-jobs", "8"],
                always=True,
            )
            runner.test(
                hdl_toplevel=top,
                test_module="verification.cocotb_runner",
                build_dir=build_dir,
                extra_env={
                    "THEOREMV_SIM_SPEC": str(sim_spec),
                    "THEOREMV_SIM_OUT": str(sim_out),
                    "PYTHONPATH": str(REPO_ROOT),
                },
            )
        sim_exec_s = time.perf_counter() - t3

        sim_rows: List[List[int]] = json.loads(sim_out.read_text(encoding="utf-8"))

    # 6. Bit-exact comparison
    if len(lean_rows) != len(sim_rows):
        raise RuntimeError(f"Cycle count mismatch: Lean={len(lean_rows)} vs {sim_name}={len(sim_rows)}")

    mismatches = 0
    compared_cycles = 0
    first_mismatch: Optional[dict] = None
    out_names = [p for p, _ in output_ports]
    in_names = [p for p, _ in input_ports]

    for cycle, (lrow, srow) in enumerate(zip(lean_rows, sim_rows)):
        # Skip initial reset warmup cycles before uninitialized RTL state has settled
        if cycle < warmup_cycles:
            continue
        compared_cycles += 1
        if lrow != srow:
            mismatches += 1
            if first_mismatch is None:
                first_mismatch = {
                    "cycle": cycle,
                    "inputs": dict(zip(in_names, vectors[cycle])),
                    "lean_outputs": dict(zip(out_names, lrow)),
                    "sim_outputs": dict(zip(out_names, srow)),
                }

    if compared_cycles != num_cycles:
        raise RuntimeError(f"Expected {num_cycles} compared post-reset cycles, got {compared_cycles}")

    return ValidationResult(
        top=top,
        hdl_kind=hdl_kind,
        simulator=sim_name,
        num_cycles=compared_cycles,
        warmup_cycles=warmup_cycles,
        total_cycles=total_cycles,
        mismatches=mismatches,
        first_mismatch=first_mismatch,
        modules_preserved=mod_order,
        compile_s=round(compile_s, 3),
        lean_build_s=round(lean_build_s, 3),
        lean_exec_s=round(lean_exec_s, 3),
        sim_exec_s=round(sim_exec_s, 3),
        lean_file=str(out_lean.relative_to(REPO_ROOT)) if out_lean.is_relative_to(REPO_ROOT) else str(out_lean),
    )
