"""Fast native Lean 4 differential filter for Speculated IR candidates (Phase 2, M2.1).

Implements Stage 2 'Filter' from `paper.pdf` (Section III-B, Fig. 2):
Before invoking expensive formal proof search on an adjacent edge `lhs ≡ rhs`,
executes both Lean 4 models on corner-case + randomized inputs via `lake env lean --run`
and immediately catches observable semantic mismatches within seconds.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import tempfile
import threading
import time
from pathlib import Path
from typing import Callable, Dict, List, Literal, Optional, Sequence, Tuple

from agent.models import FilterResult, IRNode
from compiler.lean_emitter import sanitize_ident
from verification.proof_audit import lean_env
from verification.ref_translator import PortSpec

NATIVE_MODE_THRESHOLD = 10_000
_NATIVE_FILTER_LOCK = threading.Lock()

# Deterministic IEEE-754 single-precision (f32) bit-pattern corners for Phase 3 FPU filtering
IEEE754_F32_CORNERS: Tuple[int, ...] = (
    0x00000000,  # +0.0
    0x80000000,  # -0.0
    0x00000001,  # +min_subnormal
    0x80000001,  # -min_subnormal
    0x007FFFFF,  # +max_subnormal
    0x807FFFFF,  # -max_subnormal
    0x00800000,  # +min_normal
    0x80800000,  # -min_normal
    0x3F800000,  # +1.0
    0xBF800000,  # -1.0
    0x7F7FFFFF,  # +max_normal
    0xFF7FFFFF,  # -max_normal
    0x7F800000,  # +inf
    0xFF800000,  # -inf
    0x7FC00000,  # canonical qNaN
    0x7FC00001,  # non-canonical qNaN
    0x7F800001,  # sNaN
)


def _corner_values(width: int) -> List[int]:
    mask = (1 << width) - 1
    vals = [0, 1 & mask, mask]
    if width >= 2:
        vals.append(1 << (width - 1))
        vals.append((1 << (width - 1)) - 1)
        vals.append(2 & mask)
        vals.append((mask - 1) & mask)
    return list(dict.fromkeys(vals))


def generate_operand_samples(
    input_specs: Sequence[PortSpec],
    num_samples: int = 256,
    seed: int = 42,
    input_filter: Optional[Callable[[Dict[str, int]], bool]] = None,
) -> List[Dict[str, int]]:
    """Generate deterministic corner-case + randomized operand dictionaries.

    When `input_filter` is provided (e.g. `lambda r: r["rm"] < 5` for RISC-V FPU
    preconditions), only samples satisfying `input_filter(row)` are emitted.
    """
    if num_samples <= 0:
        return []
    rng = random.Random(seed)
    samples: List[Dict[str, int]] = []

    # 1. Cartesian product of corner values (capped to half of num_samples)
    corner_lists = [_corner_values(p.width) for p in input_specs]
    max_corners = max(1, min(num_samples // 2, 128))
    for combo in itertools.product(*corner_lists):
        if len(samples) >= max_corners:
            break
        row = {p.name: v for p, v in zip(input_specs, combo)}
        if input_filter is None or input_filter(row):
            samples.append(row)

    # 2. Randomized samples for the remaining budget
    max_attempts = max(num_samples * 32, 1024)
    attempts = 0
    while len(samples) < num_samples and attempts < max_attempts:
        attempts += 1
        row = {}
        for p in input_specs:
            mask = (1 << p.width) - 1
            row[p.name] = rng.getrandbits(p.width) & mask
        if input_filter is None or input_filter(row):
            samples.append(row)

    return samples


def generate_ieee754_f32_samples(
    input_specs: Sequence[PortSpec],
    num_samples: int = 10_000,
    seed: int = 42,
    input_filter: Optional[Callable[[Dict[str, int]], bool]] = None,
) -> List[Dict[str, int]]:
    """Generate IEEE-754 f32 corner-case cross-products + randomized vectors."""
    if num_samples <= 0:
        return []
    rng = random.Random(seed)
    samples: List[Dict[str, int]] = []

    corner_lists: List[Sequence[int]] = []
    for p in input_specs:
        if p.width == 32:
            corner_lists.append(IEEE754_F32_CORNERS)
        elif p.name == "rm" and p.width == 3:
            corner_lists.append((0, 1, 2, 3, 4))
        else:
            corner_lists.append(_corner_values(p.width))

    for combo in itertools.product(*corner_lists):
        if len(samples) >= num_samples:
            break
        row = {p.name: v for p, v in zip(input_specs, combo)}
        if input_filter is None or input_filter(row):
            samples.append(row)

    max_attempts = max(num_samples * 16, 4096)
    attempts = 0
    while len(samples) < num_samples and attempts < max_attempts:
        attempts += 1
        row = {}
        for p in input_specs:
            if p.name == "rm" and p.width == 3:
                row[p.name] = rng.randrange(5)
            else:
                mask = (1 << p.width) - 1
                row[p.name] = rng.getrandbits(p.width) & mask
        if input_filter is None or input_filter(row):
            samples.append(row)

    return samples


def _emit_diff_filter_script(
    lhs: IRNode,
    rhs: IRNode,
    input_type: str,
    input_specs: Sequence[PortSpec],
    output_specs: Sequence[PortSpec],
    extra_imports: Sequence[str] = (),
    option_output: bool = False,
) -> str:
    """Emit a self-contained Lean 4 runner script comparing `lhs` and `rhs`."""
    imports = list(dict.fromkeys([*extra_imports, lhs.lean_module, rhs.lean_module]))
    lines: List[str] = [f"import {m}" for m in imports]
    lines.extend([
        "",
        "def parseNat (s : String) : Nat := s.trimAscii.toString.toNat!",
        "",
        "def main (args : List String) : IO Unit := do",
        "  match args with",
        "  | [inPath, outPath] =>",
        "    let content ← IO.FS.readFile inPath",
        "    let mut idx : Nat := 0",
        "    let mut mismatches : Nat := 0",
        "    let mut firstMsg : String := \"\"",
        "    for line in content.splitOn \"\\n\" do",
        "      let trimmed := line.trimAscii.toString",
        "      if trimmed.isEmpty then continue",
        "      let parts := (trimmed.splitOn \" \").toArray",
    ])

    field_assigns = [
        f"{sanitize_ident(p.name, prefix='in_')} := BitVec.ofNat {p.width} (parseNat parts[{i}]!)"
        for i, p in enumerate(input_specs)
    ]
    inp_lit = "{ " + ", ".join(field_assigns) + " }" if field_assigns else "{}"
    lines.append(f"      let inp : {input_type} := {inp_lit}")
    lines.append(f"      let l := {lhs.qualified_fn} inp")
    lines.append(f"      let r := {rhs.qualified_fn} inp")

    if option_output:
        val_fields = [f"toString v.{sanitize_ident(p.name, prefix='out_')}.toNat" for p in output_specs]
        val_str = ' ++ " " ++ '.join(val_fields) if val_fields else '""'
        lines.extend([
            "      if l != r then",
            "        mismatches := mismatches + 1",
            "        if firstMsg.isEmpty then",
            f"          let ls := match l with | none => \"none\" | some v => {val_str}",
            f"          let rs := match r with | none => \"none\" | some v => {val_str}",
            "          firstMsg := s!\"{idx}|{trimmed}|{ls}|{rs}\"",
            "      idx := idx + 1",
        ])
    else:
        lhs_fields = [f"toString l.{sanitize_ident(p.name, prefix='out_')}.toNat" for p in output_specs]
        rhs_fields = [f"toString r.{sanitize_ident(p.name, prefix='out_')}.toNat" for p in output_specs]
        lhs_str = ' ++ " " ++ '.join(lhs_fields) if lhs_fields else '""'
        rhs_str = ' ++ " " ++ '.join(rhs_fields) if rhs_fields else '""'
        lines.extend([
            "      if l != r then",
            "        mismatches := mismatches + 1",
            "        if firstMsg.isEmpty then",
            f"          firstMsg := s!\"{{idx}}|{{trimmed}}|{{{lhs_str}}}|{{{rhs_str}}}\"",
            "      idx := idx + 1",
        ])

    lines.extend([
        "    let summary := s!\"{idx}\\n{mismatches}\\n{firstMsg}\\n\"",
        "    IO.FS.writeFile outPath summary",
        "  | _ => throw (IO.userError \"Usage: diff_filter <in.txt> <out.txt>\")",
        "",
    ])
    return "\n".join(lines)


def _run_native_diff_filter(
    lean_dir: Path,
    script_code: str,
    in_file: Path,
    out_file: Path,
    timeout_s: float,
) -> subprocess.CompletedProcess[str]:
    """Compile and execute `diff_filter` via the Lake-managed `lean_exe diff_filter` target (Decision D5)."""
    lean_root = Path(lean_dir).resolve()
    main_file = lean_root / "DiffFilterMain.lean"
    bin_path = lean_root / ".lake" / "build" / "bin" / "diff_filter"
    with _NATIVE_FILTER_LOCK:
        prior = main_file.read_text(encoding="utf-8") if main_file.exists() else None
        try:
            main_file.write_text(script_code, encoding="utf-8")
            build_proc = subprocess.run(
                ["lake", "build", "diff_filter"],
                cwd=lean_root,
                env=lean_env(),
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            if build_proc.returncode != 0:
                return build_proc
            return subprocess.run(
                [str(bin_path), str(in_file), str(out_file)],
                cwd=lean_root,
                env=lean_env(),
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
        finally:
            if prior is not None:
                main_file.write_text(prior, encoding="utf-8")
            else:
                main_file.unlink(missing_ok=True)


def run_lean_diff_filter(
    lhs: IRNode,
    rhs: IRNode,
    input_type: str,
    input_specs: Sequence[PortSpec],
    output_specs: Sequence[PortSpec],
    lean_dir: Path,
    extra_imports: Sequence[str] = (),
    num_samples: int = 256,
    seed: int = 42,
    samples: Optional[Sequence[Dict[str, int]]] = None,
    timeout_s: float = 60.0,
    mode: Literal["auto", "interpret", "native"] = "auto",
    input_filter: Optional[Callable[[Dict[str, int]], bool]] = None,
    sample_generator: Optional[Callable[[], Sequence[Dict[str, int]]]] = None,
    option_output: bool = False,
) -> FilterResult:
    """Execute Lean differential testing between adjacent IR nodes `lhs` and `rhs`.

    Uses `lake env lean --run` for `< 10,000` samples and the Lake-managed native
    `diff_filter` executable for `>= 10,000` samples when `mode="auto"` (Decision D5).
    """
    edge_key = f"{lhs.node_id}_eq_{rhs.node_id}"
    if samples is not None:
        test_samples = list(samples)
        if input_filter is not None:
            test_samples = [s for s in test_samples if input_filter(s)]
    elif sample_generator is not None:
        test_samples = list(sample_generator())
        if input_filter is not None:
            test_samples = [s for s in test_samples if input_filter(s)]
    else:
        test_samples = generate_operand_samples(
            input_specs=input_specs,
            num_samples=num_samples,
            seed=seed,
            input_filter=input_filter,
        )

    use_native = (mode == "native") or (mode == "auto" and len(test_samples) >= NATIVE_MODE_THRESHOLD)

    if not test_samples:
        return FilterResult(
            edge_key=edge_key,
            passed=False,
            tested_samples=0,
            mismatches=0,
            elapsed_s=0.0,
            error="No samples to test (empty sample list or exhausted input_filter).",
        )

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix=f"theoremv_filter_{edge_key}_") as tmp:
        tmp_dir = Path(tmp)
        in_file = tmp_dir / "samples.txt"
        out_file = tmp_dir / "result.txt"
        script_file = tmp_dir / f"Filter_{edge_key}.lean"

        in_lines = [
            " ".join(str(s[p.name]) for p in input_specs)
            for s in test_samples
        ]
        in_file.write_text("\n".join(in_lines) + "\n", encoding="utf-8")

        script_code = _emit_diff_filter_script(
            lhs=lhs,
            rhs=rhs,
            input_type=input_type,
            input_specs=input_specs,
            output_specs=output_specs,
            extra_imports=extra_imports,
            option_output=option_output,
        )

        try:
            if use_native:
                proc = _run_native_diff_filter(
                    lean_dir=lean_dir,
                    script_code=script_code,
                    in_file=in_file,
                    out_file=out_file,
                    timeout_s=timeout_s,
                )
            else:
                script_file.write_text(script_code, encoding="utf-8")
                proc = subprocess.run(
                    ["lake", "env", "lean", "--run", str(script_file), str(in_file), str(out_file)],
                    cwd=lean_dir,
                    env=lean_env(),
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                )
        except subprocess.TimeoutExpired:
            return FilterResult(
                edge_key=edge_key,
                passed=False,
                tested_samples=0,
                mismatches=0,
                elapsed_s=round(time.perf_counter() - t0, 3),
                error=f"Lean differential filter timed out after {timeout_s}s",
            )

        elapsed_s = round(time.perf_counter() - t0, 3)
        if proc.returncode != 0:
            return FilterResult(
                edge_key=edge_key,
                passed=False,
                tested_samples=0,
                mismatches=0,
                elapsed_s=elapsed_s,
                error=f"Lean differential filter failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}",
            )

        result_lines = out_file.read_text(encoding="utf-8").splitlines()
        tested = int(result_lines[0]) if len(result_lines) > 0 and result_lines[0].strip() else 0
        mismatches = int(result_lines[1]) if len(result_lines) > 1 and result_lines[1].strip() else 0
        first_raw = result_lines[2].strip() if len(result_lines) > 2 else ""

        first_cex: Optional[Dict[str, object]] = None
        if first_raw:
            parts = first_raw.split("|")
            if len(parts) == 4:
                idx = int(parts[0])
                in_vals = [int(x) for x in parts[1].split()]
                lhs_raw = parts[2].strip()
                rhs_raw = parts[3].strip()
                lhs_out: object = (
                    None
                    if lhs_raw == "none"
                    else {p.name: int(v) for p, v in zip(output_specs, lhs_raw.split())}
                )
                rhs_out: object = (
                    None
                    if rhs_raw == "none"
                    else {p.name: int(v) for p, v in zip(output_specs, rhs_raw.split())}
                )
                first_cex = {
                    "sample_index": idx,
                    "inputs": {p.name: v for p, v in zip(input_specs, in_vals)},
                    "lhs_outputs": lhs_out,
                    "rhs_outputs": rhs_out,
                }

        return FilterResult(
            edge_key=edge_key,
            passed=(mismatches == 0 and tested == len(test_samples)),
            tested_samples=tested,
            mismatches=mismatches,
            elapsed_s=elapsed_s,
            first_counterexample=first_cex,
        )
