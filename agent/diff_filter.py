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
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from agent.models import FilterResult, IRNode
from compiler.lean_emitter import sanitize_ident
from verification.proof_audit import lean_env
from verification.ref_translator import PortSpec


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
) -> List[Dict[str, int]]:
    """Generate deterministic corner-case + randomized operand dictionaries."""
    rng = random.Random(seed)
    samples: List[Dict[str, int]] = []

    # 1. Cartesian product of corner values (capped to half of num_samples)
    corner_lists = [_corner_values(p.width) for p in input_specs]
    max_corners = max(1, min(num_samples // 2, 128))
    for combo in itertools.islice(itertools.product(*corner_lists), max_corners):
        samples.append({p.name: v for p, v in zip(input_specs, combo)})

    # 2. Randomized samples for the remaining budget
    while len(samples) < num_samples:
        row: Dict[str, int] = {}
        for p in input_specs:
            mask = (1 << p.width) - 1
            row[p.name] = rng.getrandbits(p.width) & mask
        samples.append(row)

    return samples


def _emit_diff_filter_script(
    lhs: IRNode,
    rhs: IRNode,
    input_type: str,
    input_specs: Sequence[PortSpec],
    output_specs: Sequence[PortSpec],
    extra_imports: Sequence[str] = (),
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
        "    let summary := s!\"{idx}\\n{mismatches}\\n{firstMsg}\\n\"",
        "    IO.FS.writeFile outPath summary",
        "  | _ => throw (IO.userError \"Usage: diff_filter <in.txt> <out.txt>\")",
        "",
    ])
    return "\n".join(lines)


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
) -> FilterResult:
    """Execute native Lean differential testing between adjacent IR nodes `lhs` and `rhs`."""
    edge_key = f"{lhs.node_id}_eq_{rhs.node_id}"
    test_samples = list(samples) if samples is not None else generate_operand_samples(
        input_specs=input_specs,
        num_samples=num_samples,
        seed=seed,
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
        )
        script_file.write_text(script_code, encoding="utf-8")

        try:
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
                l_vals = [int(x) for x in parts[2].split()]
                r_vals = [int(x) for x in parts[3].split()]
                first_cex = {
                    "sample_index": idx,
                    "inputs": {p.name: v for p, v in zip(input_specs, in_vals)},
                    "lhs_outputs": {p.name: v for p, v in zip(output_specs, l_vals)},
                    "rhs_outputs": {p.name: v for p, v in zip(output_specs, r_vals)},
                }

        return FilterResult(
            edge_key=edge_key,
            passed=(mismatches == 0 and tested == len(test_samples)),
            tested_samples=tested,
            mismatches=mismatches,
            elapsed_s=elapsed_s,
            first_counterexample=first_cex,
        )
