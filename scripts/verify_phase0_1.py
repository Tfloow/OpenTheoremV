#!/usr/bin/env python3
"""Run Phase 0 & Phase 1 exit-gate verification across Verilog, SV, hierarchical loop, and VHDL."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from dataclasses import asdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from verification.diff_validator import validate_rtl_against_lean  # noqa: E402

ALLOWED_STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LRAT_AXIOM_RE = re.compile(r"^.*\._native\.bv_decide\.ax_\d+_\d+$")
AXIOM_BLOCK_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.MULTILINE | re.DOTALL,
)
FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|axiom)\b")
THEOREM_DECL_RE = re.compile(r"^\s*(theorem|lemma)\s+", re.MULTILINE)


def _is_allowed_axiom(ax: str) -> bool:
    return ax in ALLOWED_STD_AXIOMS or bool(LRAT_AXIOM_RE.match(ax))


def _scan_lean_sources_for_forbidden(lean_src_dir: Path) -> list[str]:
    hits: list[str] = []
    for lean_file in sorted(lean_src_dir.rglob("*.lean")):
        for lineno, line in enumerate(lean_file.read_text(encoding="utf-8").splitlines(), start=1):
            code = line.split("--", 1)[0]
            if FORBIDDEN_TOKEN_RE.search(code):
                hits.append(f"{lean_file.relative_to(REPO_ROOT)}:{lineno}: {line.strip()}")
    return hits


def check_phase0() -> dict:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
    lean_dir = REPO_ROOT / "lean"

    t0 = time.perf_counter()
    build_res = subprocess.run(
        ["lake", "build", "TheoremV.SmokeTest"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    lake_build_s = round(time.perf_counter() - t0, 3)

    # Always run `lake env lean` directly on SmokeTest.lean so `#print axioms` is emitted
    # deterministically even when `.olean` build artifacts are already cached.
    audit_res = subprocess.run(
        ["lake", "env", "lean", "TheoremV/SmokeTest.lean"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
    )

    combined = f"{audit_res.stdout}\n{audit_res.stderr}"
    audited_theorems: dict[str, list[str]] = {}
    disallowed_axioms: dict[str, list[str]] = {}
    for m in AXIOM_BLOCK_RE.finditer(combined):
        thm = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        audited_theorems[thm] = axs
        bad = [a for a in axs if not _is_allowed_axiom(a)]
        if bad:
            disallowed_axioms[thm] = bad

    forbidden_hits = _scan_lean_sources_for_forbidden(lean_dir / "TheoremV")
    smoke_text = (lean_dir / "TheoremV" / "SmokeTest.lean").read_text(encoding="utf-8")
    proof_loc = sum(1 for line in smoke_text.splitlines() if line.strip())
    theorem_count = len(THEOREM_DECL_RE.findall(smoke_text))

    ok = (
        build_res.returncode == 0
        and audit_res.returncode == 0
        and lake_build_s < 15.0
        and len(audited_theorems) >= theorem_count
        and theorem_count > 0
        and not disallowed_axioms
        and not forbidden_hits
    )
    return {
        "passed": ok,
        "returncode": build_res.returncode,
        "audit_returncode": audit_res.returncode,
        "lake_build_s": lake_build_s,
        "build_time_gate_s": 15.0,
        "proof_loc": proof_loc,
        "theorem_count": theorem_count,
        "audited_theorems": audited_theorems,
        "disallowed_axioms": disallowed_axioms,
        "forbidden_source_hits": forbidden_hits,
        "stdout": audit_res.stdout.strip(),
        "stderr": audit_res.stderr.strip(),
    }


def _render_markdown_report(report: dict) -> str:
    p0 = report["phase0"]
    lines = [
        "# Phase 0 & Phase 1 Verification Report",
        "",
        f"- **Overall Status**: `{'PASS' if report['all_passed'] else 'FAIL'}`",
        f"- **Active Wall-Clock Time**: `{report['active_wall_clock_s']}s`",
        f"- **Phase 0 `lake build` Time**: `{p0['lake_build_s']}s` (gate `< {p0['build_time_gate_s']}s`)",
        f"- **Phase 0 Proof LoC / Theorems**: `{p0['proof_loc']}` LoC / `{p0['theorem_count']}` theorems (`0` `sorry`/`admit`/custom axioms)",
        f"- **Speculated IR Iterations / LLM Tokens**: `{report['ir_iterations']}` / `{report['llm_tokens']}` (Phase 0–1)",
        "",
        "## Phase 0 Axiom Audit (`#print axioms` Allowlist)",
        "",
        "| Theorem | Axioms | Status |",
        "| :--- | :--- | :--- |",
    ]
    for thm, axs in p0["audited_theorems"].items():
        bad = p0["disallowed_axioms"].get(thm, [])
        st = "PASS" if not bad else f"FAIL ({', '.join(bad)})"
        lines.append(f"| `{thm}` | `{', '.join(axs)}` | {st} |")

    lines.extend([
        "",
        "## Phase 1 Differential Validation (Post-Reset Cycles >= 10,000, X/Z/U Rejected)",
        "",
        "| Circuit | HDL / Sim | Compared Cycles | Warmup | Mismatches | Modules Preserved | Compile / Build / Lean / Sim (s) |",
        "| :--- | :--- | ---: | ---: | ---: | :--- | :--- |",
    ])
    for r in report["phase1"]:
        mods = ", ".join(f"`{m}`" for m in r["modules_preserved"])
        timings = f"{r['compile_s']} / {r['lean_build_s']} / {r['lean_exec_s']} / {r['sim_exec_s']}"
        lines.append(
            f"| `{r['top']}` | {r['hdl_kind']} / {r['simulator']} | {r['num_cycles']} | "
            f"{r['warmup_cycles']} | {r['mismatches']} | {mods} | {timings} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    t_start = time.perf_counter()
    print("=== Phase 0: Lean 4 Runtime & bv_decide Smoke Test ===")
    p0 = check_phase0()
    print(
        f"Phase 0 passed: {p0['passed']} "
        f"(lake_build={p0['lake_build_s']}s, audited={len(p0['audited_theorems'])}/{p0['theorem_count']}, "
        f"disallowed_axioms={len(p0['disallowed_axioms'])}, forbidden_hits={len(p0['forbidden_source_hits'])})"
    )
    if not p0["passed"]:
        print(p0["stdout"])
        print(p0["stderr"])
        if p0["disallowed_axioms"]:
            print(f"Disallowed axioms: {p0['disallowed_axioms']}")
        if p0["forbidden_source_hits"]:
            print(f"Forbidden source hits: {p0['forbidden_source_hits']}")
        return 1

    suite = [
        {
            "rtl_files": [REPO_ROOT / "benchmarks/phase1/alu32.v"],
            "top": "alu32",
            "reset_port": None,
            "num_cycles": 10_000,
        },
        {
            "rtl_files": [REPO_ROOT / "benchmarks/phase1/acc_fsm.sv"],
            "top": "acc_fsm",
            "reset_port": "rst",
            "num_cycles": 10_000,
        },
        {
            "rtl_files": [REPO_ROOT / "benchmarks/phase1/false_loop_hier.v"],
            "top": "false_loop_hier",
            "reset_port": "rst",
            "num_cycles": 10_000,
        },
        {
            "rtl_files": [REPO_ROOT / "benchmarks/phase1/mac_vhdl.vhd"],
            "top": "mac_vhdl",
            "reset_port": "rst",
            "num_cycles": 10_000,
        },
    ]

    print("\n=== Phase 1: Multi-HDL Compiler & cocotb Differential Validation (>= 10,000 post-reset cycles each) ===")
    results = []
    all_ok = True
    for item in suite:
        print(f"\n-> Validating {item['top']} ({[p.name for p in item['rtl_files']]})...")
        r = validate_rtl_against_lean(
            rtl_files=item["rtl_files"],
            top=item["top"],
            num_cycles=item["num_cycles"],
            reset_port=item["reset_port"],
        )
        results.append(asdict(r))
        passed_circuit = r.mismatches == 0 and r.num_cycles >= 10_000
        status = "PASS" if passed_circuit else "FAIL"
        if not passed_circuit:
            all_ok = False
        print(
            f"   [{status}] {r.top} ({r.hdl_kind} via {r.simulator}): "
            f"{r.num_cycles} compared cycles (+{r.warmup_cycles} warmup = {r.total_cycles}), "
            f"mismatches={r.mismatches}, modules={r.modules_preserved}, "
            f"compile={r.compile_s}s, lean_build={r.lean_build_s}s, "
            f"lean_exec={r.lean_exec_s}s, sim={r.sim_exec_s}s"
        )
        if r.first_mismatch:
            print(f"   First mismatch: {r.first_mismatch}")

    active_wall_clock_s = round(time.perf_counter() - t_start, 3)
    report = {
        "proof_status": "PASS" if (p0["passed"] and all_ok) else "FAIL",
        "active_wall_clock_s": active_wall_clock_s,
        "ir_iterations": 0,
        "llm_tokens": 0,
        "phase0": p0,
        "phase1": results,
        "all_passed": p0["passed"] and all_ok,
    }
    out_json = REPO_ROOT / "benchmarks" / "phase1" / "validation_report.json"
    out_md = REPO_ROOT / "benchmarks" / "phase1" / "validation_report.md"
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    out_md.write_text(_render_markdown_report(report), encoding="utf-8")
    print(f"\nReports written to {out_json} and {out_md}")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
