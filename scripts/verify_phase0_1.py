#!/usr/bin/env python3
"""Run Phase 0 & Phase 1 exit-gate verification across Verilog, SV, hierarchical loop, and VHDL."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from dataclasses import asdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from verification.diff_validator import validate_rtl_against_lean  # noqa: E402


def check_phase0() -> dict:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
    res = subprocess.run(
        ["lake", "build", "TheoremV.SmokeTest"],
        cwd=REPO_ROOT / "lean",
        env=env,
        capture_output=True,
        text=True,
    )
    ok = res.returncode == 0 and "sorryAx" not in res.stdout and "sorryAx" not in res.stderr
    return {
        "passed": ok,
        "returncode": res.returncode,
        "stdout": res.stdout.strip(),
        "stderr": res.stderr.strip(),
    }


def main() -> int:
    print("=== Phase 0: Lean 4 Runtime & bv_decide Smoke Test ===")
    p0 = check_phase0()
    print(f"Phase 0 passed: {p0['passed']}")
    if not p0["passed"]:
        print(p0["stdout"])
        print(p0["stderr"])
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

    print("\n=== Phase 1: Multi-HDL Compiler & cocotb Differential Validation (10,000 cycles each) ===")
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
        status = "PASS" if r.mismatches == 0 else "FAIL"
        if r.mismatches != 0:
            all_ok = False
        print(
            f"   [{status}] {r.top} ({r.hdl_kind} via {r.simulator}): "
            f"{r.num_cycles} cycles, mismatches={r.mismatches}, "
            f"modules={r.modules_preserved}, "
            f"compile={r.compile_s}s, lean_build={r.lean_build_s}s, "
            f"lean_exec={r.lean_exec_s}s, sim={r.sim_exec_s}s"
        )
        if r.first_mismatch:
            print(f"   First mismatch: {r.first_mismatch}")

    report = {"phase0": p0, "phase1": results, "all_passed": p0["passed"] and all_ok}
    out_json = REPO_ROOT / "benchmarks" / "phase1" / "validation_report.json"
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nReport written to {out_json}")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
