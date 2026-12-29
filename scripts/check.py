#!/usr/bin/env python3
"""Single repository check entrypoint run both locally and in CI.

Usage:
    uv run python scripts/check.py [--require-lean]
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from verification.proof_audit import audit_all_proofs, has_lake, scan_forbidden_tokens  # noqa: E402


def main() -> int:
    parser = argparse.ArgumentParser(description="Run TheoremV unit, hygiene, and Lean proof-audit checks.")
    parser.add_argument(
        "--require-lean",
        action="store_true",
        help="Fail if `lake` is not installed (used in CI and local full-toolchain checks).",
    )
    args = parser.parse_args()

    print("=== 1/2: Unit, Soundness & Repo Hygiene Tests (pytest) ===")
    pytest_res = subprocess.run(
        [sys.executable, "-m", "pytest", "-v"],
        cwd=REPO_ROOT,
    )
    if pytest_res.returncode != 0:
        return pytest_res.returncode

    print("\n=== 2/2: Lean 4 Proof Trust-Base Audit ===")
    forbidden = scan_forbidden_tokens(REPO_ROOT / "lean" / "TheoremV", repo_root=REPO_ROOT)
    if forbidden:
        print("FAIL: Forbidden Lean tokens detected:")
        for hit in forbidden:
            print(f"  - {hit}")
        return 1

    if not has_lake():
        if args.require_lean:
            print("FAIL: `lake` not found on PATH (or ~/.elan/bin) and --require-lean was set.")
            return 1
        print("NOTE: `lake` not found in current PATH; static Lean scan passed (use --require-lean for kernel audit).")
        return 0

    audit = audit_all_proofs(REPO_ROOT / "lean", repo_root=REPO_ROOT, build_time_gate_s=180.0)
    print(
        f"Lean proof audit passed: {audit['passed']} "
        f"(files={len(audit['proof_files'])}, build={audit['lake_build_s']}s/{audit['build_time_gate_s']}s, "
        f"audited={len(audit['audited_theorems'])}/{audit['theorem_count']}, "
        f"disallowed_axioms={len(audit['disallowed_axioms'])})"
    )
    if not audit["passed"]:
        if audit["stdout"]:
            print(audit["stdout"])
        if audit["stderr"]:
            print(audit["stderr"])
        if audit["disallowed_axioms"]:
            print(f"Disallowed axioms: {audit['disallowed_axioms']}")
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
