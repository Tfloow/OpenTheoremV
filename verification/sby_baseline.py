"""SymbiYosys (`sby`) + Z3 open-source model-checking baseline runner (Phase 2, M2.4).

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Uses open-source SymbiYosys (`sby`) + Z3 instead of commercial X-EPIC GalaxFV HEC
  for baseline equivalence comparison (AGENTS.md Contract #1: Zero Proprietary EDA).
"""

from __future__ import annotations

import os
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, List, Optional, Union

from compiler.frontend import synthesize_vhdl_to_verilog


@dataclass
class SbyBaselineResult:
    """Result of running SymbiYosys (`sby`) + Z3 BMC equivalence check."""

    name: str
    status: str  # "PASS", "FAIL", "TIMEOUT", "ERROR"
    depth: int
    elapsed_s: float
    engine: str = "smtbmc z3"
    detail: str = ""


def run_sby_bmc(
    *,
    name: str,
    rtl_files: Iterable[Union[str, Path]],
    miter_sv: str,
    miter_top: str,
    depth: int = 12,
    timeout_s: float = 30.0,
    vhdl_top: Optional[str] = None,
) -> SbyBaselineResult:
    """Run SymbiYosys bounded model checking (`smtbmc z3`) on a miter wrapping `rtl_files`."""
    files = [Path(f).resolve() for f in rtl_files]
    t0 = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix=f"theoremv_sby_{name}_") as tmp:
        tmp_dir = Path(tmp)
        verilog_sources: List[Path] = []
        for f in files:
            if f.suffix.lower() in {".vhd", ".vhdl"}:
                v_out = tmp_dir / f"{f.stem}_ghdl.v"
                synthesize_vhdl_to_verilog([f], top=vhdl_top or f.stem, out_verilog=v_out)
                verilog_sources.append(v_out)
            else:
                dst = tmp_dir / f.name
                dst.write_text(f.read_text(encoding="utf-8"), encoding="utf-8")
                verilog_sources.append(dst)

        miter_path = tmp_dir / f"{miter_top}.sv"
        miter_path.write_text(miter_sv, encoding="utf-8")

        read_cmds = [f"read -formal {p.name}" for p in verilog_sources]
        read_cmds.append(f"read -formal {miter_path.name}")
        file_list = [p.name for p in verilog_sources] + [miter_path.name]

        sby_text = "\n".join([
            "[options]",
            "mode bmc",
            f"depth {depth}",
            "",
            "[engines]",
            "smtbmc z3",
            "",
            "[script]",
            *read_cmds,
            f"prep -top {miter_top}",
            "",
            "[files]",
            *file_list,
            "",
        ])
        sby_path = tmp_dir / f"{name}.sby"
        sby_path.write_text(sby_text, encoding="utf-8")

        # Strip active virtualenv from PATH so `sby`'s `#!/usr/bin/env python3` uses system python3 (with click)
        sby_env = os.environ.copy()
        venv = sby_env.pop("VIRTUAL_ENV", None)
        if venv:
            venv_bin = str(Path(venv) / "bin")
            sby_env["PATH"] = os.pathsep.join(
                p for p in sby_env.get("PATH", "").split(os.pathsep) if p != venv_bin
            )

        try:
            proc = subprocess.run(
                ["sby", "-f", sby_path.name],
                cwd=tmp_dir,
                env=sby_env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
        except subprocess.TimeoutExpired:
            return SbyBaselineResult(
                name=name,
                status="TIMEOUT",
                depth=depth,
                elapsed_s=round(time.perf_counter() - t0, 3),
                detail=f"Exceeded {timeout_s}s timeout",
            )

        elapsed_s = round(time.perf_counter() - t0, 3)
        combined = f"{proc.stdout}\n{proc.stderr}"
        if proc.returncode == 0 and "DONE (PASS" in combined:
            status = "PASS"
        elif "DONE (FAIL" in combined:
            status = "FAIL"
        else:
            status = "ERROR"

        tail = "\n".join(combined.strip().splitlines()[-8:])
        return SbyBaselineResult(
            name=name,
            status=status,
            depth=depth,
            elapsed_s=elapsed_s,
            detail=tail,
        )
