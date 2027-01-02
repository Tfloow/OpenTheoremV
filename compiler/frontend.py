"""Multi-HDL frontend: Verilog/SystemVerilog (Yosys) and VHDL (GHDL -> Yosys).

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Adds VHDL-2008 support via `ghdl --synth --out=verilog` into the same Yosys RTLIL pipeline
  (`paper.pdf` targets Verilog/SystemVerilog only).
"""

from __future__ import annotations

import json
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Iterable, List, Optional, Sequence, Tuple, Union


VHDL_SUFFIXES = {".vhd", ".vhdl"}
VERILOG_SUFFIXES = {".v", ".sv", ".vh", ".svh"}


def synthesize_vhdl_to_verilog(
    vhdl_files: List[Path],
    top: str,
    out_verilog: Path,
    vhdl_std: str = "08",
) -> Path:
    """Translate synthesizable VHDL files to Verilog using GHDL `--synth --out=verilog`."""
    cmd = [
        "ghdl",
        "--synth",
        f"--std={vhdl_std}",
        "--out=verilog",
        *[str(f) for f in vhdl_files],
        "-e",
        top,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"GHDL VHDL->Verilog synthesis failed (exit {res.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
        )
    out_verilog.write_text(res.stdout, encoding="utf-8")
    return out_verilog


def elaborate_to_yosys_json(
    rtl_files: Iterable[Union[str, Path]],
    top: str,
    out_json: Optional[Path] = None,
    flatten: bool = False,
    vhdl_std: str = "08",
    include_dirs: Optional[Sequence[Union[str, Path]]] = None,
    defines: Sequence[str] = (),
) -> Tuple[dict, Path]:
    """Elaborate Verilog, SystemVerilog, or VHDL files into word-level Yosys JSON.

    By default (`flatten=False`), preserves module hierarchy and word-level RTLIL cells
    (no bit-blasting via `techmap`/`abc`). Supports Verilog preprocessor `-D` (`defines`)
    and `-I` (`include_dirs`) flags for production RTL such as NVDLA.
    """
    files = [Path(f).resolve() for f in rtl_files]
    vhdl_files = [f for f in files if f.suffix.lower() in VHDL_SUFFIXES]
    verilog_files = [f for f in files if f.suffix.lower() in VERILOG_SUFFIXES]

    if not vhdl_files and not verilog_files:
        raise ValueError(f"No recognized Verilog/SystemVerilog/VHDL files in {files}")

    tmp_ctx = tempfile.TemporaryDirectory(prefix="theoremv_yosys_")
    tmp_dir = Path(tmp_ctx.name)
    try:
        all_verilog: List[Path] = list(verilog_files)
        if vhdl_files:
            synth_v = tmp_dir / f"{top}_from_vhdl.v"
            synthesize_vhdl_to_verilog(vhdl_files, top=top, out_verilog=synth_v, vhdl_std=vhdl_std)
            all_verilog.append(synth_v)

        json_target = Path(out_json).resolve() if out_json is not None else (tmp_dir / f"{top}.json")
        json_target.parent.mkdir(parents=True, exist_ok=True)
        # Yosys `-p` tokenizer splits strictly on whitespace without shell quoting,
        # so stage paths containing whitespace via symlinks / a temp output path.
        def _yosys_safe_path(p: Path, prefix: str, idx: int) -> Path:
            resolved = p.resolve()
            if not any(ch.isspace() for ch in str(resolved)):
                return resolved
            link_path = tmp_dir / f"{prefix}_{idx}{resolved.suffix}"
            link_path.symlink_to(resolved)
            return link_path

        safe_verilog = [_yosys_safe_path(f, "rtl", i) for i, f in enumerate(all_verilog)]
        json_path = (
            (tmp_dir / f"{top}_out.json")
            if any(ch.isspace() for ch in str(json_target))
            else json_target
        )

        preproc_flags: List[str] = []
        if defines:
            for d in defines:
                stripped = d.strip()
                if not stripped or stripped == "-D":
                    continue
                if stripped.startswith("-D"):
                    name = stripped[2:].strip()
                    if not name:
                        continue
                    preproc_flags.append(f"-D{name}")
                else:
                    preproc_flags.append(f"-D{stripped}")
        if include_dirs:
            for i, inc in enumerate(include_dirs):
                safe_inc = _yosys_safe_path(Path(inc), "inc", i)
                preproc_flags.append(f"-I{safe_inc}")
        flag_str = (" ".join(preproc_flags) + " ") if preproc_flags else ""

        read_cmds = [f"read_verilog -sv {flag_str}{f}" for f in safe_verilog]
        passes = [
            *read_cmds,
            f"hierarchy -check -top {top}",
            "proc",
            "opt_expr",
            "opt_clean",
            "memory_dff",
            "opt_clean",
        ]
        if flatten:
            passes.extend(["flatten -noscopeinfo", "opt_expr", "opt_clean"])
        passes.append(f"write_json {json_path}")

        script = "; ".join(passes)
        res = subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(
                f"Yosys elaboration failed (exit {res.returncode}):\n"
                f"SCRIPT: {script}\nSTDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
            )

        data = json.loads(json_path.read_text(encoding="utf-8"))
        if json_path != json_target:
            shutil.copy2(json_path, json_target)
        return data, json_target
    finally:
        if out_json is not None:
            tmp_ctx.cleanup()
        else:
            # Data is already parsed into memory; safe to clean up temp dir
            tmp_ctx.cleanup()
