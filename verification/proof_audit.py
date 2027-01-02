"""Reusable Lean 4 proof trust-base auditor for TheoremV.

Single owner for enforcing AGENTS.md Contract #2:
- Zero `sorry`, zero `admit`, zero custom `axiom` declarations in Lean sources.
- Every proof file declaring `theorem` or `lemma` under `lean/TheoremV/` is
  kernel-checked via `lake build` + `lake env lean` (`#print axioms`), allowing
  only Lean standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and
  kernel-verified `bv_decide`/LRAT axioms.
"""

from __future__ import annotations

from dataclasses import dataclass
import inspect
import os
import re
import shutil
import subprocess
import time
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

ALLOWED_STD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
LEAN_WORKSPACES: Tuple[Tuple[str, str], ...] = (
    ("lean", "TheoremV"),
    ("lean-phase3", "TheoremVPhase3"),
)
LRAT_AXIOM_RE = re.compile(
    r"^(?:"
    + "|".join(re.escape(lib) for _, lib in LEAN_WORKSPACES)
    + r")\.[A-Za-z0-9_.']+\._native\.bv_decide\.ax_\d+_\d+✝?$"
)
AXIOM_BLOCK_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.MULTILINE | re.DOTALL,
)
NO_AXIOMS_RE = re.compile(
    r"^'([^']+)'\s+does not depend on any axioms\s*$",
    re.MULTILINE,
)
FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|axiom)\b")
THEOREM_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)*(theorem|lemma)\s+",
    re.MULTILINE,
)


def lean_env() -> dict:
    """Return environment with `~/.elan/bin` prepended to `PATH`."""
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def has_lake() -> bool:
    """Return True if `lake` is available on PATH (including `~/.elan/bin`)."""
    return shutil.which("lake", path=lean_env().get("PATH", "")) is not None


def is_allowed_axiom(ax: str) -> bool:
    """Return True iff `ax` is a standard Lean axiom or a kernel-checked bv_decide LRAT axiom."""
    return ax in ALLOWED_STD_AXIOMS or bool(LRAT_AXIOM_RE.match(ax))


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments, nested `/- ... -/` block comments, and string literals.

    Preserves newline positions so line numbers remain exact for diagnostics.
    """
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == "'":
                # Skip Lean character literals like `'"'` inside interpolated strings (`s!"{'"'}"`).
                if i + 2 < n and text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                    out.append("    ")
                    i += 4
                elif i + 2 < n and text[i + 1] != "\\" and text[i + 2] == "'":
                    out.append("   ")
                    i += 3
                else:
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "'":
            # Skip Lean character literals like `'"'` or `'\''` so they do not toggle string mode
            if i + 2 < n and text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and text[i + 1] != "\\" and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def lean_dir_for_lib(lib_name: str) -> str:
    """Return the repository-relative Lean workspace directory owning `lib_name`."""
    for ws_dir, ws_lib in LEAN_WORKSPACES:
        if ws_lib == lib_name:
            return ws_dir
    known = ", ".join(ws_lib for _, ws_lib in LEAN_WORKSPACES)
    raise ValueError(f"Unknown Lean library {lib_name!r}; expected one of: {known}")


def scan_all_workspaces_forbidden_tokens(repo_root: Path) -> List[str]:
    """Scan every configured Lean workspace source tree in `LEAN_WORKSPACES` for forbidden tokens."""
    hits: List[str] = []
    for ws_dir, ws_lib in LEAN_WORKSPACES:
        src_dir = repo_root / ws_dir / ws_lib
        if src_dir.exists():
            hits.extend(scan_forbidden_tokens(src_dir, repo_root=repo_root))
    return hits


def scan_forbidden_tokens(lean_src_dir: Path, repo_root: Optional[Path] = None) -> List[str]:
    """Scan all `.lean` files under `lean_src_dir` for `sorry`, `admit`, or `axiom`."""
    hits: List[str] = []
    root = repo_root or lean_src_dir.parent
    for lean_file in sorted(lean_src_dir.rglob("*.lean")):
        raw = lean_file.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        raw_lines = raw.splitlines()
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            m = FORBIDDEN_TOKEN_RE.search(line)
            if m:
                rel = lean_file.relative_to(root) if lean_file.is_relative_to(root) else lean_file
                orig = raw_lines[lineno - 1].strip() if lineno - 1 < len(raw_lines) else line.strip()
                hits.append(
                    f"{rel}:{lineno}: forbidden token '{m.group(1)}' in `{orig}` "
                    f"(use kernel-checked proofs only; see verification/proof_audit.py)"
                )
    return hits


def count_theorems(lean_text: str) -> int:
    """Count `theorem` and `lemma` declarations in comment-stripped Lean source."""
    return len(THEOREM_DECL_RE.findall(strip_lean_comments(lean_text)))


def parse_axiom_audit(output: str) -> Tuple[Dict[str, List[str]], Dict[str, List[str]]]:
    """Parse `#print axioms` output into `(audited_theorems, disallowed_axioms)`."""
    audited_theorems: Dict[str, List[str]] = {}
    disallowed_axioms: Dict[str, List[str]] = {}
    for m in AXIOM_BLOCK_RE.finditer(output):
        thm = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        audited_theorems[thm] = axs
        bad = [a for a in axs if not is_allowed_axiom(a)]
        if bad:
            disallowed_axioms[thm] = bad
    for m in NO_AXIOMS_RE.finditer(output):
        thm = m.group(1).strip()
        audited_theorems.setdefault(thm, [])
    return audited_theorems, disallowed_axioms


@dataclass(frozen=True)
class EdgeAuditResult:
    """Result of Lean-side edge theorem type-check and axiom audit."""

    passed: bool
    audited_theorems: Dict[str, List[str]]
    disallowed_axioms: Dict[str, List[str]]
    type_check_passed: bool
    error_message: str = ""


def format_theorem_binders(
    ref_input_type: str,
    precondition_lean: Optional[str] = None,
) -> Tuple[str, str]:
    """Single source of truth for `(binder_decl, call_args)` on equivalence theorems (Decision D6)."""
    if precondition_lean and precondition_lean.strip():
        return f"(inp : {ref_input_type}) (hpre : {precondition_lean.strip()})", "inp hpre"
    return f"(inp : {ref_input_type})", "inp"


def build_edge_audit_snippet(
    *,
    edge_module: str,
    theorem_name: str,
    ref_module: str,
    ref_input_type: str,
    lhs_module: str,
    lhs_qualified_fn: str,
    rhs_module: str,
    rhs_qualified_fn: str,
    precondition_lean: Optional[str] = None,
) -> str:
    """Build a Lean 4 snippet that type-checks an edge theorem and prints its axioms."""
    imports = list(dict.fromkeys([ref_module, lhs_module, rhs_module, edge_module]))
    full_thm = f"{edge_module}.{theorem_name}"
    binders, call_args = format_theorem_binders(ref_input_type, precondition_lean)
    lines = [
        *[f"import {m}" for m in imports],
        "",
        f"example {binders} : {lhs_qualified_fn} inp = {rhs_qualified_fn} inp :=",
        f"  {full_thm} {call_args}",
        "",
        f"#print axioms {full_thm}",
        "",
    ]
    return "\n".join(lines)


def verify_edge_theorem(
    lean_dir: Path,
    *,
    edge_module: str,
    theorem_name: str,
    ref_module: str,
    ref_input_type: str,
    lhs_module: str,
    lhs_qualified_fn: str,
    rhs_module: str,
    rhs_qualified_fn: str,
    precondition_lean: Optional[str] = None,
    timeout_s: float = 120.0,
    runner: Optional[Callable[..., subprocess.CompletedProcess[str]]] = None,
) -> EdgeAuditResult:
    """Verify an edge theorem's statement type and axioms in one `lake env lean --stdin` run."""
    snippet = build_edge_audit_snippet(
        edge_module=edge_module,
        theorem_name=theorem_name,
        ref_module=ref_module,
        ref_input_type=ref_input_type,
        lhs_module=lhs_module,
        lhs_qualified_fn=lhs_qualified_fn,
        rhs_module=rhs_module,
        rhs_qualified_fn=rhs_qualified_fn,
        precondition_lean=precondition_lean,
    )
    cmd = ["lake", "env", "lean", "--stdin"]
    if runner is not None:
        sig_target = getattr(runner, "side_effect", None)
        if not callable(sig_target):
            sig_target = runner
        sig = inspect.signature(sig_target)
        if "input_text" in sig.parameters or any(
            p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.parameters.values()
        ):
            res = runner(cmd, lean_dir, timeout_s, input_text=snippet)
        else:
            res = runner(cmd, lean_dir, timeout_s)
    else:
        res = subprocess.run(
            cmd,
            cwd=lean_dir,
            env=lean_env(),
            input=snippet,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )

    combined = f"{res.stdout}\n{res.stderr}".strip()
    audited, disallowed = parse_axiom_audit(combined)
    full_thm = f"{edge_module}.{theorem_name}"
    target_audited = full_thm in audited or theorem_name in audited
    type_check_passed = res.returncode == 0
    passed = type_check_passed and not disallowed and target_audited

    err = ""
    if not passed:
        if not type_check_passed:
            err = (
                f"Theorem type check failed for {full_thm} "
                f"(expected `∀ inp : {ref_input_type}, {lhs_qualified_fn} inp = {rhs_qualified_fn} inp`): "
                f"{combined}"
            )
        else:
            err = (
                f"Axiom audit failed for {edge_module}: "
                f"target={full_thm}, audited={sorted(audited.keys())}, disallowed={disallowed}"
            )

    return EdgeAuditResult(
        passed=passed,
        audited_theorems=audited,
        disallowed_axioms=disallowed,
        type_check_passed=type_check_passed,
        error_message=err,
    )


def discover_proof_files(lean_src_dir: Path) -> List[Path]:
    """Find every non-generated `.lean` file under `lean_src_dir` declaring >= 1 theorem/lemma."""
    proof_files: List[Path] = []
    for lean_file in sorted(lean_src_dir.rglob("*.lean")):
        rel_parts = lean_file.relative_to(lean_src_dir).parts
        if rel_parts and rel_parts[0] == "Generated":
            continue
        if count_theorems(lean_file.read_text(encoding="utf-8")) > 0:
            proof_files.append(lean_file)
    return proof_files


def _lean_module_name(lean_dir: Path, lean_file: Path) -> str:
    rel = lean_file.relative_to(lean_dir).with_suffix("")
    return ".".join(rel.parts)


def audit_all_proofs(
    lean_dir: Path,
    repo_root: Optional[Path] = None,
    build_time_gate_s: float = 15.0,
    lib_name: str = "TheoremV",
) -> dict:
    """Audit all proof files under `lean_dir / lib_name` via `lake build` + `#print axioms`."""
    env = lean_env()
    src_dir = lean_dir / lib_name
    forbidden_hits = scan_forbidden_tokens(src_dir, repo_root=repo_root or lean_dir.parent)
    proof_files = discover_proof_files(src_dir)

    audited_theorems: Dict[str, List[str]] = {}
    disallowed_axioms: Dict[str, List[str]] = {}
    file_reports: List[dict] = []
    total_build_s = 0.0
    total_proof_loc = 0
    total_theorem_count = 0
    all_builds_ok = True
    all_audits_ok = True
    stdout_chunks: List[str] = []
    stderr_chunks: List[str] = []

    for pf in proof_files:
        mod_name = _lean_module_name(lean_dir, pf)
        rel_path = str(pf.relative_to(lean_dir))
        text = pf.read_text(encoding="utf-8")
        loc = sum(1 for line in text.splitlines() if line.strip())
        thm_count = count_theorems(text)
        total_proof_loc += loc
        total_theorem_count += thm_count

        t0 = time.perf_counter()
        build_res = subprocess.run(
            ["lake", "build", mod_name],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
        )
        build_s = round(time.perf_counter() - t0, 3)
        total_build_s += build_s

        # Always run `lake env lean` directly so `#print axioms` is emitted deterministically
        # even when `.olean` build artifacts are already cached.
        audit_res = subprocess.run(
            ["lake", "env", "lean", rel_path],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
        )

        combined = f"{audit_res.stdout}\n{audit_res.stderr}"
        file_audited, file_disallowed = parse_axiom_audit(combined)
        audited_theorems.update(file_audited)
        disallowed_axioms.update(file_disallowed)

        if build_res.returncode != 0:
            all_builds_ok = False
        # Every proof file must emit at least one `#print axioms` audit (which transitively
        # checks all helper lemmas it depends on, while `scan_forbidden_tokens` guards every line).
        if audit_res.returncode != 0 or len(file_audited) < 1:
            all_audits_ok = False

        if audit_res.stdout.strip():
            stdout_chunks.append(audit_res.stdout.strip())
        if audit_res.stderr.strip():
            stderr_chunks.append(audit_res.stderr.strip())

        file_reports.append({
            "file": rel_path,
            "module": mod_name,
            "build_returncode": build_res.returncode,
            "audit_returncode": audit_res.returncode,
            "lake_build_s": build_s,
            "proof_loc": loc,
            "theorem_count": thm_count,
            "audited_count": len(file_audited),
            "disallowed_axioms": file_disallowed,
        })

    total_build_s = round(total_build_s, 3)
    ok = (
        len(proof_files) > 0
        and all_builds_ok
        and all_audits_ok
        and total_build_s < build_time_gate_s
        and len(audited_theorems) >= len(proof_files)
        and total_theorem_count > 0
        and not disallowed_axioms
        and not forbidden_hits
    )
    return {
        "passed": ok,
        "returncode": 0 if all_builds_ok else 1,
        "audit_returncode": 0 if all_audits_ok else 1,
        "lake_build_s": total_build_s,
        "build_time_gate_s": build_time_gate_s,
        "proof_files": file_reports,
        "proof_loc": total_proof_loc,
        "theorem_count": total_theorem_count,
        "audited_theorems": audited_theorems,
        "disallowed_axioms": disallowed_axioms,
        "forbidden_source_hits": forbidden_hits,
        "stdout": "\n".join(stdout_chunks),
        "stderr": "\n".join(stderr_chunks),
    }
