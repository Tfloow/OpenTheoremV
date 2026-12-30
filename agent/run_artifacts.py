"""Per-run artifact and trace store for TheoremV verification runs.

Single owner for:
- Allocating isolated per-run directories (`<runs_root>/<timestamp>_<git_sha>/`)
  so unit tests or subsequent runs never clobber prior `run.log` or reports.
- Recording append-only `traces.jsonl` entries (conversation IDs, raw responses,
  extracted code, tokens, errors) for deterministic post-mortem inspection.
- Capturing git metadata (`git_sha`, `git_dirty`) for run manifests.
"""

from __future__ import annotations

import json
import subprocess
import threading
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, Optional, Tuple

from agent.models import AgentCallTrace


def get_git_metadata(repo_root: Path) -> Tuple[str, bool]:
    """Return `(short_sha, is_dirty)` for `repo_root`, or `('unknown', False)` if unavailable."""
    try:
        sha_res = subprocess.run(
            ["git", "rev-parse", "--short=8", "HEAD"],
            cwd=repo_root,
            capture_output=True,
            text=True,
            timeout=5.0,
        )
        sha = sha_res.stdout.strip() if sha_res.returncode == 0 and sha_res.stdout.strip() else "unknown"
        dirty_res = subprocess.run(
            ["git", "status", "--porcelain"],
            cwd=repo_root,
            capture_output=True,
            text=True,
            timeout=5.0,
        )
        dirty = bool(dirty_res.stdout.strip()) if dirty_res.returncode == 0 else False
        return sha, dirty
    except (OSError, subprocess.SubprocessError):
        return "unknown", False


def _contained_path(root: Path, rel: str, *, what: str) -> Path:
    """Return `root / rel`, raising `ValueError` if it is absolute or resolves outside `root`."""
    if Path(rel).is_absolute():
        raise ValueError(f"{what} must be relative to {root}: {rel!r}")
    candidate = root / rel
    if not candidate.resolve().is_relative_to(root.resolve()) or candidate.resolve() == root.resolve():
        raise ValueError(f"{what} escapes {root}: {rel!r}")
    return candidate


class RunArtifactStore:
    """Thread-safe owner of a single verification run's logs, traces, and reports."""

    def __init__(
        self,
        runs_root: Path,
        *,
        repo_root: Optional[Path] = None,
        run_id: Optional[str] = None,
        log_path: Optional[Path] = None,
    ) -> None:
        now = datetime.now(timezone.utc)
        self.started_at: str = now.isoformat()
        self.git_sha, self.git_dirty = get_git_metadata(repo_root or runs_root)
        runs_root.mkdir(parents=True, exist_ok=True)
        if run_id is not None:
            self.run_id: str = run_id
            self.run_dir: Path = _contained_path(runs_root, run_id, what="run_id")
            self.run_dir.mkdir(parents=True, exist_ok=True)
        else:
            base_id = f"{now.strftime('%Y%m%d_%H%M%S_%f')}_{self.git_sha}"
            candidate = base_id
            suffix = 1
            while True:
                candidate_dir = runs_root / candidate
                try:
                    candidate_dir.mkdir(parents=False, exist_ok=False)
                    self.run_id = candidate
                    self.run_dir = candidate_dir
                    break
                except FileExistsError:
                    candidate = f"{base_id}_{suffix}"
                    suffix += 1
        self.log_path: Path = log_path if log_path is not None else (self.run_dir / "run.log")
        self.traces_path: Path = self.run_dir / "traces.jsonl"
        self._lock = threading.Lock()

    def record_trace(self, trace: AgentCallTrace) -> None:
        """Append one `AgentCallTrace` JSON line to `traces.jsonl`."""
        line = json.dumps(asdict(trace), ensure_ascii=False)
        with self._lock:
            with self.traces_path.open("a", encoding="utf-8") as fh:
                fh.write(line + "\n")

    def save_text_artifact(self, rel_name: str, content: str) -> Path:
        """Save a diagnostic text artifact (e.g. failed Lean draft) inside `run_dir`.

        Raises `ValueError` if `rel_name` is absolute or escapes `run_dir` via `..`.
        """
        dst = _contained_path(self.run_dir, rel_name, what="artifact name")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(content, encoding="utf-8")
        return dst

    def manifest_metadata(self) -> Dict[str, object]:
        """Return run metadata fields to embed in `verification_report.json`."""
        return {
            "run_id": self.run_id,
            "started_at": self.started_at,
            "git_sha": self.git_sha,
            "git_dirty": self.git_dirty,
            "artifact_dir": str(self.run_dir),
            "log_file": str(self.log_path),
            "traces_file": str(self.traces_path),
        }
