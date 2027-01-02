"""Typed domain models for the Phase 2 Speculated IR agentic prover.

Single owner for all data structures shared across differential filtering,
parallel subagent proving, bug confirmation/repair, and report generation.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Literal, Optional, Sequence, Tuple

from verification.proof_audit import lean_dir_for_lib
from verification.ref_translator import PortSpec, PythonRefSpec, RefSpec

IRKind = Literal["duv", "state_ir", "temporal_ir", "spec_ir", "ref"]
EdgeStatus = Literal["pending", "filtered", "proving", "proved", "timeout", "counterexample", "error"]


def content_fingerprint(*parts: str) -> str:
    """Stable SHA-256 prefix used to cache/reuse proofs across RTL repair iterations."""
    h = hashlib.sha256()
    for p in parts:
        h.update(p.encode("utf-8"))
        h.update(b"\x00")
    return h.hexdigest()[:16]


ProtocolMode = Literal["combinational", "fixed_latency", "handshake"]


@dataclass(frozen=True)
class TransactionProtocol:
    """Describes how a combinational, fixed-latency, or handshake RTL transaction maps to REF."""

    clock_port: Optional[str]
    reset_port: Optional[str]
    reset_active_high: bool
    start_port: Optional[str]
    done_port: Optional[str]
    latency_cycles: int
    operand_ports: Tuple[PortSpec, ...]
    result_ports: Tuple[PortSpec, ...]
    rtl_input_order: Tuple[str, ...]
    rtl_output_order: Tuple[str, ...]
    mode: Optional[ProtocolMode] = None
    valid_in_port: Optional[str] = None
    ready_in_port: Optional[str] = None
    valid_out_port: Optional[str] = None
    ready_out_port: Optional[str] = None
    max_cycles: int = 0
    precondition_lean: Optional[str] = None
    rtl_input_map: Tuple[Tuple[str, str], ...] = ()
    rtl_output_map: Tuple[Tuple[str, str], ...] = ()
    rtl_input_widths: Tuple[Tuple[str, int], ...] = ()
    rtl_input_defaults: Tuple[Tuple[str, int], ...] = ()

    @property
    def effective_mode(self) -> ProtocolMode:
        if self.mode is not None:
            return self.mode
        return "combinational" if self.clock_port is None else "fixed_latency"


@dataclass(frozen=True)
class VerificationTask:
    """Complete specification of one RTL-vs-REF verification target."""

    task_id: str
    rtl_files: Tuple[Path, ...]
    top: str
    protocol: TransactionProtocol
    ref_spec: RefSpec
    duv_wrapper_fn: str
    duv_lean_module: str
    duv_lean_namespace: str
    proof_namespace: str
    soundness_cycles: int = 10_000
    lean_lib_name: str = "TheoremV"
    input_filter: Optional[Callable[[Dict[str, int]], bool]] = None
    defines: Tuple[str, ...] = ()
    include_dirs: Tuple[Path, ...] = ()
    use_lean_package: bool = False
    flatten: bool = False

    @property
    def lean_dir_name(self) -> str:
        """Repository-relative Lean workspace directory owning `self.lean_lib_name`."""
        return lean_dir_for_lib(self.lean_lib_name)

    @property
    def proofs_dir_hint(self) -> str:
        """Canonical proofs directory hint for planner/prover prompts."""
        return f"{self.lean_dir_name}/{self.lean_lib_name}/Proofs/"


@dataclass
class IRNode:
    """One model in the equivalence chain: DUV -> IR1 -> ... -> IRk -> REF."""

    node_id: str
    kind: IRKind
    lean_module: str
    lean_namespace: str
    entry_fn: str
    lean_code: str = ""
    version: int = 1
    description: str = ""

    @property
    def qualified_fn(self) -> str:
        return f"{self.lean_namespace}.{self.entry_fn}"


@dataclass
class ProofEdge:
    """Adjacent equivalence obligation `lhs ≡ rhs` in the Speculated IR chain."""

    lhs_id: str
    rhs_id: str
    theorem_name: str
    lean_module: str
    status: EdgeStatus = "pending"
    proof_code: str = ""
    fingerprint: str = ""
    build_s: float = 0.0
    error_message: str = ""
    counterexample: Optional[Dict[str, int]] = None
    reused: bool = False
    attempts: int = 0

    @property
    def edge_key(self) -> str:
        return f"{self.lhs_id}_eq_{self.rhs_id}"


@dataclass
class FilterResult:
    """Result of native Lean differential filtering on an adjacent model pair."""

    edge_key: str
    passed: bool
    tested_samples: int
    mismatches: int
    elapsed_s: float
    first_counterexample: Optional[Dict[str, Any]] = None
    error: Optional[str] = None


@dataclass
class EdgeProofResult:
    """Outcome returned by a proving subagent for a single adjacent edge."""

    edge_key: str
    status: Literal["proved", "timeout", "counterexample", "error"]
    proof_code: str = ""
    theorem_name: str = ""
    lean_module: str = ""
    build_s: float = 0.0
    elapsed_s: float = 0.0
    tokens_used: int = 0
    counterexample: Optional[Dict[str, int]] = None
    error_message: str = ""
    reused: bool = False
    attempts: int = 1


@dataclass(frozen=True)
class ProverResponse:
    """Typed structured outcome returned by an edge prover backend."""

    status: Literal["proof", "counterexample", "error"]
    lean_code: str = ""
    counterexample: Optional[Dict[str, int]] = None
    summary: str = ""
    conversation_id: Optional[str] = None


@dataclass(frozen=True)
class AgentCallTrace:
    """Structured telemetry record for one LLM / agent invocation."""

    timestamp: str
    task_id: str
    role: str
    action: str
    model: str
    conversation_id: Optional[str]
    attempt: int
    elapsed_s: float
    status: str
    input_tokens: int = 0
    output_tokens: int = 0
    thought_tokens: int = 0
    cached_tokens: int = 0
    raw_response: str = ""
    extracted_code: str = ""
    error: Optional[str] = None


@dataclass
class BugConfirmationResult:
    """Result of replaying a suspected RTL counterexample on unmodified RTL via cocotb."""

    confirmed: bool
    top: str
    simulator: str
    trigger_inputs: Dict[str, int]
    rtl_outputs: Dict[str, int]
    ref_outputs: Dict[str, int]
    elapsed_s: float
    repro_script: Optional[str] = None
    error: Optional[str] = None


@dataclass
class RepairEvent:
    """Audit record of one Stage 3 bug-confirmation + RTL-patch + incremental-reprove cycle."""

    iteration: int
    bug_confirmation: BugConfirmationResult
    patched_file: str
    patch_summary: str
    reused_edges: List[str]
    reproved_edges: List[str]
    soundness_cycles: int
    soundness_mismatches: int


@dataclass
class RunMetrics:
    """Reproducible single-command metrics mandated by reproduction-plan.md Contract #5."""

    proof_status: str
    active_wall_clock_s: float = 0.0
    lean_build_s: float = 0.0
    translator_validation_cycles: int = 0
    translator_mismatches: int = 0
    proof_loc: int = 0
    theorem_count: int = 0
    ir_iterations: int = 0
    filter_runs: int = 0
    subagent_runs: int = 0
    reused_edge_proofs: int = 0
    llm_input_tokens: int = 0
    llm_output_tokens: int = 0
    llm_thought_tokens: int = 0
    llm_cached_tokens: int = 0

    @property
    def llm_total_tokens(self) -> int:
        return self.llm_input_tokens + self.llm_output_tokens + self.llm_thought_tokens


@dataclass
class VerificationReport:
    """Complete end-to-end verification outcome for one benchmark task."""

    task_id: str
    top: str
    passed: bool
    end_to_end_theorem: Optional[str]
    ir_chain: List[str]
    edge_summaries: List[dict]
    repair_events: List[RepairEvent]
    audit_report: Optional[dict]
    metrics: RunMetrics
    error: Optional[str] = None
