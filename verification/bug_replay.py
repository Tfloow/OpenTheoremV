"""Minimal cocotb + Verilator/GHDL counterexample replay for Stage 3 bug confirmation (M2.3).

Single owner of AGENTS.md Contract #4 (Confirmed Bug Standard):
Every reported RTL defect must be reproduced on the original unmodified RTL
using cocotb (Verilator for Verilog/SV, GHDL for VHDL) against the native
Python golden reference model.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Replays counterexamples via Python + cocotb (Verilator/GHDL) against Python
  golden references in addition to native Verilog/C++ testbenches.
"""

from __future__ import annotations

import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence

from agent.models import BugConfirmationResult, TransactionProtocol, VerificationTask
from verification.ref_translator import simulate_rtl_vectors


def build_transaction_vectors(
    protocol: TransactionProtocol,
    operand_values: Dict[str, int],
) -> tuple[List[List[int]], int]:
    """Build a minimal cycle-by-cycle stimulus sequence for one hardware transaction.

    Returns `(vectors, warmup_cycles)`.
    """
    vectors: List[List[int]] = []
    mode = protocol.effective_mode
    warmup_cycles = 2 if (protocol.clock_port is not None and protocol.reset_port is not None) else 0
    valid_in_port = protocol.valid_in_port or protocol.start_port
    in_map = dict(protocol.rtl_input_map)
    default_map = dict(protocol.rtl_input_defaults)

    def _make_row(
        *,
        rst_asserted: bool,
        start_val: int,
        drive_operands: bool,
        ready_out_val: int = 1,
    ) -> List[int]:
        row: List[int] = []
        for pname in protocol.rtl_input_order:
            ref_op = in_map.get(pname)
            if ref_op is None:
                if pname in operand_values:
                    ref_op = pname
                elif pname.startswith("io_") and pname[3:] in operand_values:
                    ref_op = pname[3:]
            if protocol.reset_port is not None and pname == protocol.reset_port:
                if protocol.reset_active_high:
                    row.append(1 if rst_asserted else 0)
                else:
                    row.append(0 if rst_asserted else 1)
            elif valid_in_port is not None and pname == valid_in_port:
                row.append(start_val)
            elif protocol.ready_out_port is not None and pname == protocol.ready_out_port:
                row.append(ready_out_val)
            elif drive_operands and ref_op is not None and ref_op in operand_values:
                row.append(operand_values[ref_op])
            else:
                row.append(default_map.get(pname, 0))
        return row

    if mode == "combinational" or protocol.clock_port is None:
        # Purely combinational circuit
        vectors.append(_make_row(rst_asserted=False, start_val=0, drive_operands=True, ready_out_val=1))
        return vectors, 0

    # 1. Reset warmup cycles
    for _ in range(warmup_cycles):
        vectors.append(_make_row(rst_asserted=True, start_val=0, drive_operands=False, ready_out_val=0))

    # 2. Launch cycle (assert start/in_valid + drive operands)
    vectors.append(_make_row(rst_asserted=False, start_val=1, drive_operands=True, ready_out_val=1))

    # 3. Wait cycles: `max_cycles` for handshake, `latency_cycles + 1` for fixed_latency
    wait_cycles = (
        max(protocol.max_cycles, protocol.latency_cycles, 1)
        if mode == "handshake"
        else (protocol.latency_cycles + 1)
    )
    for _ in range(wait_cycles):
        vectors.append(_make_row(rst_asserted=False, start_val=0, drive_operands=True, ready_out_val=1))

    return vectors, warmup_cycles


def _render_minimal_repro_script(
    task: VerificationTask,
    trigger_inputs: Dict[str, int],
    rtl_outputs: Dict[str, int],
    ref_outputs: Dict[str, int],
) -> str:
    """Render a concise, self-contained reproducer description for the confirmed bug."""
    rtl_list = ", ".join(f'"{p.name}"' for p in task.rtl_files)
    return (
        f"# Minimal confirmed bug reproducer for {task.top} ({rtl_list})\n"
        f"# Trigger inputs : {trigger_inputs}\n"
        f"# RTL outputs    : {rtl_outputs}\n"
        f"# Native REF out : {ref_outputs}\n"
    )


def confirm_bug_in_sim(
    task: VerificationTask,
    trigger_inputs: Dict[str, int],
    rtl_files_override: Optional[Sequence[Path]] = None,
) -> BugConfirmationResult:
    """Replay `trigger_inputs` on the RTL via cocotb and compare against native Python REF."""
    if task.input_filter is not None and not task.input_filter(trigger_inputs):
        raise ValueError(
            f"trigger_inputs {trigger_inputs!r} violates input_filter precondition for task {task.task_id!r}"
        )
    t0 = time.perf_counter()
    protocol = task.protocol
    rtl_files = list(rtl_files_override) if rtl_files_override is not None else list(task.rtl_files)

    vectors, warmup_cycles = build_transaction_vectors(protocol, trigger_inputs)
    sim_name, sim_rows, _ = simulate_rtl_vectors(
        rtl_files=rtl_files,
        top=task.top,
        input_ports=protocol.rtl_input_order,
        output_ports=protocol.rtl_output_order,
        clock_port=protocol.clock_port,
        vectors=vectors,
        warmup_cycles=warmup_cycles,
    )

    out_idx = {name: i for i, name in enumerate(protocol.rtl_output_order)}
    valid_out_port = protocol.valid_out_port or protocol.done_port
    out_map = dict(protocol.rtl_output_map)

    # Locate the observation cycle: first post-launch cycle where `done`/`valid_out == 1`
    done_seen = True
    obs_row = sim_rows[-1]
    if valid_out_port is not None and valid_out_port in out_idx:
        done_seen = False
        done_i = out_idx[valid_out_port]
        for row in sim_rows[warmup_cycles + 1 :]:
            if row[done_i] == 1:
                obs_row = row
                done_seen = True
                break

    rtl_outputs: Dict[str, int] = {}
    for p in protocol.result_ports:
        rtl_p = out_map.get(p.name)
        if rtl_p is None:
            if p.name in out_idx:
                rtl_p = p.name
            elif f"io_{p.name}" in out_idx:
                rtl_p = f"io_{p.name}"
            else:
                rtl_p = p.name
        rtl_outputs[p.name] = obs_row[out_idx[rtl_p]]
    ref_outputs = task.ref_spec.eval_native(trigger_inputs)

    confirmed = (not done_seen) or (rtl_outputs != ref_outputs)
    elapsed_s = round(time.perf_counter() - t0, 3)
    if confirmed:
        repro = _render_minimal_repro_script(task, trigger_inputs, rtl_outputs, ref_outputs)
        if not done_seen:
            budget = (
                max(protocol.max_cycles, protocol.latency_cycles, 1)
                if protocol.effective_mode == "handshake"
                else protocol.latency_cycles
            )
            repro += (
                f"# Handshake fault: `{valid_out_port}` never asserted after "
                f"{budget} post-launch cycles.\n"
            )
    else:
        repro = None

    return BugConfirmationResult(
        confirmed=confirmed,
        top=task.top,
        simulator=sim_name,
        trigger_inputs=dict(trigger_inputs),
        rtl_outputs=rtl_outputs,
        ref_outputs=ref_outputs,
        elapsed_s=elapsed_s,
        repro_script=repro,
    )
