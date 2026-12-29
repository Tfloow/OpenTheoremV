"""Generic cocotb testbench for cycle-accurate differential validation of RTL designs.

Reads input stimulus vectors from JSON file at `THEOREMV_SIM_SPEC` and writes
observed output vectors to `THEOREMV_SIM_OUT`.
Works seamlessly with Verilator (Verilog/SV) and GHDL (VHDL).

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Uses Python + cocotb (Verilator/GHDL) in addition to native Verilog/C++ flows.
- Models rising-edge single-phase synchronous stepping (two-phase clocking deferred to Phase 4).
"""

from __future__ import annotations

import json
import os
from pathlib import Path

import cocotb
from cocotb.triggers import Timer


def _read_signal_int(sig, *, allow_unknown: bool, port_name: str, cycle: int) -> int:
    """Read a cocotb signal value as an unsigned integer.

    During pre-reset warmup cycles (`allow_unknown=True`), unresolved X/Z/U bits
    are coerced to 0. On all post-reset (and combinational) cycles
    (`allow_unknown=False`), any X/Z/U bit raises an AssertionError so unknown
    propagation is never silently masked as a match.
    """
    val = sig.value
    try:
        return int(val)
    except ValueError as exc:
        if not allow_unknown:
            raise AssertionError(
                f"Unresolved X/Z/U bit(s) on output '{port_name}' at cycle {cycle}: {val!r}"
            ) from exc
        s = str(val).lower().replace("x", "0").replace("z", "0").replace("u", "0")
        return int(s, 2) if s else 0


@cocotb.test()
async def differential_trace_test(dut) -> None:
    spec_path = Path(os.environ["THEOREMV_SIM_SPEC"])
    out_path = Path(os.environ["THEOREMV_SIM_OUT"])
    spec = json.loads(spec_path.read_text(encoding="utf-8"))

    input_ports: list[str] = spec["input_ports"]
    output_ports: list[str] = spec["output_ports"]
    clock_port: str | None = spec.get("clock_port")
    warmup_cycles: int = int(spec.get("warmup_cycles", 0))
    vectors: list[list[int]] = spec["vectors"]

    outputs: list[list[int]] = []

    if clock_port is None:
        # Purely combinational circuit: never allow X/Z/U on outputs
        for cycle, vec in enumerate(vectors):
            for pname, val in zip(input_ports, vec):
                getattr(dut, pname).value = val
            await Timer(1, unit="ns")
            row = [
                _read_signal_int(
                    getattr(dut, pname),
                    allow_unknown=False,
                    port_name=pname,
                    cycle=cycle,
                )
                for pname in output_ports
            ]
            outputs.append(row)
    else:
        # Synchronous sequential circuit (rising-edge triggered)
        clk = getattr(dut, clock_port)
        clk.value = 0
        await Timer(1, unit="ns")

        for cycle, vec in enumerate(vectors):
            # Drive inputs before rising edge
            for pname, val in zip(input_ports, vec):
                getattr(dut, pname).value = val
            await Timer(1, unit="ns")
            # Sample combinational outputs BEFORE the clock edge (matches Lean `outputs st inp`)
            allow_unknown = cycle < warmup_cycles
            row = [
                _read_signal_int(
                    getattr(dut, pname),
                    allow_unknown=allow_unknown,
                    port_name=pname,
                    cycle=cycle,
                )
                for pname in output_ports
            ]
            outputs.append(row)
            # Rising edge advances state (matches Lean `step st inp`)
            clk.value = 1
            await Timer(1, unit="ns")
            clk.value = 0
            await Timer(1, unit="ns")

    out_path.write_text(json.dumps(outputs), encoding="utf-8")
