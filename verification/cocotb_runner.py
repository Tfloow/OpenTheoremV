"""Generic cocotb testbench for cycle-accurate differential validation of RTL designs.

Reads input stimulus vectors from JSON file at `THEOREMV_SIM_SPEC` and writes
observed output vectors to `THEOREMV_SIM_OUT`.
Works seamlessly with Verilator (Verilog/SV) and GHDL (VHDL).
"""

from __future__ import annotations

import json
import os
from pathlib import Path

import cocotb
from cocotb.triggers import Timer


def _read_signal_int(sig) -> int:
    """Read a cocotb signal value as an unsigned integer (treating X/Z as 0 if needed)."""
    val = sig.value
    try:
        return int(val)
    except ValueError:
        # Handle any unresolved bits cleanly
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
    vectors: list[list[int]] = spec["vectors"]

    outputs: list[list[int]] = []

    if clock_port is None:
        # Purely combinational circuit
        for vec in vectors:
            for pname, val in zip(input_ports, vec):
                getattr(dut, pname).value = val
            await Timer(1, unit="ns")
            row = [_read_signal_int(getattr(dut, pname)) for pname in output_ports]
            outputs.append(row)
    else:
        # Synchronous sequential circuit (rising-edge triggered)
        clk = getattr(dut, clock_port)
        clk.value = 0
        await Timer(1, unit="ns")

        for vec in vectors:
            # Drive inputs before rising edge
            for pname, val in zip(input_ports, vec):
                getattr(dut, pname).value = val
            await Timer(1, unit="ns")
            # Sample combinational outputs BEFORE the clock edge (matches Lean `outputs st inp`)
            row = [_read_signal_int(getattr(dut, pname)) for pname in output_ports]
            outputs.append(row)
            # Rising edge advances state (matches Lean `step st inp`)
            clk.value = 1
            await Timer(1, unit="ns")
            clk.value = 0
            await Timer(1, unit="ns")

    out_path.write_text(json.dumps(outputs), encoding="utf-8")
