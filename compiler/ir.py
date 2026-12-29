"""Yosys RTLIL JSON intermediate representation for TheoremV."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Union

from compiler.cell_registry import COMB_CELL_TYPES, DFF_CELL_TYPES

BitRef = Union[int, str]  # integer net ID or constant '0', '1', 'x', 'z'


def parse_param_int(val: Union[int, str], default: int = 0) -> int:
    """Parse a Yosys JSON parameter (either int or binary string like '000010')."""
    if val is None:
        return default
    if isinstance(val, int):
        return val
    s = str(val).strip()
    if not s:
        return default
    # Yosys JSON encodes bit-vector parameters as strings of '0'/'1' (MSB first)
    if all(c in "01xzXZ" for c in s):
        s_clean = s.replace("x", "0").replace("X", "0").replace("z", "0").replace("Z", "0")
        return int(s_clean, 2)
    try:
        return int(s, 0)
    except ValueError:
        return default


@dataclass
class Port:
    name: str
    direction: str  # "input", "output", "inout"
    bits: List[BitRef]

    @property
    def width(self) -> int:
        return len(self.bits)


@dataclass
class Cell:
    name: str
    cell_type: str
    parameters: Dict[str, Union[int, str]]
    port_directions: Dict[str, str]
    connections: Dict[str, List[BitRef]]

    def is_dff(self) -> bool:
        return self.cell_type in DFF_CELL_TYPES

    def is_comb_primitive(self) -> bool:
        return self.cell_type in COMB_CELL_TYPES

    def param_int(self, key: str, default: int = 0) -> int:
        return parse_param_int(self.parameters.get(key), default)

    def param_bool(self, key: str, default: bool = False) -> bool:
        if key not in self.parameters:
            return default
        return self.param_int(key, 1 if default else 0) != 0

    def output_ports(self) -> Dict[str, List[BitRef]]:
        return {
            p: bits
            for p, bits in self.connections.items()
            if self.port_directions.get(p) == "output"
        }

    def input_ports(self) -> Dict[str, List[BitRef]]:
        return {
            p: bits
            for p, bits in self.connections.items()
            if self.port_directions.get(p) == "input"
        }


@dataclass
class Module:
    name: str
    ports: Dict[str, Port]
    cells: Dict[str, Cell]
    netnames: Dict[str, List[BitRef]] = field(default_factory=dict)

    def input_ports(self) -> Dict[str, Port]:
        return {k: v for k, v in self.ports.items() if v.direction == "input"}

    def output_ports(self) -> Dict[str, Port]:
        return {k: v for k, v in self.ports.items() if v.direction == "output"}


@dataclass
class Design:
    top: str
    modules: Dict[str, Module]

    def is_submodule_cell(self, cell: Cell) -> bool:
        return cell.cell_type in self.modules


def parse_yosys_json(raw: dict, top: str) -> Design:
    """Parse the dictionary loaded from Yosys `write_json` into a `Design`."""
    raw_modules = raw.get("modules", {})
    modules: Dict[str, Module] = {}
    for mod_name, mod_data in raw_modules.items():
        ports: Dict[str, Port] = {}
        for pname, pdata in mod_data.get("ports", {}).items():
            ports[pname] = Port(
                name=pname,
                direction=pdata["direction"],
                bits=list(pdata["bits"]),
            )
        cells: Dict[str, Cell] = {}
        for cname, cdata in mod_data.get("cells", {}).items():
            cells[cname] = Cell(
                name=cname,
                cell_type=cdata["type"],
                parameters=dict(cdata.get("parameters", {})),
                port_directions=dict(cdata.get("port_directions", {})),
                connections={k: list(v) for k, v in cdata.get("connections", {}).items()},
            )
        netnames: Dict[str, List[BitRef]] = {}
        for nname, ndata in mod_data.get("netnames", {}).items():
            netnames[nname] = list(ndata.get("bits", []))
        modules[mod_name] = Module(
            name=mod_name,
            ports=ports,
            cells=cells,
            netnames=netnames,
        )

    # Resolve top module name (Yosys may strip or keep leading backslash)
    resolved_top = top
    if resolved_top not in modules:
        if f"\\{top}" in modules:
            resolved_top = f"\\{top}"
        else:
            # Find module marked with top attribute
            for mname, mdata in raw_modules.items():
                attrs = mdata.get("attributes", {})
                if parse_param_int(attrs.get("top"), 0) == 1:
                    resolved_top = mname
                    break
    if resolved_top not in modules:
        raise KeyError(f"Top module '{top}' not found in Yosys JSON (available: {list(modules.keys())})")

    return Design(top=resolved_top, modules=modules)
