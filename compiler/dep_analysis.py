"""Port-level dependency analysis and per-output splitting (TheoremV Section III-C, Fig. 4)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Set, Tuple, Union

from compiler.ir import BitRef, Cell, Design, Module

# A combinational evaluation node in a module is either:
# - ("cell", cell_name) for a combinational primitive cell
# - ("subout", cell_name, out_port_name) for one output port of a submodule instance
CombNode = Union[Tuple[str, str], Tuple[str, str, str]]


@dataclass
class ModuleAnalysis:
    module_name: str
    # For each output port of this module: which input ports combinational paths reach it
    output_input_deps: Dict[str, Set[str]]
    # For each output port: topological order of CombNodes needed to compute it
    output_eval_order: Dict[str, List[CombNode]]
    # Full topological order of all CombNodes in the module (for `outputs` and `step`)
    full_eval_order: List[CombNode]
    # Map from integer net ID -> driving CombNode (if driven by a comb cell or submod output)
    net_to_comb_driver: Dict[int, CombNode]
    # Map from integer net ID -> (source_kind, source_name, bit_idx)
    # source_kind in {"input", "dff", "comb", "subout"}
    net_sources: Dict[int, Tuple[str, str, int]]
    # Set of input port names that are clock ports (connected only to DFF CLK pins or submod clocks)
    clock_ports: Set[str]


def topological_module_order(design: Design) -> List[str]:
    """Return module names bottom-up (children before parents)."""
    visited: Set[str] = set()
    visiting: Set[str] = set()
    order: List[str] = []

    def dfs(mname: str) -> None:
        if mname in visited:
            return
        if mname in visiting:
            raise ValueError(f"Cyclic module instantiation detected involving '{mname}'")
        visiting.add(mname)
        mod = design.modules[mname]
        for cell in mod.cells.values():
            if design.is_submodule_cell(cell):
                dfs(cell.cell_type)
        visiting.remove(mname)
        visited.add(mname)
        order.append(mname)

    dfs(design.top)
    return order


def analyze_design(design: Design) -> Tuple[List[str], Dict[str, ModuleAnalysis]]:
    """Analyze all reachable modules bottom-up, computing per-output dependencies and DAGs."""
    mod_order = topological_module_order(design)
    analyses: Dict[str, ModuleAnalysis] = {}
    for mname in mod_order:
        analyses[mname] = _analyze_module(design, design.modules[mname], analyses)
    return mod_order, analyses


def _analyze_module(
    design: Design,
    mod: Module,
    child_analyses: Dict[str, ModuleAnalysis],
) -> ModuleAnalysis:
    net_sources: Dict[int, Tuple[str, str, int]] = {}
    net_to_comb_driver: Dict[int, CombNode] = {}

    # 1. Register input port bits
    for pname, port in mod.input_ports().items():
        for idx, b in enumerate(port.bits):
            if isinstance(b, int):
                net_sources[b] = ("input", pname, idx)

    # 2. Register DFF output bits (state-holding boundary)
    clock_nets: Set[int] = set()
    for cname, cell in mod.cells.items():
        if cell.is_dff():
            for clk_pin in ("CLK", "C"):
                if clk_pin in cell.connections:
                    for b in cell.connections[clk_pin]:
                        if isinstance(b, int):
                            clock_nets.add(b)
            q_bits = cell.connections.get("Q", [])
            for idx, b in enumerate(q_bits):
                if isinstance(b, int):
                    net_sources[b] = ("dff", cname, idx)

    # Propagate clock nets from submodules
    for cname, cell in mod.cells.items():
        if design.is_submodule_cell(cell):
            c_ana = child_analyses[cell.cell_type]
            for clk_port in c_ana.clock_ports:
                for b in cell.connections.get(clk_port, []):
                    if isinstance(b, int):
                        clock_nets.add(b)

    clock_ports: Set[str] = set()
    for pname, port in mod.input_ports().items():
        if port.width == 1 and isinstance(port.bits[0], int) and port.bits[0] in clock_nets:
            clock_ports.add(pname)

    # 3. Register combinational primitive cell outputs and submodule per-output nodes
    all_comb_nodes: List[CombNode] = []
    node_input_bits: Dict[CombNode, List[BitRef]] = {}

    for cname, cell in mod.cells.items():
        if cell.is_dff():
            continue
        elif design.is_submodule_cell(cell):
            c_ana = child_analyses[cell.cell_type]
            child_mod = design.modules[cell.cell_type]
            for out_pname in child_mod.output_ports():
                node: CombNode = ("subout", cname, out_pname)
                all_comb_nodes.append(node)
                out_bits = cell.connections.get(out_pname, [])
                for idx, b in enumerate(out_bits):
                    if isinstance(b, int):
                        net_sources[b] = ("subout", f"{cname}::{out_pname}", idx)
                        net_to_comb_driver[b] = node
                # Crucial per-output dependency splitting (Fig. 4):
                # This output port depends ONLY on the child's input ports in output_input_deps[out_pname]
                dep_bits: List[BitRef] = []
                for in_pname in sorted(c_ana.output_input_deps.get(out_pname, set())):
                    dep_bits.extend(cell.connections.get(in_pname, []))
                node_input_bits[node] = dep_bits
        elif cell.is_comb_primitive():
            node = ("cell", cname)
            all_comb_nodes.append(node)
            for out_pname, out_bits in cell.output_ports().items():
                for idx, b in enumerate(out_bits):
                    if isinstance(b, int):
                        net_sources[b] = ("comb", cname, idx)
                        net_to_comb_driver[b] = node
            dep_bits = []
            for in_pname, in_bits in cell.input_ports().items():
                dep_bits.extend(in_bits)
            node_input_bits[node] = dep_bits
        else:
            raise NotImplementedError(
                f"Unsupported Yosys cell type '{cell.cell_type}' (instance '{cname}' in module '{mod.name}'). "
                f"Register it in compiler/cell_registry.py (COMB_CELL_EMITTERS or DFF_CELL_EMITTERS)."
            )

    # 4. Build combinational DAG adjacency and topological sort
    def node_deps(n: CombNode) -> List[CombNode]:
        deps: List[CombNode] = []
        seen: Set[CombNode] = set()
        for b in node_input_bits[n]:
            if isinstance(b, int) and b in net_to_comb_driver:
                drv = net_to_comb_driver[b]
                if drv not in seen:
                    seen.add(drv)
                    deps.append(drv)
        return deps

    def topo_sort_from(roots: List[CombNode]) -> List[CombNode]:
        visited: Set[CombNode] = set()
        visiting: Set[CombNode] = set()
        order: List[CombNode] = []

        def dfs(n: CombNode) -> None:
            if n in visited:
                return
            if n in visiting:
                raise ValueError(
                    f"True combinational loop detected in module '{mod.name}' involving {n}"
                )
            visiting.add(n)
            for d in node_deps(n):
                dfs(d)
            visiting.remove(n)
            visited.add(n)
            order.append(n)

        for r in roots:
            dfs(r)
        return order

    full_eval_order = topo_sort_from(all_comb_nodes)

    # 5. Compute per-output evaluation orders and exact input port dependencies
    output_eval_order: Dict[str, List[CombNode]] = {}
    output_input_deps: Dict[str, Set[str]] = {}

    for out_pname, out_port in mod.output_ports().items():
        roots: List[CombNode] = []
        seen_roots: Set[CombNode] = set()
        in_deps: Set[str] = set()

        for b in out_port.bits:
            if isinstance(b, int):
                if b in net_to_comb_driver:
                    drv = net_to_comb_driver[b]
                    if drv not in seen_roots:
                        seen_roots.add(drv)
                        roots.append(drv)
                elif b in net_sources and net_sources[b][0] == "input":
                    in_deps.add(net_sources[b][1])

        cone_order = topo_sort_from(roots)
        output_eval_order[out_pname] = cone_order

        # Collect all module input ports feeding any node in this output's cone
        for n in cone_order:
            for b in node_input_bits[n]:
                if isinstance(b, int) and b in net_sources and net_sources[b][0] == "input":
                    in_deps.add(net_sources[b][1])

        # Exclude pure clock ports from combinational data dependencies
        in_deps -= clock_ports
        output_input_deps[out_pname] = in_deps

    return ModuleAnalysis(
        module_name=mod.name,
        output_input_deps=output_input_deps,
        output_eval_order=output_eval_order,
        full_eval_order=full_eval_order,
        net_to_comb_driver=net_to_comb_driver,
        net_sources=net_sources,
        clock_ports=clock_ports,
    )
