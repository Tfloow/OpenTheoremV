"""Emit executable, hierarchy-preserving Lean 4 state machines from analyzed Yosys designs.

Divergences from `paper.pdf` (tracked in `AGENTS.md`):
- Emits dedicated per-output `out_<port>` functions alongside `outputs` (instead of Fig. 4's
  `add.outputs { ... }.y`) to avoid evaluating sibling output cones while preserving the exact
  Fig. 4(c) zeroed-unused-input semantics.
- Single-phase synchronous stepping only (two-phase rising/falling-edge clocking from Section IV-D
  and `$mem_v2` memory cell lowering are deferred to Phases 3-4).
- Asynchronous reset/load DFFs (`$adff`, `$adffe`, `$aldff`, `$_ADFF_*`) are modeled synchronously
  on the `step` transition boundary.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Tuple, Union

from compiler.cell_registry import COMB_CELL_EMITTERS, DFF_CELL_EMITTERS
from compiler.dep_analysis import CombNode, ModuleAnalysis, analyze_design
from compiler.frontend import elaborate_to_yosys_json
from compiler.ir import BitRef, Cell, Design, Module, parse_yosys_json

LEAN_KEYWORDS = {
    "def", "theorem", "lemma", "structure", "inductive", "class", "instance",
    "namespace", "end", "open", "import", "let", "in", "if", "then", "else",
    "match", "with", "do", "return", "where", "fun", "for", "type", "Prop",
    "Type", "Sort", "true", "false", "and", "or", "not", "init", "step",
    "outputs", "Input", "State", "Output",
}


def shorten_cell_ident(name: str, fallback_prefix: str, idx: int) -> str:
    """Shorten Yosys auto-generated cell names like `$add$/abs/path/foo.v:11$2` into `add_L11_2`."""
    # Pattern: $<op>$<filepath>:<line>$<id>
    m = re.match(r"^\$([A-Za-z0-9_]+)\$.*:(\d+)\$(\d+)$", name)
    if m:
        op, line_no, cell_id = m.group(1), m.group(2), m.group(3)
        return sanitize_ident(f"{op}_L{line_no}_{cell_id}", prefix=fallback_prefix)
    # Pattern: $procmux$<id> or $auto$...
    m2 = re.match(r"^\$([A-Za-z0-9_]+)\$(.+)$", name)
    if m2:
        op, rest = m2.group(1), m2.group(2)
        tail = rest.split("$")[-1]
        if len(tail) <= 24:
            return sanitize_ident(f"{op}_{tail}", prefix=fallback_prefix)
        return sanitize_ident(f"{op}_{idx}", prefix=fallback_prefix)
    return sanitize_ident(name, prefix=fallback_prefix)


def sanitize_ident(name: str, prefix: str = "v_") -> str:
    """Turn an arbitrary Yosys identifier into a valid Lean 4 identifier."""
    s = name.lstrip("\\").lstrip("$")
    s = re.sub(r"[^A-Za-z0-9_]", "_", s)
    if not s or s[0].isdigit() or s in LEAN_KEYWORDS:
        s = f"{prefix}{s}"
    return s


def sanitize_mod_name(name: str) -> str:
    """Turn a Yosys module name into a valid Lean 4 capitalized namespace."""
    s = sanitize_ident(name, prefix="Mod_")
    if s[0].islower():
        s = s[0].upper() + s[1:]
    return s


class ModuleEmitter:
    """Emits a single Lean 4 module namespace with Input/State/Output, per-output functions, outputs, and step."""

    def __init__(
        self,
        design: Design,
        mod: Module,
        ana: ModuleAnalysis,
        all_analyses: Dict[str, ModuleAnalysis],
        mod_lean_names: Dict[str, str],
    ) -> None:
        self.design = design
        self.mod = mod
        self.ana = ana
        self.all_analyses = all_analyses
        self.mod_lean_names = mod_lean_names

        # Deterministic sanitized names
        self.input_fields: Dict[str, str] = {}
        for pname in sorted(mod.input_ports().keys()):
            if pname in ana.clock_ports:
                continue
            self.input_fields[pname] = sanitize_ident(pname, prefix="in_")

        self.output_fields: Dict[str, str] = {}
        for pname in sorted(mod.output_ports().keys()):
            self.output_fields[pname] = sanitize_ident(pname, prefix="out_")

        self.dff_fields: Dict[str, str] = {}
        self.submod_fields: Dict[str, str] = {}
        self.comb_vars: Dict[str, str] = {}

        used_state: set[str] = set()
        used_vars: set[str] = set()

        for idx, cname in enumerate(sorted(mod.cells.keys())):
            cell = mod.cells[cname]
            if cell.is_dff():
                base = shorten_cell_ident(cname, "reg_", idx)
                if base in used_state:
                    base = f"{base}_{idx}"
                used_state.add(base)
                self.dff_fields[cname] = base
            elif design.is_submodule_cell(cell):
                base = shorten_cell_ident(cname, "sub_", idx)
                if base in used_state:
                    base = f"{base}_{idx}"
                used_state.add(base)
                self.submod_fields[cname] = base
            else:
                base = shorten_cell_ident(cname, "c_", idx)
                if base in used_vars:
                    base = f"{base}_{idx}"
                used_vars.add(base)
                self.comb_vars[cname] = base

        # Map each integer net ID to (expr_name, width, bit_index)
        self.net_expr: Dict[int, Tuple[str, int, int]] = {}
        for pname, port in mod.input_ports().items():
            if pname in ana.clock_ports:
                continue
            fname = f"inp.{self.input_fields[pname]}"
            for i, b in enumerate(port.bits):
                if isinstance(b, int):
                    self.net_expr[b] = (fname, port.width, i)

        for cname, fname in self.dff_fields.items():
            cell = mod.cells[cname]
            q_bits = cell.connections.get("Q", [])
            w = len(q_bits)
            for i, b in enumerate(q_bits):
                if isinstance(b, int):
                    self.net_expr[b] = (f"st.{fname}", w, i)

        for cname, vname in self.comb_vars.items():
            cell = mod.cells[cname]
            for out_p, out_bits in cell.output_ports().items():
                w = len(out_bits)
                for i, b in enumerate(out_bits):
                    if isinstance(b, int):
                        self.net_expr[b] = (vname, w, i)

        for cname, fname in self.submod_fields.items():
            cell = mod.cells[cname]
            child_mod = design.modules[cell.cell_type]
            for out_p, port in child_mod.output_ports().items():
                out_bits = cell.connections.get(out_p, [])
                vname = self._subout_var(cname, out_p)
                w = len(out_bits)
                for i, b in enumerate(out_bits):
                    if isinstance(b, int):
                        self.net_expr[b] = (vname, w, i)

    def _subout_var(self, cname: str, out_p: str) -> str:
        return f"so_{self.submod_fields[cname]}_{sanitize_ident(out_p, prefix='p_')}"

    def _bits_to_expr(self, bits: List[BitRef]) -> str:
        """Assemble a list of LSB-first Yosys BitRefs into a compact word-level Lean BitVec expression."""
        if not bits:
            return "0#0"

        # Group contiguous runs of constants or consecutive slices of the same source expression
        # Each segment is (width, lean_expr) in LSB-to-MSB order
        segments: List[Tuple[int, str]] = []
        i = 0
        n = len(bits)
        while i < n:
            b = bits[i]
            if isinstance(b, str):
                # Constant run
                val = 0
                run_len = 0
                while i + run_len < n and isinstance(bits[i + run_len], str):
                    ch = bits[i + run_len]
                    if ch == "1":
                        val |= (1 << run_len)
                    run_len += 1
                segments.append((run_len, f"BitVec.ofNat {run_len} {val}"))
                i += run_len
            elif isinstance(b, int) and b in self.net_expr:
                src_expr, src_w, src_bit = self.net_expr[b]
                run_len = 1
                while i + run_len < n:
                    nb = bits[i + run_len]
                    if isinstance(nb, int) and nb in self.net_expr:
                        ne, nw, nbit = self.net_expr[nb]
                        if ne == src_expr and nw == src_w and nbit == src_bit + run_len:
                            run_len += 1
                            continue
                    break
                if src_bit == 0 and run_len == src_w:
                    segments.append((run_len, src_expr))
                else:
                    segments.append((run_len, f"(slice {src_expr} {src_bit} {run_len})"))
                i += run_len
            else:
                # Undriven net defaults to 0
                segments.append((1, "0#1"))
                i += 1

        if len(segments) == 1:
            return segments[0][1]

        # BitVec.append (++) puts MSB on the left, LSB on the right
        expr = segments[-1][1]
        for _, seg_expr in reversed(segments[:-1]):
            expr = f"({expr} ++ {seg_expr})"
        return expr

    def _emit_comb_cell(self, cell: Cell) -> str:
        emitter = COMB_CELL_EMITTERS.get(cell.cell_type)
        if emitter is None:
            raise NotImplementedError(
                f"Unsupported combinational cell '{cell.cell_type}' in module '{self.mod.name}'. "
                f"Register it in compiler/cell_registry.py (COMB_CELL_EMITTERS)."
            )
        return emitter(cell, self._bits_to_expr)

    def _emit_comb_node_binding(self, node: CombNode) -> str:
        if node[0] == "cell":
            cname = node[1]
            cell = self.mod.cells[cname]
            vname = self.comb_vars[cname]
            rhs = self._emit_comb_cell(cell)
            return f"  let {vname} := {rhs}"
        else:
            _, cname, out_p = node
            cell = self.mod.cells[cname]
            child_mod_lean = self.mod_lean_names[cell.cell_type]
            child_ana = self.all_analyses[cell.cell_type]
            child_mod = self.design.modules[cell.cell_type]
            vname = self._subout_var(cname, out_p)
            sub_st = f"st.{self.submod_fields[cname]}"
            out_fn = f"out_{sanitize_ident(out_p, prefix='out_')}"

            # Pass ONLY the input ports that affect `out_p` (per-output splitting, Fig. 4c)
            dep_in_ports = sorted(child_ana.output_input_deps.get(out_p, set()))
            field_assigns: List[str] = []
            for in_p in dep_in_ports:
                if in_p in child_ana.clock_ports:
                    continue
                if in_p in cell.connections:
                    in_field = sanitize_ident(in_p, prefix="in_")
                    in_expr = self._bits_to_expr(cell.connections[in_p])
                    field_assigns.append(f"{in_field} := {in_expr}")
            inp_lit = "{ " + ", ".join(field_assigns) + " }" if field_assigns else "{}"
            return f"  let {vname} := {child_mod_lean}.{out_fn} {sub_st} {inp_lit}"

    def _emit_dff_next(self, cname: str, cell: Cell) -> str:
        emitter = DFF_CELL_EMITTERS.get(cell.cell_type)
        if emitter is None:
            raise NotImplementedError(
                f"Unsupported DFF cell '{cell.cell_type}' in module '{self.mod.name}'. "
                f"Register it in compiler/cell_registry.py (DFF_CELL_EMITTERS)."
            )
        st_cur = f"st.{self.dff_fields[cname]}"
        return emitter(cell, st_cur, self._bits_to_expr)

    def emit(self) -> str:
        mod_lean = self.mod_lean_names[self.mod.name]
        lines: List[str] = [f"namespace {mod_lean}", "open TheoremV.RTL", ""]

        # Input structure
        lines.append("structure Input where")
        if not self.input_fields:
            lines.append("  _dummy : Unit := ()")
        else:
            for pname, fname in self.input_fields.items():
                w = self.mod.ports[pname].width
                lines.append(f"  {fname} : BitVec {w} := 0#{w}")
        lines.append("  deriving Repr, DecidableEq, Inhabited")
        lines.append("")

        # State structure
        lines.append("structure State where")
        if not self.dff_fields and not self.submod_fields:
            lines.append("  _dummy : Unit := ()")
        else:
            for cname, fname in self.dff_fields.items():
                w = len(self.mod.cells[cname].connections["Q"])
                lines.append(f"  {fname} : BitVec {w} := 0#{w}")
            for cname, fname in self.submod_fields.items():
                child_lean = self.mod_lean_names[self.mod.cells[cname].cell_type]
                lines.append(f"  {fname} : {child_lean}.State := {{}}")
        lines.append("  deriving Repr, DecidableEq, Inhabited")
        lines.append("")

        # Output structure
        lines.append("structure Output where")
        if not self.output_fields:
            lines.append("  _dummy : Unit := ()")
        else:
            for pname, fname in self.output_fields.items():
                w = self.mod.ports[pname].width
                lines.append(f"  {fname} : BitVec {w} := 0#{w}")
        lines.append("  deriving Repr, DecidableEq, Inhabited")
        lines.append("")

        lines.append("def init : State := {}")
        lines.append("")

        # Per-output functions (enabling port-level dependency splitting by parents)
        for pname, fname in self.output_fields.items():
            port = self.mod.ports[pname]
            cone = self.ana.output_eval_order[pname]
            lines.append(f"def out_{fname} (st : State) (inp : Input) : BitVec {port.width} :=")
            for node in cone:
                lines.append(self._emit_comb_node_binding(node))
            lines.append(f"  {self._bits_to_expr(port.bits)}")
            lines.append("")

        # Full outputs function
        lines.append("def outputs (st : State) (inp : Input) : Output :=")
        for node in self.ana.full_eval_order:
            lines.append(self._emit_comb_node_binding(node))
        if not self.output_fields:
            lines.append("  {}")
        else:
            lines.append("  {")
            for pname, fname in self.output_fields.items():
                lines.append(f"    {fname} := {self._bits_to_expr(self.mod.ports[pname].bits)},")
            lines.append("  }")
        lines.append("")

        # Cycle-accurate next-state step function
        if not self.dff_fields and not self.submod_fields:
            lines.append("def step (st : State) (_inp : Input) : State := st")
        else:
            lines.append("def step (st : State) (inp : Input) : State :=")
            for node in self.ana.full_eval_order:
                lines.append(self._emit_comb_node_binding(node))
            lines.append("  {")
            for cname, fname in self.dff_fields.items():
                next_expr = self._emit_dff_next(cname, self.mod.cells[cname])
                lines.append(f"    {fname} := {next_expr},")
            for cname, fname in self.submod_fields.items():
                cell = self.mod.cells[cname]
                child_lean = self.mod_lean_names[cell.cell_type]
                child_ana = self.all_analyses[cell.cell_type]
                child_mod = self.design.modules[cell.cell_type]
                assigns: List[str] = []
                for in_p in sorted(child_mod.input_ports().keys()):
                    if in_p in child_ana.clock_ports:
                        continue
                    if in_p in cell.connections:
                        in_f = sanitize_ident(in_p, prefix="in_")
                        in_e = self._bits_to_expr(cell.connections[in_p])
                        assigns.append(f"{in_f} := {in_e}")
                inp_lit = "{ " + ", ".join(assigns) + " }" if assigns else "{}"
                lines.append(f"    {fname} := {child_lean}.step st.{fname} {inp_lit},")
            lines.append("  }")
        lines.append("")

        lines.append(f"end {mod_lean}")
        lines.append("")
        return "\n".join(lines)


def emit_design_lean(design: Design, root_namespace: str) -> str:
    """Emit a complete Lean 4 module for `design` under `root_namespace`."""
    mod_order, analyses = analyze_design(design)
    mod_lean_names: Dict[str, str] = {}
    used_mod_names: set[str] = set()
    for mname in mod_order:
        lname = sanitize_mod_name(mname)
        if lname in used_mod_names:
            lname = f"{lname}_{len(used_mod_names)}"
        used_mod_names.add(lname)
        mod_lean_names[mname] = lname

    header = [
        "import TheoremV.Runtime",
        "",
        "/-! Auto-generated by TheoremV RTL-to-Lean 4 Compiler -/",
        "",
        f"namespace {root_namespace}",
        "",
    ]
    body: List[str] = []
    for mname in mod_order:
        emitter = ModuleEmitter(
            design=design,
            mod=design.modules[mname],
            ana=analyses[mname],
            all_analyses=analyses,
            mod_lean_names=mod_lean_names,
        )
        body.append(emitter.emit())

    footer = [f"end {root_namespace}", ""]
    return "\n".join(header + body + footer)


def compile_rtl_to_lean(
    rtl_files: Iterable[Union[str, Path]],
    top: str,
    out_lean: Path,
    root_namespace: Optional[str] = None,
    flatten: bool = False,
    vhdl_std: str = "08",
    save_json: Optional[Path] = None,
) -> Tuple[Path, Design]:
    """End-to-end compile Verilog/SV/VHDL -> Yosys RTLIL JSON -> Lean 4."""
    raw_json, _ = elaborate_to_yosys_json(
        rtl_files=rtl_files,
        top=top,
        out_json=save_json,
        flatten=flatten,
        vhdl_std=vhdl_std,
    )
    design = parse_yosys_json(raw_json, top=top)
    ns = root_namespace or f"TheoremV.Generated.{sanitize_mod_name(top)}"
    lean_code = emit_design_lean(design, root_namespace=ns)
    out_lean = Path(out_lean)
    out_lean.parent.mkdir(parents=True, exist_ok=True)
    out_lean.write_text(lean_code, encoding="utf-8")
    return out_lean, design
