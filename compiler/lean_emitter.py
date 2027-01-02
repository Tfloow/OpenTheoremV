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
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple, Union

DEFAULT_MAX_DERIVING_FIELDS = 32
DEFAULT_MAX_LET_CHUNK = 128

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
        *,
        needed_out_ports: Optional[Set[str]] = None,
        max_deriving_fields: int = DEFAULT_MAX_DERIVING_FIELDS,
        child_full_deriving: Optional[Dict[str, bool]] = None,
        child_has_state: Optional[Dict[str, bool]] = None,
        prune_outputs_cone: bool = False,
        max_let_chunk: int = DEFAULT_MAX_LET_CHUNK,
    ) -> None:
        self.design = design
        self.mod = mod
        self.ana = ana
        self.all_analyses = all_analyses
        self.mod_lean_names = mod_lean_names
        self.needed_out_ports = needed_out_ports
        self.max_deriving_fields = max_deriving_fields
        self.child_full_deriving = child_full_deriving or {}
        self.child_has_state = child_has_state or {}
        self.prune_outputs_cone = prune_outputs_cone
        self.max_let_chunk = max_let_chunk
        self._var_override: Dict[str, str] = {}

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
        self.stateful_submod_fields: Dict[str, str] = {}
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
                if self.child_has_state.get(cell.cell_type, True):
                    self.stateful_submod_fields[cname] = base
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
                    resolved = self._var_override.get(src_expr, src_expr)
                    segments.append((run_len, resolved))
                else:
                    resolved = self._var_override.get(src_expr, src_expr)
                    segments.append((run_len, f"(slice {resolved} {src_bit} {run_len})"))
                i += run_len
            else:
                # Undriven net defaults to 0
                segments.append((1, "0#1"))
                i += 1

        if len(segments) == 1:
            return segments[0][1]

        # BitVec.append puts MSB on the left, LSB on the right.
        # In package mode (`prune_outputs_cone=True`), call `BitVec.append` directly
        # with an explicit concrete `BitVec <total_w>` ascription to bypass thousands
        # of `HAppend` typeclass syntheses and avoid `(a + b) + c` vs `a + (b + c)` unification.
        cum_w, expr = segments[-1]
        for seg_w, seg_expr in reversed(segments[:-1]):
            cum_w += seg_w
            if self.prune_outputs_cone:
                expr = f"(BitVec.append ({expr}) ({seg_expr}) : BitVec {cum_w})"
            else:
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
            if cname in self.stateful_submod_fields:
                sub_st = f"st.{self.stateful_submod_fields[cname]}"
            else:
                sub_st = f"{child_mod_lean}.init"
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

    def _deriving_clause(self, field_count: int, *, allow_full: bool = True) -> str:
        """Skip `Repr, DecidableEq` on large structs (`> max_deriving_fields`) to avoid O(N^2) Lean elaboration."""
        if allow_full and field_count <= self.max_deriving_fields:
            return "  deriving Repr, DecidableEq, Inhabited"
        return "  deriving Inhabited"

    def has_state(self) -> bool:
        """Return True iff this module or any transitive submodule contains sequential state."""
        return bool(self.dff_fields or self.stateful_submod_fields)

    def state_has_full_deriving(self) -> bool:
        """Return True iff `State` derives `Repr, DecidableEq, Inhabited`."""
        field_count = len(self.dff_fields) + len(self.stateful_submod_fields)
        if field_count > self.max_deriving_fields:
            return False
        for cname in self.stateful_submod_fields:
            child_type = self.mod.cells[cname].cell_type
            if not self.child_full_deriving.get(child_type, True):
                return False
        return True

    def _node_var_and_width(self, node: CombNode) -> Tuple[str, int]:
        if node[0] == "cell":
            cname = node[1]
            cell = self.mod.cells[cname]
            vname = self.comb_vars[cname]
            out_ports = cell.output_ports()
            width = len(next(iter(out_ports.values()))) if out_ports else 0
            return vname, width
        _, cname, out_p = node
        cell = self.mod.cells[cname]
        return self._subout_var(cname, out_p), len(cell.connections.get(out_p, []))

    def _node_input_bits(self, node: CombNode) -> List[BitRef]:
        if node[0] == "cell":
            cell = self.mod.cells[node[1]]
            bits: List[BitRef] = []
            for p_bits in cell.input_ports().values():
                bits.extend(p_bits)
            return bits
        _, cname, out_p = node
        cell = self.mod.cells[cname]
        child_ana = self.all_analyses[cell.cell_type]
        bits = []
        for in_p in child_ana.output_input_deps.get(out_p, set()):
            if in_p in child_ana.clock_ports:
                continue
            bits.extend(cell.connections.get(in_p, []))
        return bits

    def _referenced_vars(self, bits: Iterable[BitRef], known_vars: Dict[str, int]) -> Set[str]:
        refs: Set[str] = set()
        for b in bits:
            if isinstance(b, int) and b in self.net_expr:
                src_expr = self.net_expr[b][0]
                if src_expr in known_vars:
                    refs.add(src_expr)
        return refs

    def _emit_chunked_comb_helpers(
        self,
        prefix: str,
        nodes: List[CombNode],
        final_bits: List[BitRef],
    ) -> Tuple[List[str], List[str], Dict[str, str]]:
        """Split a long combinational `let`-chain into bounded helper defs to prevent Lean stack overflow.

        Returns `(helper_lines, call_lines, final_var_override)`.
        """
        chunk_size = self.max_let_chunk
        chunks = [nodes[i : i + chunk_size] for i in range(0, len(nodes), chunk_size)]
        var_chunk: Dict[str, int] = {}
        var_width: Dict[str, int] = {}
        for c_idx, chunk in enumerate(chunks):
            for node in chunk:
                vname, w = self._node_var_and_width(node)
                var_chunk[vname] = c_idx
                var_width[vname] = w

        # Determine exact cross-chunk variable dependencies and live-out sets
        live_out: List[Set[str]] = [set() for _ in chunks]
        chunk_prev_deps: List[Set[int]] = [set() for _ in chunks]

        for c_idx, chunk in enumerate(chunks):
            c_bits: List[BitRef] = []
            for node in chunk:
                c_bits.extend(self._node_input_bits(node))
            for v in self._referenced_vars(c_bits, var_chunk):
                src_c = var_chunk[v]
                if src_c < c_idx:
                    live_out[src_c].add(v)
                    chunk_prev_deps[c_idx].add(src_c)

        final_refs = self._referenced_vars(final_bits, var_chunk)
        for v in final_refs:
            live_out[var_chunk[v]].add(v)

        helper_lines: List[str] = []
        call_lines: List[str] = []
        final_override = {v: f"_ch{var_chunk[v]}.{v}" for v in final_refs}

        for c_idx, chunk in enumerate(chunks):
            struct_name = f"_Chunk_{prefix}_{c_idx}"
            fn_name = f"_evalChunk_{prefix}_{c_idx}"
            out_vars = sorted(live_out[c_idx])
            prev_chunks = sorted(chunk_prev_deps[c_idx])

            # Emit live-out struct (public so downstream proof modules can unfold chunk helpers,
            # with no deriving overhead)
            helper_lines.append(f"structure {struct_name} where")
            if not out_vars:
                helper_lines.append("  _dummy : Unit := ()")
            else:
                for v in out_vars:
                    helper_lines.append(f"  {v} : BitVec {var_width[v]}")
            helper_lines.append("")

            # Emit chunk evaluation helper with <= chunk_size let bindings
            params = ["(st : State)", "(inp : Input)"] + [
                f"(_ch{k} : _Chunk_{prefix}_{k})" for k in prev_chunks
            ]
            helper_lines.append(f"def {fn_name} {' '.join(params)} : {struct_name} :=")
            self._var_override = {
                v: f"_ch{var_chunk[v]}.{v}"
                for v, k in var_chunk.items()
                if k < c_idx
            }
            try:
                for node in chunk:
                    helper_lines.append(self._emit_comb_node_binding(node))
            finally:
                self._var_override = {}
            if not out_vars:
                helper_lines.append("  {}")
            else:
                assigns = ", ".join(f"{v} := {v}" for v in out_vars)
                helper_lines.append(f"  {{ {assigns} }}")
            helper_lines.append("")

            call_args = ["st", "inp"] + [f"_ch{k}" for k in prev_chunks]
            call_lines.append(f"  let _ch{c_idx} := {fn_name} {' '.join(call_args)}")

        return helper_lines, call_lines, final_override

    def _outputs_eval_order(self) -> List[CombNode]:
        if not self.prune_outputs_cone:
            return self.ana.full_eval_order
        needed: Set[CombNode] = set()
        for cone in self.ana.output_eval_order.values():
            needed.update(cone)
        if not needed:
            return []
        return [n for n in self.ana.full_eval_order if n in needed]

    def _step_eval_order(self) -> List[CombNode]:
        if not self.prune_outputs_cone:
            return self.ana.full_eval_order
        # Backward reachability from DFF inputs and submodule step inputs
        var_to_node: Dict[str, CombNode] = {}
        for node in self.ana.full_eval_order:
            vname, _ = self._node_var_and_width(node)
            var_to_node[vname] = node
        needed: Set[CombNode] = set()
        worklist: List[CombNode] = []
        for v in self._referenced_vars(self._step_final_bits(), {k: 0 for k in var_to_node}):
            nd = var_to_node[v]
            if nd not in needed:
                needed.add(nd)
                worklist.append(nd)
        known = {k: 0 for k in var_to_node}
        while worklist:
            cur = worklist.pop()
            for v in self._referenced_vars(self._node_input_bits(cur), known):
                nd = var_to_node[v]
                if nd not in needed:
                    needed.add(nd)
                    worklist.append(nd)
        if not needed:
            return []
        return [n for n in self.ana.full_eval_order if n in needed]

    def _step_final_bits(self) -> List[BitRef]:
        bits: List[BitRef] = []
        for cname in self.dff_fields:
            cell = self.mod.cells[cname]
            for p_bits in cell.input_ports().values():
                bits.extend(p_bits)
        for cname in self.stateful_submod_fields:
            cell = self.mod.cells[cname]
            child_ana = self.all_analyses[cell.cell_type]
            child_mod = self.design.modules[cell.cell_type]
            for in_p in child_mod.input_ports():
                if in_p in child_ana.clock_ports:
                    continue
                bits.extend(cell.connections.get(in_p, []))
        return bits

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
        lines.append(self._deriving_clause(len(self.input_fields)))
        lines.append("")

        # State structure (omits stateless combinational submodules so large compressor
        # trees such as Fudian `Multiplier` stay well within Lean 4's 256-field ctor limit)
        lines.append("structure State where")
        if not self.dff_fields and not self.stateful_submod_fields:
            lines.append("  _dummy : Unit := ()")
        else:
            for cname, fname in self.dff_fields.items():
                w = len(self.mod.cells[cname].connections["Q"])
                lines.append(f"  {fname} : BitVec {w} := 0#{w}")
            for cname, fname in self.stateful_submod_fields.items():
                child_lean = self.mod_lean_names[self.mod.cells[cname].cell_type]
                lines.append(f"  {fname} : {child_lean}.State := {{}}")
        lines.append(
            self._deriving_clause(
                len(self.dff_fields) + len(self.stateful_submod_fields),
                allow_full=self.state_has_full_deriving(),
            )
        )
        lines.append("")

        # Output structure
        lines.append("structure Output where")
        if not self.output_fields:
            lines.append("  _dummy : Unit := ()")
        else:
            for pname, fname in self.output_fields.items():
                w = self.mod.ports[pname].width
                lines.append(f"  {fname} : BitVec {w} := 0#{w}")
        lines.append(self._deriving_clause(len(self.output_fields)))
        lines.append("")

        lines.append("def init : State := {}")
        lines.append("")

        # Per-output functions (emitted for all ports when `needed_out_ports is None`,
        # or on-demand only for submodule outputs referenced by parent combinational cones)
        for pname, fname in self.output_fields.items():
            if self.needed_out_ports is not None and pname not in self.needed_out_ports:
                continue
            port = self.mod.ports[pname]
            cone = self.ana.output_eval_order[pname]
            if len(cone) > self.max_let_chunk:
                helpers, calls, override = self._emit_chunked_comb_helpers(
                    f"out_{fname}", cone, list(port.bits)
                )
                lines.extend(helpers)
                lines.append(f"def out_{fname} (st : State) (inp : Input) : BitVec {port.width} :=")
                lines.extend(calls)
                self._var_override = override
                try:
                    lines.append(f"  {self._bits_to_expr(port.bits)}")
                finally:
                    self._var_override = {}
            else:
                lines.append(f"def out_{fname} (st : State) (inp : Input) : BitVec {port.width} :=")
                for node in cone:
                    lines.append(self._emit_comb_node_binding(node))
                lines.append(f"  {self._bits_to_expr(port.bits)}")
            lines.append("")

        # Full outputs function
        all_outs_have_port_fn = (
            self.prune_outputs_cone
            and bool(self.output_fields)
            and (
                self.needed_out_ports is None
                or all(pname in self.needed_out_ports for pname in self.output_fields)
            )
        )
        if all_outs_have_port_fn:
            lines.append("def outputs (st : State) (inp : Input) : Output :=")
            lines.append("  {")
            for _pname, fname in self.output_fields.items():
                lines.append(f"    {fname} := out_{fname} st inp,")
            lines.append("  }")
        else:
            out_order = self._outputs_eval_order()
            if len(out_order) > self.max_let_chunk:
                out_final_bits: List[BitRef] = []
                for pname in self.output_fields:
                    out_final_bits.extend(self.mod.ports[pname].bits)
                helpers, calls, override = self._emit_chunked_comb_helpers("outputs", out_order, out_final_bits)
                lines.extend(helpers)
                lines.append("def outputs (st : State) (inp : Input) : Output :=")
                lines.extend(calls)
                self._var_override = override
            else:
                lines.append("def outputs (st : State) (inp : Input) : Output :=")
                for node in out_order:
                    lines.append(self._emit_comb_node_binding(node))
                self._var_override = {}
            try:
                if not self.output_fields:
                    lines.append("  {}")
                else:
                    lines.append("  {")
                    for pname, fname in self.output_fields.items():
                        lines.append(f"    {fname} := {self._bits_to_expr(self.mod.ports[pname].bits)},")
                    lines.append("  }")
            finally:
                self._var_override = {}
        lines.append("")

        # Cycle-accurate next-state step function
        if not self.dff_fields and not self.stateful_submod_fields:
            lines.append("def step (st : State) (_inp : Input) : State := st")
        else:
            step_order = self._step_eval_order()
            if len(step_order) > self.max_let_chunk:
                helpers, calls, override = self._emit_chunked_comb_helpers(
                    "step", step_order, self._step_final_bits()
                )
                lines.extend(helpers)
                lines.append("def step (st : State) (inp : Input) : State :=")
                lines.extend(calls)
                self._var_override = override
            else:
                lines.append("def step (st : State) (inp : Input) : State :=")
                for node in step_order:
                    lines.append(self._emit_comb_node_binding(node))
                self._var_override = {}
            try:
                lines.append("  {")
                for cname, fname in self.dff_fields.items():
                    next_expr = self._emit_dff_next(cname, self.mod.cells[cname])
                    lines.append(f"    {fname} := {next_expr},")
                for cname, fname in self.stateful_submod_fields.items():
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
            finally:
                self._var_override = {}
        lines.append("")

        lines.append(f"end {mod_lean}")
        lines.append("")
        return "\n".join(lines)


def _assign_mod_lean_names(mod_order: Sequence[str]) -> Dict[str, str]:
    mod_lean_names: Dict[str, str] = {}
    used_mod_names: set[str] = set()
    for mname in mod_order:
        lname = sanitize_mod_name(mname)
        if lname in used_mod_names:
            lname = f"{lname}_{len(used_mod_names)}"
        used_mod_names.add(lname)
        mod_lean_names[mname] = lname
    return mod_lean_names


def _compute_needed_out_ports(
    design: Design,
    mod_order: Sequence[str],
    analyses: Dict[str, ModuleAnalysis],
) -> Dict[str, Set[str]]:
    """Collect the exact set of submodule output ports called by parent modules."""
    needed: Dict[str, Set[str]] = {mname: set() for mname in mod_order}
    for mname in mod_order:
        mod = design.modules[mname]
        ana = analyses[mname]
        for node in ana.full_eval_order:
            if node[0] == "subout":
                _, cname, out_p = node
                child_type = mod.cells[cname].cell_type
                needed[child_type].add(out_p)
        for cone in ana.output_eval_order.values():
            for node in cone:
                if node[0] == "subout":
                    _, cname, out_p = node
                    child_type = mod.cells[cname].cell_type
                    needed[child_type].add(out_p)
    return needed


def emit_design_lean(
    design: Design,
    root_namespace: str,
    *,
    emit_all_port_outs: bool = True,
    max_deriving_fields: int = DEFAULT_MAX_DERIVING_FIELDS,
) -> str:
    """Emit a single-file Lean 4 module for `design` under `root_namespace`."""
    mod_order, analyses = analyze_design(design)
    mod_lean_names = _assign_mod_lean_names(mod_order)
    needed_map = None if emit_all_port_outs else _compute_needed_out_ports(design, mod_order, analyses)

    header = [
        "import TheoremV.Runtime",
        "",
        "/-! Auto-generated by TheoremV RTL-to-Lean 4 Compiler -/",
        "",
        f"namespace {root_namespace}",
        "",
    ]
    body: List[str] = []
    child_full_deriving: Dict[str, bool] = {}
    for mname in mod_order:
        emitter = ModuleEmitter(
            design=design,
            mod=design.modules[mname],
            ana=analyses[mname],
            all_analyses=analyses,
            mod_lean_names=mod_lean_names,
            needed_out_ports=None if needed_map is None else needed_map[mname],
            max_deriving_fields=max_deriving_fields,
            child_full_deriving=child_full_deriving,
        )
        child_full_deriving[mname] = emitter.state_has_full_deriving()
        body.append(emitter.emit())

    footer = [f"end {root_namespace}", ""]
    return "\n".join(header + body + footer)


def emit_design_lean_package(
    design: Design,
    root_namespace: str,
    out_dir: Union[str, Path],
    *,
    emit_all_port_outs: bool = False,
    max_deriving_fields: int = DEFAULT_MAX_DERIVING_FIELDS,
) -> Tuple[Path, List[Path]]:
    """Emit one Lean 4 file per RTL module under `out_dir/` plus a barrel `<out_dir>.lean`.

    Enables parallel `lake build` and incremental `.olean` caching across submodules.
    By default (`emit_all_port_outs=False`), emits `out_<port>` functions only for
    submodule output ports referenced by parent combinational cones, avoiding 2x LoC
    duplication on large acyclic datapaths.

    Returns `(barrel_path, module_paths)` in topological dependency order.
    """
    mod_order, analyses = analyze_design(design)
    mod_lean_names = _assign_mod_lean_names(mod_order)
    needed_map = None if emit_all_port_outs else _compute_needed_out_ports(design, mod_order, analyses)

    out_path = Path(out_dir)
    out_path.mkdir(parents=True, exist_ok=True)

    mod_index = {mname: i for i, mname in enumerate(mod_order)}
    module_paths: List[Path] = []
    child_full_deriving: Dict[str, bool] = {}
    child_has_state: Dict[str, bool] = {}

    for mname in mod_order:
        mod = design.modules[mname]
        mod_lean = mod_lean_names[mname]

        # Direct submodule dependencies sorted in topological order
        direct_children = sorted(
            {
                cell.cell_type
                for cell in mod.cells.values()
                if design.is_submodule_cell(cell)
            },
            key=lambda c: mod_index[c],
        )

        emitter = ModuleEmitter(
            design=design,
            mod=mod,
            ana=analyses[mname],
            all_analyses=analyses,
            mod_lean_names=mod_lean_names,
            needed_out_ports=None if needed_map is None else needed_map[mname],
            max_deriving_fields=max_deriving_fields,
            child_full_deriving=child_full_deriving,
            child_has_state=child_has_state,
            prune_outputs_cone=True,
        )
        child_full_deriving[mname] = emitter.state_has_full_deriving()
        child_has_state[mname] = emitter.has_state()

        imports = ["import TheoremV.Runtime"]
        for child_type in direct_children:
            imports.append(f"import {root_namespace}.{mod_lean_names[child_type]}")

        file_lines = [
            *imports,
            "",
            f"/-! Auto-generated by TheoremV RTL-to-Lean 4 Compiler (module `{mname}`) -/",
            "",
            "set_option linter.unusedVariables false",
            "",
            f"namespace {root_namespace}",
            "",
            emitter.emit(),
            f"end {root_namespace}",
            "",
        ]
        mod_file = out_path / f"{mod_lean}.lean"
        mod_file.write_text("\n".join(file_lines), encoding="utf-8")
        module_paths.append(mod_file)

    barrel_path = out_path.parent / f"{out_path.name}.lean"
    barrel_lines = [
        *[f"import {root_namespace}.{mod_lean_names[mname]}" for mname in mod_order],
        "",
        f"/-! Barrel re-export for TheoremV compiled RTL package `{root_namespace}` -/",
        "",
    ]
    barrel_path.write_text("\n".join(barrel_lines), encoding="utf-8")
    return barrel_path, module_paths


def compile_rtl_to_lean(
    rtl_files: Iterable[Union[str, Path]],
    top: str,
    out_lean: Path,
    root_namespace: Optional[str] = None,
    flatten: bool = False,
    vhdl_std: str = "08",
    save_json: Optional[Path] = None,
    defines: Sequence[str] = (),
    include_dirs: Optional[Sequence[Union[str, Path]]] = None,
    emit_all_port_outs: bool = True,
    max_deriving_fields: int = DEFAULT_MAX_DERIVING_FIELDS,
) -> Tuple[Path, Design]:
    """End-to-end compile Verilog/SV/VHDL -> Yosys RTLIL JSON -> single-file Lean 4."""
    raw_json, _ = elaborate_to_yosys_json(
        rtl_files=rtl_files,
        top=top,
        out_json=save_json,
        flatten=flatten,
        vhdl_std=vhdl_std,
        include_dirs=include_dirs,
        defines=defines,
    )
    design = parse_yosys_json(raw_json, top=top)
    ns = root_namespace or f"TheoremV.Generated.{sanitize_mod_name(top)}"
    lean_code = emit_design_lean(
        design,
        root_namespace=ns,
        emit_all_port_outs=emit_all_port_outs,
        max_deriving_fields=max_deriving_fields,
    )
    out_lean = Path(out_lean)
    out_lean.parent.mkdir(parents=True, exist_ok=True)
    out_lean.write_text(lean_code, encoding="utf-8")
    return out_lean, design


def compile_rtl_to_lean_package(
    rtl_files: Iterable[Union[str, Path]],
    top: str,
    out_dir: Union[str, Path],
    root_namespace: Optional[str] = None,
    flatten: bool = False,
    vhdl_std: str = "08",
    save_json: Optional[Path] = None,
    defines: Sequence[str] = (),
    include_dirs: Optional[Sequence[Union[str, Path]]] = None,
    emit_all_port_outs: bool = False,
    max_deriving_fields: int = DEFAULT_MAX_DERIVING_FIELDS,
) -> Tuple[Path, List[Path], Design]:
    """End-to-end compile Verilog/SV/VHDL -> Yosys RTLIL JSON -> multi-file Lean 4 package."""
    raw_json, _ = elaborate_to_yosys_json(
        rtl_files=rtl_files,
        top=top,
        out_json=save_json,
        flatten=flatten,
        vhdl_std=vhdl_std,
        include_dirs=include_dirs,
        defines=defines,
    )
    design = parse_yosys_json(raw_json, top=top)
    ns = root_namespace or f"TheoremV.Generated.{sanitize_mod_name(top)}"
    barrel_path, module_paths = emit_design_lean_package(
        design,
        root_namespace=ns,
        out_dir=out_dir,
        emit_all_port_outs=emit_all_port_outs,
        max_deriving_fields=max_deriving_fields,
    )
    return barrel_path, module_paths, design
