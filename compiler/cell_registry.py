"""Single source of truth for supported Yosys RTLIL cell types and Lean 4 emitters.

Every combinational and sequential cell type recognized by `compiler.ir` and
`compiler.dep_analysis` is derived directly from `COMB_CELL_EMITTERS` and
`DFF_CELL_EMITTERS`, making it impossible for IR cell-type sets and Lean emitter
dispatch logic to drift out of sync.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Asynchronous reset/load DFFs (`$adff`, `$adffe`, `$aldff`, `$_ADFF_*`) are modeled
  synchronously on the `step` transition boundary (two-phase clocking deferred to Phase 4).
- `$mem_v2` memory cell lowering is deferred to Phases 3-4.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Callable, Dict, FrozenSet, List

if TYPE_CHECKING:
    from compiler.ir import BitRef, Cell

BitsExprFn = Callable[[List["BitRef"]], str]
CombEmitterFn = Callable[["Cell", BitsExprFn], str]
DffEmitterFn = Callable[["Cell", str, BitsExprFn], str]


def _bstr(val: bool) -> str:
    return "true" if val else "false"


def _yw(cell: Cell) -> int:
    return len(next(iter(cell.output_ports().values())))


def _make_unary_signed(fn_name: str) -> CombEmitterFn:
    def _emit(cell: Cell, bits_to_expr: BitsExprFn) -> str:
        a_s = _bstr(cell.param_bool("A_SIGNED"))
        return f"{fn_name} {a_s} {_yw(cell)} ({bits_to_expr(cell.connections['A'])})"

    return _emit


def _make_unary_unsigned(fn_name: str) -> CombEmitterFn:
    def _emit(cell: Cell, bits_to_expr: BitsExprFn) -> str:
        return f"{fn_name} {_yw(cell)} ({bits_to_expr(cell.connections['A'])})"

    return _emit


def _make_binary_signed(fn_name: str) -> CombEmitterFn:
    def _emit(cell: Cell, bits_to_expr: BitsExprFn) -> str:
        a_s = _bstr(cell.param_bool("A_SIGNED"))
        b_s = _bstr(cell.param_bool("B_SIGNED"))
        a_expr = bits_to_expr(cell.connections["A"])
        b_expr = bits_to_expr(cell.connections["B"])
        return f"{fn_name} {a_s} {b_s} {_yw(cell)} ({a_expr}) ({b_expr})"

    return _emit


def _make_binary_unsigned(fn_name: str) -> CombEmitterFn:
    def _emit(cell: Cell, bits_to_expr: BitsExprFn) -> str:
        a_expr = bits_to_expr(cell.connections["A"])
        b_expr = bits_to_expr(cell.connections["B"])
        return f"{fn_name} {_yw(cell)} ({a_expr}) ({b_expr})"

    return _emit


def _make_shift_a_signed(fn_name: str) -> CombEmitterFn:
    def _emit(cell: Cell, bits_to_expr: BitsExprFn) -> str:
        a_s = _bstr(cell.param_bool("A_SIGNED"))
        a_expr = bits_to_expr(cell.connections["A"])
        b_expr = bits_to_expr(cell.connections["B"])
        return f"{fn_name} {a_s} {_yw(cell)} ({a_expr}) ({b_expr})"

    return _emit


def _emit_mux(cell: Cell, bits_to_expr: BitsExprFn) -> str:
    a_expr = bits_to_expr(cell.connections["A"])
    b_expr = bits_to_expr(cell.connections["B"])
    s_expr = bits_to_expr(cell.connections["S"])
    return f"yosysMux ({a_expr}) ({b_expr}) ({s_expr})"


def _emit_nmux(cell: Cell, bits_to_expr: BitsExprFn) -> str:
    return f"(~~~({_emit_mux(cell, bits_to_expr)}))"


def _emit_pmux(cell: Cell, bits_to_expr: BitsExprFn) -> str:
    conns = cell.connections
    yw = _yw(cell)
    s_bits = conns["S"]
    b_bits = conns["B"]
    expr = f"({bits_to_expr(conns['A'])})"
    for k in range(len(s_bits)):
        sel_k = bits_to_expr([s_bits[k]])
        slice_k = bits_to_expr(b_bits[k * yw : (k + 1) * yw])
        expr = f"(if ({sel_k}) == 1#1 then ({slice_k}) else {expr})"
    return expr


COMB_CELL_EMITTERS: Dict[str, CombEmitterFn] = {
    # Word-level unary
    "$pos": _make_unary_signed("yosysPos"),
    "$not": _make_unary_signed("yosysNot"),
    "$neg": _make_unary_signed("yosysNeg"),
    "$reduce_and": _make_unary_unsigned("yosysReduceAnd"),
    "$reduce_or": _make_unary_unsigned("yosysReduceOr"),
    "$reduce_bool": _make_unary_unsigned("yosysReduceBool"),
    "$reduce_xor": _make_unary_unsigned("yosysReduceXor"),
    "$reduce_xnor": _make_unary_unsigned("yosysReduceXnor"),
    "$logic_not": _make_unary_unsigned("yosysLogicNot"),
    # Word-level binary
    "$and": _make_binary_signed("yosysAnd"),
    "$or": _make_binary_signed("yosysOr"),
    "$xor": _make_binary_signed("yosysXor"),
    "$xnor": _make_binary_signed("yosysXnor"),
    "$add": _make_binary_signed("yosysAdd"),
    "$sub": _make_binary_signed("yosysSub"),
    "$mul": _make_binary_signed("yosysMul"),
    "$eq": _make_binary_signed("yosysEq"),
    "$eqx": _make_binary_signed("yosysEq"),
    "$ne": _make_binary_signed("yosysNe"),
    "$nex": _make_binary_signed("yosysNe"),
    "$lt": _make_binary_signed("yosysLt"),
    "$le": _make_binary_signed("yosysLe"),
    "$gt": _make_binary_signed("yosysGt"),
    "$ge": _make_binary_signed("yosysGe"),
    "$logic_and": _make_binary_unsigned("yosysLogicAnd"),
    "$logic_or": _make_binary_unsigned("yosysLogicOr"),
    # Word-level shifts
    "$shl": _make_shift_a_signed("yosysShl"),
    "$sshl": _make_shift_a_signed("yosysSshl"),
    "$shr": _make_shift_a_signed("yosysShr"),
    "$sshr": _make_shift_a_signed("yosysSshr"),
    "$shift": _make_binary_signed("yosysShift"),
    "$shiftx": _make_binary_signed("yosysShift"),
    # Word-level muxes
    "$mux": _emit_mux,
    "$pmux": _emit_pmux,
    # Gate-level combinational (1-bit)
    "$_BUF_": lambda c, b2e: f"({b2e(c.connections['A'])})",
    "$_NOT_": lambda c, b2e: f"(~~~({b2e(c.connections['A'])}))",
    "$_AND_": lambda c, b2e: f"(({b2e(c.connections['A'])}) &&& ({b2e(c.connections['B'])}))",
    "$_NAND_": lambda c, b2e: f"(~~~(({b2e(c.connections['A'])}) &&& ({b2e(c.connections['B'])})))",
    "$_OR_": lambda c, b2e: f"(({b2e(c.connections['A'])}) ||| ({b2e(c.connections['B'])}))",
    "$_NOR_": lambda c, b2e: f"(~~~(({b2e(c.connections['A'])}) ||| ({b2e(c.connections['B'])})))",
    "$_XOR_": lambda c, b2e: f"(({b2e(c.connections['A'])}) ^^^ ({b2e(c.connections['B'])}))",
    "$_XNOR_": lambda c, b2e: f"(~~~(({b2e(c.connections['A'])}) ^^^ ({b2e(c.connections['B'])})))",
    "$_ANDNOT_": lambda c, b2e: f"(({b2e(c.connections['A'])}) &&& (~~~({b2e(c.connections['B'])})))",
    "$_ORNOT_": lambda c, b2e: f"(({b2e(c.connections['A'])}) ||| (~~~({b2e(c.connections['B'])})))",
    "$_MUX_": _emit_mux,
    "$_NMUX_": _emit_nmux,
}


def _emit_dff_plain(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    return bits_to_expr(cell.connections["D"])


def _emit_dffe(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    d_expr = bits_to_expr(cell.connections["D"])
    en_expr = bits_to_expr(cell.connections["EN"])
    en_pol = "1#1" if cell.param_bool("EN_POLARITY", True) else "0#1"
    return f"(if ({en_expr}) == {en_pol} then ({d_expr}) else {st_cur})"


def _make_gate_dffe(active_high: bool) -> DffEmitterFn:
    en_pol = "1#1" if active_high else "0#1"

    def _emit(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
        d_expr = bits_to_expr(cell.connections["D"])
        en_expr = bits_to_expr(cell.connections["E"])
        return f"(if ({en_expr}) == {en_pol} then ({d_expr}) else {st_cur})"

    return _emit


def _emit_sdff(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    w = len(cell.connections["Q"])
    d_expr = bits_to_expr(cell.connections["D"])
    srst_expr = bits_to_expr(cell.connections["SRST"])
    srst_pol = "1#1" if cell.param_bool("SRST_POLARITY", True) else "0#1"
    srst_val = cell.param_int("SRST_VALUE", 0)
    return f"(if ({srst_expr}) == {srst_pol} then BitVec.ofNat {w} {srst_val} else ({d_expr}))"


def _emit_sdffe(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    w = len(cell.connections["Q"])
    d_expr = bits_to_expr(cell.connections["D"])
    srst_expr = bits_to_expr(cell.connections["SRST"])
    srst_pol = "1#1" if cell.param_bool("SRST_POLARITY", True) else "0#1"
    srst_val = cell.param_int("SRST_VALUE", 0)
    en_expr = bits_to_expr(cell.connections["EN"])
    en_pol = "1#1" if cell.param_bool("EN_POLARITY", True) else "0#1"
    return (
        f"(if ({srst_expr}) == {srst_pol} then BitVec.ofNat {w} {srst_val} "
        f"else if ({en_expr}) == {en_pol} then ({d_expr}) else {st_cur})"
    )


def _emit_sdffce(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    w = len(cell.connections["Q"])
    d_expr = bits_to_expr(cell.connections["D"])
    srst_expr = bits_to_expr(cell.connections["SRST"])
    srst_pol = "1#1" if cell.param_bool("SRST_POLARITY", True) else "0#1"
    srst_val = cell.param_int("SRST_VALUE", 0)
    en_expr = bits_to_expr(cell.connections["EN"])
    en_pol = "1#1" if cell.param_bool("EN_POLARITY", True) else "0#1"
    return (
        f"(if ({en_expr}) == {en_pol} then "
        f"(if ({srst_expr}) == {srst_pol} then BitVec.ofNat {w} {srst_val} else ({d_expr})) "
        f"else {st_cur})"
    )


def _emit_aldff(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    d_expr = bits_to_expr(cell.connections["D"])
    aload_expr = bits_to_expr(cell.connections["ALOAD"])
    aload_pol = "1#1" if cell.param_bool("ALOAD_POLARITY", True) else "0#1"
    ad_expr = bits_to_expr(cell.connections["AD"])
    return f"(if ({aload_expr}) == {aload_pol} then ({ad_expr}) else ({d_expr}))"


def _emit_adff(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    w = len(cell.connections["Q"])
    d_expr = bits_to_expr(cell.connections["D"])
    arst_expr = bits_to_expr(cell.connections["ARST"])
    arst_pol = "1#1" if cell.param_bool("ARST_POLARITY", True) else "0#1"
    arst_val = cell.param_int("ARST_VALUE", 0)
    return f"(if ({arst_expr}) == {arst_pol} then BitVec.ofNat {w} {arst_val} else ({d_expr}))"


def _emit_adffe(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
    w = len(cell.connections["Q"])
    d_expr = bits_to_expr(cell.connections["D"])
    arst_expr = bits_to_expr(cell.connections["ARST"])
    arst_pol = "1#1" if cell.param_bool("ARST_POLARITY", True) else "0#1"
    arst_val = cell.param_int("ARST_VALUE", 0)
    en_expr = bits_to_expr(cell.connections["EN"])
    en_pol = "1#1" if cell.param_bool("EN_POLARITY", True) else "0#1"
    return (
        f"(if ({arst_expr}) == {arst_pol} then BitVec.ofNat {w} {arst_val} "
        f"else if ({en_expr}) == {en_pol} then ({d_expr}) else {st_cur})"
    )


def _make_gate_rst_dff(rst_active_high: bool, rst_val_one: bool) -> DffEmitterFn:
    r_pol = "1#1" if rst_active_high else "0#1"
    r_val = "1#1" if rst_val_one else "0#1"

    def _emit(cell: Cell, st_cur: str, bits_to_expr: BitsExprFn) -> str:
        d_expr = bits_to_expr(cell.connections["D"])
        r_expr = bits_to_expr(cell.connections["R"])
        return f"(if ({r_expr}) == {r_pol} then {r_val} else ({d_expr}))"

    return _emit


DFF_CELL_EMITTERS: Dict[str, DffEmitterFn] = {
    "$dff": _emit_dff_plain,
    "$dffe": _emit_dffe,
    "$sdff": _emit_sdff,
    "$sdffe": _emit_sdffe,
    "$sdffce": _emit_sdffce,
    "$adff": _emit_adff,
    "$adffe": _emit_adffe,
    "$aldff": _emit_aldff,
    "$_DFF_P_": _emit_dff_plain,
    "$_DFF_N_": _emit_dff_plain,
    "$_DFFE_PP_": _make_gate_dffe(active_high=True),
    "$_DFFE_NP_": _make_gate_dffe(active_high=True),
    "$_DFFE_PN_": _make_gate_dffe(active_high=False),
    "$_DFFE_NN_": _make_gate_dffe(active_high=False),
    "$_SDFF_PP0_": _make_gate_rst_dff(rst_active_high=True, rst_val_one=False),
    "$_SDFF_PP1_": _make_gate_rst_dff(rst_active_high=True, rst_val_one=True),
    "$_SDFF_PN0_": _make_gate_rst_dff(rst_active_high=False, rst_val_one=False),
    "$_SDFF_PN1_": _make_gate_rst_dff(rst_active_high=False, rst_val_one=True),
    "$_ADFF_PP0_": _make_gate_rst_dff(rst_active_high=True, rst_val_one=False),
    "$_ADFF_PP1_": _make_gate_rst_dff(rst_active_high=True, rst_val_one=True),
    "$_ADFF_PN0_": _make_gate_rst_dff(rst_active_high=False, rst_val_one=False),
    "$_ADFF_PN1_": _make_gate_rst_dff(rst_active_high=False, rst_val_one=True),
}

# Derived sets: single source of truth shared with `compiler.ir` and `compiler.dep_analysis`.
COMB_CELL_TYPES: FrozenSet[str] = frozenset(COMB_CELL_EMITTERS.keys())
DFF_CELL_TYPES: FrozenSet[str] = frozenset(DFF_CELL_EMITTERS.keys())
