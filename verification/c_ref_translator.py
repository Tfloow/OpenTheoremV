"""C/C++-to-Lean 4 golden reference translator using `clang -Xclang -ast-dump=json` (Phase 3, Step 3.2).

Translates multi-file C/C++ golden references (Berkeley SoftFloat 3e `f32_*` and
NVIDIA NVDLA `NvdlaMacCell::calculation_int8`) into pure, total, executable Lean 4
`BitVec` models following Decision D8:
- Multi-file transitive call-graph bundling from `entry_c_fn` in topological order.
- Exact width/signedness coercions derived from Clang's resolved `desugaredQualType`
  on every `ImplicitCastExpr`, `CStyleCastExpr`, and `CompoundAssignOperator`.
- Pure explicit state threading (`_rm`, `_tininess` as read-only parameters; `_flags : BitVec 8`
  threaded explicitly in `(val, flags)` return tuples — zero `StateM` monad overhead).
- Forward-only `GotoStmt`/`LabelStmt` DAGs lowered to local `let` continuations in reverse
  topological order.
- Bounded `for` loops lowered to `List.foldl` for NVDLA `calculation_int8`.
- `CRefSpec` implementing the unified `RefSpec` Protocol (`translate_to_lean`, `eval_native`).
"""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
import tempfile
import time
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple, Union

from agent.diff_filter import NATIVE_MODE_THRESHOLD, _run_native_diff_filter
from compiler.lean_emitter import sanitize_ident
from verification.proof_audit import lean_env
from verification.ref_translator import PortSpec
from verification.softfloat_oracle import (
    SOFTFLOAT_DIR,
    SoftFloatF32Op,
    eval_softfloat_one,
)

REPO_ROOT = Path(__file__).resolve().parent.parent

# ---------------------------------------------------------------------------
# Resolved C/C++ type representation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CType:
    """Resolved Lean-lowerable C/C++ type."""

    kind: str  # "bool" | "bv" | "struct" | "void" | "array"
    width: int = 0
    signed: bool = False
    struct_name: str = ""
    elem_width: int = 0

    def lean_type(self) -> str:
        if self.kind == "bool":
            return "Bool"
        if self.kind == "bv":
            return f"BitVec {self.width}"
        if self.kind == "struct":
            return _lean_struct_name(self.struct_name)
        if self.kind == "array":
            return f"Array (BitVec {self.elem_width})"
        return "Unit"

    def lean_default(self) -> str:
        if self.kind == "bool":
            return "false"
        if self.kind == "bv":
            return f"0#{self.width}"
        if self.kind == "struct":
            return "{}"
        if self.kind == "array":
            return "#[]"
        return "()"


_SC_INT_RE = re.compile(r"^(?:(?:struct|class)\s+)?(?:sc_dt::)?sc_(u?)int<\s*(\d+)\s*>$")
_ARRAY_RE = re.compile(r"^(.+?)\s*\[\s*\d+\s*\]$")
_PTR_RE = re.compile(r"^(.+?)\s*\*$")
_BITPUN_32_TYPES = frozenset({"float32_t", "struct float32_t", "union ui32_f32", "ui32_f32"})
_BITPUN_64_TYPES = frozenset({"float64_t", "struct float64_t", "union ui64_f64", "ui64_f64"})

# Global SoftFloat variables handled via explicit parameter/return threading
SF_RM_VAR = "softfloat_roundingMode"
SF_TININESS_VAR = "softfloat_detectTininess"
SF_FLAGS_VAR = "softfloat_exceptionFlags"
SF_RAISE_FN = "softfloat_raiseFlags"


def _lean_struct_name(c_name: str) -> str:
    clean = re.sub(r"^(?:struct|union)\s+", "", c_name).strip()
    s = sanitize_ident(clean, prefix="S_")
    return s[0].upper() + s[1:] if s and s[0].islower() else s


def _lean_fn_name(c_name: str) -> str:
    return sanitize_ident(c_name, prefix="c_")


def _lean_var_name(c_name: str) -> str:
    return sanitize_ident(c_name, prefix="v_")


def _clean_qual_type(raw: str) -> str:
    s = raw.strip()
    # Strip qualifiers
    s = re.sub(r"\b(?:const|volatile|restrict|static|inline|extern)\b", "", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def parse_clang_type(type_info: Optional[dict]) -> CType:
    """Resolve a Clang JSON AST `type` dict (`desugaredQualType` / `qualType`) into `CType`."""
    if not type_info:
        return CType("void")
    raw_q = _clean_qual_type(type_info.get("qualType", ""))
    raw_d = _clean_qual_type(type_info.get("desugaredQualType", "") or raw_q)

    # Recognize SoftFloat 32/64-bit float/union bit-pun wrappers before struct fallback
    if raw_q in _BITPUN_32_TYPES or raw_d in _BITPUN_32_TYPES:
        return CType("bv", 32, False)
    if raw_q in _BITPUN_64_TYPES or raw_d in _BITPUN_64_TYPES:
        return CType("bv", 64, False)

    # SystemC fixed-width sc_int<W> / sc_uint<W>
    for cand in (raw_q, raw_d):
        m_sc = _SC_INT_RE.match(cand)
        if m_sc:
            is_unsigned = bool(m_sc.group(1))
            return CType("bv", int(m_sc.group(2)), not is_unsigned)

    # Fixed-size array (e.g. `unsigned char[256]`) or read-only pointer parameter (`const uint16_t *`)
    m_arr = _ARRAY_RE.match(raw_d)
    if m_arr:
        elem = parse_clang_type({"qualType": m_arr.group(1)})
        return CType("array", elem_width=elem.width or 8)
    m_ptr = _PTR_RE.match(raw_d)
    if m_ptr:
        elem_raw = m_ptr.group(1).strip()
        if elem_raw != "void":
            elem = parse_clang_type({"qualType": elem_raw})
            return CType("array", elem_width=elem.width or 8)

    if raw_d in ("void",):
        return CType("void")
    if raw_d in ("_Bool", "bool"):
        return CType("bool")
    if raw_d in ("unsigned char", "uint8_t", "uint_least8_t", "uint_fast8_t"):
        return CType("bv", 8, False)
    if raw_d in ("signed char", "char", "int8_t", "int_least8_t", "int_fast8_t"):
        return CType("bv", 8, True)
    if raw_d in ("unsigned short", "short unsigned int", "uint16_t", "uint_least16_t"):
        return CType("bv", 16, False)
    if raw_d in ("short", "signed short", "short int", "int16_t", "int_least16_t"):
        return CType("bv", 16, True)
    if raw_d in ("unsigned int", "unsigned", "uint32_t", "uint_least32_t"):
        return CType("bv", 32, False)
    if raw_d in ("int", "signed int", "signed", "int32_t", "int_least32_t"):
        return CType("bv", 32, True)
    if raw_d in (
        "unsigned long", "long unsigned int", "unsigned long long", "long long unsigned int",
        "uint64_t", "uint_least64_t", "uint_fast16_t", "uint_fast32_t", "uint_fast64_t",
    ):
        return CType("bv", 64, False)
    if raw_d in (
        "long", "signed long", "long int", "long long", "signed long long", "long long int",
        "int64_t", "int_least64_t", "int_fast16_t", "int_fast32_t", "int_fast64_t",
    ):
        return CType("bv", 64, True)
    if raw_d.startswith("enum "):
        return CType("bv", 32, False)
    if raw_d.startswith("struct "):
        sname = raw_d[len("struct ") :].strip()
        if sname in ("float32_t",):
            return CType("bv", 32, False)
        if sname in ("float64_t",):
            return CType("bv", 64, False)
        return CType("struct", struct_name=sname)
    if raw_d.startswith("union "):
        uname = raw_d[len("union ") :].strip()
        if uname == "ui32_f32":
            return CType("bv", 32, False)
        if uname == "ui64_f64":
            return CType("bv", 64, False)
        return CType("struct", struct_name=uname)
    raise ValueError(f"Unsupported C/C++ type in clang AST: qualType={raw_q!r}, desugared={raw_d!r}")


# ---------------------------------------------------------------------------
# Clang JSON AST extraction & multi-file call-graph indexing
# ---------------------------------------------------------------------------


def dump_clang_ast_json(
    source_file: Path,
    *,
    defines: Sequence[str] = (),
    include_dirs: Sequence[Union[str, Path]] = (),
    extra_args: Sequence[str] = (),
    is_cpp: Optional[bool] = None,
) -> dict:
    """Invoke `clang -fsyntax-only -Xclang -ast-dump=json` on `source_file` and return parsed JSON."""
    src = Path(source_file).resolve()
    cpp = is_cpp if is_cpp is not None else (src.suffix.lower() in {".cpp", ".cc", ".cxx", ".hpp"})
    compiler = "clang++" if cpp else "clang"
    cmd: List[str] = [compiler, "-fsyntax-only", "-Xclang", "-ast-dump=json"]
    for d in defines:
        cmd.append(d if d.startswith("-D") else f"-D{d}")
    for inc in include_dirs:
        cmd.extend(["-I", str(Path(inc).resolve())])
    cmd.extend(extra_args)
    cmd.append(str(src))

    res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if res.returncode != 0:
        raise RuntimeError(
            f"`{compiler}` AST dump failed for {src} (rc={res.returncode}):\nSTDERR:\n{res.stderr}"
        )
    return json.loads(res.stdout)


def _walk_ast(node: dict) -> Iterable[dict]:
    yield node
    for child in node.get("inner", ()):
        if isinstance(child, dict):
            yield from _walk_ast(child)


def _find_body(fn_decl: dict) -> Optional[dict]:
    for child in fn_decl.get("inner", ()):
        if child.get("kind") == "CompoundStmt":
            return child
    return None


def _get_fn_params(fn_decl: dict) -> List[Tuple[str, CType]]:
    params: List[Tuple[str, CType]] = []
    for child in fn_decl.get("inner", ()):
        if child.get("kind") == "ParmVarDecl":
            params.append((child.get("name", f"arg{len(params)}"), parse_clang_type(child.get("type"))))
    return params


def _get_fn_return_type(fn_decl: dict) -> CType:
    tinfo = fn_decl.get("type", {})
    qt = tinfo.get("desugaredQualType") or tinfo.get("qualType", "")
    # Function type looks like `struct float32_t (uint_fast32_t, uint_fast32_t)`
    ret_str = qt.split("(", 1)[0].strip()
    return parse_clang_type({"qualType": ret_str, "desugaredQualType": ret_str})


def _extract_const_array_values(var_decl: dict) -> Optional[Tuple[int, List[int]]]:
    """Extract constant integer array initializer values (e.g. `softfloat_countLeadingZeros8[256]`)."""
    try:
        ctype = parse_clang_type(var_decl.get("type"))
    except ValueError:
        return None
    if ctype.kind != "array":
        return None
    for child in var_decl.get("inner", ()):
        if child.get("kind") == "InitListExpr":
            vals: List[int] = []
            for item in child.get("inner", ()):
                val = _eval_const_int(item)
                if val is None:
                    return None
                vals.append(val)
            return ctype.elem_width, vals
    return None


def _eval_const_int(node: dict) -> Optional[int]:
    kind = node.get("kind")
    if kind == "IntegerLiteral":
        return int(node["value"], 0)
    if kind == "ImplicitCastExpr" or kind == "CStyleCastExpr" or kind == "ParenExpr":
        inner = node.get("inner", ())
        return _eval_const_int(inner[0]) if inner else None
    if kind == "UnaryOperator" and node.get("opcode") == "-":
        inner = node.get("inner", ())
        v = _eval_const_int(inner[0]) if inner else None
        return -v if v is not None else None
    if kind == "ConstantExpr":
        if "value" in node:
            return int(node["value"], 0)
        inner = node.get("inner", ())
        return _eval_const_int(inner[0]) if inner else None
    return None


# ---------------------------------------------------------------------------
# Multi-file C bundle analyzer & Lean 4 code emitter (Decision D8)
# ---------------------------------------------------------------------------


@dataclass
class _BundleIndex:
    functions: Dict[str, dict] = field(default_factory=dict)
    structs: Dict[str, List[Tuple[str, CType]]] = field(default_factory=dict)
    const_arrays: Dict[str, Tuple[int, List[int]]] = field(default_factory=dict)
    enum_values: Dict[str, int] = field(default_factory=dict)
    direct_calls: Dict[str, Set[str]] = field(default_factory=dict)
    uses_rm: Dict[str, bool] = field(default_factory=dict)
    uses_tininess: Dict[str, bool] = field(default_factory=dict)
    mutates_flags: Dict[str, bool] = field(default_factory=dict)


def _index_translation_units(
    sources: Sequence[Path],
    *,
    defines: Sequence[str] = (),
    include_dirs: Sequence[Union[str, Path]] = (),
    extra_args: Sequence[str] = (),
    is_cpp: Optional[bool] = None,
) -> _BundleIndex:
    idx = _BundleIndex()
    for src in sources:
        ast = dump_clang_ast_json(
            src,
            defines=defines,
            include_dirs=include_dirs,
            extra_args=extra_args,
            is_cpp=is_cpp,
        )
        for node in ast.get("inner", ()):
            kind = node.get("kind")
            if kind == "FunctionDecl" and _find_body(node) is not None:
                fname = node.get("name", "")
                if fname and fname not in idx.functions:
                    idx.functions[fname] = node
            elif kind == "CXXRecordDecl":
                cname = node.get("name", "")
                for ch in node.get("inner", ()):
                    if ch.get("kind") == "CXXMethodDecl" and _find_body(ch) is not None:
                        mname = ch.get("name", "")
                        if mname and mname not in idx.functions:
                            idx.functions[mname] = ch
                        if cname and mname:
                            qual = f"{cname}::{mname}"
                            if qual not in idx.functions:
                                idx.functions[qual] = ch
            elif kind == "RecordDecl" and node.get("tagUsed") == "struct":
                sname = node.get("name", "")
                if sname and sname not in ("float32_t", "float64_t") and sname not in idx.structs:
                    fields: List[Tuple[str, CType]] = []
                    for ch in node.get("inner", ()):
                        if ch.get("kind") == "FieldDecl" and ch.get("name"):
                            try:
                                fields.append((ch["name"], parse_clang_type(ch.get("type"))))
                            except ValueError:
                                fields = []
                                break
                    if fields:
                        idx.structs[sname] = fields
            elif kind == "EnumDecl":
                next_val = 0
                for ch in node.get("inner", ()):
                    if ch.get("kind") == "EnumConstantDecl" and ch.get("name"):
                        c_inner = ch.get("inner", ())
                        ev = _eval_const_int(c_inner[0]) if c_inner else None
                        val = ev if ev is not None else next_val
                        idx.enum_values[ch["name"]] = val
                        next_val = val + 1
            elif kind == "VarDecl" and node.get("name"):
                vname = node["name"]
                if vname not in idx.const_arrays:
                    arr = _extract_const_array_values(node)
                    if arr is not None:
                        idx.const_arrays[vname] = arr

    # Scan each indexed function for direct callees and SoftFloat global references
    for fname, fdecl in idx.functions.items():
        callees: Set[str] = set()
        rm = False
        tiny = False
        flags = (fname == SF_RAISE_FN)
        body = _find_body(fdecl)
        if body is not None:
            for n in _walk_ast(body):
                k = n.get("kind")
                if k == "DeclRefExpr":
                    ref = n.get("referencedDecl", {})
                    rname = ref.get("name", "")
                    rkind = ref.get("kind", "")
                    if rkind == "FunctionDecl" and rname in idx.functions:
                        callees.add(rname)
                    elif rname == SF_RM_VAR:
                        rm = True
                    elif rname == SF_TININESS_VAR:
                        tiny = True
                    elif rname == SF_FLAGS_VAR:
                        flags = True
        idx.direct_calls[fname] = callees
        idx.uses_rm[fname] = rm
        idx.uses_tininess[fname] = tiny
        idx.mutates_flags[fname] = flags

    return idx


def _reachable_topo_order(idx: _BundleIndex, entry_fn: str) -> List[str]:
    if entry_fn not in idx.functions:
        raise ValueError(f"Entry function `{entry_fn}` not found in parsed C/C++ translation units.")
    visited: Set[str] = set()
    order: List[str] = []

    def dfs(fn: str) -> None:
        if fn in visited:
            return
        visited.add(fn)
        for callee in sorted(idx.direct_calls.get(fn, ())):
            if callee in idx.functions:
                dfs(callee)
        order.append(fn)

    dfs(entry_fn)

    # Propagate global state requirements bottom-up (callees before callers)
    for fn in order:
        for callee in idx.direct_calls.get(fn, ()):
            if callee in idx.functions:
                idx.uses_rm[fn] = idx.uses_rm[fn] or idx.uses_rm[callee]
                idx.uses_tininess[fn] = idx.uses_tininess[fn] or idx.uses_tininess[callee]
                idx.mutates_flags[fn] = idx.mutates_flags[fn] or idx.mutates_flags[callee]
    return order


def _coerce_expr(expr: str, src: CType, dst: CType) -> str:
    """Emit exact Lean 4 width/signedness/bool coercion from `src` to `dst`."""
    if src.kind == dst.kind and src.width == dst.width:
        return expr
    if dst.kind == "bool":
        if src.kind == "bool":
            return expr
        if src.kind == "bv":
            return f"(({expr}) != 0#{src.width})"
    if dst.kind == "bv":
        if src.kind == "bool":
            return f"(if ({expr}) then 1#{dst.width} else 0#{dst.width})"
        if src.kind == "bv":
            if src.width > dst.width:
                return f"(BitVec.truncate {dst.width} ({expr}))"
            if src.width < dst.width:
                if src.signed:
                    return f"(BitVec.signExtend {dst.width} ({expr}))"
                return f"(BitVec.zeroExtend {dst.width} ({expr}))"
            return expr
    return expr


class _FnLowerer:
    """Lower one C function AST into pure functional Lean 4 (explicit state + forward-DAG continuations)."""

    def __init__(self, idx: _BundleIndex, fdecl: dict) -> None:
        self.idx = idx
        self.fdecl = fdecl
        self.fname = fdecl["name"]
        self.params = _get_fn_params(fdecl)
        self.ret_type = _get_fn_return_type(fdecl)
        self.uses_rm = idx.uses_rm[self.fname]
        self.uses_tininess = idx.uses_tininess[self.fname]
        self.mutates_flags = idx.mutates_flags[self.fname]
        self.var_types: Dict[str, CType] = {p: t for p, t in self.params}
        self._cont_counter = 0

        # Pre-collect all local VarDecl types so labels/continuations know every variable type
        body = _find_body(fdecl)
        if body is not None:
            for n in _walk_ast(body):
                if n.get("kind") == "VarDecl" and n.get("name"):
                    self.var_types[n["name"]] = parse_clang_type(n.get("type"))

    def _lean_ret_type(self) -> str:
        if self.mutates_flags:
            if self.ret_type.kind == "void":
                return "BitVec 8"
            return f"({self.ret_type.lean_type()} × BitVec 8)"
        return self.ret_type.lean_type()

    def _fresh_cont(self, prefix: str = "_k") -> str:
        self._cont_counter += 1
        return f"{prefix}_{self._cont_counter}"

    def _expr_type(self, node: dict) -> CType:
        return parse_clang_type(node.get("type"))

    def _lower_expr(self, node: dict, env: Dict[str, str]) -> Tuple[str, CType, Optional[str]]:
        """Lower a C expression. Returns `(lean_expr, ctype, flags_update_expr_or_none)`."""
        kind = node.get("kind")

        if kind in ("ParenExpr", "ExprWithCleanups", "MaterializeTemporaryExpr", "CXXBindTemporaryExpr"):
            return self._lower_expr(node["inner"][0], env)

        if kind == "ImplicitValueInitExpr":
            ct = self._expr_type(node)
            return ct.lean_default(), ct, None

        if kind == "CXXConstructExpr":
            dst_ct = self._expr_type(node)
            inner = [c for c in node.get("inner", ()) if c.get("kind") != "CXXDefaultArgExpr"]
            if not inner:
                return dst_ct.lean_default(), dst_ct, None
            e, src_ct, flg = self._lower_expr(inner[0], env)
            return _coerce_expr(e, src_ct, dst_ct), dst_ct, flg

        if kind == "CXXMemberCallExpr":
            dst_ct = self._expr_type(node)
            callee = node["inner"][0]
            mname = callee.get("name", "")
            if callee.get("kind") == "MemberExpr" and callee.get("inner"):
                obj_e, obj_ct, flg = self._lower_expr(callee["inner"][0], env)
                if mname.startswith("operator ") or mname in ("to_int", "to_uint", "to_int64", "to_uint64"):
                    return _coerce_expr(obj_e, obj_ct, dst_ct), dst_ct, flg
            raise ValueError(f"Unsupported C++ member call `{mname}` in `{self.fname}`")

        if kind == "CXXOperatorCallExpr":
            dst_ct = self._expr_type(node)
            op_node = node["inner"][0]
            op_name = op_node.get("referencedDecl", {}).get("name", "")
            if not op_name and op_node.get("inner"):
                op_name = op_node["inner"][0].get("referencedDecl", {}).get("name", "")
            if op_name.startswith("operator"):
                op_sym = op_name[len("operator") :].strip()
                if op_sym in ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "==", "!=", "<", "<=", ">", ">=") and len(node["inner"]) == 3:
                    synth = {
                        "kind": "BinaryOperator",
                        "opcode": op_sym,
                        "type": node.get("type"),
                        "inner": [node["inner"][1], node["inner"][2]],
                    }
                    return self._lower_expr(synth, env)
            raise ValueError(f"Unsupported C++ operator call `{op_name}` in `{self.fname}`")

        if kind == "ConstantExpr":
            if "inner" in node and node["inner"]:
                return self._lower_expr(node["inner"][0], env)
            ct = self._expr_type(node)
            val = int(node["value"], 0)
            return self._int_lit(val, ct), ct, None

        if kind == "IntegerLiteral":
            ct = self._expr_type(node)
            val = int(node["value"], 0)
            return self._int_lit(val, ct), ct, None

        if kind == "CXXBoolLiteralExpr":
            val = "true" if node.get("value") else "false"
            return val, CType("bool"), None

        if kind == "DeclRefExpr":
            ref = node.get("referencedDecl", {})
            rname = ref.get("name", "")
            rkind = ref.get("kind", "")
            if rkind == "EnumConstantDecl":
                if rname not in self.idx.enum_values:
                    raise ValueError(f"Unresolved EnumConstantDecl `{rname}`")
                ct = self._expr_type(node)
                return self._int_lit(self.idx.enum_values[rname], ct), ct, None
            if rname == SF_RM_VAR:
                return "_rm", CType("bv", 8, False), None
            if rname == SF_TININESS_VAR:
                return "_tininess", CType("bv", 8, False), None
            if rname == SF_FLAGS_VAR:
                return "_flags", CType("bv", 8, False), None
            if rname in self.idx.const_arrays:
                ew, _ = self.idx.const_arrays[rname]
                return _lean_var_name(rname), CType("array", elem_width=ew), None
            ct = self.var_types.get(rname) or self._expr_type(node)
            return env.get(rname, _lean_var_name(rname)), ct, None

        if kind in ("ImplicitCastExpr", "CStyleCastExpr", "CXXStaticCastExpr", "CXXFunctionalCastExpr"):
            cast_kind = node.get("castKind", "")
            inner = node["inner"][0]
            if cast_kind in ("ArrayToPointerDecay", "LValueToRValue", "NoOp", "FunctionToPointerDecay"):
                return self._lower_expr(inner, env)
            dst_ct = self._expr_type(node)
            e, src_ct, flg = self._lower_expr(inner, env)
            return _coerce_expr(e, src_ct, dst_ct), dst_ct, flg

        if kind == "MemberExpr":
            mname = node.get("name", "")
            base_node = node["inner"][0]
            base_e, base_ct, flg = self._lower_expr(base_node, env)
            res_ct = self._expr_type(node)
            # Bit-pun member access on `union ui32_f32` or `float32_t`
            if base_ct.kind == "bv" and res_ct.kind == "bv" and base_ct.width == res_ct.width:
                return base_e, res_ct, flg
            return f"({base_e}).{sanitize_ident(mname, prefix='f_')}", res_ct, flg

        if kind == "ArraySubscriptExpr":
            arr_e, arr_ct, f1 = self._lower_expr(node["inner"][0], env)
            idx_e, _idx_ct, f2 = self._lower_expr(node["inner"][1], env)
            res_ct = self._expr_type(node)
            ew = arr_ct.elem_width or res_ct.width
            return f"(({arr_e}).getD (({idx_e}).toNat) 0#{ew})", res_ct, f2 or f1

        if kind == "UnaryOperator":
            op = node["opcode"]
            dst_ct = self._expr_type(node)
            sub_e, sub_ct, flg = self._lower_expr(node["inner"][0], env)
            if op == "!":
                b_expr = f"(!({sub_e}))" if sub_ct.kind == "bool" else f"(({sub_e}) == 0#{sub_ct.width})"
                return _coerce_expr(b_expr, CType("bool"), dst_ct), dst_ct, flg
            if op == "~":
                return f"(~~~({sub_e}))", dst_ct, flg
            if op == "-":
                return f"(-({sub_e}))", dst_ct, flg
            if op == "+":
                return sub_e, dst_ct, flg
            raise ValueError(f"Unsupported unary operator `{op}` in expression position in `{self.fname}`")

        if kind == "BinaryOperator":
            op = node["opcode"]
            dst_ct = self._expr_type(node)
            lhs_node, rhs_node = node["inner"][0], node["inner"][1]
            le, lct, lf = self._lower_expr(lhs_node, env)
            re_expr, rct, rf = self._lower_expr(rhs_node, env)
            if lf or rf:
                raise ValueError(f"Flag-mutating subexpression inside binary op `{op}` in `{self.fname}`")

            if op in ("&&", "||"):
                lb = _coerce_expr(le, lct, CType("bool"))
                rb = _coerce_expr(re_expr, rct, CType("bool"))
                b_res = f"(({lb}) {op} ({rb}))"
                return _coerce_expr(b_res, CType("bool"), dst_ct), dst_ct, None

            if op in ("==", "!=", "<", "<=", ">", ">="):
                if op in ("==", "!="):
                    b_res = f"(({le}) {op} ({re_expr}))"
                elif lct.signed:
                    if op == "<":
                        b_res = f"(BitVec.slt ({le}) ({re_expr}))"
                    elif op == "<=":
                        b_res = f"(BitVec.sle ({le}) ({re_expr}))"
                    elif op == ">":
                        b_res = f"(BitVec.slt ({re_expr}) ({le}))"
                    else:
                        b_res = f"(BitVec.sle ({re_expr}) ({le}))"
                else:
                    if op == "<":
                        b_res = f"(BitVec.ult ({le}) ({re_expr}))"
                    elif op == "<=":
                        b_res = f"(BitVec.ule ({le}) ({re_expr}))"
                    elif op == ">":
                        b_res = f"(BitVec.ult ({re_expr}) ({le}))"
                    else:
                        b_res = f"(BitVec.ule ({re_expr}) ({le}))"
                return _coerce_expr(b_res, CType("bool"), dst_ct), dst_ct, None

            if op == "<<":
                return f"(BitVec.shiftLeft ({le}) (({re_expr}).toNat))", dst_ct, None
            if op == ">>":
                if lct.signed:
                    return f"(BitVec.sshiftRight ({le}) (({re_expr}).toNat))", dst_ct, None
                return f"(BitVec.ushiftRight ({le}) (({re_expr}).toNat))", dst_ct, None

            if op == "/":
                if dst_ct.signed:
                    return f"(BitVec.sdiv ({le}) ({re_expr}))", dst_ct, None
                return f"(({le}) / ({re_expr}))", dst_ct, None
            if op == "%":
                if dst_ct.signed:
                    return f"(BitVec.srem ({le}) ({re_expr}))", dst_ct, None
                return f"(({le}) % ({re_expr}))", dst_ct, None

            op_map = {"+": "+", "-": "-", "*": "*", "&": "&&&", "|": "|||", "^": "^^^"}
            if op in op_map:
                return f"(({le}) {op_map[op]} ({re_expr}))", dst_ct, None
            raise ValueError(f"Unsupported binary operator `{op}` in `{self.fname}`")

        if kind == "ConditionalOperator":
            dst_ct = self._expr_type(node)
            ce, cct, cf = self._lower_expr(node["inner"][0], env)
            te, tct, tf = self._lower_expr(node["inner"][1], env)
            ee, ect, ef = self._lower_expr(node["inner"][2], env)
            if cf or tf or ef:
                raise ValueError(f"Flag-mutating subexpression inside ternary `?:` in `{self.fname}`")
            cb = _coerce_expr(ce, cct, CType("bool"))
            te = _coerce_expr(te, tct, dst_ct)
            ee = _coerce_expr(ee, ect, dst_ct)
            return f"(if ({cb}) then ({te}) else ({ee}))", dst_ct, None

        if kind == "CallExpr":
            callee_node = node["inner"][0]
            callee_name = self._extract_callee_name(callee_node)
            args_lean: List[str] = []
            for arg_node in node["inner"][1:]:
                ae, _act, af = self._lower_expr(arg_node, env)
                if af:
                    raise ValueError(f"Flag-mutating arg inside call `{callee_name}` in `{self.fname}`")
                args_lean.append(f"({ae})")
            if callee_name == "__builtin_clz" and len(args_lean) == 1:
                res_ct = self._expr_type(node)
                return f"(BitVec.clz {args_lean[0]})", res_ct, None
            if callee_name in ("__builtin_clzl", "__builtin_clzll") and len(args_lean) == 1:
                res_ct = self._expr_type(node)
                return f"(BitVec.truncate {res_ct.width} (BitVec.clz {args_lean[0]}))", res_ct, None
            if callee_name not in self.idx.functions:
                raise ValueError(f"Unsupported external function call `{callee_name}` in `{self.fname}`")
            if self.idx.uses_rm[callee_name]:
                args_lean.append("_rm")
            if self.idx.uses_tininess[callee_name]:
                args_lean.append("_tininess")
            if self.idx.mutates_flags[callee_name]:
                args_lean.append("_flags")
            call_str = f"({_lean_fn_name(callee_name)} {' '.join(args_lean)})" if args_lean else _lean_fn_name(callee_name)
            res_ct = self._expr_type(node)
            if self.idx.mutates_flags[callee_name]:
                return call_str, res_ct, "CALL_TUPLE"
            return call_str, res_ct, None

        raise ValueError(f"Unsupported Clang AST expression `{kind}` in `{self.fname}`")

    def _extract_callee_name(self, node: dict) -> str:
        if node.get("kind") == "ImplicitCastExpr" and node.get("inner"):
            return self._extract_callee_name(node["inner"][0])
        if node.get("kind") == "DeclRefExpr":
            return node.get("referencedDecl", {}).get("name", "")
        raise ValueError(f"Cannot resolve callee in `{self.fname}`: {node.get('kind')}")

    def _int_lit(self, val: int, ct: CType) -> str:
        if ct.kind == "bool":
            return "true" if val != 0 else "false"
        mask = (1 << ct.width) - 1
        return f"BitVec.ofNat {ct.width} {val & mask}"

    # ------------------------------------------------------------------
    # Statement & forward-DAG continuation lowering
    # ------------------------------------------------------------------

    def _mutated_vars_in_stmts(self, stmts: Sequence[dict]) -> Set[str]:
        mut: Set[str] = set()
        for s in stmts:
            for n in _walk_ast(s):
                k = n.get("kind")
                if k in ("BinaryOperator", "CompoundAssignOperator") and n.get("opcode", "").endswith("=") and n.get("opcode") not in ("==", "!=", "<=", ">="):
                    lhs = n["inner"][0]
                    vname = self._lvalue_root_name(lhs)
                    if vname:
                        mut.add(vname)
                elif k == "UnaryOperator" and n.get("opcode") in ("++", "--"):
                    vname = self._lvalue_root_name(n["inner"][0])
                    if vname:
                        mut.add(vname)
                elif k == "CXXOperatorCallExpr":
                    op_node = n["inner"][0]
                    op_name = op_node.get("referencedDecl", {}).get("name", "")
                    if not op_name and op_node.get("inner"):
                        op_name = op_node["inner"][0].get("referencedDecl", {}).get("name", "")
                    if op_name in ("operator=", "operator+=", "operator-=", "operator*=", "operator&=", "operator|=", "operator^="):
                        vname = self._lvalue_root_name(n["inner"][1])
                        if vname:
                            mut.add(vname)
                elif k == "CallExpr":
                    cname = self._extract_callee_name(n["inner"][0])
                    if cname in self.idx.functions and self.idx.mutates_flags[cname]:
                        mut.add(SF_FLAGS_VAR)
        return mut

    def _lvalue_root_name(self, node: dict) -> Optional[str]:
        k = node.get("kind")
        if k == "DeclRefExpr":
            return node.get("referencedDecl", {}).get("name")
        if k == "MemberExpr" and node.get("inner"):
            return self._lvalue_root_name(node["inner"][0])
        if k == "ParenExpr" and node.get("inner"):
            return self._lvalue_root_name(node["inner"][0])
        return None

    def _assign_lvalue(self, lhs_node: dict, rhs_expr: str, rhs_ct: CType, env: Dict[str, str]) -> Tuple[str, str]:
        """Return `(target_var_name, new_value_lean_expr)` for an assignment to `lhs_node`."""
        k = lhs_node.get("kind")
        if k == "DeclRefExpr":
            vname = lhs_node["referencedDecl"]["name"]
            if vname == SF_FLAGS_VAR:
                return SF_FLAGS_VAR, _coerce_expr(rhs_expr, rhs_ct, CType("bv", 8, False))
            dst_ct = self.var_types[vname]
            return vname, _coerce_expr(rhs_expr, rhs_ct, dst_ct)
        if k == "MemberExpr":
            fields: List[str] = []
            node = lhs_node
            while node.get("kind") == "MemberExpr":
                fields.append(sanitize_ident(node.get("name", ""), prefix="f_"))
                node = node["inner"][0]
            fields.reverse()
            base_var = self._lvalue_root_name(node)
            assert base_var is not None
            base_ct = self.var_types[base_var]
            # Bit-pun union (`uA.f = a` or `uZ.ui = uiZ`) -> plain BitVec 32 assignment!
            if base_ct.kind == "bv":
                return base_var, _coerce_expr(rhs_expr, rhs_ct, base_ct)
            cur = env.get(base_var, _lean_var_name(base_var))
            val = f"({rhs_expr})"
            for depth in range(len(fields) - 1, -1, -1):
                prefix = ".".join([cur, *fields[:depth]])
                val = f"{{ {prefix} with {fields[depth]} := {val} }}"
            return base_var, val
        raise ValueError(f"Unsupported assignment target `{k}` in `{self.fname}`")

    def _lower_compound_assign(self, node: dict, env: Dict[str, str]) -> Tuple[str, str]:
        op_full = node["opcode"]
        base_op = op_full[:-1]  # "+", "-", "|", "&", "^", "<<", ">>"
        lhs_node, rhs_node = node["inner"][0], node["inner"][1]
        comp_lhs_ct = parse_clang_type(node.get("computeLHSType"))
        comp_res_ct = parse_clang_type(node.get("computeResultType"))

        le, lct, _ = self._lower_expr(lhs_node, env)
        re_expr, rct, _ = self._lower_expr(rhs_node, env)
        le_prom = _coerce_expr(le, lct, comp_lhs_ct)

        if base_op == "<<":
            res_e = f"(BitVec.shiftLeft ({le_prom}) (({re_expr}).toNat))"
        elif base_op == ">>":
            if comp_lhs_ct.signed:
                res_e = f"(BitVec.sshiftRight ({le_prom}) (({re_expr}).toNat))"
            else:
                res_e = f"(BitVec.ushiftRight ({le_prom}) (({re_expr}).toNat))"
        elif base_op == "/":
            if comp_res_ct.signed:
                res_e = f"(BitVec.sdiv ({le_prom}) ({re_expr}))"
            else:
                res_e = f"(({le_prom}) / ({re_expr}))"
        elif base_op == "%":
            if comp_res_ct.signed:
                res_e = f"(BitVec.srem ({le_prom}) ({re_expr}))"
            else:
                res_e = f"(({le_prom}) % ({re_expr}))"
        else:
            op_map = {"+": "+", "-": "-", "*": "*", "&": "&&&", "|": "|||", "^": "^^^"}
            res_e = f"(({le_prom}) {op_map[base_op]} ({re_expr}))"

        return self._assign_lvalue(lhs_node, res_e, comp_res_ct, env)

    def _lower_stmts(
        self,
        stmts: Sequence[dict],
        env: Dict[str, str],
        label_vars: Dict[str, List[str]],
        indent: str,
        fallthrough: Optional[Callable[[Dict[str, str], str], List[str]]] = None,
        continue_fn: Optional[Callable[[Dict[str, str], str], List[str]]] = None,
    ) -> List[str]:
        """Lower a sequence of statements in CPS / tail-block style."""
        if not stmts:
            if fallthrough is not None:
                return fallthrough(env, indent)
            if self.ret_type.kind == "void":
                return [f"{indent}_flags"] if self.mutates_flags else [f"{indent}()"]
            raise ValueError(f"Non-void function `{self.fname}` fell off end without return")

        stmt = stmts[0]
        rest = stmts[1:]
        kind = stmt.get("kind")

        if kind == "NullStmt":
            return self._lower_stmts(rest, env, label_vars, indent, fallthrough, continue_fn)

        if kind == "ContinueStmt":
            if continue_fn is None:
                raise ValueError(f"`continue` statement outside supported `for` loop in `{self.fname}`")
            return continue_fn(env, indent)

        if kind == "CompoundStmt":
            inner = stmt.get("inner", [])
            return self._lower_stmts(list(inner) + list(rest), env, label_vars, indent, fallthrough, continue_fn)

        if kind == "ExprWithCleanups" and stmt.get("inner"):
            return self._lower_stmts([stmt["inner"][0]] + list(rest), env, label_vars, indent, fallthrough, continue_fn)

        if kind == "CXXOperatorCallExpr":
            op_node = stmt["inner"][0]
            op_name = op_node.get("referencedDecl", {}).get("name", "")
            if not op_name and op_node.get("inner"):
                op_name = op_node["inner"][0].get("referencedDecl", {}).get("name", "")
            if op_name == "operator=" and len(stmt["inner"]) == 3:
                synth = {
                    "kind": "BinaryOperator",
                    "opcode": "=",
                    "type": stmt.get("type"),
                    "inner": [stmt["inner"][1], stmt["inner"][2]],
                }
                return self._lower_stmts([synth] + list(rest), env, label_vars, indent, fallthrough, continue_fn)
            if op_name in ("operator+=", "operator-=", "operator*=", "operator&=", "operator|=", "operator^=") and len(stmt["inner"]) == 3:
                base_op = op_name[len("operator") : -1]
                lhs_n, rhs_n = stmt["inner"][1], stmt["inner"][2]
                synth = {
                    "kind": "BinaryOperator",
                    "opcode": "=",
                    "type": lhs_n.get("type"),
                    "inner": [
                        lhs_n,
                        {"kind": "BinaryOperator", "opcode": base_op, "type": lhs_n.get("type"), "inner": [lhs_n, rhs_n]},
                    ],
                }
                return self._lower_stmts([synth] + list(rest), env, label_vars, indent, fallthrough, continue_fn)

        if kind == "DeclStmt":
            lines: List[str] = []
            new_env = dict(env)
            for decl in stmt.get("inner", ()):
                if decl.get("kind") != "VarDecl":
                    continue
                vname = decl["name"]
                vct = self.var_types[vname]
                lvar = _lean_var_name(vname)
                init_nodes = decl.get("inner", ())
                if init_nodes:
                    ie, ict, flg = self._lower_expr(init_nodes[0], new_env)
                    if flg == "CALL_TUPLE":
                        lines.append(f"{indent}let ({lvar}, _flags) := {ie}")
                    else:
                        lines.append(f"{indent}let {lvar} : {vct.lean_type()} := {_coerce_expr(ie, ict, vct)}")
                else:
                    lines.append(f"{indent}let {lvar} : {vct.lean_type()} := {vct.lean_default()}")
                new_env[vname] = lvar
            lines.extend(self._lower_stmts(rest, new_env, label_vars, indent, fallthrough, continue_fn))
            return lines

        if kind == "ReturnStmt":
            inner = stmt.get("inner", ())
            if not inner:
                return [f"{indent}_flags"] if self.mutates_flags else [f"{indent}()"]
            re_expr, rct, flg = self._lower_expr(inner[0], env)
            if flg == "CALL_TUPLE":
                if self.mutates_flags:
                    return [f"{indent}{re_expr}"]
                return [f"{indent}({re_expr}).1"]
            coerced = _coerce_expr(re_expr, rct, self.ret_type)
            if self.mutates_flags:
                return [f"{indent}({coerced}, _flags)"]
            return [f"{indent}{coerced}"]

        if kind == "GotoStmt":
            target = stmt.get("label") or stmt.get("name") or self._label_id_to_name[stmt["targetLabelDeclId"]]
            args = [
                "_flags" if v == SF_FLAGS_VAR else env.get(v, _lean_var_name(v))
                for v in label_vars[target]
            ]
            arg_str = (" " + " ".join(args)) if args else ""
            return [f"{indent}_lbl_{sanitize_ident(target, prefix='L_')}{arg_str}"]

        if kind == "IfStmt":
            # Clang JSON AST for IfStmt: inner is [cond, then_stmt] or [cond, then_stmt, else_stmt]
            inner = stmt.get("inner", [])
            has_else = bool(stmt.get("hasElse"))
            cond_node = inner[0]
            then_node = inner[1]
            else_node = inner[2] if (has_else and len(inner) >= 3) else None

            ce, cct, cflg = self._lower_expr(cond_node, env)
            if cflg:
                raise ValueError(f"Flag-mutating condition in `if` in `{self.fname}`")
            cond_bool = _coerce_expr(ce, cct, CType("bool"))

            # If there are trailing statements (or a fallthrough), bind them as a local continuation `_k`
            if rest or fallthrough is not None:
                mut_vars = sorted(
                    self._mutated_vars_in_stmts([then_node] + ([else_node] if else_node else []))
                )
                # Keep only variables that exist in scope (or _flags)
                live_mut = [v for v in mut_vars if v == SF_FLAGS_VAR or v in env]
                k_name = self._fresh_cont("_k")
                k_params: List[str] = []
                k_env = dict(env)
                for v in live_mut:
                    if v == SF_FLAGS_VAR:
                        k_params.append("(_flags : BitVec 8)")
                    else:
                        lvar = _lean_var_name(v)
                        k_params.append(f"({lvar} : {self.var_types[v].lean_type()})")
                        k_env[v] = lvar
                k_param_str = (" " + " ".join(k_params)) if k_params else ""
                lines = [f"{indent}let {k_name}{k_param_str} : {self._lean_ret_type() if continue_fn is None else '_'} :="]
                lines.extend(self._lower_stmts(rest, k_env, label_vars, indent + "  ", fallthrough, continue_fn))

                def call_k(branch_env: Dict[str, str], b_indent: str) -> List[str]:
                    k_args = [
                        "_flags" if v == SF_FLAGS_VAR else branch_env.get(v, _lean_var_name(v))
                        for v in live_mut
                    ]
                    astr = (" " + " ".join(k_args)) if k_args else ""
                    return [f"{b_indent}{k_name}{astr}"]

                lines.append(f"{indent}if {cond_bool} then")
                lines.extend(self._lower_stmts([then_node], env, label_vars, indent + "  ", call_k, continue_fn))
                lines.append(f"{indent}else")
                if else_node is not None:
                    lines.extend(self._lower_stmts([else_node], env, label_vars, indent + "  ", call_k, continue_fn))
                else:
                    lines.extend(call_k(env, indent + "  "))
                return lines
            else:
                lines = [f"{indent}if {cond_bool} then"]
                lines.extend(self._lower_stmts([then_node], env, label_vars, indent + "  ", None, continue_fn))
                lines.append(f"{indent}else")
                if else_node is not None:
                    lines.extend(self._lower_stmts([else_node], env, label_vars, indent + "  ", None, continue_fn))
                else:
                    lines.extend(self._lower_stmts([], env, label_vars, indent + "  ", None, continue_fn))
                return lines

        if kind == "BinaryOperator" and stmt.get("opcode") == "=":
            lhs_node, rhs_node = stmt["inner"][0], stmt["inner"][1]
            re_expr, rct, flg = self._lower_expr(rhs_node, env)
            new_env = dict(env)
            lines = []
            if flg == "CALL_TUPLE":
                tmp_v = self._fresh_cont("_call")
                lines.append(f"{indent}let ({tmp_v}, _flags) := {re_expr}")
                target, val_expr = self._assign_lvalue(lhs_node, tmp_v, rct, new_env)
            else:
                target, val_expr = self._assign_lvalue(lhs_node, re_expr, rct, new_env)
            if target == SF_FLAGS_VAR:
                lines.append(f"{indent}let _flags : BitVec 8 := {val_expr}")
            else:
                lvar = _lean_var_name(target)
                lines.append(f"{indent}let {lvar} : {self.var_types[target].lean_type()} := {val_expr}")
                new_env[target] = lvar
            lines.extend(self._lower_stmts(rest, new_env, label_vars, indent, fallthrough, continue_fn))
            return lines

        if kind == "CompoundAssignOperator":
            target, val_expr = self._lower_compound_assign(stmt, env)
            new_env = dict(env)
            if target == SF_FLAGS_VAR:
                line = f"{indent}let _flags : BitVec 8 := {val_expr}"
            else:
                lvar = _lean_var_name(target)
                line = f"{indent}let {lvar} : {self.var_types[target].lean_type()} := {val_expr}"
                new_env[target] = lvar
            return [line] + self._lower_stmts(rest, new_env, label_vars, indent, fallthrough, continue_fn)

        if kind == "UnaryOperator" and stmt.get("opcode") in ("++", "--"):
            op = "+" if stmt["opcode"] == "++" else "-"
            lhs_node = stmt["inner"][0]
            le, lct, _ = self._lower_expr(lhs_node, env)
            val_expr = f"(({le}) {op} 1#{lct.width})"
            target, assigned = self._assign_lvalue(lhs_node, val_expr, lct, env)
            new_env = dict(env)
            if target == SF_FLAGS_VAR:
                line = f"{indent}let _flags : BitVec 8 := {assigned}"
            else:
                lvar = _lean_var_name(target)
                new_env[target] = lvar
                line = f"{indent}let {lvar} : {self.var_types[target].lean_type()} := {assigned}"
            return [line] + self._lower_stmts(rest, new_env, label_vars, indent, fallthrough, continue_fn)

        if kind == "CallExpr":
            ce, _cct, flg = self._lower_expr(stmt, env)
            if flg == "CALL_TUPLE":
                callee_name = self._extract_callee_name(stmt["inner"][0])
                callee_ret = _get_fn_return_type(self.idx.functions[callee_name])
                if callee_ret.kind == "void":
                    line = f"{indent}let _flags : BitVec 8 := {ce}"
                else:
                    line = f"{indent}let (_, _flags) := {ce}"
                return [line] + self._lower_stmts(rest, env, label_vars, indent, fallthrough, continue_fn)
            return self._lower_stmts(rest, env, label_vars, indent, fallthrough, continue_fn)

        if kind == "ForStmt":
            return self._lower_for_stmt(stmt, rest, env, label_vars, indent, fallthrough)

        raise ValueError(f"Unsupported statement `{kind}` in `{self.fname}`")

    def _extract_for_step(self, inc_e: dict, loop_var: str) -> int:
        """Extract positive constant step from a `for` loop increment expression."""
        kind = inc_e.get("kind")
        if kind == "UnaryOperator" and inc_e.get("opcode") == "++":
            if self._lvalue_root_name(inc_e["inner"][0]) == loop_var:
                return 1
        elif kind == "CompoundAssignOperator" and inc_e.get("opcode") == "+=":
            if self._lvalue_root_name(inc_e["inner"][0]) == loop_var:
                step = _eval_const_int(inc_e["inner"][1])
                if step is not None and step > 0:
                    return step
        elif kind == "BinaryOperator" and inc_e.get("opcode") == "=":
            lhs, rhs = inc_e["inner"][0], inc_e["inner"][1]
            if (
                self._lvalue_root_name(lhs) == loop_var
                and rhs.get("kind") == "BinaryOperator"
                and rhs.get("opcode") == "+"
            ):
                r0, r1 = rhs["inner"][0], rhs["inner"][1]
                # Unwrap LValueToRValue cast on loop var
                r0_u = r0["inner"][0] if r0.get("kind") == "ImplicitCastExpr" and r0.get("inner") else r0
                if self._lvalue_root_name(r0_u) == loop_var:
                    step = _eval_const_int(r1)
                    if step is not None and step > 0:
                        return step
        raise ValueError(f"Unsupported `for` loop increment in `{self.fname}` (must be `++` or `+= const > 0`)")

    def _lower_for_stmt(
        self,
        stmt: dict,
        rest: Sequence[dict],
        env: Dict[str, str],
        label_vars: Dict[str, List[str]],
        indent: str,
        fallthrough: Optional[Callable[[Dict[str, str], str], List[str]]],
    ) -> List[str]:
        """Lower bounded `for (int i = lo; i < hi; i += step) { body }` to `List.foldl` (NVDLA CMAC)."""
        inner = stmt.get("inner", [])
        if len(inner) < 5:
            raise ValueError(f"Unsupported `ForStmt` shape in `{self.fname}`")
        init_s, _cond_decl, cond_e, inc_e, body_s = inner[0], inner[1], inner[2], inner[3], inner[4]

        # Extract loop variable and constant bounds `lo .. hi-1`
        if init_s.get("kind") == "DeclStmt":
            vdecl = init_s["inner"][0]
            loop_var = vdecl["name"]
            loop_ct = parse_clang_type(vdecl.get("type"))
            lo = _eval_const_int(vdecl["inner"][0])
        elif init_s.get("kind") == "BinaryOperator" and init_s.get("opcode") == "=":
            loop_var = self._lvalue_root_name(init_s["inner"][0]) or ""
            loop_ct = self.var_types[loop_var]
            lo = _eval_const_int(init_s["inner"][1])
        else:
            raise ValueError(f"Unsupported `for` init in `{self.fname}`")

        if cond_e.get("kind") != "BinaryOperator" or cond_e.get("opcode") != "<":
            raise ValueError(f"Only `<` upper-bounded `for` loops are supported in `{self.fname}`")
        hi = _eval_const_int(cond_e["inner"][1])
        if lo is None or hi is None or hi < lo:
            raise ValueError(f"Non-constant `for` bounds ({lo}, {hi}) in `{self.fname}`")
        step = self._extract_for_step(inc_e, loop_var)
        num_iters = (hi - lo + step - 1) // step if hi > lo else 0

        mut_vars = sorted(v for v in self._mutated_vars_in_stmts([body_s]) if v != loop_var and (v == SF_FLAGS_VAR or v in env))
        if not mut_vars:
            return self._lower_stmts(rest, env, label_vars, indent, fallthrough)

        # Build foldl state tuple over `mut_vars`
        tuple_names = ["_flags" if v == SF_FLAGS_VAR else _lean_var_name(v) for v in mut_vars]
        init_tuple = "(" + ", ".join(tuple_names) + ")" if len(tuple_names) > 1 else tuple_names[0]

        body_env = dict(env)
        l_loop_var = _lean_var_name(loop_var)
        body_env[loop_var] = l_loop_var
        for v in mut_vars:
            if v != SF_FLAGS_VAR:
                body_env[v] = _lean_var_name(v)

        def return_state(b_env: Dict[str, str], b_indent: str) -> List[str]:
            vals = ["_flags" if v == SF_FLAGS_VAR else b_env.get(v, _lean_var_name(v)) for v in mut_vars]
            tup = "(" + ", ".join(vals) + ")" if len(vals) > 1 else vals[0]
            return [f"{b_indent}{tup}"]

        if lo < 0:
            step_expr = "Int.ofNat _idx" if step == 1 else f"Int.ofNat (_idx * {step})"
            loop_val_expr = f"BitVec.ofInt {loop_ct.width} ({lo} + {step_expr})"
        else:
            idx_expr = f"({lo} + _idx)" if step == 1 else f"({lo} + _idx * {step})"
            loop_val_expr = f"BitVec.ofNat {loop_ct.width} {idx_expr}"
        lines = [
            f"{indent}let {init_tuple} := (List.range {num_iters}).foldl (fun {init_tuple} _idx =>",
            f"{indent}  let {l_loop_var} : {loop_ct.lean_type()} := {loop_val_expr}",
        ]
        lines.extend(self._lower_stmts([body_s], body_env, label_vars, indent + "  ", return_state, return_state))
        lines.append(f"{indent}) {init_tuple}")

        new_env = dict(env)
        for v in mut_vars:
            if v != SF_FLAGS_VAR:
                new_env[v] = _lean_var_name(v)
        lines.extend(self._lower_stmts(rest, new_env, label_vars, indent, fallthrough))
        return lines

    def emit(self) -> str:
        """Emit the complete pure Lean 4 `def` for this C function."""
        body = _find_body(self.fdecl)
        assert body is not None
        top_stmts = list(body.get("inner", ()))

        # Split top-level statements into `(entry_stmts, [(label_name, stmts), ...])`
        # Also hoist nested labels inside single-branch `if (cond) { label: ... }`
        # (e.g. `completeCancellation:` in SoftFloat `s_mulAddF32.c`).
        self._label_id_to_name: Dict[str, str] = {}
        segments: List[Tuple[Optional[str], List[dict]]] = [(None, [])]
        synth_skip_counter = [0]

        def _unwrap_single_label(node: dict) -> Optional[dict]:
            if node.get("kind") == "LabelStmt":
                return node
            if node.get("kind") == "CompoundStmt":
                inner = node.get("inner", [])
                if inner and inner[0].get("kind") == "LabelStmt":
                    return node
            return None

        def _flatten_labels(st_list: Sequence[dict]) -> None:
            for s in st_list:
                if s.get("kind") == "LabelStmt":
                    lname = s["name"]
                    if "declId" in s:
                        self._label_id_to_name[s["declId"]] = lname
                    segments.append((lname, []))
                    inner = s.get("inner", [])
                    if inner:
                        _flatten_labels(inner)
                elif (
                    s.get("kind") == "IfStmt"
                    and not s.get("hasElse")
                    and len(s.get("inner", [])) >= 2
                    and _unwrap_single_label(s["inner"][1]) is not None
                ):
                    # Rewrite `if (cond) { L: body }` -> `if (!cond) goto _skip; L: body; _skip:`
                    synth_skip_counter[0] += 1
                    skip_lbl = f"_skip_if_{synth_skip_counter[0]}"
                    cond_node = s["inner"][0]
                    neg_cond = {
                        "kind": "UnaryOperator",
                        "opcode": "!",
                        "type": {"qualType": "int", "desugaredQualType": "int"},
                        "inner": [cond_node],
                    }
                    skip_if = {
                        "kind": "IfStmt",
                        "hasElse": False,
                        "inner": [neg_cond, {"kind": "GotoStmt", "label": skip_lbl}],
                    }
                    segments[-1][1].append(skip_if)
                    then_branch = s["inner"][1]
                    if then_branch.get("kind") == "CompoundStmt":
                        _flatten_labels(then_branch.get("inner", []))
                    else:
                        _flatten_labels([then_branch])
                    segments.append((skip_lbl, []))
                else:
                    segments[-1][1].append(s)

        _flatten_labels(top_stmts)

        # All local variables + params (+ _flags if mutated) passed into label continuations
        all_scope_vars = sorted(self.var_types.keys())
        if self.mutates_flags:
            all_scope_vars.append(SF_FLAGS_VAR)
        label_vars: Dict[str, List[str]] = {
            lname: all_scope_vars
            for lname, _ in segments
            if lname is not None
        }

        # Function header
        params_lean: List[str] = [f"({_lean_var_name(p)} : {t.lean_type()})" for p, t in self.params]
        if self.uses_rm:
            params_lean.append("(_rm : BitVec 8)")
        if self.uses_tininess:
            params_lean.append("(_tininess : BitVec 8)")
        if self.mutates_flags:
            params_lean.append("(_flags : BitVec 8)")
        param_str = (" " + " ".join(params_lean)) if params_lean else ""

        lines: List[str] = [
            f"def {_lean_fn_name(self.fname)}{param_str} : {self._lean_ret_type()} :="
        ]

        # Emit label continuations in reverse topological order (strictly forward DAG jumps)
        label_segs = [(ln, st) for ln, st in segments if ln is not None]
        for rev_i in range(len(label_segs) - 1, -1, -1):
            lname, lst = label_segs[rev_i]
            next_lname = label_segs[rev_i + 1][0] if rev_i + 1 < len(label_segs) else None
            l_params: List[str] = []
            l_env: Dict[str, str] = {}
            for v in label_vars[lname]:
                if v == SF_FLAGS_VAR:
                    l_params.append("(_flags : BitVec 8)")
                else:
                    lv = _lean_var_name(v)
                    l_params.append(f"({lv} : {self.var_types[v].lean_type()})")
                    l_env[v] = lv
            lp_str = (" " + " ".join(l_params)) if l_params else ""
            lines.append(f"  let _lbl_{sanitize_ident(lname, prefix='L_')}{lp_str} : {self._lean_ret_type()} :=")

            ft: Optional[Callable[[Dict[str, str], str], List[str]]] = None
            if next_lname is not None:
                def _mk_ft(nxt: str) -> Callable[[Dict[str, str], str], List[str]]:
                    def _ft(f_env: Dict[str, str], f_indent: str) -> List[str]:
                        args = [
                            "_flags" if v == SF_FLAGS_VAR else f_env.get(v, _lean_var_name(v))
                            for v in label_vars[nxt]
                        ]
                        astr = (" " + " ".join(args)) if args else ""
                        return [f"{f_indent}_lbl_{sanitize_ident(nxt, prefix='L_')}{astr}"]
                    return _ft
                ft = _mk_ft(next_lname)

            lines.extend(self._lower_stmts(lst, l_env, label_vars, "    ", ft))

        # Emit entry segment: pre-bind non-param locals to defaults when labels exist so
        # forward `goto` jumping over a later `DeclStmt` still has every continuation arg in scope.
        entry_stmts = segments[0][1]
        param_names = {p for p, _ in self.params}
        entry_env = {p: _lean_var_name(p) for p, _ in self.params}
        if label_segs:
            for v in sorted(self.var_types.keys()):
                if v not in param_names:
                    lv = _lean_var_name(v)
                    vct = self.var_types[v]
                    lines.append(f"  let {lv} : {vct.lean_type()} := {vct.lean_default()}")
                    entry_env[v] = lv
        entry_ft: Optional[Callable[[Dict[str, str], str], List[str]]] = None
        if label_segs:
            first_lbl = label_segs[0][0]
            def _entry_ft(f_env: Dict[str, str], f_indent: str) -> List[str]:
                args = [
                    "_flags" if v == SF_FLAGS_VAR else f_env.get(v, _lean_var_name(v))
                    for v in label_vars[first_lbl]
                ]
                astr = (" " + " ".join(args)) if args else ""
                return [f"{f_indent}_lbl_{sanitize_ident(first_lbl, prefix='L_')}{astr}"]
            entry_ft = _entry_ft

        lines.extend(self._lower_stmts(entry_stmts, entry_env, label_vars, "  ", entry_ft))
        lines.append("")
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# Public CRefSpec (RefSpec Protocol) & translation entrypoint
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CRefSpec:
    """C/C++ golden reference specification implementing the unified `RefSpec` Protocol (Decision D6/D8)."""

    name: str
    sources: Tuple[Path, ...]
    entry_c_fn: str
    inputs: Tuple[PortSpec, ...]
    outputs: Tuple[PortSpec, ...]
    lean_module: str
    lean_namespace: str
    entry_fn: str = "eval"
    defines: Tuple[str, ...] = ()
    include_dirs: Tuple[Path, ...] = ()
    extra_clang_args: Tuple[str, ...] = ()
    is_cpp: Optional[bool] = None
    tininess_mode: int = 1  # 1 = softfloat_tininess_afterRounding (RISC-V)
    native_evaluator: Optional[Callable[[Dict[str, int]], Dict[str, int]]] = None

    def translate_to_lean(self, out_lean: Optional[Path] = None) -> str:
        return translate_c_ref_to_lean(self, out_lean=out_lean)

    def eval_native(self, inputs: Dict[str, int]) -> Dict[str, int]:
        if self.native_evaluator is None:
            raise NotImplementedError(f"No native evaluator configured for CRefSpec `{self.name}`")
        return self.native_evaluator(inputs)


def translate_c_ref_to_lean(
    spec: CRefSpec,
    out_lean: Optional[Path] = None,
) -> str:
    """Translate a multi-file C/C++ golden reference bundle into a pure Lean 4 `BitVec` module."""
    idx = _index_translation_units(
        sources=spec.sources,
        defines=spec.defines,
        include_dirs=spec.include_dirs,
        extra_args=spec.extra_clang_args,
        is_cpp=spec.is_cpp,
    )
    order = _reachable_topo_order(idx, spec.entry_c_fn)

    # Collect referenced const arrays and structs across reachable functions
    used_arrays: Set[str] = set()
    used_structs: Set[str] = set()
    for fn in order:
        body = _find_body(idx.functions[fn])
        if body is None:
            continue
        for n in _walk_ast(body):
            if n.get("kind") == "DeclRefExpr":
                rname = n.get("referencedDecl", {}).get("name", "")
                if rname in idx.const_arrays:
                    used_arrays.add(rname)
            tinfo = n.get("type")
            if tinfo:
                try:
                    ct = parse_clang_type(tinfo)
                    if ct.kind == "struct" and ct.struct_name in idx.structs:
                        used_structs.add(ct.struct_name)
                except ValueError:
                    pass

    lines: List[str] = [
        "/-!",
        f"# Auto-translated Lean 4 Golden Reference (C/C++): `{spec.name}`",
        "",
        "Generated by `verification/c_ref_translator.py` via `clang -Xclang -ast-dump=json`.",
        "Pure functional lowering with explicit `(val, flags)` state threading (Decision D8).",
        "-/",
        "",
        "set_option linter.unusedVariables false",
        "",
        f"namespace {spec.lean_namespace}",
        "",
        "structure Input where",
    ]
    for p in spec.inputs:
        lines.append(f"  {sanitize_ident(p.name, prefix='in_')} : BitVec {p.width} := 0#{p.width}")
    lines.append("  deriving Repr, DecidableEq, BEq")
    lines.append("")
    lines.append("structure Output where")
    for p in spec.outputs:
        lines.append(f"  {sanitize_ident(p.name, prefix='out_')} : BitVec {p.width} := 0#{p.width}")
    lines.append("  deriving Repr, DecidableEq, BEq")
    lines.append("")

    # Emit referenced structs
    for sname in sorted(used_structs):
        lines.append(f"structure {_lean_struct_name(sname)} where")
        for fname, fct in idx.structs[sname]:
            lines.append(f"  {sanitize_ident(fname, prefix='f_')} : {fct.lean_type()} := {fct.lean_default()}")
        lines.append("  deriving Repr, DecidableEq, Inhabited")
        lines.append("")

    # Emit referenced const lookup arrays
    for aname in sorted(used_arrays):
        ew, vals = idx.const_arrays[aname]
        elems = ", ".join(f"{v}#{ew}" for v in vals)
        lines.append(f"def {_lean_var_name(aname)} : Array (BitVec {ew}) := #[{elems}]")
        lines.append("")

    # Emit reachable functions in topological order
    for fn in order:
        lowerer = _FnLowerer(idx, idx.functions[fn])
        lines.append(lowerer.emit())

    # Emit top-level `eval : Input -> Output` wrapper
    entry_decl = idx.functions[spec.entry_c_fn]
    entry_params = _get_fn_params(entry_decl)
    entry_uses_rm = idx.uses_rm[spec.entry_c_fn]
    entry_uses_tiny = idx.uses_tininess[spec.entry_c_fn]
    entry_mut_flags = idx.mutates_flags[spec.entry_c_fn]

    lines.append("@[inline]")
    lines.append(f"def {spec.entry_fn} (inp : Input) : Output :=")
    call_args: List[str] = []
    # Map C function parameters to matching Input fields (excluding `rm` which maps to `_rm`)
    in_map = {p.name: p for p in spec.inputs}
    data_inputs = [p for p in spec.inputs if p.name != "rm"]
    for i, (pname, pct) in enumerate(entry_params):
        pspec = in_map.get(pname)
        if pspec is None:
            if i >= len(data_inputs):
                raise ValueError(
                    f"Entry C function `{spec.entry_c_fn}` has {len(entry_params)} parameters "
                    f"but `spec.inputs` only provides {len(data_inputs)} matching data inputs "
                    f"(missing parameter `{pname}` at index {i})."
                )
            pspec = data_inputs[i]
        in_field = f"inp.{sanitize_ident(pspec.name, prefix='in_')}"
        call_args.append(_coerce_expr(in_field, CType("bv", pspec.width, False), pct))
    if entry_uses_rm:
        rm_spec = in_map.get("rm")
        if rm_spec is not None:
            call_args.append(f"(BitVec.zeroExtend 8 inp.{sanitize_ident(rm_spec.name, prefix='in_')})")
        else:
            call_args.append("0#8")
    if entry_uses_tiny:
        call_args.append(f"{spec.tininess_mode}#8")
    if entry_mut_flags:
        call_args.append("0#8")

    call_expr = f"{_lean_fn_name(spec.entry_c_fn)} {' '.join(call_args)}"
    if entry_mut_flags:
        lines.append(f"  let (resVal, flagsVal) := {call_expr}")
        out_assigns: List[str] = []
        for p in spec.outputs:
            fname = sanitize_ident(p.name, prefix="out_")
            if p.name == "fflags":
                out_assigns.append(f"{fname} := BitVec.truncate {p.width} flagsVal")
            else:
                out_assigns.append(f"{fname} := {_coerce_expr('resVal', _get_fn_return_type(entry_decl), CType('bv', p.width, False))}")
        lines.append("  { " + ", ".join(out_assigns) + " }")
    else:
        lines.append(f"  let resVal := {call_expr}")
        out_assigns = []
        for p in spec.outputs:
            fname = sanitize_ident(p.name, prefix="out_")
            if p.name == "fflags":
                out_assigns.append(f"{fname} := 0#{p.width}")
            else:
                out_assigns.append(f"{fname} := {_coerce_expr('resVal', _get_fn_return_type(entry_decl), CType('bv', p.width, False))}")
        lines.append("  { " + ", ".join(out_assigns) + " }")

    lines.extend([
        "",
        f"end {spec.lean_namespace}",
        "",
    ])

    lean_code = "\n".join(lines)
    if out_lean is not None:
        out_lean.parent.mkdir(parents=True, exist_ok=True)
        out_lean.write_text(lean_code, encoding="utf-8")
    return lean_code


@dataclass(frozen=True)
class CRefDifferentialResult:
    """Result of bit-exact Native C/C++ <-> Lean 4 REF differential validation."""

    name: str
    tested_vectors: int
    mismatches: int
    elapsed_s: float
    first_mismatch: Optional[Dict[str, object]] = None

    @property
    def passed(self) -> bool:
        return self.tested_vectors > 0 and self.mismatches == 0


def validate_lean_ref_against_native(
    spec: CRefSpec,
    lean_dir: Path,
    vectors: Sequence[Dict[str, int]],
    native_outputs: Sequence[Dict[str, int]],
    *,
    timeout_s: float = 120.0,
) -> CRefDifferentialResult:
    """Verify bit-exact agreement between native C/C++ oracle outputs and translated Lean REF."""
    if len(vectors) != len(native_outputs):
        raise ValueError(f"Vector count ({len(vectors)}) != native output count ({len(native_outputs)})")

    t0 = time.perf_counter()
    in_fields = [
        f"{sanitize_ident(p.name, prefix='in_')} := BitVec.ofNat {p.width} (parseNat parts[{i}]!)"
        for i, p in enumerate(spec.inputs)
    ]
    out_offset = len(spec.inputs)
    exp_fields = [
        f"{sanitize_ident(p.name, prefix='out_')} := BitVec.ofNat {p.width} (parseNat parts[{out_offset + i}]!)"
        for i, p in enumerate(spec.outputs)
    ]
    got_str = ' ++ " " ++ '.join(
        f"toString got.{sanitize_ident(p.name, prefix='out_')}.toNat" for p in spec.outputs
    )
    exp_str = ' ++ " " ++ '.join(
        f"toString exp.{sanitize_ident(p.name, prefix='out_')}.toNat" for p in spec.outputs
    )

    script_lines = [
        f"import {spec.lean_module}",
        "",
        "def parseNat (s : String) : Nat := s.trimAscii.toString.toNat!",
        "",
        "def main (args : List String) : IO Unit := do",
        "  match args with",
        "  | [inPath, outPath] =>",
        "    let content ← IO.FS.readFile inPath",
        "    let mut idx : Nat := 0",
        "    let mut mismatches : Nat := 0",
        '    let mut firstMsg : String := ""',
        '    for line in content.splitOn "\\n" do',
        "      let trimmed := line.trimAscii.toString",
        "      if trimmed.isEmpty then continue",
        '      let parts := (trimmed.splitOn " ").toArray',
        f"      let inp : {spec.lean_namespace}.Input := {{ {', '.join(in_fields)} }}",
        f"      let exp : {spec.lean_namespace}.Output := {{ {', '.join(exp_fields)} }}",
        f"      let got := {spec.lean_namespace}.{spec.entry_fn} inp",
        "      if got != exp then",
        "        mismatches := mismatches + 1",
        "        if firstMsg.isEmpty then",
        f'          firstMsg := s!"{{idx}}|{{trimmed}}|{{{got_str}}}|{{{exp_str}}}"',
        "      idx := idx + 1",
        '    IO.FS.writeFile outPath s!"{idx}\\n{mismatches}\\n{firstMsg}\\n"',
        '  | _ => throw (IO.userError "Usage: diff_filter <in.txt> <out.txt>")',
        "",
    ]
    script_code = "\n".join(script_lines)

    with tempfile.TemporaryDirectory(prefix=f"theoremv_cref_diff_{spec.name}_") as tmp:
        tmp_dir = Path(tmp)
        in_file = tmp_dir / "vectors.txt"
        out_file = tmp_dir / "result.txt"
        rows = [
            " ".join(
                [str(v[p.name]) for p in spec.inputs] + [str(o[p.name]) for p in spec.outputs]
            )
            for v, o in zip(vectors, native_outputs)
        ]
        in_file.write_text("\n".join(rows) + "\n", encoding="utf-8")

        if len(vectors) >= NATIVE_MODE_THRESHOLD:
            proc = _run_native_diff_filter(
                lean_dir=lean_dir,
                script_code=script_code,
                in_file=in_file,
                out_file=out_file,
                timeout_s=timeout_s,
            )
        else:
            script_file = tmp_dir / "CRefDiff.lean"
            script_file.write_text(script_code, encoding="utf-8")
            proc = subprocess.run(
                ["lake", "env", "lean", "--run", str(script_file), str(in_file), str(out_file)],
                cwd=lean_dir,
                env=lean_env(),
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )

        if proc.returncode != 0:
            raise RuntimeError(
                f"Lean REF differential runner failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
            )

        res_lines = out_file.read_text(encoding="utf-8").splitlines()
        tested = int(res_lines[0]) if len(res_lines) > 0 and res_lines[0].strip() else 0
        mismatches = int(res_lines[1]) if len(res_lines) > 1 and res_lines[1].strip() else 0
        first_raw = res_lines[2].strip() if len(res_lines) > 2 else ""

    first_mm: Optional[Dict[str, object]] = None
    if first_raw:
        parts = first_raw.split("|")
        if len(parts) == 4:
            idx = int(parts[0])
            all_vals = [int(x) for x in parts[1].split()]
            got_vals = [int(x) for x in parts[2].split()]
            exp_vals = [int(x) for x in parts[3].split()]
            first_mm = {
                "vector_index": idx,
                "inputs": {p.name: v for p, v in zip(spec.inputs, all_vals[: len(spec.inputs)])},
                "lean_outputs": {p.name: v for p, v in zip(spec.outputs, got_vals)},
                "native_outputs": {p.name: v for p, v in zip(spec.outputs, exp_vals)},
            }

    return CRefDifferentialResult(
        name=spec.name,
        tested_vectors=tested,
        mismatches=mismatches,
        elapsed_s=round(time.perf_counter() - t0, 3),
        first_mismatch=first_mm,
    )


def make_softfloat_f32_ref_spec(
    op: SoftFloatF32Op,
    *,
    softfloat_dir: Path = SOFTFLOAT_DIR,
) -> CRefSpec:
    """Build a ready-to-translate `CRefSpec` for Berkeley SoftFloat 3e `f32_{add,mul,div,mulAdd}`."""
    src_dir = softfloat_dir / "source"
    riscv_dir = src_dir / "RISCV"
    common = [
        src_dir / "s_roundPackToF32.c",
        src_dir / "s_normRoundPackToF32.c",
        src_dir / "s_normSubnormalF32Sig.c",
        src_dir / "s_countLeadingZeros8.c",
        riscv_dir / "s_propagateNaNF32UI.c",
        riscv_dir / "softfloat_raiseFlags.c",
    ]
    op_table = {
        "add": (
            "f32_add",
            "SoftFloatF32Add",
            [src_dir / "f32_add.c", src_dir / "s_addMagsF32.c", src_dir / "s_subMagsF32.c", *common],
            (PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        ),
        "mul": (
            "f32_mul",
            "SoftFloatF32Mul",
            [src_dir / "f32_mul.c", *common],
            (PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        ),
        "div": (
            "f32_div",
            "SoftFloatF32Div",
            [src_dir / "f32_div.c", src_dir / "s_approxRecip32_1.c", src_dir / "s_approxRecip_1Ks.c", *common],
            (PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        ),
        "fma": (
            "f32_mulAdd",
            "SoftFloatF32MulAdd",
            [src_dir / "f32_mulAdd.c", src_dir / "s_mulAddF32.c", *common],
            (PortSpec("a", 32), PortSpec("b", 32), PortSpec("c", 32), PortSpec("rm", 3)),
        ),
    }
    entry_c_fn, mod_short, sources, inputs = op_table[op]
    mod_name = f"TheoremVPhase3.Ref.{mod_short}"
    return CRefSpec(
        name=f"softfloat_{entry_c_fn}",
        sources=tuple(sources),
        entry_c_fn=entry_c_fn,
        inputs=inputs,
        outputs=(PortSpec("result", 32), PortSpec("fflags", 5)),
        lean_module=mod_name,
        lean_namespace=mod_name,
        defines=("SOFTFLOAT_FAST_INT64", "SOFTFLOAT_ROUND_ODD", "INLINE_LEVEL=5"),
        include_dirs=(
            src_dir / "include",
            riscv_dir,
            softfloat_dir / "build" / "Linux-x86_64-GCC",
        ),
        native_evaluator=lambda inp: eval_softfloat_one(op, inp, softfloat_dir=softfloat_dir),
    )
