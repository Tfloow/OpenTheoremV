"""Python-to-Lean 4 golden reference translator and cocotb validator (Phase 2, M2.1).

Translates a clean, pure subset of Python golden reference functions (annotated
with bit-width types or integer masks) into executable Lean 4 `BitVec` models,
and validates the Python reference directly against RTL via cocotb.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Adds Python + cocotb golden reference models and Python-AST-to-Lean translation
  alongside the paper's C/C++ and Sail paths (planned for Phases 3-4).
"""

from __future__ import annotations

import ast
import inspect
import json
import tempfile
import textwrap
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Protocol, Sequence, Tuple, Union, runtime_checkable

from cocotb_tools.runner import get_runner

from compiler.lean_emitter import sanitize_ident, sanitize_mod_name

REPO_ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class PortSpec:
    """Typed port specification (name and bit-width) for Python/Lean reference models."""

    name: str
    width: int


@runtime_checkable
class RefSpec(Protocol):
    """Unified golden reference specification protocol (Python, C/C++, or Sail; Decision D6)."""

    name: str
    inputs: Tuple[PortSpec, ...]
    outputs: Tuple[PortSpec, ...]
    lean_module: str
    lean_namespace: str
    entry_fn: str

    def translate_to_lean(self, out_lean: Optional[Path] = None) -> str:
        """Emit the executable Lean 4 REF module and optionally write it to `out_lean`."""
        ...

    def eval_native(self, inputs: Dict[str, int]) -> Dict[str, int]:
        """Evaluate the native golden reference (Python or compiled C/C++ oracle) on one input."""
        ...


@dataclass(frozen=True)
class PythonRefSpec:
    """Metadata describing a Python golden reference function for a hardware transaction."""

    name: str
    func: Callable[..., Dict[str, int]]
    inputs: Tuple[PortSpec, ...]
    outputs: Tuple[PortSpec, ...]
    lean_module: str
    lean_namespace: str
    entry_fn: str = "eval"

    def translate_to_lean(self, out_lean: Optional[Path] = None) -> str:
        return translate_python_ref_to_lean(self, out_lean=out_lean)

    def eval_native(self, inputs: Dict[str, int]) -> Dict[str, int]:
        return self.func(**inputs)


@dataclass
class RefValidationResult:
    """Result of validating a Python golden reference against RTL via cocotb."""

    top: str
    simulator: str
    transactions_tested: int
    mismatches: int
    first_mismatch: Optional[dict]
    elapsed_s: float


class _PyToLeanExprEmitter(ast.NodeVisitor):
    """Lower a pure Python AST expression over `BitVec` / `Nat` values into Lean 4."""

    def __init__(self, width_env: Dict[str, int]) -> None:
        self.width_env = width_env

    def emit(self, node: ast.AST) -> str:
        if isinstance(node, ast.Name):
            return sanitize_ident(node.id, prefix="v_")
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            return str(node.value)
        if isinstance(node, ast.Constant) and isinstance(node.value, bool):
            return "true" if node.value else "false"
        if isinstance(node, ast.UnaryOp):
            operand = self.emit(node.operand)
            if isinstance(node.op, ast.Not):
                return f"(!({operand}))"
            if isinstance(node.op, (ast.Invert, ast.USub)):
                raise ValueError(
                    f"Unsupported unary operator {type(node.op).__name__} on unbounded Python int; "
                    "cannot lower safely to Lean Nat"
                )
            raise ValueError(f"Unsupported unary operator: {type(node.op).__name__}")
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Sub):
                raise ValueError(
                    "Unsupported binary operator Sub on unbounded Python int; "
                    "Lean Nat subtraction saturates at 0 (use explicit BitVec/Int lowering)"
                )
            left = self.emit(node.left)
            right = self.emit(node.right)
            op_map = {
                ast.Add: "+",
                ast.Mult: "*",
                ast.FloorDiv: "/",
                ast.Mod: "%",
                ast.BitAnd: "&&&",
                ast.BitOr: "|||",
                ast.BitXor: "^^^",
                ast.LShift: "<<<",
                ast.RShift: ">>>",
            }
            for op_cls, sym in op_map.items():
                if isinstance(node.op, op_cls):
                    return f"(({left}) {sym} ({right}))"
            raise ValueError(f"Unsupported binary operator: {type(node.op).__name__}")
        if isinstance(node, ast.Compare):
            if len(node.ops) != 1 or len(node.comparators) != 1:
                raise ValueError("Chained comparisons are not supported in Python-to-Lean REF translator")
            left = self.emit(node.left)
            right = self.emit(node.comparators[0])
            cmp_map = {
                ast.Eq: "==",
                ast.NotEq: "!=",
                ast.Lt: "<",
                ast.LtE: "<=",
                ast.Gt: ">",
                ast.GtE: ">=",
            }
            for cmp_cls, sym in cmp_map.items():
                if isinstance(node.ops[0], cmp_cls):
                    return f"(({left}) {sym} ({right}))"
            raise ValueError(f"Unsupported comparison operator: {type(node.ops[0]).__name__}")
        if isinstance(node, ast.BoolOp):
            vals = [self.emit(v) for v in node.values]
            sym = " && " if isinstance(node.op, ast.And) else " || "
            return "(" + sym.join(vals) + ")"
        if isinstance(node, ast.IfExp):
            cond = self.emit(node.test)
            body = self.emit(node.body)
            orelse = self.emit(node.orelse)
            return f"(if {cond} then {body} else {orelse})"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            fname = node.func.id
            args = [self.emit(a) for a in node.args]
            if fname == "mask" and len(args) == 2:
                # mask(x, w) -> x % (2 ^ w)
                return f"(({args[0]}) % (1 <<< ({args[1]})))"
            if fname == "bit" and len(args) == 2:
                return f"((({args[0]}) >>> ({args[1]})) &&& 1)"
            raise ValueError(f"Unsupported call in Python REF: {fname}")
        raise ValueError(f"Unsupported Python AST expression node: {type(node).__name__}")


def _emit_stmt_block(
    stmts: Sequence[ast.stmt],
    emitter: _PyToLeanExprEmitter,
    outputs: Sequence[PortSpec],
    indent: str = "  ",
) -> List[str]:
    """Emit a sequence of pure Python statements as Lean `let` bindings ending in `Output`."""
    lines: List[str] = []
    out_map = {p.name: p.width for p in outputs}

    for stmt in stmts:
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str):
            # Skip docstring
            continue
        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                raise ValueError("Only simple variable assignments `x = expr` are supported in Python REF")
            var = sanitize_ident(stmt.targets[0].id, prefix="v_")
            rhs = emitter.emit(stmt.value)
            lines.append(f"{indent}let {var} : Nat := {rhs}")
        elif isinstance(stmt, ast.Return):
            if not isinstance(stmt.value, ast.Dict):
                raise ValueError("Python REF function must return a dict literal mapping output port names to ints")
            entries: Dict[str, str] = {}
            for k, v in zip(stmt.value.keys, stmt.value.values):
                if not (isinstance(k, ast.Constant) and isinstance(k.value, str)):
                    raise ValueError("Return dict keys must be string literals matching output port names")
                entries[k.value] = emitter.emit(v)
            missing = [p.name for p in outputs if p.name not in entries]
            if missing:
                raise ValueError(f"Python REF return dict missing declared output ports: {missing}")
            fields = [
                f"{sanitize_ident(p.name, prefix='out_')} := BitVec.ofNat {p.width} ({entries[p.name]})"
                for p in outputs
            ]
            lines.append(f"{indent}{{ " + ", ".join(fields) + " }")
        elif isinstance(stmt, ast.If):
            if not stmt.orelse:
                raise ValueError("`if` statement in Python REF must have an `else` branch")
            if not (stmt.body and isinstance(stmt.body[-1], ast.Return)) or not isinstance(stmt.orelse[-1], ast.Return):
                raise ValueError(
                    "`if`/`else` branches in Python REF must each end with `return` "
                    "(use conditional expressions `a if cond else b` for local assignments)"
                )
            cond = emitter.emit(stmt.test)
            lines.append(f"{indent}if {cond} then")
            lines.extend(_emit_stmt_block(stmt.body, emitter, outputs, indent + "  "))
            lines.append(f"{indent}else")
            lines.extend(_emit_stmt_block(stmt.orelse, emitter, outputs, indent + "  "))
        else:
            raise ValueError(f"Unsupported statement in Python REF: {type(stmt).__name__}")
    return lines


def translate_python_ref_to_lean(
    spec: PythonRefSpec,
    out_lean: Optional[Path] = None,
) -> str:
    """Translate a pure Python golden reference function into an executable Lean 4 module.

    The generated Lean module defines `Input`, `Output`, and `eval : Input -> Output`
    inside `spec.lean_namespace`, using exact `BitVec` widths matching `spec.inputs`
    and `spec.outputs`.
    """
    src = textwrap.dedent(inspect.getsource(spec.func))
    tree = ast.parse(src)
    fn_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if len(fn_defs) != 1:
        raise ValueError(f"Expected exactly one function definition in {spec.func.__name__}")
    fn = fn_defs[0]

    arg_names = [a.arg for a in fn.args.args]
    declared_inputs = [p.name for p in spec.inputs]
    if arg_names != declared_inputs:
        raise ValueError(
            f"Python REF '{spec.name}' parameter names {arg_names} do not match declared inputs {declared_inputs}"
        )

    width_env = {p.name: p.width for p in spec.inputs}
    emitter = _PyToLeanExprEmitter(width_env)

    lines: List[str] = [
        "/-!",
        f"# Auto-translated Lean 4 Golden Reference: `{spec.name}`",
        "",
        "Generated by `verification/ref_translator.py` from Python golden reference.",
        "Divergence from `paper.pdf` (tracked in `AGENTS.md`): Python-AST-to-Lean REF path.",
        "-/",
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
    lines.append(f"@[inline, simp]")
    lines.append(f"def {spec.entry_fn} (inp : Input) : Output :=")
    for p in spec.inputs:
        lname = sanitize_ident(p.name, prefix="v_")
        fname = sanitize_ident(p.name, prefix="in_")
        lines.append(f"  let {lname} : Nat := inp.{fname}.toNat")
    lines.extend(_emit_stmt_block(fn.body, emitter, spec.outputs, indent="  "))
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


def simulate_rtl_vectors(
    rtl_files: Iterable[Union[str, Path]],
    top: str,
    input_ports: Sequence[str],
    output_ports: Sequence[str],
    clock_port: Optional[str],
    vectors: Sequence[Sequence[int]],
    warmup_cycles: int = 0,
) -> Tuple[str, List[List[int]], float]:
    """Run unmodified RTL through cocotb + Verilator (Verilog/SV) or GHDL (VHDL).

    Returns `(simulator_name, output_rows, elapsed_s)`.
    """
    files = [Path(f).resolve() for f in rtl_files]
    is_vhdl = any(f.suffix.lower() in {".vhd", ".vhdl"} for f in files)
    sim_name = "ghdl" if is_vhdl else "verilator"

    with tempfile.TemporaryDirectory(prefix=f"theoremv_sim_{top}_") as tmp:
        tmp_dir = Path(tmp)
        sim_spec = tmp_dir / "sim_spec.json"
        sim_out = tmp_dir / "sim_out.json"
        sim_spec.write_text(
            json.dumps({
                "input_ports": list(input_ports),
                "output_ports": list(output_ports),
                "clock_port": clock_port,
                "warmup_cycles": warmup_cycles,
                "vectors": [list(v) for v in vectors],
            }),
            encoding="utf-8",
        )

        runner = get_runner(sim_name)
        build_dir = tmp_dir / f"sim_build_{sim_name}"
        t0 = time.perf_counter()
        if is_vhdl:
            runner.build(
                sources=files,
                hdl_toplevel=top,
                build_dir=build_dir,
                build_args=["--std=08"],
                always=True,
            )
            runner.test(
                hdl_toplevel=top,
                test_module="verification.cocotb_runner",
                build_dir=build_dir,
                test_args=["--std=08"],
                extra_env={
                    "THEOREMV_SIM_SPEC": str(sim_spec),
                    "THEOREMV_SIM_OUT": str(sim_out),
                    "PYTHONPATH": str(REPO_ROOT),
                },
            )
        else:
            runner.build(
                sources=files,
                hdl_toplevel=top,
                build_dir=build_dir,
                build_args=["--Wno-fatal", "--build-jobs", "8"],
                always=True,
            )
            runner.test(
                hdl_toplevel=top,
                test_module="verification.cocotb_runner",
                build_dir=build_dir,
                extra_env={
                    "THEOREMV_SIM_SPEC": str(sim_spec),
                    "THEOREMV_SIM_OUT": str(sim_out),
                    "PYTHONPATH": str(REPO_ROOT),
                },
            )
        elapsed_s = time.perf_counter() - t0
        sim_rows: List[List[int]] = json.loads(sim_out.read_text(encoding="utf-8"))

    return sim_name, sim_rows, round(elapsed_s, 3)
