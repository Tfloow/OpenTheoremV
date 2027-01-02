Compiler pipeline (``compiler/``)
=================================

The ``compiler/`` package compiles Verilog, SystemVerilog, and VHDL-2008 into word-level Lean 4 state machines while preserving module hierarchy. It elaborates RTL into Yosys RTLIL JSON, splits combinational cones per output port, and emits Lean 4 structures and transition functions.

Pipeline dataflow
-----------------

.. graphviz::
   :caption: Hierarchy-preserving RTL-to-Lean 4 compilation pipeline in compiler/.

   digraph CompilerPipeline {
     rankdir=LR;
     node [shape=box, style="filled", fillcolor="#F9F7F2", color="#1C1B19", fontcolor="#1C1B19", fontsize=10, penwidth=1];
     edge [color="#58554E", fontcolor="#58554E", fontsize=9, penwidth=1];

     vhdl [label="VHDL-2008\n(.vhd, .vhdl)", fillcolor="#EAE6DC"];
     vlog [label="Verilog / SV\n(.v, .sv, .vh, .svh)", fillcolor="#EAE6DC"];
     ghdl [label="frontend.py\nsynthesize_vhdl_to_verilog\n(ghdl --synth --out=verilog)"];
     yosys [label="frontend.py\nelaborate_to_yosys_json\n(hierarchy, proc, opt_expr,\nopt_clean, memory_dff)"];
     ir [label="ir.py\nparse_yosys_json\nDesign, Module, Cell, Port"];
     dep [label="dep_analysis.py\nanalyze_design\n(bottom-up topo sort,\nclock_ports, per-output cones)"];
     reg [label="cell_registry.py\nCOMB_CELL_EMITTERS\nDFF_CELL_EMITTERS", fillcolor="#EAE6DC", color="#D94E1F", penwidth=1.5];
     emit [label="lean_emitter.py\nemit_design_lean\n(Input, State, Output,\nout_<port>, outputs, step)"];
     lean [label="Lean 4 module\nTheoremV.Generated.<Top>", fillcolor="#F9F7F2", color="#2E6B4E", penwidth=1.5];

     vhdl -> ghdl -> yosys;
     vlog -> yosys;
     yosys -> ir -> dep -> emit -> lean;
     reg -> ir [style=dashed, label="cell sets", color="#D94E1F", fontcolor="#D94E1F"];
     reg -> emit [style=dashed, label="emitters", color="#D94E1F", fontcolor="#D94E1F"];
   }

Supported Yosys RTLIL cells
---------------------------

``compiler/cell_registry.py`` derives ``COMB_CELL_TYPES`` and ``DFF_CELL_TYPES`` directly from ``COMB_CELL_EMITTERS`` and ``DFF_CELL_EMITTERS``. IR classification and Lean emission share one table and cannot drift apart.

.. include:: ../_generated/cell_registry.rst

Code behavior, edge cases, and missing guards
---------------------------------------------

The current ``compiler/`` implementation and Lean runtime have the following notable behaviors and missing guards.

- **Unquoted Yosys script interpolation.** In ``compiler/frontend.py``, ``elaborate_to_yosys_json`` interpolates ``top``, ``include_dirs``, and file paths into a semicolon-separated Yosys command string without escaping spaces or metacharacters. Both ``ghdl`` and ``yosys`` run without a ``timeout`` argument.
- **Deleted temporary JSON path.** When ``out_json`` is ``None`` in ``compiler/frontend.py``, ``elaborate_to_yosys_json`` returns ``(data, json_path)`` after ``tmp_ctx.cleanup()`` removes the temporary directory. Callers must read the returned ``data`` dict instead of opening ``json_path``.
- **Unconditional ``-sv`` parsing and header inputs.** ``elaborate_to_yosys_json`` in ``compiler/frontend.py`` runs ``read_verilog -sv`` for every non-VHDL file (including plain ``.v``, GHDL-emitted ``*_from_vhdl.v``, ``.vh``, and ``.svh`` headers), enabling SystemVerilog rules on Verilog inputs and treating headers listed in ``rtl_files`` as standalone compilation units.
- **Silent coercion of unknown parameters, top-module fallback, and ignored ``inout`` ports.** In ``compiler/ir.py``, ``parse_param_int`` replaces ``x`` and ``z`` bits in binary strings with ``0`` and returns ``default`` on ``ValueError``. If ``top`` (or ``\top``) is missing from ``raw["modules"]``, ``parse_yosys_json`` falls back to the first module with ``attributes.top == 1`` instead of raising ``KeyError``. ``Module`` stores ``inout`` ports in ``ports``, but ``input_ports()``, ``output_ports()``, ``dep_analysis.py``, and ``lean_emitter.py`` ignore them.
- **Single-bit direct clock detection and zeroed combinational uses.** ``compiler/dep_analysis.py`` classifies an input port as a clock whenever it is 1 bit wide and connects to a DFF ``CLK`` or ``C`` pin (or propagates from a submodule clock port), without checking for non-clock fanout. Multi-bit, gated, and derived clocks are not detected, and any combinational or output read of a misclassified clock port is stripped from ``input_fields``/``net_expr`` and silently lowers to ``0#1``.
- **Single-phase stepping, ignored ``CLK_POLARITY``, and undriven nets.** ``compiler/cell_registry.py`` and ``compiler/lean_emitter.py`` evaluate async reset and load DFFs (``$adff``, ``$adffe``, ``$aldff``, ``$_ADFF_*``), negative-edge gate DFFs (``$_DFF_N_``, ``$_DFFE_NP_``, ``$_DFFE_NN_``), and all word-level DFFs (ignoring ``CLK_POLARITY``) on the single-phase ``step`` boundary. ``ModuleEmitter._bits_to_expr`` lowers undriven integer nets and (implicitly) ``'x'`` or ``'z'`` constant bits to ``0``. ``$mem_v2`` is absent from ``cell_registry.py`` and raises ``NotImplementedError`` during dependency analysis.
- **Priority-encoded ``$pmux`` and 2-state lowering of 4-state cells.** In ``compiler/cell_registry.py``, ``_emit_pmux`` nests ``if`` branches so the highest set select bit silently wins when ``S`` is not one-hot, and it does not check ``len(B) == len(S) * yw``. ``$eqx``/``$nex`` map to ``yosysEq``/``yosysNe`` and ``$shiftx`` maps to ``yosysShift``, dropping 4-state case-equality and X-fill semantics.
- **Port-name collisions, submodule width, and dropped ``include_dirs``.** In ``compiler/lean_emitter.py``, ``input_fields`` and ``output_fields`` are not deduplicated after ``sanitize_ident`` (unlike DFF, submodule, and combinational names), so distinct ports that sanitize identically emit duplicate Lean fields. Submodule output bindings use ``len(out_bits)`` instead of the child's declared ``port.width``, which can skip slicing on partial connections. ``compile_rtl_to_lean`` does not accept or forward ``include_dirs`` to ``elaborate_to_yosys_json``.
- **Missing ``@[simp]`` on parity reductions.** In ``lean/TheoremV/Runtime.lean``, ``yosysReduceXor`` and ``yosysReduceXnor`` are marked ``@[inline]`` without ``simp``, unlike the other primitives in ``TheoremV.RTL``, so ``simp`` and ``bv_decide`` do not automatically unfold them.
- **Stateless submodule omission in package mode and ``flatten -noscopeinfo``.** In ``compiler/lean_emitter.py``, ``emit_design_lean_package`` omits stateless combinational submodules from parent ``State`` structs and ``step`` functions (passing ``{}`` directly) so modules with ``> 256`` combinational instances (such as Fudian ``FMUL``'s 264-compressor ``Multiplier``) do not hit Lean 4's ``LEAN_MAX_CTOR_FIELDS`` (256) limit; single-file ``emit_design_lean`` retains the legacy behavior for Phase 1 snapshot compatibility. In ``compiler/frontend.py``, ``flatten=True`` runs ``flatten -noscopeinfo`` so Yosys does not emit unsupported ``$scopeinfo`` cells.
