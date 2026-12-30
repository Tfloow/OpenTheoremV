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

The current ``compiler/`` implementation has five notable behaviors and missing guards.

- **Unquoted Yosys script interpolation.** In ``compiler/frontend.py``, ``elaborate_to_yosys_json`` interpolates ``top``, ``include_dirs``, and file paths into a semicolon-separated Yosys command string without escaping spaces or metacharacters. Both ``ghdl`` and ``yosys`` run without a ``timeout`` argument.
- **Deleted temporary JSON path.** When ``out_json`` is ``None`` in ``compiler/frontend.py``, ``elaborate_to_yosys_json`` returns ``(data, json_path)`` after ``tmp_ctx.cleanup()`` removes the temporary directory. Callers must read the returned ``data`` dict instead of opening ``json_path``.
- **Silent coercion of unknown parameters and ignored ``inout`` ports.** In ``compiler/ir.py``, ``parse_param_int`` replaces ``x`` and ``z`` bits in binary strings with ``0`` and returns ``default`` on ``ValueError``. ``Module`` stores ``inout`` ports in ``ports``, but ``input_ports()``, ``output_ports()``, ``dep_analysis.py``, and ``lean_emitter.py`` ignore them.
- **Single-bit direct clock detection.** ``compiler/dep_analysis.py`` classifies an input port as a clock only when it is 1 bit wide and connects directly to a DFF ``CLK`` or ``C`` pin (or propagates from a submodule clock port). Multi-bit clock buses and gated or derived clocks are not detected.
- **Single-phase stepping and undriven nets.** ``compiler/cell_registry.py`` and ``compiler/lean_emitter.py`` evaluate async reset and load DFFs (``$adff``, ``$adffe``, ``$aldff``, ``$_ADFF_*``) and negative-edge gate DFFs (``$_DFF_N_``, ``$_DFFE_NP_``, ``$_DFFE_NN_``) on the single-phase ``step`` boundary. ``ModuleEmitter._bits_to_expr`` lowers undriven integer nets and ``'x'`` or ``'z'`` constant bits to ``0``. ``$mem_v2`` is absent from ``cell_registry.py`` and raises ``NotImplementedError`` during dependency analysis.
