Compiler Pipeline (``compiler/``)
=================================

The ``compiler/`` package implements TheoremV's hierarchy-preserving, word-level
RTL-to-Lean 4 compiler. It elaborates Verilog, SystemVerilog, and VHDL-2008 into Yosys
RTLIL JSON, performs port-level combinational dependency splitting, and emits executable
Lean 4 state machines.

Pipeline Dataflow
-----------------

.. graphviz::
   :caption: Hierarchy-preserving RTL-to-Lean 4 compilation pipeline in compiler/.

   digraph CompilerPipeline {
     rankdir=LR;
     node [shape=box, style="rounded,filled", fillcolor="#eff6ff", color="#2563eb", fontsize=10];
     edge [color="#475569", fontsize=9];

     vhdl [label="VHDL-2008\n(.vhd, .vhdl)", fillcolor="#f8fafc", color="#64748b"];
     vlog [label="Verilog / SV\n(.v, .sv, .vh, .svh)", fillcolor="#f8fafc", color="#64748b"];
     ghdl [label="frontend.py\nsynthesize_vhdl_to_verilog\n(ghdl --synth --out=verilog)"];
     yosys [label="frontend.py\nelaborate_to_yosys_json\n(hierarchy, proc, opt_expr,\nopt_clean, memory_dff)"];
     ir [label="ir.py\nparse_yosys_json\n-> Design / Module / Cell / Port"];
     dep [label="dep_analysis.py\nanalyze_design\n(bottom-up topo sort,\nclock_ports, per-output cones)"];
     reg [label="cell_registry.py\nCOMB_CELL_EMITTERS\nDFF_CELL_EMITTERS", fillcolor="#fef3c7", color="#d97706"];
     emit [label="lean_emitter.py\nemit_design_lean\n(Input, State, Output,\nout_<port>, outputs, step)"];
     lean [label="Lean 4 Module\nTheoremV.Generated.<Top>", fillcolor="#ecfdf5", color="#059669"];

     vhdl -> ghdl -> yosys;
     vlog -> yosys;
     yosys -> ir -> dep -> emit -> lean;
     reg -> ir [style=dashed, label="cell sets"];
     reg -> emit [style=dashed, label="emitters"];
   }

Supported Yosys RTLIL Cells (Live from ``compiler/cell_registry.py``)
---------------------------------------------------------------------

``COMB_CELL_TYPES`` and ``DFF_CELL_TYPES`` are derived directly from ``COMB_CELL_EMITTERS``
and ``DFF_CELL_EMITTERS`` so IR classification and Lean emission cannot drift out of sync.

.. include:: ../_generated/cell_registry.rst

Code Behavior, Edge Cases & Missing Guards
------------------------------------------

The following behaviors and guard gaps are present in the current ``compiler/`` source code:

- **Unquoted Yosys script interpolation** (``compiler/frontend.py``):
  ``elaborate_to_yosys_json`` interpolates ``top``, ``include_dirs``, and file paths directly
  into a semicolon-separated Yosys command string without escaping spaces or metacharacters,
  and calls ``subprocess.run`` without a ``timeout`` argument for both ``ghdl`` and ``yosys``.
- **Ephemeral JSON path when ``out_json=None``** (``compiler/frontend.py``):
  When ``out_json`` is ``None``, ``elaborate_to_yosys_json`` returns ``(data, json_path)``
  after ``tmp_ctx.cleanup()`` has deleted the temporary directory; callers must consume the
  parsed ``data`` dict rather than re-opening ``json_path``.
- **Silent coercion of X/Z/invalid parameters** (``compiler/ir.py``):
  ``parse_param_int`` coerces ``x``/``z`` characters in binary parameter strings to ``0`` and
  returns ``default`` on ``ValueError`` without raising. ``inout`` ports are parsed into
  ``Module.ports`` but ignored by ``input_ports()`` / ``output_ports()`` and not emitted.
- **Single-bit direct clock detection** (``compiler/dep_analysis.py``):
  ``clock_ports`` only classifies 1-bit input ports wired directly to DFF ``CLK``/``C`` pins
  (or propagated from submodule ``clock_ports``); multi-bit clock buses or gated/derived
  clocks are not detected as clocks.
- **Single-phase stepping & undriven nets** (``compiler/cell_registry.py``, ``compiler/lean_emitter.py``):
  Async reset/load DFFs (``$adff``, ``$adffe``, ``$aldff``, ``$_ADFF_*``) and negative-edge
  gate DFFs (``$_DFF_N_``, ``$_DFFE_NP_``, ``$_DFFE_NN_``) are lowered onto the single-phase
  ``step`` transition boundary. ``ModuleEmitter._bits_to_expr`` silently lowers undriven
  integer nets and ``'x'``/``'z'`` constant bits to ``0``. ``$mem_v2`` is not registered in
  ``cell_registry.py`` and raises ``NotImplementedError`` during ``dep_analysis``.
