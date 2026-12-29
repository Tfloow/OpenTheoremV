QiMeng-TheoremV: Agentic Theorem Proving with
Speculated IRs for Large-Scale RTL Formal
Verification
Chenrui Cao1,2 , Chongxiao Li2 , Yutong Wu2,3 , Hongqin Lyu2,3 , Di Huang2,3 ,
Chuanhao Wang3 , Lei Zhang4 , Chao Wang1 , Tian Zhi2,3 , Rui Zhang2,3 ,
Yiwei Ci5,3 , Qiusong Yang5,3 , Zidong Du2,3 , Qi Guo2,3 , Xing Hu2,3* , Yunji Chen2,6,3
1

arXiv:2611.36857v3 [cs.AR] 14 Dec 2026

2

University of Science and Technology of China, Hefei, China
State Key Lab of Processors, Institute of Computing Technology, Chinese Academy of Sciences, Beijing, China
3
University of Chinese Academy of Sciences, Beijing, China 4 Cambricon Technologies, Beijing, China
5
Institute of Software, Chinese Academy of Sciences, Beijing, China
6
Institute of AI for Industries, Chinese Academy of Sciences, Nanjing, China

Abstract—As LLMs speed up automated Register-Transfer
Level (RTL) code generation, verifying that generated designs
meet their specifications has become a key bottleneck. We
present TheoremV, an agentic framework that uses Lean 4
theorem proving to automatically build complete proofs of endto-end functional equivalence between large-scale RTL designs
and high-level reference models. TheoremV bridges two gaps:
the abstraction gap between cycle-accurate RTL and highlevel reference models, and the representation gap between
RTL and proof languages. For the abstraction gap, TheoremV
introduces Speculated IRs: an LLM agent proposes candidate
intermediate models, quickly filters out bad ones via differential
simulation, and revises them using proof feedback—breaking
an end-to-end proof across abstraction levels into a chain of
equivalence lemmas. For the representation gap, a Yosys-based
RTL-to-Lean compiler keeps industrial frontend coverage while
preserving word-level signals and module hierarchy, and portlevel dependency analysis removes false combinational loops at
module interfaces. Furthermore, when verification uncovers real
RTL bugs, TheoremV leverages proof feedback and agentic
diagnosis to guide automated bug repair and then formally proves
equivalence of the patched design.
On tasks where commercial high-level equivalence checkers
time out and existing automated provers fail, TheoremV proves
end-to-end functional equivalence for silicon-proven floatingpoint and matrix units (XiangShan Fudian and NVDLA CMAC)
against high-level reference models, and verifies both the multicycle PicoRV32 core and the repaired dual-issue out-of-order
RIDECORE processor against the official RISC-V Sail specification. In doing so, TheoremV uncovers a specification-violating
FENCE bug in PicoRV32 as well as ten hardware bugs in
RIDECORE.
Index Terms—formal verification, theorem proving, large language models, proof automation.

I. I NTRODUCTION
Advanced large language models (LLMs) have excelled at
automated register-transfer-level (RTL) code generation for
*Corresponding author: Xing Hu (huxing@ict.ac.cn). First author contact:
caochenrui@mail.ustc.edu.cn.

TABLE I
C OMPARING T HEOREM V WITH RECENT RTL THEOREM PROVING WORK .
CircuitProver [3]

Infini-Verif
[4]

TheoremV
(Ours)

PySlang
Narrow
✗
✓

Chisel
Narrow
✗
✓

Yosys
Large
✓
✓

Abstraction

Manual inv. 4-tier split

Lemma
reuse

CIRCT
Medium
✗
✓
Circuit
semantic
lifting

Benchmarks

XiangShan /
Rocket
Mul/Div

Aspect
Frontend
Syntax cov.
End-to-end equiv.
Automated

Chicala [1] Rtl2lean [2]
Chisel
Narrow
✗
✗

Speculated IRs

6 RTL
Fudian,
63 circuits,
designs XiangShan / MIPS, Ibex,
CMAC,
from
PicoRV32,
Rocket
Spatz
OpenCores Mul/Div
RIDECORE

integrated circuit (IC) design [5]. To apply the large volume of
generated RTL code in industrial scenarios, ensuring its correctness is of critical importance. Even after extensive UVM
testing, rare error cases may still remain uncovered. For example, the Intel Pentium floating-point division bug occurred
in only about one out of nine billion random operand pairs,
thereby escaping simulation-based verification and leading to
a costly recall [6]. Consequently, formal verification—which
guarantees correctness for all legal inputs—has become one
of the ultimate safeguards for hardware verification.
However, formal verification of large-scale hardware designs remains challenging. Model checking and equivalence
checking are widely used formal methods for circuit verification, but both suffer from state-space explosion as system complexity grows. Theorem proving avoids state-space explosion
by employing abstraction, induction, and modular reasoning
to construct proofs of correctness without enumerating every
state; however, it demands substantial human effort and expertise to build formal models, discover invariants, and write
proofs.

Recent progress in LLM-assisted mathematical theorem
proving [7] has inspired experimental efforts to automate
hardware proof generation [2]–[4]. Nevertheless, these efforts
still face two limitations. ❶ Limited verification scope.
Existing work focuses largely on local properties, whereas
practical hardware development requires end-to-end functional
equivalence between RTL and independently developed highlevel reference models. ❷ Limited circuit scale. Existing
methods mainly target standalone modules or small arithmetic
blocks, falling short of complex designs.
Automated theorem proving for large-scale circuits is fundamentally hard due to the huge gap between the Verilog design
under verification (DUV) and the high-level reference model
(REF). This gap severely impedes automatic invariant discovery and causes the state space and proof paths to explode.
We therefore propose TheoremV, a validation framework
for automatically constructing complete, machine-checkable
Lean proofs of end-to-end functional equivalence between
large-scale RTL designs and high-level reference models. As
shown in Table I, TheoremV supports broad Verilog syntax,
establishes end-to-end equivalence against reference models,
and scales to complex circuits by bridging two gaps:
❶ The abstraction gap between RTL and reference
models. RTL implements functionality through parallel datapaths and state transitions across multiple clock cycles, while
reference models are typically implemented at a much higher
level of abstraction. Their intermediate states and execution
steps may differ significantly; therefore, structural decomposition that splits hardware proofs along module boundaries
or execution stages [2], [3] does not resolve the difficulty of
proving equivalence, as shown in Fig. 1(b). Our central insight
is that introducing intermediate models between RTL and its
reference model decomposes an equivalence proof spanning
multiple abstraction levels into smaller proofs between adjacent models. For example, connecting the RTL implementation
of a floating-point FMA unit to the SoftFloat C reference
model [8] can be decomposed into smaller equivalence proofs
through a formal specification of IEEE 754 FMA. To automate
this decomposition, TheoremV introduces an agentic workflow
based on Speculated IRs that automatically proposes, filters,
and revises tentative intermediate reference models to reduce
the proof complexity.
(a) Speculated IR Decomposition

(b) Structural Decomposition

REF (SoftFloat)

REF (SoftFloat)

M behavior branches

M behavior branches

mulAddF32

→

roundPackF32

mulAddF32

→

roundPackF32

Speculated IR · IEEE-754 fma

MUL

FMA-ADD

ROUND

DUV (fma_f32)

❷ The representation gap between RTL and the proof
language. Translating RTL into Lean requires faithfully capturing parallel behavior and cycle-level semantics while preserving module hierarchy to support definition reuse and avoid
the excessive model growth caused by full flattening. TheoremV designs an RTL-to-Lean compiler that integrates closely
with existing EDA flows. Built on Yosys’s RTL frontend and
RTLIL representation [9], the RTL-to-Lean compiler inherits
the frontend’s syntax coverage while preserving word-level
signals and module hierarchy. This allows module instances
to share definitions, avoiding the code growth caused by fully
expanding each instance. Our port-level dependency analysis
resolves false combinational loops at module interfaces, enabling the generation of executable, purely functional Lean
state machines.
TheoremV handles verification tasks substantially larger
than those supported by conventional formal verification tools
and prior automated theorem-proving methods. Beyond oneshot verification and bug reporting, when proof search uncovers a real discrepancy between the DUV and REF, the agent
diagnoses the fault from the failing subgoal, confirms it with a
minimal simulation test, and guides automated RTL repair. By
recompiling the patched RTL and reusing the Speculated IR
chain, the framework closes the loop to formally prove endto-end equivalence of the repaired design, ensuring that fixes
do not introduce new bugs.
Our main contributions are summarized as follows:
• Speculated IR-Driven Proof Decomposition. We introduce an agentic workflow that dynamically proposes, simulation-filters, and revises executable Speculated IRs to decompose multi-level equivalence proofs
into tractable sub-goals without manual theorem libraries.
• Hierarchical RTL-to-Lean Compilation. We build a
Yosys/RTLIL-based compiler that preserves word-level
semantics and module hierarchy while resolving false
combinational loops into purely functional Lean state
machines.
• Industrial Evaluation, Bug Discovery, and Verified Repair. TheoremV proves end-to-end equivalence
for taped-out floating-point and matrix arithmetic units
against high-level reference models, and extends to both
multi-cycle and dual-issue out-of-order RISC-V processors, uncovering a specification-violating FENCE defect
in PicoRV32 [10] as well as ten hardware bugs in
RIDECORE [11], and further automatically repairs the
RIDECORE bugs to formally prove end-to-end equivalence of the patched processor against the ISA specification.
II. R ELATED W ORK

MUL

FMA-ADD

ROUND

DUV (fma_f32)

N behavior branches

N behavior branches

Proof obligations ≈ N + M

Proof obligations ≈ N × M

Fig. 1. Comparison of proof decomposition strategies for fma_f32. (a)
Speculated IR decomposition. (b) Structural decomposition.

a) Hardware Model Checking: Open-source (SymbiYosys [9], riscv-formal [12]) and commercial (JasperGold,
VC Formal) model checkers excel at local properties, while
CIll [13] uses LLMs to synthesize inductive invariants from
IC3/PDR counterexamples for PicoRV32. However, on complex arithmetic datapaths, model checking still suffers from

state-space explosion and often degrades into bounded checks.
In contrast, our work uses algebraic abstraction and induction
in Lean 4 to prove correctness over all inputs and unbounded
cycles.
b) Hardware Semantics in Theorem Provers: Formalizing hardware in proof assistants follows three paths. First,
embedded HDLs like Kami [14] (Coq), Sparkle [15] (Lean 4),
and CktFormalizer [16] require rewriting designs and cannot
verify existing RTL. Second, direct Verilog semantics define
formal execution rules, such as Lutsig [17] via topological
sorting and Choi et al. [18] via least fixed points. Third,
frontend translators target narrow subsets, such as Rtl2lean [2]
(SystemVerilog), CircuitProver [3] and Chicala [1] (Chisel),
and InfiniVerif [4] (CIRCT/MLIR). Unlike custom frontends,
TheoremV builds on Yosys for broad RTL support and emits
clean, executable Lean state machines for fast testing and
proving.
c) Formal Verification of Floating-Point Units and Processors: Verifying floating-point units and processors has long
required heavy manual effort. Classic milestones, including
Harrison’s IA-64 division proof [6], Kaivola et al.’s Pentium 4
multiplier proof [19], and Flocq [20], either checked highlevel algorithms or took months to years of manual work.
For processors, Choi et al. [18] manually proved a pipelined
RISC-V core, while Lee and Kang [21] verified an out-oforder multiprocessor with LLM help yet still needed heavy
guidance. Our framework automates this workflow, verifying
production RTL like XiangShan Fudian and PicoRV32 directly
against SoftFloat and RISC-V Sail [22] models.
d) LLM Theorem Proving and Agentic Hardware Verification: Inspired by closed-loop math provers such as
DSP [23], LEGO-Prover [24], DeepSeek-Prover [25], and
AlphaProof [7], [26], recent tools extend this paradigm to
RTL: Chicala [1] checks Chisel in Stainless with manual
invariants; Rtl2lean [2] splits proofs by modules and fixed
cycles; CircuitProver [3] reuses sub-block lemmas; and InfiniVerif [4] lifts loops to check local contracts. Yet when
linking multi-cycle RTL to external C or ISA golden models,
structural splitting along modules or cycles breaks down.
Instead, our agents build and test executable Speculated IRs
to bridge this gap.
III. M ETHOD
TheoremV verifies a design under verification (DUV, e.g.,
RTL Verilog/SystemVerilog) against a reference model (REF,
e.g., a C implementation or formal ISA specification), optionally assisted by specification documents (Fig. 2). It compiles
both into executable Lean 4 models, inserts Speculated IRs
to decompose verification along semantic abstraction levels,
and dispatches adjacent proofs to subagents. A main agent
coordinates this chain and composes the proofs into an endto-end equivalence theorem or reports a confirmed counterexample, optionally triggering verification-guided RTL repair
and re-verification until the patched design is formally proved
equivalent.

To bridge the abstraction gap between the DUV and REF
(gap ❶), Speculated IRs provide intermediate models (Section III-A) linking circuit behavior to underlying algorithms
and specifications, thereby reducing the semantic distance
covered by each proof. Our agentic workflow (Section III-B)
automatically proposes, filters, and revises these initially unverified IRs and dispatches the resulting subgoals to subagents
in parallel.
To bridge the representation gap between RTL and Lean
(gap ❷), our RTL-to-Lean compiler (Section III-C) ensures
broad Verilog semantic coverage, maps parallel circuit behavior into dependency-ordered pure functions, and preserves
module definitions for reuse across instances. With the translators that convert high-level reference models into Lean,
including C/C++-to-Lean and Sail-to-Lean translators, DUV
and REF are in the same proof environment.
A. Speculated IR
A Speculated IR is an executable intermediate model proposed by the agent to bridge semantic gaps between adjacent levels of abstraction. By inserting intermediate models
between the DUV and REF, the framework decomposes a
monolithic proof spanning wide semantic gaps into a chain
of local equivalence or refinement proofs. Depending on the
verification bottleneck, a Speculated IR may capture either
the entire design or an isolated subfunction, with its scope
and abstraction level guided by the behavior of the DUV and
REF.
An illustrative example of semantic decomposition. Fig. 3
illustrates the semantic gap between two implementations of
floating-point division. In Fig. 3(a), the REF divides the scaled
significand mA64 by mB in a single integer operation before
rounding. In Fig. 3(b), the DUV computes the quotient iteratively over multiple cycles in an SRT core, selecting quotient
digits step by step while maintaining the partial remainder
in carry-save form. Because the REF exposes no intermediate
states matching these cycle-by-cycle updates, direct state-level
equivalence checking fails.
To bridge this gap, we introduce two Speculated IRs in
Fig. 3(c): an algorithmic IR (IRSRT ) that replaces the multicycle SRT core and carry-save representation with an integer
recurrence, and a specification IR (IR754 ) that formalizes exact
IEEE 754 division and rounding semantics. For the normalnumber path under the default RNE rounding mode shown, letting ≡ denote bit-exact output equivalence on identical inputs,
we establish the proof chain DUV ≡ IRSRT ≡ IR754 ≡ REF,
where each intermediate model targets a distinct abstraction
barrier:
(1) State abstraction via IRSRT . While structural decomposition isolates the SRT core, proving its functional correctness requires lifting its low-level hardware encodings into
mathematical values. Specifically, the DUV maintains two
redundant quotient candidates (Q, Q_m1) alongside a carrysave remainder (ws, wc), whereas IRSRT tracks the abstract
partial remainder W and partial quotient q as integers (e.g.,
updating q to 16q + 4d1 + d2 across a full iteration with two

Stage 1 | RTL/REF-to-Lean Compilation
Golden REF

REF-to-Lean Translation

C, C++, Sail

C/C++ translator or direct Sail export

Stage 2 | Parallel Agentic Proving with Speculated IRs
Intermediate models reduce proof complexity by splitting the end-to-end proof into local lemmas.
REF in Lean

≡

DUV in Lean

IR1 model

≡

IR2 model

Algorithmic

Temporal

···

Within each module
RTL DUV
Verilog / SV

Word-level cells
Cell dependencies
Sequential logic

DUV in Lean

BitVec operations
Topological order
Pure-functional FSM

Across modules
Proof scalability
False loops

Propose

Hierarchy preservation
Per-output splitting

Difftest
passed?

Speculated
IRs

Revise IR
Spec docs

Specification

REF in Lean

End-to-end
Lean proof

Pass
Subagentk+1
IRk ≡ REF

Fail

Insert finer-grained IRs

Proof timeout

Revise IR

DUV(x) = REF(x) ̸= IRi (x)

(optional)

≡

Subagent1
DUV ≡ IR1

RTL-to-Lean Compiler
Main
Agent

IRk model

Localize suspected bug
Construct input trace x
DUV(x) ̸= REF(x)

Re-verify

Stage 3 | Verification–Repair Loop

Automatic bug repair

Confirm RTL bug

Simulate original DUV and REF

Fig. 2. Overview of TheoremV. Stage 1. TheoremV translates the RTL design and reference into executable Lean 4 models while preserving the RTL
hierarchy. Stage 2. The main agent proposes a chain of Speculated IRs and screens them through differential testing. Subagents then prove equivalence
between adjacent models in parallel. The main agent uses counterexamples to revise faulty IRs and inserts finer-grained IRs to bridge large abstraction gaps.
It combines the local proofs into an end-to-end proof checked by the Lean kernel. Stage 3. TheoremV confirms bugs by simulating the original design and
reference, patches the RTL, and re-verifies the design.

(a) REF: sequential C
In: a,b : float32

(b) DUV: synchronous RTL

(c) Speculated IRs
Out: z : float32

← unpack(a,b)
2 if mA < mB then
3
eZ ← eZ - 1; mA64 ← uint64(mA)<<31
4 else mA64 ← uint64(mA)<<30
5 mZ ← mA64 ÷ mB
6 if (mZ & 0x3F) == 0 then
7
mZ ← mZ | (mB × mZ ̸= mA64)
8 roundBits ← mZ & 0x7F
9 mZ ← (mZ + 0x40) ≫ 7
10 if roundBits == 0x40 then mZ ← mZ & ˜1
11 return pack(sZ,eZ,mZ)
1 (sZ,eZ,mA,mB)

IRSRT (Algorithmic Recurrence)

∀ a, b < 2

, rm < 5 : DUV(a, b, rm) = REF(a, b, rm)

Out: [31:0] result

IDLE : if in_valid: (sZ,eZ,mA,mB) ← unpack(a,b)

Lift: (ws,wc),(Q,Q_m1) ↦→ (W, q)

1

Step: q ← 16q + 4q1 + q2

2

PRE_1 : ws<=(mA<mB)?mA<<2:mA<<1; wc<=0; state<=ITER

3

init qPrev,Q,Q_m1; cnt <= 6
ITER // 6 full cycles (2 digits) + 1 half
(q1,q2) ← DigitSelect(ws,wc,qPrev,mB)
(ws,wc) <= CSA_Step(ws,wc,mB,qPrev,q1,q2,cnt==0)
(Q,Q_m1) <= OTFC_Step(Q,Q_m1,qPrev,q1,q2,cnt==0)
qPrev<=q2; cnt<=cnt-1; if !cnt: state<=POST_0

Contract: integer (W, q)
quotient/remainder

4
5

exports contract

6

IR754 (Exact Div. & Rounding)

7
8

Exact: rational quotient mA /mB

9

POST_0

Align: scaled significand shifts

10

Round: canonical RNE(mA /mB )

11

rem ← signed(ws+wc); qFinal ← (rem<0)?Q_m1:Q
rnd ← qFinal[0]; stk ← (rem != 0)
up ← rnd & (stk | qFinal[1])
(cout,mant) ← qFinal[23:1] + up
result <= pack(sZ,eZ+cout,mant); state<=IDLE

12

(d) Proved full-design equivalence
32

In: [31:0] a,b; in_valid

13

composes to

14

Notation: Normal-path RNE logic (corner cases/flags omitted). ÷: floor div; ←/<=: comb./clocked update; (ws,wc)/(Q,Q_m1): CSA/quotient registers; mA/mB/mZ include hidden bit.

Fig. 3. Semantic decomposition of FDIV via Speculated IR models: (a) SoftFloat REF; (b) Fudian radix-4 DUV; (c) IRSRT (purple, SRT integer contract)
and IR754 (blue, exact division and IEEE 754 rounding); (d) equivalence of result bits and flags for all binary32 inputs and five legal rounding modes.

radix-4 digits d1 , d2 ). The local proof DUV ≡ IRSRT verifies
that decoding the initial registers recovers (W, q) and that
each ITER cycle preserves this relation under the recurrence
update.
(2) Specification abstraction via IR754 . Having reduced
the multi-cycle SRT core to an integer recurrence, we must
still verify that the surrounding divider datapath and rounding
logic match the REF. Rather than proving equivalence directly
between two distinct algorithms, IR754 acts as a neutral specification anchor defining the target IEEE 754 quotient for any
operand pair and rounding mode. This requires two separate
proofs: showing that significand division and rounding in
IRSRT satisfy IR754 , and proving that the REF’s single-step
integer division and rounding satisfy the same specification.
Composing these three local proofs by transitivity guarantees that the multi-cycle DUV and the REF produce identical
output bits for every input on the illustrated path.
Roles of Speculated IRs. Generalizing from this example,

Speculated IRs bridge semantic gaps across diverse hardware
designs through three complementary forms of abstraction:
State Abstraction. Hardware implementations often rely
on low-level encodings (e.g., redundant number systems
or one-hot states) that obscure arithmetic or logical intent.
An IR can lift bit-level register states to abstract mathematical objects while preserving the original control
structure, as IRSRT does by mapping encoded registers
to (W, q).
• Temporal Abstraction. Microarchitectural optimizations
frequently spread a single architectural operation across
multiple pipeline stages or clock cycles. An IR can compress multi-cycle execution into coarser atomic steps to
align observation boundaries with the REF. For instance,
in the PicoRV32 RISC-V processor, a single-cycle IR
abstracts multi-cycle instruction execution into one step
per instruction, enabling direct state comparison against
the Sail ISA model at instruction boundaries.

•

Specification Abstraction. When the DUV and REF
implement the same high-level behavior through vastly
different algorithms, a specification IR serves as a neutral,
declarative anchor. Rather than proving direct equivalence
between two complex implementations, both sides are
proved to satisfy this common specification, as seen with
IR754 in the divider.
Guided by the DUV, REF, and optional specification documents, the main agent determines which abstractions are
needed and orders them into a progressive refinement chain.
•

B. Parallel Agentic Proving with Speculated IRs
Because LLM-generated Speculated IRs are heuristic proposals rather than guaranteed abstractions, an initial candidate
may contain subtle semantic bugs or leave an abstraction gap
too wide to prove in one step. Attempting formal proof in
Lean directly on flawed models is computationally expensive
and wastes substantial proving budget. To address this, we
make every Speculated IR executable, pairing fast differential
testing with parallel formal proving in an iterative propose–
filter–revise workflow.
Iterative chain construction by the main agent. The
main agent orchestrates the overall proof structure through
an iterative propose–filter–revise loop: (1) Propose. Inspecting
the DUV, REF, and any available specification documents, the
main agent identifies underlying algorithms, data encodings,
and control boundaries, then synthesizes an executable Lean
model for each Speculated IR along with local equivalence
or refinement theorem statements between adjacent models.
(2) Filter. Before invoking expensive proof search, the main
agent runs lightweight differential testing by executing candidate IRs alongside adjacent Lean models on randomized inputs
and comparing outputs at matching observation boundaries
(checking local subfunction IRs against the corresponding
DUV module, or embedding them in a surrounding wrapper
for full-design checks). This rapid check catches observable
semantic errors within seconds, ensuring that costly formal
proving is spent only on empirically consistent candidates.
(3) Revise. The main agent updates the chain using feedback from either differential filtering or subagent proving.
When a testing mismatch or proof counterexample exposes
an inaccurate IR definition or interface, the agent repairs the
model; when a subagent proof times out due to an overly large
semantic leap, the agent subdivides that edge by inserting a
finer-grained intermediate IR. Any revised model must pass
differential filtering again before proof tasks are dispatched.
Parallel proving and counterexample triage by subagents. Once adjacent interfaces pass filtering, the main agent
dispatches each adjacent model pair to an isolated subagent.
Because each edge spans only a single abstraction step,
subagents operate within a compact proof context and execute
in parallel, substantially reducing end-to-end proving latency.
Each subagent returns a kernel-checked Lean proof, a proof
bottleneck report (e.g., timeout), or a concrete counterexample.
When a counterexample is returned, the main agent validates
whether the discrepancy is reproducible on a valid top-level

input trace: (1) IR or interface error: if the DUV and REF
agree while the IR diverges—or if the local counterexample is
unreachable from valid top-level states—the main agent triggers a revision of the IR definition or its interface assumptions
and resumes proving for the affected edges; (2) Confirmed
design bug: if the discrepancy reproduces end-to-end between
the DUV and REF, the framework reports a confirmed DUV–
REF mismatch and either terminates for unmodified-RTL
auditing or invokes our verification-guided RTL repair loop
described below.
End-to-end proof composition. Once all adjacent edges
in the chain are proved, the main agent composes the local
proofs by transitivity into the final end-to-end theorem and
checks the complete proof with the Lean kernel, guaranteeing
formal equivalence or refinement between the DUV and REF.
Verification-guided RTL repair and re-verification.
When verification uncovers a real design bug, TheoremV can
extend the workflow into a closed-loop verify–repair–reprove
cycle. Speculated IR decomposition and hierarchy-preserving
compilation assist bug localization by scoping proof obligations to specific abstraction levels and module boundaries.
Leveraging its semantic understanding of the failing proof
goal, RTL, and REF/IR, the LLM agent identifies the root
cause, constructs a minimal triggering input to confirm the bug
via simulation, and generates a targeted RTL patch. TheoremV
then re-verifies the patched RTL while reusing the Speculated
IRs and unaffected proofs (such as IR ≡ REF), iterating this
repair and proving loop until no further bugs remain and the
composed end-to-end equivalence theorem succeeds for the
repaired design.
C. Hierarchy-Preserving Compilation to Lean Models
To bridge the representation gap between hardware designs
and Lean (gap ❷), TheoremV compiles both the DUV and
REF into executable, hierarchy-preserving Lean 4 state machines in one proof environment. Pure functional execution
enables fast differential filtering before proving, while preserving module hierarchy prevents code bloat and lets agents
isolate subfunction Speculated IRs.
Word-level lowering to executable state machines. Built
on Yosys [9], our RTL-to-Lean compiler elaborates Verilog/SystemVerilog into Yosys’s word-level intermediate representation, RTLIL, reusing mature EDA handling of macros,
generate blocks, and parameters while mapping roughly 40
cell types directly to Lean 4’s fixed-width bit-vector (BitVec)
operations without premature bit-blasting. To model concurrent hardware in a sequential proof language [17], the compiler
translates each module into a deterministic, purely functional
state machine: combinational cells are topologically ordered
into an outputs function, while state updates are isolated
into a cycle-accurate step function. This decoupling exposes
clean inductive structure for proving while enabling fast native
Lean execution for differential filtering.
Hierarchy preservation via port-level dependency splitting. Flattening multi-module designs causes severe code bloat
and obscures modular boundaries, so we preserve module

hierarchy as reusable per-module Lean definitions. However,
invoking a submodule as one monolithic function creates false
combinational loops when a parent feeds one output back to
an independent input, even if internal logic is acyclic. We
eliminate these false loops via per-output dependency splitting
(Figure 4): the compiler identifies which inputs or registers
affect each output port and evaluates each output separately in
the parent, passing only relevant inputs and zeroing unused
ones. This breaks false loops at module boundaries while
preserving hierarchy and executable semantics.

TABLE II
V ERIFICATION CAPABILITIES AND RESOURCE OVERHEAD ACROSS
BENCHMARKS . TO DENOTES TIMEOUT ( EXCEEDING THE RESPECTIVE
WALL - CLOCK LIMITS ); U N S U P . DENOTES UNSUPPORTED .
Rtl2lean

Time

Time

fadd
fmul
fdiv
fma

25s
TO (> 24h)
TO (> 24h)
TO (> 24h)

Lean syntax error
Build TO (> 1h)
Build TO (> 1h)
Build TO (> 1h)

CMAC

TO (> 24h) Unsup. Verilog syntax 10h 01m

PicoRV32
(a) Monolithic Call

(b) True Dependencies

a := x

a := x

let x_out :=
(add.outputs {}).x

b

y

x

0x11

x
add

a := xout

a

+
b

y

Unsup.

Time

TO (> 24h)

Ours

Tokens

Time

Tokens

8h 51m 7.62M 8h 03m 2.39M
8h 34m 6.12M 7h 58m 6.94M
20h 34m 13.04M 10h 46m 12.42M
TO (> 48h)
29h 39m 63.61M
7.25M

TO (> 24h)

6h 48m

9.31M

12h 59m 19.05M

(c) Per-Output Split

add

a

Ours (w/o
Speculated IR)

HEC

Benchmark

b

let y_out :=
(add.outputs
{a:=x_out, b:=b}).y

Fig. 4. Eliminating false combinational loops via per-output evaluation. (a)
Monolithic invocation creates a false a → x cycle; (b) Inside add, x is
constant and y = a + b, with no path from a to x; (c) Per-output evaluation
computes xout first (defaulting unused inputs to 0) and then yout with a = xout .

Reference model translation. For end-to-end proofs in one
environment, TheoremV pairs the RTL compiler with two
REF translation paths: a lightweight C/C++-to-Lean translator
lowering algorithmic reference models (such as Berkeley SoftFloat [8] and NVDLA C++ models [27]) into matching pure
Lean functions, and formal ISA backends such as Sail [22]
exporting RISC-V semantics directly to Lean 4. We thoroughly
validate both our RTL and C/C++ translators against standard
simulators and native executables to ensure faithful translation.
IV. E VALUATION
A. Experimental Setup
a) Benchmark Circuits: We test our system on three
open-source hardware benchmarks covering both datapaths
and control logic: (1) Floating-Point Units: single-precision
arithmetic modules from the XiangShan [28] Fudian FPU,
including fadd, fmul, fdiv, and fma, checked against
Berkeley SoftFloat [8]; (2) Convolution Unit: the 8-bit integer
(int8) CMAC datapath from NVIDIA NVDLA [27], checked
against its official C++ reference model; and (3) Processor
Core: the multi-cycle RISC-V core PicoRV32 [10] executing
the 38-instruction RV32I base ISA, checked against the official
Sail [22] ISA spec.
b) Baselines: We compare TheoremV against three baselines: (1) HEC: the commercial High-Level Equivalence
Checking tool in X-EPIC GalaxFV, which checks C/C++-toVerilog equivalence directly; (2) Rtl2lean [2]: its PySlang
AST-based RTL-to-Lean translator plugged into our proving
pipeline to test frontend representations, since its original
workflow mainly checks properties rather than full equivalence
between the RTL and reference models; and (3) Ours w/o
Speculated IR: an ablation that removes the explicit IR

TABLE III
S CALE OF L EAN MODELS AND PROOFS ACROSS BENCHMARKS .
Benchmark

DUV LoC

REF LoC

Proof LoC

Theorems

fadd
fmul
fdiv
fma
CMAC
PicoRV32

762
1,318
2,233
2,186
35,320
1,240

1,438
1,238
1,337
5,367
561
56,482

1,826
21,782
35,026
170,923
121,175
77,580

74
1,355
1,631
5,605
15,521
2,609

specification from the workflow and asks the agent to prove
equivalence directly between the translated DUV and REF
using the same LLM setup.
c) Environment and Setup: The six benchmark proofs
are built and checked in Lean v4.29.0 with Mathlib on a
Linux server with Intel Xeon Gold 6254 CPUs. Both TheoremV and the LLM baselines run on Claude Code v2.1.319
with DeepSeek-V4.1-Flash-1017, using up to five parallel
subagents. We cap each Lean build at 1 h and set a 24 h timeout
per task for all methods, extending it to 48 h for the complex
fma benchmark.
d) Evaluation Metrics: To measure system efficiency, we
report Time and Tokens. Time is the total time when at least
one agent is actively generating responses or running tools.
Tokens measures the total input and output tokens used by all
agents.
B. Main Results
Tables II and III report verification performance, resource
overheads, and proof scales across all benchmarks. TheoremV
successfully closes all formal proofs from RTL to the golden
reference on every circuit.
a) TheoremV Surpasses HEC in Scalability and Expressiveness: Although HEC verifies the lightweight, linear fadd
datapath in 25 s, it times out after 24 h on all remaining arithmetic benchmarks due to SAT/SMT clause blowup and cannot
encode ISA-to-RTL refinement for PicoRV32. In contrast,
TheoremV avoids circuit unrolling by combining algebraic
abstraction and inductive reasoning in Lean 4, closing endto-end proofs for fmul, fdiv, fma, and CMAC in 6h 48m to
29h 39m across all inputs. Furthermore, Lean 4’s expressive
logic naturally captures cycle-to-instruction refinement relations, enabling TheoremV to check PicoRV32 across the 38instruction RV32I base set against Sail in 12h 59m and uncover
a real FENCE bug (Section IV-C).

b) Hierarchy-Preserving, Executable Compilation Is
Necessary for Full Proofs: Under the same agent setup,
Rtl2lean fails to finish whole-design equivalence proofs due
to three frontend limits. First, its direct AST translator covers
a narrower SystemVerilog subset, failing to import fadd and
CMAC. Second, it flattens the whole design globally, causing
Lean builds to exceed the 1 h cap. Third, on PicoRV32, its
Lean model repeatedly unfolds combinational logic, which
blocks proof convergence. These results show that hierarchypreserving, executable RTL-to-Lean compilation with broad
syntax coverage is necessary for finishing full proofs.
c) Speculated IRs Scale and Speed Up Proving: Speculated IRs cut runtime by up to 47.6% on arithmetic units and
enable full proofs for fma and PicoRV32. Without these
speculatively generated intermediate models, agents must link
raw DUV and REF code directly with ad-hoc lemmas, which
slows down proofs and limits scale. On math units, Speculated
IRs split big proofs into smaller parallel goals, letting the
complex fma unit finish within the 48 h limit. On PicoRV32,
proving multi-cycle RTL directly against single-step Sail specs
often stalls and times out; adding a single-cycle IR folds
multi-cycle steps into clean instruction bounds, resolving this
gap. While Speculated IRs raise token usage by 13.5% on
fmul, this reflects a clear trade-off. Without IRs, the baseline
compares both models directly using long-timeout SAT calls
like bv_decide, keeping code short but prone to timeouts.
With IRs, agents separate both sides and prove each against a
pure math spec via small lemmas and short SAT calls, growing
proof code by 4.4×. Writing these explicit proofs uses slightly
more output tokens, yet it prevents solver stalls and speeds up
overall runtime.
d) Hierarchy Preservation Enables Lemma Reuse and
Cuts Proof Overhead: To evaluate hierarchy preservation,
we flattened the fmul RTL before Lean translation under
identical settings. While it still compiles, proof time increases
from 7h 58m to 13h 20m. Preserving hierarchy keeps clear
boundaries around compressor submodules so the agent can
split and reuse local lemmas, whereas flattening merges all
internal logic into a single large scope, increasing both proof
search and compilation overhead.
e) TheoremV Scales Formal Proofs Far Beyond Manual
Effort: Table III shows sharp size asymmetries between DUV
and REF (35,320 vs. 561 LoC on CMAC, and 1,240 vs. 56,482
LoC on PicoRV32), which reflect wide semantic differences
between the two implementations and therefore make direct
alignment difficult. Yet TheoremV still automatically builds
1,826 to 170,923 LoC of Lean proofs (5,605 theorems on
fma) and up to 15,521 theorems (CMAC), far beyond practical
manual effort.
C. Case Study
a) Uncovering a Real Spec-Violating Hardware Bug in
PicoRV32: The RISC-V specification requires processors to
ignore the reserved rs1 and rd fields in the FENCE instruction. However, during proof search, PicoRV32 failed
the subgoal ensuring that the register file stays unchanged

when executing FENCE. We built and verified the following
counterexample sequence:
addi x1, x0, 5; fence (rd=1);

Ignores rd

Sail
addi x1, x0, 5
fence (rd=1)

Input Sequence

Erroneous
writeback

x0 = 0
x1 = 5

PicoRV32

x0 = 0
x1 = 0

Execution Model

Post-Execution State

Fig. 5. PicoRV32 fence writeback bug: Sail ignores reserved rd (x1 =
5), whereas PicoRV32 erroneously writes back (x1 = 0).

As illustrated in Figure 5, after execution, Sail ignores rd
and keeps x1 = 5, whereas PicoRV32 falls through to
its default write-back path and executes regs[rd] <= 0,
wrongly clearing x1 to zero. Since we verify the unmodified
PicoRV32 RTL, our end-to-end equivalence proof assumes
FENCE has rd = 0.
b) Testing and Proof Feedback Repair Flawed Speculated IRs: Beyond finding real hardware bugs, our system
also catches and fixes mistakes in its IRs during proof search.
On fma, the agent’s initial IEEE-754 model had four edgecase bugs, such as wrongly setting the underflow flag on exact
subnormal results and missing the invalid flag when 0 × ∞
appears with a NaN. Running one million differential tests
caught and fixed these bugs before formal proving began,
avoiding wasted work on false goals. On fdiv, subagents
found counterexamples during local checks and sent flawed
SRT division specs back to the main agent for fixes, correcting
wrong remainder bounds and selection factors. This feedback
loop keeps the intermediate models accurate and helps finish
the full proof smoothly.

D. Scaling to an Out-of-Order Processor
To evaluate scalability beyond Tables II and III, we applied
TheoremV to RIDECORE [11], an open-source dual-issue outof-order RISC-V processor. During verification, TheoremV
uncovered ten hardware bugs in the original RTL (Table IV);
after repairing them, we formally proved the correctness of
the fixed CPU. Unlike in-order cores such as PicoRV32, outof-order speculative execution widens the gap between cyclelevel hardware state and ISA semantics: in-flight instructions
across the reorder buffer (ROB), reservation stations (RS),
register alias table (RAT), store buffer (SB), and branch
target buffer (BTB) require cross-module invariants across
stalls and misprediction rollbacks. To preserve RIDECORE’s
falling-edge branch predictor, our compiler models two-phase
clocking by stepping rising and falling edges sequentially.
Matching RIDECORE’s RTL and memory interface, we
verify all 31 implemented RV32I instructions (omitting unimplemented byte/halfword accesses, FENCE, and system in-

TABLE IV
H ARDWARE BUGS FOUND IN THE ORIGINAL RIDECORE RTL.
ID

Unit

B1

Free List / ROB

Bug Description

Full-ROB recovery counts matching
pointers as 64 free slots instead of 0.
B2 Store Buffer
Insert mask marks older non-speculative
stores as speculative.
B3 Reservation Stn.
Recovery flushes by branch tag without
checking speculation bits.
B4 Load/Store Unit
A stalled store writes into a full store
buffer.
B5 Branch Unit
JALR target logic does not clear bit 0.
B6 Pipeline Ctrl.
Speculation bits keep updating during a
dispatch stall.
B7 Store Buffer / EX New or stalled stores keep old speculation bits when a matching branch
resolves.
B8 Register Alias
Dual-issue renaming of the same register drops lane 1’s link checkpoint.
B9 Imm. Generator
JALR immediate logic drops bit 0 before adding.
B10 BTB
First write to a BTB row pairs its new
valid bit with the old tag and target.

Impact
Lost insts/stores
Lost stores
Deadlock
Overwritten stores
Odd-PC commits
Lost stores
Lost stores

Stale reg reads
Wrong targets
Wrong-PC commits

structions). From reset and an arbitrary initial memory M0 ,
we prove:
∀M0 , n :

ValidSail (M0 , n) =⇒ ∃T ≤ 4,751n,
|τRTL (M0 , T )| ≥ n
∧ τRTL (M0 , T )1..n = τSail (M0 , n),

where ValidSail (M0 , n) requires the n-instruction prefix to run
on the configured Sail RV32 model [22] without exceptions,
unaligned accesses/branches, or self-modifying code, and τ (·)
is the committed trace of PCs, non-x0 register writes, and
word stores. In short, the fixed CPU commits at least n
instructions within 4,751n cycles, matching Sail on each one.
To build this proof, TheoremV reused the single-cycle IR
from PicoRV32 and ran on stronger closed-source commercial LLMs, exercising our closed-loop verification-guided RTL
repair workflow (Section III-B). During proof search, TheoremV uncovered these ten bugs spanning control, renaming,
memory ordering, and branch prediction units in the original
RTL and generated a short test to confirm each one in Verilog
simulation. Guided by each failing proof subgoal and its
simulation-confirmed triggering test, the LLM automatically
synthesized targeted RTL fixes, after which TheoremV recompiled the patched RTL into Lean 4, reused the single-cycle IR
chain, and resumed verification across iterations until all ten
defects were resolved. Finally, TheoremV completed a kernelchecked Lean 4 proof showing that the repaired CPU meets the
equivalence theorem, relying only on Lean’s standard axioms
and native LRAT certificate checking—formally guaranteeing
that the patches eliminate all uncovered bugs without introducing new defects.
E. Limitations and Future Work
TheoremV targets synchronous single-clock synthesizable
RTL, covering standard datapaths and processor cores. Extending support to multi-clock or gated-clock domains, tristate/inout interfaces, and x/z semantics is left for future

work. Also, while Speculated IRs enable proving complex
logic, they can add token overhead on tasks where direct proving already succeeds; we plan to explore adaptive strategies
that balance layered IR construction with module reuse or
model checking to reduce proof cost on larger designs.
V. C ONCLUSION
In this work, we introduced TheoremV, showing that
agentic theorem proving can automate end-to-end functional
equivalence verification for complex, large-scale RTL without
manual proof libraries. By pairing a Speculated IR-based
agent workflow with a hierarchy-preserving, executable RTLto-Lean compiler, TheoremV bridges both the abstraction gap
and the representation gap within a unified Lean 4 flow. Our
evaluation on Fudian, CMAC, PicoRV32, and RIDECORE
demonstrates that this approach scales to formal proofs of up
to 170,923 lines of proof code on circuits beyond the reach of
commercial equivalence checkers and prior provers, uncovering a real FENCE spec violation in PicoRV32 as well as ten
hardware bugs in RIDECORE, which TheoremV automatically
repairs and formally proves functionally equivalent. Future
work will extend support to multi-clock circuits and adaptive
IR reuse.
C ONTENT G ENERATED BY AI
Large language models were used to assist with preliminary
literature search and language polishing of the manuscript.
All technical claims, experiments, and conclusions were completed and verified by the authors, who take full responsibility
for the content of this paper.
R EFERENCES
[1] W. Feng, Y. Liu, J. Liu, D. N. Jansen, L. Zhang, and Z. Wu, “Formally
verifying arithmetic Chisel designs for all bit widths at once,” in
Proceedings of the 61st ACM/IEEE Design Automation Conference,
2024, pp. 1–6.
[2] H. Lyu, J. Dong, Y. Wang, Z. Chao, T. Wang, and H. Li, “Rtl2lean: Automated RTL-to-Lean translation with hierarchical theorem generation
and lemma reuse,” arXiv preprint arXiv:2607.16855, 2026.
[3] Z. Yang, W. Fang, C. Chen, Z. Xie, and H. Zhang, “CircuitProver:
Agentic Lean 4 theorem proving with reusable circuit proof library for
hardware verification,” arXiv preprint arXiv:2607.27259, 2026.
[4] Y. Xia, Q. Liu, B. Wang, and Y. Xie, “InfiniVerif: Closing the trust gap
in agentic hardware design via fully automated formal verification,”
in AI for Chip Design - NeurIPS 2026 Workshop, 2026. [Online].
Available: https://openreview.net/forum?id=fk53pcimJT
[5] N. Pinckney, C. Batten, M. Liu, H. Ren, and B. Khailany, “Revisiting
VerilogEval: A year of improvements in large-language models for
hardware code generation,” ACM Transactions on Design Automation
of Electronic Systems, vol. 30, no. 6, pp. 1–20, 2025.
[6] J. Harrison, “Formal verification of IA-64 division algorithms,” in
International Conference on Theorem Proving in Higher Order Logics.
Springer, 2000, pp. 233–251.
[7] T. Hubert, R. Mehta, L. Sartran, M. Z. Horváth, G. Žužić, E. Wieser,
A. Huang, J. Schrittwieser, Y. Schroecker, H. Masoom et al., “Olympiadlevel formal mathematical reasoning with reinforcement learning,” Nature, vol. 651, no. 8106, pp. 607–613, 2026.
[8] J. R. Hauser, “Berkeley SoftFloat release 3e,” https://www.jhauser.us/
arithmetic/SoftFloat.html, Jan. 2018.
[9] C. Wolf, “Yosys open SYnthesis suite,” https://yosyshq.net/yosys/.
[10] C. X. Wolf, “PicoRV32 – a size-optimized RISC-V CPU,” https://github.
com/YosysHQ/picorv32, accessed: 2026-11-16.

[11] Arch Lab., Tokyo Institute of Technology, “RIDECORE: RIsc-v Dynamic Execution CORE,” https://github.com/ridecore/ridecore, accessed:
2026-12-03.
[12] YosysHQ, “riscv-formal: RISC-V formal verification framework,” https:
//github.com/YosysHQ/riscv-formal, accessed: 2026-11-16.
[13] Y. Su, T. Bu, Q. Yang, Y. Ci, and E. Tian, “CIll: CTI-guided invariant generation via LLMs for model checking,” arXiv preprint
arXiv:2602.23389, 2026.
[14] J. Choi, M. Vijayaraghavan, B. Sherman, A. Chlipala, and Arvind,
“Kami: a platform for high-level parametric hardware specification and
its modular verification,” Proceedings of the ACM on Programming
Languages, vol. 1, no. ICFP, pp. 1–30, 2017.
[15] J. Hashimoto, “Sparkle: A type-safe, formally verifiable HDL compiler
in Lean 4,” https://github.com/Verilean/sparkle, accessed: 2026-11-16.
[16] J. Xiong, Q. Han, C. Ding, H. Xiao, Z. Su, C. Tao, and N. Wong,
“CktFormalizer: Autoformalization of natural language into circuit representations,” arXiv preprint arXiv:2605.07782, 2026.
[17] A. Lööw, “Reconciling verified-circuit development and Verilog development,” in 2022 Formal Methods in Computer-Aided Design (FMCAD),
2022, pp. 1–10.
[18] J. Choi, J. Kim, and J. Kang, “Revamping Verilog semantics for
foundational verification,” Proceedings of the ACM on Programming
Languages, vol. 9, no. OOPSLA2, pp. 950–977, 2025.
[19] R. Kaivola and N. Narasimhan, “Formal verification of the Pentium 4
floating-point multiplier,” in Proceedings 2002 Design, Automation and
Test in Europe Conference and Exhibition. IEEE, 2002, pp. 20–27.
[20] S. Boldo and G. Melquiond, “Flocq: A unified library for proving
floating-point algorithms in Coq,” in 2011 IEEE 20th Symposium on
Computer Arithmetic. IEEE, 2011, pp. 243–252.
[21] J. Lee and J. Kang, “Formal verification of an out-of-order multiprocessor against an in-order weak-memory ISA,” arXiv preprint
arXiv:2607.18727, 2026.
[22] A. Armstrong, T. Bauereiss, B. Campbell, A. Reid, K. E. Gray, R. M.
Norton, P. Mundkur, M. Wassell, J. French, C. Pulte et al., “ISA
semantics for ARMv8-A, RISC-V, and CHERI-MIPS,” Proceedings of
the ACM on Programming Languages, vol. 3, no. POPL, pp. 1–31, 2019.
[23] A. Q. Jiang, S. Welleck, J. P. Zhou, T. Lacroix, J. Liu, W. Li,
M. Jamnik, G. Lample, and Y. Wu, “Draft, sketch, and prove:
Guiding formal theorem provers with informal proofs,” in The Eleventh
International Conference on Learning Representations, 2023. [Online].
Available: https://openreview.net/forum?id=SMa9EAovKMC
[24] H. Wang, H. Xin, C. Zheng, Z. Liu, Q. Cao, Y. Huang, J. Xiong,
H. Shi, E. Xie, J. Yin, Z. Li, and X. Liang, “LEGO-prover: Neural
theorem proving with growing libraries,” in The Twelfth International
Conference on Learning Representations, 2024. [Online]. Available:
https://openreview.net/forum?id=3f5PALef5B
[25] H. Xin, D. Guo, Z. Shao, Z. Ren, Q. Zhu, B. Liu, C. Ruan, W. Li,
and X. Liang, “DeepSeek-Prover: Advancing theorem proving in LLMs
through large-scale synthetic data,” arXiv preprint arXiv:2405.14333,
2024.
[26] G. Tsoukalas, A. Kovsharov, S. Shirobokov, A. Surina, M. Firsching,
G. Bérczi, F. J. Ruiz, A. Suggala, A. Z. Wagner, E. Wieser et al.,
“Advancing mathematics research with AI-driven formal proof search,”
Science, vol. 394, no. 6820, pp. 234–239, 2026.
[27] NVIDIA Corporation, “NVIDIA Deep Learning Accelerator (NVDLA),”
http://nvdla.org/, 2017.
[28] Y. Xu, Z. Yu, D. Tang, G. Chen, L. Chen, L. Gou, Y. Jin, Q. Li, X. Li,
Z. Li et al., “Towards developing high performance RISC-V processors
using agile methodology,” in 2022 55th IEEE/ACM International Symposium on Microarchitecture (MICRO). IEEE, 2022, pp. 1178–1199.

