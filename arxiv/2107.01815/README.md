# A Formal Semantics of the GraalVM Intermediate Representation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Condition-evaluability guard for `CanonicalizeIf.sameSucc` (Section 8, Figure 8)**: Forward simulation (`canonicalizeIf_step_fwd`, `canonicalizeIf_localStep_fwd`, `canonicalizeIf_localStepStar_fwd`, `canonicalizeIf_topStepStar_fwd`) holds unconditionally for all three `CanonicalizeIf` rules. For the third rule (`CanonicalizeIf.sameSucc`, rewriting `IfNode cond tb fb` with `tb = fb` to `RefNode tb`), backward simulation requires that `cond` evaluates to some value when the `IfNode` is reached; otherwise the original `IfNode` is stuck while the canonicalized `RefNode tb` steps unconditionally to `tb`, as demonstrated by `example_canonicalizeIf_sameSucc_unstuck_counterexample` in `Papers/arxiv_2107_01815/Examples.lean`. Accordingly, the bidirectional soundness and strong bisimulation theorems (`canonicalizeIf_step_iff`, `canonicalizeIf_localStep_iff`, `canonicalizeIf_strongBisim`, `canonicalizeIf_localStepStar_iff`, `canonicalizeIf_global_strongBisim`, `canonicalizeIf_topStepStar_iff`) take a step-closed invariant `Inv` guaranteeing condition evaluability whenever control reaches the rewritten node `nid`. For the two constant-condition rules (`constTrue` and `constFalse`), no invariant is needed (`canonicalizeIf_const_strongBisim`, `canonicalizeIf_const_localStepStar_iff`, `canonicalizeIf_const_global_strongBisim`, `canonicalizeIf_const_topStepStar_iff`).
- **Interprocedural lifting hypotheses (Section 6 & Section 8)**: The interprocedural equivalence theorems (`canonicalizeIf_global_strongBisim`, `canonicalizeIf_topStepStar_iff`, `canonicalizeIf_const_global_strongBisim`, `canonicalizeIf_const_topStepStar_iff`) make explicit two structural side-conditions on the global execution context: (i) `ValidCallerTail`, requiring caller frames below the active frame to be paused at invocation nodes (`isInvoke`), and (ii) graph non-collision (`hP_no_g'` / no pre-existing method in `P` or stack frame already equal to the rewritten graph `g'`), ensuring that substituting `g` by `g'` in `substProgram` and `substStack` preserves frame correspondence.
- **Explicit data-flow and $\phi$-resolution conventions (Sections 5 & 8)**: In Section 5, `anyUsage` and `phiList` resolve finite-set iteration deterministically via `Finset.sort (· ≤ ·)` (uniquely pinned for well-formed graphs by `WfEnds`), enabling `localStep_deterministic`. In Section 8, `canonicalizeConditional_sound` makes explicit the acyclicity (`DataFlowAcyclicAt`), closure (`WfClosed`), and condition-evaluability (for `sameBranch`) side-conditions, and the supplementary `canonicalizeAdd_sound` theorem makes explicit the 32-bit integer typing hypothesis in place of the omitted stamp invariants.

## Source & Attribution

- **Title**: *A Formal Semantics of the GraalVM Intermediate Representation*
- **Author(s)**: Brae J. Webb, Mark Utting, Ian J. Hayes
- **Copyright**: Copyright © 2021 Brae J. Webb, Mark Utting, Ian J. Hayes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01815 (`arXiv:2107.01815v1`); DOI: https://doi.org/10.1007/978-3-030-88885-5_8; Published in *Automated Technology for Verification and Analysis* (ATVA 2021, LNCS)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Brae J. Webb, Mark Utting, and Ian J. Hayes (*"A Formal Semantics of the GraalVM Intermediate Representation"*, `arXiv:2107.01815v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — using no external axioms, `sorry`s, or megatheorems. All declarations live under the `Papers.arxiv_2107_01815` namespace.

- **Formalized in full**:
  - Graph data model and well-formedness invariants (Section 3, *Graph Model in Isabelle/HOL*).
  - Big-step data-flow semantics, expression determinism, reachability acyclicity (`DataFlowReaches`, `DataFlowAcyclicAt`), and DAG canonicalization congruence (Section 4 & Section 8).
  - Dynamic heap model, $\phi$-node resolution, and small-step local control-flow semantics including static field loads/stores (Section 5, *Local control-flow semantics*).
  - Interprocedural call-stack operational semantics for invocation, normal return, and exception unwinding (Section 6, *Global control-flow semantics*).
  - Conditional expression canonicalization (`CanonicalizeConditional`), control-flow `IfNode` canonicalization (`CanonicalizeIf`), unconditional forward preservation, local and interprocedural strong bisimulation (`SetRel.StrongBisim`), and invariant-scoped local/global multi-step semantic preservation theorems (Section 8, *Proving Optimizations*).
  - Running factorial example (`factGraph`) from Section 5 (Figure 6) with well-formedness proof and executions $4! = 24$, $0! = 1$, concrete witnesses for all optimization theorems (including reachable-state `sameSucc` and interprocedural call/return/unwind), and a sharpness counterexample for `CanonicalizeIf.sameSucc`.
- **Additional proved pass beyond compiled paper text**:
  - `CanonicalizeAdd` and `canonicalizeAdd_sound` formalize 32-bit integer `AddNode` constant folding and zero-identity elimination (`0 + y = y`, `x + 0 = x`), adapted from the unprinted `AddNodeRules` snippet in `snippets.tex` (replacing `RefNode` with data-flow `ProxyNode`).
- **Out of paper / omitted scope**:
  - Section 7 reports running 1,400+ GraalVM compiler unit tests via Isabelle code generation.
  - Section 4 and Section 8 mention additional GraalVM node variants (beyond the printed subset) and an external Isabelle repository containing exploratory canonicalization and conditional-elimination passes whose rules are not stated in the compiled LaTeX source (built without stamp annotations).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 3 (`graal_isabelle_model.tex`) | `Value`, 32-bit twos-complement ops, `IRNode`, edge accessors, `Finmap`-backed `IRGraph`, `Program`, `kind`, neighborhoods, `WfStart`/`WfClosed`/`WfPhis`/`WfEnds`/`WfGraph` | `Papers/arxiv_2107_01815/Graph.lean` |
| Section 4 & Section 8 (`inductive_semantics.tex`, `proving_optimizations.tex`) | `MapState`, `Params`, `Eval`, `EvalAll`, determinism, `DataFlowReaches`, `DataFlowAcyclicAt`, and data-flow canonicalization congruence | `Papers/arxiv_2107_01815/DataFlow.lean` |
| Section 5 (`inductive_semantics.tex`) | `DynamicHeap`, `hLoadField`, `hStoreField`, `hNewInst`, `phiList`/`phiInputs?`/`setPhis`, `LocalStep`, `LocalStepStar`, determinism, non-data replacement preservation | `Papers/arxiv_2107_01815/LocalControl.lean` |
| Section 6 (`inductive_semantics.tex`) | `StackFrame`, `GlobalConfig`, `TopStep`, `TopStepStar`, determinism, lifting and invoke/return/unwind compositions | `Papers/arxiv_2107_01815/GlobalControl.lean` |
| Section 8 (`proving_optimizations.tex`) & supplementary `AddNode` pass | `CanonicalizeConditional`, `CanonicalizeIf`, soundness, `SetRel.StrongBisim` (local and global), forward preservation, reachable-state multi-step equivalences, plus `CanonicalizeAdd` | `Papers/arxiv_2107_01815/Optimizations.lean` |
| Section 5 & Section 8 Examples | `factGraph` (`WfGraph`, $4! = 24$, $0! = 1$), concrete optimization witnesses (including `loadFieldSameSuccGraph`), and `CanonicalizeIf.sameSucc` sharpness counterexample | `Papers/arxiv_2107_01815/Examples.lean` |
