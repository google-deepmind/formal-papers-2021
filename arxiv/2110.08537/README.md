# Verification of MPI Programs (`arXiv:2110.08537`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Andrew M. Mironov**, *"Verification of MPI programs"* (`arXiv:2110.08537`).

All declarations live in `namespace Papers.arxiv_2110_08537` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms. Distributed-process transition semantics are built directly on upstream `Cslib.Foundations.Semantics.LTS` (`Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.TrInv`, `Cslib.LTS.OmegaExecution`, `Cslib.LTS.BoundedUpTo`, `Cslib.LTS.Bounded`, `Cslib.LTS.Terminating`, `Cslib.LTS.generatedBy`), and the matrix-multiplication specification connects directly to Mathlib's `Matrix` product `A * B`.

Theorem 2(1)–(3), (5)–(12) and Theorem 4 (finite termination and explicit step bound) hold for all worker counts `n : ℕ`. Theorem 2(4), Theorem 3 (deadlock freedom), and terminal-state reachability are proved under the explicit hypothesis `1 ≤ n` (at least one worker process, i.e., `nprocs ≥ 2`); the necessity of `1 ≤ n` under the paper's verbatim initial predicate `φ_{P_0}` is witnessed by compiling counterexamples in `## Formalization Notes` below.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2110_08537.lean` | Top-level public export module |
| `Papers/arxiv_2110_08537/Signature.lean` | Section 4.1 typed signatures, channels, queues, terms, formulas, bindings, valuations, and substitution lemmas |
| `Papers/arxiv_2110_08537/Process.lean` | Sections 4.2–4.4 sequential processes, graph reduction, distributed processes (`DistProcess.lts : Cslib.LTS`, eq. (6)), invariant induction, and lockstep auxiliary-variable extensions (`DistProcess.AuxExtension`) |
| `Papers/arxiv_2110_08537/MatMulSig.lean` | Section 3 row-vector/matrix multiplication (`vecmat`, `vecmat_eq_vecMul`, `mul_row_eq_vecmat`) and Section 5 typed MPI signature, state accessors, message constructors, and receive patterns |
| `Papers/arxiv_2110_08537/MatMulModel.lean` | Section 5.1 unaugmented MPI matrix-multiplication DP `matMulDP` (diagrams (7)–(8)) and exact step characterization `MatMulStep` |
| `Papers/arxiv_2110_08537/MatMulAug.lean` | Section 5.2 auxiliary-variable-augmented DP `matMulAugDP` (diagrams (9)–(10)), exact step characterization `MatMulAugStep`, and lockstep bisimulation `matMul_auxExtension` |
| `Papers/arxiv_2110_08537/PhaseInv.lean` | Computation-phase (`Phase1Inv`) and shutdown-phase (`Phase2Inv`) invariants, token conservation (`workerTokens`, `rowTokens`), exact step counter and global bound (`totalSteps`, `totalSteps_init`, `totalSteps_le_bound`), initialization, and manager Phase-1 transitions |
| `Papers/arxiv_2110_08537/Invariants.lean` | Full invariant preservation (`fullInv_reachable`), step progress (`totalSteps_step`), **Theorem 2** (`theorem2_invariants`, `theorem2_invariants_uncond`), and Phase-1 `⊔` disjointness (`disjoint_unions_phase1`) |
| `Papers/arxiv_2110_08537/Verification.lean` | **Theorem 3** (`theorem3_no_deadlock_aug`, `theorem3_no_deadlock`), **Theorem 4** (`theorem4_step_bound`, `theorem4_boundedUpTo`, `theorem4_terminating`, `theorem4_no_omegaExecution`), specification correctness (`matmul_spec_terminal`, `matmul_matrix_correctness`), formalization-note counterexamples, and concrete `2 × 2` execution witness (`nonvacuity_matmul_2x2_execution`) |

## Main Results Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_08537` |
| :--- | :--- |
| Section 3.2–3.4 (`vecmat`, specification eq. (4)) | `vecmat`, `vecmat_eq_vecMul`, `mul_row_eq_vecmat`, `matmul_spec_terminal`, `matmul_matrix_correctness` |
| Section 4.1 (Typed signatures, terms, bindings, queues, eq. (5)) | `Channel`, `Signature`, `Term`, `Formula`, `Binding`, `Valuation`, `Term.eval_subst` |
| Section 4.2 (Sequential processes, transitions, reduction) | `Pattern`, `Pattern.Updates`, `ElemAction`, `Action`, `ProcessState`, `SeqProcess`, `SeqProcess.reduce` |
| Section 4.3 (Distributed processes, eq. (6)) | `DistProcess`, `DistProcess.lts`, `DistProcess.tr_emptyStep_other`, `DistProcess.reachable_inv` |
| Section 4.4 (Auxiliary-variable augmentation) | `DistProcess.AuxAgree`, `DistProcess.AuxExtension`, `DistProcess.AuxExtension.no_deadlock`, `DistProcess.AuxExtension.no_omegaExecution` |
| Section 5.1 (Initial condition `φ_{P_0}` at line 800; diagrams (7)–(8)) | `matMulSig`, `managerSP`, `workerSP`, `matMulDP`, `MatMulStep`, `matMulDP_unlabelledTr_iff` |
| Section 5.2 (Diagrams (9)–(10) at lines 985, 1094; `⊔` remark at lines 1134–1136) | `managerAugSP`, `workerAugSP`, `matMulAugDP`, `MatMulAugStep`, `matMul_auxExtension`, `disjoint_unions_phase1` |
| **Theorem 2** (Section 5.2, lines 1138–1174) | `theorem2_invariants` (all 12 clauses under `1 ≤ n`), `theorem2_invariants_uncond` (clauses 1–3, 5–12 for all `n : ℕ`) |
| **Theorem 3** (Section 5.2, lines 1179–1231) | `theorem3_no_deadlock_aug`, `theorem3_no_deadlock` (under `1 ≤ n`) |
| **Theorem 4** (Section 5.2, lines 1235–1269) | `theorem4_step_bound_aug`, `theorem4_step_bound`, `theorem4_boundedUpTo_aug`, `theorem4_boundedUpTo`, `theorem4_terminating_aug`, `theorem4_terminating`, `theorem4_no_omegaExecution_aug`, `theorem4_no_omegaExecution` (all `n : ℕ`) |
| Final specification corollary (Section 5.2, following Theorem 4) | `matmul_spec_terminal_aug`, `matmul_spec_terminal`, `matmul_canReach_terminal_aug`, `matmul_canReach_terminal`, `matmul_matrix_correctness` |
| Joint non-vacuity witness (`2 × 2` integer matrices, `n = 2`) | `nonvacuity_matmul_2x2_execution` |

## Formalization Notes

1. **Nonzero worker count (`1 ≤ n`) for Theorem 2(4) and Theorem 3 (`main.tex:800`, `main.tex:1146`, `main.tex:1179–1182`, `arXiv:2110.08537`).**
   The initial condition `φ_{P_0} = (N ≥ 1) ∧ (i = 1) ∧ (k = 0) ∧ (l = 1)` at `main.tex:800` requires `N ≥ 1` but does not explicitly state `n ≥ 1` (at least one worker process, i.e., `nprocs ≥ 2`). When `n = 0` and `N = 1`, the manager takes the edge `0 → 1` (since `i = 1 > min(0, 1) = 0`) into a reachable state `s₁` with `at_{P_0}^{s₁} = 1`, `k^{s₁} = 0 < 1 = N`, `i^{s₁} - 1 = 0`, and `[c_0]^{s₁} = []`. In this state, literal Theorem 2(4) (`k^{s₁} < i^{s₁} - 1`) fails (`0 < 0`) and `s₁` is a reachable deadlock, falsifying literal Theorem 3 without `n ≥ 1`.
   - The formalized models `matMulDP` and `matMulAugDP` preserve `φ_{P_0}` verbatim without baking `1 ≤ n` into the model definition.
   - Compiling counterexamples on the exact models are proved in `Papers.arxiv_2110_08537.counterexample_zero_workers_theorem2_4` and `Papers.arxiv_2110_08537.counterexample_zero_workers_deadlock`.
   - Under the explicit repair hypothesis `(hn : 1 ≤ n)`, all 12 assertions of Theorem 2 (`theorem2_invariants`), deadlock freedom (`theorem3_no_deadlock_aug`, `theorem3_no_deadlock`), and terminal-state reachability (`matmul_canReach_terminal_aug`, `matmul_canReach_terminal`) hold unconditionally; Theorem 2 clauses 1–3 and 5–12 (`theorem2_invariants_uncond`) and Theorem 4 (`theorem4_*`) hold for all `n : ℕ`.

2. **Scope of disjointness for the `⊔` updates (`main.tex:985`, `main.tex:1094`, `main.tex:1134–1136`, `arXiv:2110.08537`).**
   The remark at `main.tex:1134–1136` states that whenever `⊔` is performed in diagrams (9) and (10), its arguments are disjoint sets, following from Theorem 2. Because Theorem 2 applies to states with `at_{P_0}^s ∉ {3, 4}`, all four `⊔` operations are indeed strictly disjoint throughout the computation phase (`Papers.arxiv_2110_08537.disjoint_unions_phase1`). During the shutdown phase (`at_{P_0}^s ∈ {3, 4}`) with `n ≥ 2` workers, however, worker 1 receives the termination triple `(⊥, 0, 0)` on `P_1^{0 → 1}` and executes `β := β ⊔ {0}` without subsequently removing `0` on `P_1^{1 → 2}`, so when worker 2 executes `P_2^{0 → 1}` on `(⊥, 0, 0)`, `0` is already in `β`.
   - This Phase-2 overlap is verified by the compiling `n = 2, N = 1` counterexample `Papers.arxiv_2110_08537.counterexample_shutdown_beta_overlap`.

## Source & Attribution

- **Title**: *Verification of MPI programs*
- **Author(s)**: Andrew M. Mironov
- **Copyright**: Copyright © 2021 Andrew M. Mironov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08537 (`arXiv:2110.08537v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
