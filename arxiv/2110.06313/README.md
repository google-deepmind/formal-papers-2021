# Algebra of Data Reconciliation (`arXiv:2110.06313v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`, compiled source `reconciliation-v2.tex`) strictly inside `namespace Papers.arxiv_2110_06313` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Algebra of Data Reconciliation*
- **Author(s)**: Elod P. Csirmaz, Laszlo Csirmaz
- **Copyright**: Copyright © 2021 Elod P. Csirmaz, Laszlo Csirmaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06313 (`arXiv:2110.06313v3`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, proposition, and corollary in the compiled source (`reconciliation-v2.tex`), together with the two-stage state-based and operation-based synchronization pipelines in Figure `` (`sync_process_pipeline`, `sync_process_state_based`, `sync_process_state_based_exists`, `sync_process_op_based`), is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `axiom`/`megatheorem` declarations.

Seven literal statements in `arXiv:2110.06313v3` that fail at boundary cases under the paper's standing assumptions are documented with compiling genuine-carrier counterexamples and sharp repaired theorems; see [Formalization Notes](#formalization-notes). Standing value assumptions `[Nonempty D] [Nonempty E] [Nontrivial F]` (and `[Nontrivial D] [Nontrivial E]` in `thm:simple-completeness` part (b), matching the paper's single-element counterexample `simple_completeness_subsingleton_counterexample`) are passed explicitly where mathematically needed.

## Canonical Upstream Carriers Reused

- `Order.IsForestPoset` ([`PaperLib/Order/Extension/ForestPoset.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Extension/ForestPoset.lean)): certifies that the well-founded parent partial order `NodeStructure.le` is a forest poset (`NodeStructure.isForestPoset_le`).
- `TauCeti.Quiver.IsAcyclic` and `TauCeti.Quiver.IsAcyclic.exists_pairwise_isEmpty_hom` (`TauCeti.RepresentationTheory.Quiver.Acyclic.{Basic,TopologicalSort}`): yields topological sort permutations honoring `≪` (`exists_honorsOrder_perm_of_list`).
- `FreeMonoid`, `WithZero`, and `Relation.ReflTransGen` (`Mathlib`): model command sequences `CommandSeq`, extended command words `CommandWord` (with breaking zero `0` for `ε`), and syntactic rewriting closures `Wequiv` (`≡ʷ`) and `Wxle` (`≤ʷ`).

## Module Map

Root import module: [`Papers/arxiv_2110_06313.lean`](Papers/arxiv_2110_06313/) (imports all 36 submodules).

| Module | Sections / Results Covered |
| --- | --- |
| `NodeTree.lean` | Sections 2.1–2.2: `NodeStructure`, forest poset `NodeStructure.le`, `ValueType`, `FsValue`, `NodeStructure.IsTree` (local monotonicity and eventual emptiness along branches via `IsBranch`) / `isTree_iff_branch`, `Filesystem`. |
| `Defs.lean` | Sections 2.3–2.5: `Command`, categories (`IsStructural`, `IsTransient`, `IsUp`, `IsDown`), `Command.apply`, `evalSeq`, `evalWord`, `SemExtends`, `SemEquiv`, `NonBreaking`, `Models`, `Refluent`, Proposition ``. |
| `Rewriting.lean` | Section 4: Proposition ``, `OrderRel` (`≪`), `Indep` (`∥`), Proposition ``, ``, ``, `EqStep`/`ExtStep`/`Wequiv`/`Wxle`, ``, Theorem `` (`functional_completeness`). |
| `SimpleSeqBasics.lean` | Section 5: `Simple`, `HonorsOrder`, `IsLeader`, existence of leaders, Lemma `` (`wequiv_cons_of_isLeader`, `wequiv_zero_of_not_honorsOrder`, `wequiv_of_perm_of_honorsOrder`). |
| `OrderChains.lean` | Section 5: `OrderChain` (`≪`-chains) and Lemma `` (`exists_orderChain_of_not_indep`, `structural_chain_of_not_indep`). |
| `SimpleSets.lean` | Section 5: `IsSubtree` (finite convex subtrees), `IsSimpleSet`, `IsSetLeader`, repaired four-way active-node partition `N_D ∪ N_E ∪ N_F ∪ N_*`, and unlabelled simple-set Proposition (parts a–e, with `S.Finite` in part c). |
| `StructuralTheorem.lean` | Section 5: Theorem `` (`struct_thm_a`..`struct_thm_d`), `SeqIndepCmd`, `SeqIndep`, Proposition `` (repaired characterizations + `claim_add_one_counterexample`). |
| `Completeness.lean` | Section 5: Theorem `` (`NonBreakingCond`, `nonBreaking_evalSeq_iff`), Corollary ``, Theorem `` (parts a–b), and `simple_completeness_subsingleton_counterexample`. |
| `RewritingContraction*.lean` (20 modules) | Contraction-lifting lemmas for `EqStep`/`Wequiv` used in Theorem `` (`RewritingContraction`, `RewritingContractionBreak`, `CaseA*`, `CaseB*`). |
| `RewritingTheorem.lean` | Section 5: `wequiv_zero_of_contract_pair` and Theorem `` (`exists_simple_wxle`). |
| `UpdateDetection.lean` | Section 6 (``) & Theorem ``: acyclic `≪` topological sort (`exists_honorsOrder_perm_of_list`, quadratic `orderRelSort`), Theorem `` (`detectDiffList`, `updateDetector`, `updateDetection_finite`), Theorem `` (`simplifySeqAlgo`, `simplifySeqAlgo_steps_le`, `update_of_seq_simple`), `informal_update_detection`, and `threeNode_updateDetection_example`. |
| `Refluent.lean` | Section 7 (``): Theorem `` (`refluent_iff_of_disjoint_nodes`) and Lemma `` (`orderRel_seqIndepCmd_left`). |
| `RefluentReduction.lean` | Section 7 (``): Lemma ``, Lemma ``, `capTp`, Theorem `` (`reduction_wequiv_of_refluent`, `reduction_of_refluent`), Theorem `` (`refluent_mul_left_iff`). |
| `ReconcilerBasics.lean` | Section 8 (``) & §3.1: `DisjointNodes`, semantic `IsReconciler` (non-override + `{α, β} ⊨ α * β'`), `Confluent`, Theorem `` (`confluent_iff_seqIndep_of_disjointNodes`), `minusTp`, `reconcilerSet`, `reconcilerList`, `reconcilerSeq`, and quadratic `reconcilerAlgo`. |
| `Reconciliation.lean` | Section 8 & Theorem ``: Theorem `` (`reconcilerSeq_isReconciler`, `subset_reconcilerSet_of_isReconciler`), `wequiv_of_perm_reconcilerSet`, Theorem `` (`confluent_iff_capTp_eq_and_indep`), `strong_optimality_of_reconcilerSeq`, `informal_reconciliation`, and `fourNode_reconciliation_example`. |
| `SyncPipeline.lean` | Figure `` & Section 8 conflict classification: `sync_process_pipeline`, state-based `sync_process_state_based` / `sync_process_state_based_exists` (`updateDetector`), operation-based `sync_process_op_based` (`simplifySeqAlgo`), and `fourNode_sync_process_example`. |
| `Errata.lean` | Compiling genuine-carrier counterexamples (`starTree`, `unitTree`, `rayTree`) to literal boundary discrepancies in `reconciliation-v2.tex`. |

## Formalization Notes

This note documents seven literal boundary discrepancies found during the Lean 4 formalization of Elod P. Csirmaz and Laszlo Csirmaz, *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`, compiled source `reconciliation-v2.tex`). Each entry cites the exact compiled location, supplies a compiling counterexample on genuine `NodeStructure` and `Filesystem` types under the paper's standing assumptions, and points to the sharp formal theorem proved in the codebase.

### 1. Compactness of Semantic Consequence on Infinite Node Structures
- **Compiled location**: Proposition `` (d), `reconciliation-v2.tex`, lines 512–513 ("$\Delta \models \alpha$ iff $\Delta' \models \alpha$ for some finite subset $\Delta' \subseteq \Delta$").
- **Issue**: Without finiteness of the node set `N` (or a finite restriction on the underlying dependencies), compactness fails for infinite-degree trees. On the infinite star `starTree` (`N := ℕ`, `parent 0 = none`, `parent (k + 1) = some 0`), the infinite set `errata1Delta` requiring `0` to be a directory and every child `k + 1` to be empty semantically entails `rmdir 0` (`errata1Target`), whereas no finite subset `Δ' ⊆ errata1Delta` prevents some child `K + 1` from holding a file.
- **Counterexample**: `errata1_models_compactness_counterexample` in `Papers/arxiv_2110_06313/Errata.lean`.
- **Formalized statement**: `models_of_finite_subset` (unconditional backward implication) and `models_iff_exists_finite_subset` (full equivalence under `[Finite N]`) in `Papers/arxiv_2110_06313/Defs.lean`.

### 2. Left Preconditioning When the Premise Set Is Empty
- **Compiled location**: Proposition `` (f), `reconciliation-v2.tex`, lines 515–516 ("If $\Delta \models \alpha$, then $\{\gamma\delta : \delta \in \Delta\} \models \gamma\alpha$").
- **Issue**: When `Δ = ∅`, `{γδ : δ ∈ ∅} = ∅`. On `unitTree` (`N := Unit`), `∅ ⊨ 1` holds trivially, whereas `∅ ⊭ γ * 1` when `γ = ⟨(), .file, .empty false⟩`, which fails on `Filesystem.allEmpty unitTree false`.
- **Counterexample**: `errata2_models_precondition_empty_counterexample` in `Papers/arxiv_2110_06313/Errata.lean`.
- **Formalized statement**: `models_precondition` in `Papers/arxiv_2110_06313/Defs.lean` adds the hypothesis `Δ.Nonempty`.

### 3. Mutual-Exclusivity Wording for Same-Node Command Pairs
- **Compiled location**: Proposition ``, `reconciliation-v2.tex`, lines 667–672 (stating that for commands `σ, τ` on the same node, "exactly one of `στ ⊑ ω` or `στ ≡ ε` holds").
- **Issue**: Whenever `στ ≡ ε` (`SemEquiv T (pairW σ τ) 0`), `SemExtends T (pairW σ τ) ω` also holds vacuously for every `ω`, so `στ ⊑ ω` and `στ ≡ ε` can hold simultaneously. On `unitTree`, `errata4Cmd1 = ⟨(), .dir, .file true⟩` and `errata4Cmd2 = ⟨(), .empty, .empty false⟩` satisfy both `SemEquiv unitTree (pairW errata4Cmd1 errata4Cmd2) 0` and `SemExtends unitTree (pairW errata4Cmd1 errata4Cmd2) (singleW errata4Omega)`.
- **Counterexample**: `errata4_command_pairs_1_counterexample` in `Papers/arxiv_2110_06313/Errata.lean`.
- **Formalized statement**: `command_pairs_same_node_extends`, `command_pairs_same_node_zero`, `command_pairs_same_node_nonBreaking`, and `command_pairs_1` in `Papers/arxiv_2110_06313/Rewriting.lean` establish the sharp dichotomy `σ.outType = τ.inType ∨ σ.outType ≠ τ.inType` and non-breaking equivalence under `[Nonempty D] [Nonempty F] [Nonempty E]`.

### 4. Transient File Commands in Simple-Set Active-Node Partitions
- **Compiled location**: Section 5 unlabelled Simple-Set Proposition, parts (d)–(e), `reconciliation-v2.tex`, lines 1054–1069 (partitioning active nodes into `N_D ∪ N_E ∪ N_*` and classifying every command in `N_*` as up or down).
- **Issue**: Any transient file command `⟨n, .file, .file x⟩` lies in `N \ (N_D ∪ N_E)` under the literal 3-way split, making `{⟨(), .file, .file true⟩}` a singleton simple set on `unitTree` whose unique node falls in `N_*` while being neither an up command nor a down command.
- **Counterexample**: `errata3_simpleSet_transient_file_counterexample` in `Papers/arxiv_2110_06313/Errata.lean`.
- **Formalized statement**: `simpleSet_node_partition`, `simpleSet_prop_d`, and `simpleSet_prop_e` in `Papers/arxiv_2110_06313/SimpleSets.lean` include `simpleSetNodeF` (`N_F`) explicitly in the four-way partition `N_D ∪ N_E ∪ N_F ∪ N_*` and in parts (a)–(e).

### 5. Sibling Compatibility in One-Command Non-Breaking Extensions
- **Compiled location**: Proposition `` (a), `reconciliation-v2.tex`, lines 1112–1119 (stating that when `α` is non-breaking and `α τ` is simple, `α τ ≢ʷ 0` iff either `α ∥ τ` or `∃ σ ∈ α, σ ≪ τ`).
- **Issue**: In the backward direction, having some `σ ∈ α` with `σ ≪ τ` is insufficient if another command `x ∈ α` cannot move past `τ` (or `σ` cannot commute to `τ`) without creating a breaking pair. On `Fin 3` with parent `0` and children `1, 2`, `α = [⟨2, .empty, .dir ()⟩, ⟨1, .dir, .empty ()⟩]` is simple and non-breaking, `σ = ⟨1, .dir, .empty ()⟩ ≪ ⟨0, .dir, .empty ()⟩ = τ`, and `α τ` is simple, yet `α τ ≡ʷ 0` because commuting `x = ⟨2, .empty, .dir ()⟩` past `σ` leaves the breaking pair `[x, τ]`.
- **Counterexample**: `claim_add_one_counterexample` in `Papers/arxiv_2110_06313/StructuralTheorem.lean`.
- **Formalized statement**: `not_wequiv_zero_mul_of_iff` and `not_wequiv_zero_of_mul_iff` in `Papers/arxiv_2110_06313/StructuralTheorem.lean` prove the exact necessary and sufficient characterization incorporating compatibility along the `≪`-chain to `τ`.

### 6. Identical Transient Commands Under Semantic Reconcilers
- **Compiled location**: Theorem `` (b), `reconciliation-v2.tex`, lines 1614–1615 ("If $\beta'$ is a reconciler, then $\beta' \subseteq \mathcal{R}(\beta \mid \alpha)$"), and Theorem ``, `reconciliation-v2.tex`, lines 595–599 ("if $\beta''$ contains a command not in $\beta'$, then either $\beta''$ overrides a change made by $\alpha$, or $\alpha\beta''$ breaks every filesystem").
- **Issue**: Under the paper's semantic definition of reconciler (`IsReconciler`: `β'` consists of commands from `β`, `{α, β} ⊨ α * β'`, and no command in `β'` overrides any local change made by `α`), any identical transient command `σ ∈ α ∩ β` (`σ.IsTransient`) lies in `capTp β α` and therefore outside `reconcilerSet T β α`, yet repeating `σ` after `α` preserves `α`'s output without breaking any filesystem where `α` succeeds. On `unitTree`, `errata5Seq = [⟨(), .file, .file true⟩]` is a semantic reconciler for `errata5Seq` over itself despite lying outside `reconcilerSet unitTree errata5Seq errata5Seq`, and `errata5Seq * errata5Seq` neither alters `errata5Seq`'s effect nor breaks every filesystem.
- **Counterexample**: `errata5_reconciler_identical_transient_counterexample` in `Papers/arxiv_2110_06313/Errata.lean`.
- **Formalized statement**: `subset_reconcilerSet_of_isReconciler`, `subset_reconcilerSet_of_isReconciler_of_disjointNodes`, `subset_reconcilerSet_of_isReconciler_of_not_mem_capTp`, `strong_optimality_of_reconcilerSeq`, and `informal_reconciliation` in `Papers/arxiv_2110_06313/Reconciliation.lean` state the exact containment modulo identical transient commands `τ ∈ α.toList ∧ τ.IsTransient` (and recover literal `β' ⊆ R(β | α)` whenever `DisjointNodes α β'` or `β'` avoids `capTp β α`).

### 7. Finiteness Hypothesis in Simple-Set Subtree Decomposition
- **Compiled location**: Section 5 unlabelled Simple-Set Proposition, part (c), `reconciliation-v2.tex`, lines 1057–1058 ("$N_*$ is a disjoint union of subtrees whose roots are pairwise uncomparable"), where subtrees are defined as finite sets of nodes (`reconciliation-v2.tex`, lines 1032–1034).
- **Issue**: When `N` is infinite and the simple set `S` is infinite, a structural component `simpleSetSubtreeComp T S r` of `N_*` can be infinite and thus fail the finiteness condition of `IsSubtree`. On the infinite downward ray `rayTree` (`N := ℕ`, `parent 0 = none`, `parent (k + 1) = some k`), `raySimpleSet = { ⟨k, .empty, .dir false⟩ | k : ℕ }` is an `IsSimpleSet` whose root `0` generates `simpleSetSubtreeComp rayTree raySimpleSet 0 = Set.univ`, which is infinite.
- **Counterexample**: `errata6_simpleSet_infinite_subtree_counterexample` in `Papers/arxiv_2110_06313/Errata.lean`.
- **Formalized statement**: `simpleSet_prop_c` in `Papers/arxiv_2110_06313/SimpleSets.lean` assumes `S.Finite` to guarantee finite `IsSubtree` components (while `simpleSet_prop_d` and `simpleSet_prop_e` remain free of `S.Finite`).

### Note on Explicit Standing Assumptions
Where the source requires at least two file values (`|F| ≥ 2`) or at least two values of each type (`|D|, |F|, |E| ≥ 2` in Theorem `` part (b), explicitly noted in `reconciliation-v2.tex`, lines 1223–1231, and verified by `simple_completeness_subsingleton_counterexample` in `Papers/arxiv_2110_06313/Completeness.lean`), those conditions are carried as explicit `[Nonempty ...]` / `[Nontrivial ...]` typeclass binders.
