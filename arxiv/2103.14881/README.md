# Formalization of `arXiv:2103.14881`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the packing/covering conjecture of infinite matroids*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2023 Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14881 (`arXiv:2103.14881v1`, 2021); DOI: https://doi.org/10.1007/s11856-023-2595-4; Israel Journal of Mathematics (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every compiled definition, construction, lemma, proposition, theorem, corollary, counterexample, and proof in Attila Joó's paper (`main.tex`, lines 1–1410).

- **Open conjectures / problems**: Bowler–Carmesin's Packing/Covering Conjecture (Conjecture 1.1: `PackingCoveringConjectureFor`, `PackingCoveringConjecture`), Nash-Williams' Finitary Intersection Conjecture (Conjecture 1.3: `Matroid.NashWilliamsFinitaryIntersectionConjectureFor`, plus its generalized form `Matroid.NashWilliamsIntersectionConjectureFor`), and the two-sided countable graph orientation question (Question 7.2: `TwoSidedOrientationProblem`) are formalized as `Prop` definitions (and `TwoSidedOrientationProblem` is proved unconditionally in the finite case via `twoSidedOrientationProblem_finite`).
- **Minor literal source divergences repaired**:
  1. In Lemma 3.2 (`main.tex:373`), a subscript typo wrote $\mathsf{span}_M(I + x_1)$ instead of $\mathsf{span}_N(I + x_1)$. We prove a genuine-matroid counterexample (`exists_not_edmonds_literal_span`) refuting the literal statement and prove the intended repaired theorem (`edmonds_augmentingPath_xor`).
  2. In Section 7 (`main.tex:1129–1132`), the finite converse to Theorem 7.1 omits looplessness and $o(v) \neq 0$ on $V'$. Under the standing bound $|o(v)| \le d(v)$, we formalize finite counterexamples for both obstructions (`exists_finite_loopless_certificate_and_above_of_zero` on $K_2$ with $o \equiv 0$, and `exists_finite_certificate_and_above_of_loop` on the one-loop bouquet with $o \equiv 1$), together with the sharp repairs (`exists_orientation_certificate_ne_zero_of_not_exists_above`, `exists_not_exists_above_of_certificate_finite`, and `not_exists_above_iff_exists_certificate_finite`).
  See [Formalization Notes](#formalization-notes) for details.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (`PackingCoveringConjectureFor`, `PackingCoveringConjecture`, `Matroid.NashWilliamsFinitaryIntersectionConjectureFor`, `Matroid.NashWilliamsIntersectionConjectureFor`, and `TwoSidedOrientationProblem` are formalized as `Prop` definitions rather than axioms or theorem hypotheses).

## Module Map

| Module | Coverage |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_2103_14881/Defs.lean) | Class `IsFinitaryCofinitarySum` ($\mathfrak{F} \oplus \mathfrak{F}^*$) and closure properties, `HasPackingCoveringFamily`, `PackingCoveringConjectureFor`, `PackingCoveringConjecture`, `commonBases` ($B(M,N,X)$), `properClosure`, `IsDuallySafe`, `mixedExchangeArc`, `IsMixedAugmentingChain`, `IsMixedAugmentingPath`. |
| [`Prelims.lean`](Papers/arxiv_2103_14881/Prelims.lean) | Section 3: simultaneous exchange, Edmonds' augmenting-path dichotomy (disproof + repaired `Xor` theorem), infinite circuit multi-elimination, wave unions, mixed finitary/cofinitary intersection, waves, feasibility, and `commonBases` minor lemmas. |
| [`FinitaryReduction.lean`](Papers/arxiv_2103_14881/FinitaryReduction.lean) | Section 4.1 (Lemma 4.1): reduction of Theorems 1.2 and 1.4 to finitary left-hand matroid intersection via `Matroid.indexedSum` and `Matroid.fiberPartition`. |
| [`MixedAugmentingPath.lean`](Papers/arxiv_2103_14881/MixedAugmentingPath.lean) | Section 5: `IsDuallySafe` and `commonBases` foundations, invariance of dual safety/independence along mixed augmenting chains (Proposition 5.3), extension to nice feasible dually safe sets (Lemma 5.4), and arc-persistence lemmas (Lemma 5.5, Observation 5.6). |
| [`KeyLemma.lean`](Papers/arxiv_2103_14881/KeyLemma.lean) | Section 6: reachability cones `mixedExchangeReachable` ($E(x,n)$), stabilization (Lemma 6.1 and internal propositions/corollaries), limit wave construction, and Joó's Key Lemma (Lemma 4.4). |
| [`MainTheorems.lean`](Papers/arxiv_2103_14881/MainTheorems.lean) | Sections 1 and 4.2–4.3: ultrafilter proof of Claim 4.2 via `Filter.hyperfilter ℕ`, reductions (Lemma 4.3, Lemma 4.5), Theorems 1.2 and 1.4, and joint non-vacuity witnesses on `ℕ`. |
| [`OrientationPreds.lean`](Papers/arxiv_2103_14881/OrientationPreds.lean) | Section 7 predicates: `ingoingEdges`, `nonIngoingEdges`, `IsAboveAt`, `IsStrictlyAboveAt`, `IsAbove`, `IsBelowAt`, `IsStrictlyBelowAt`, `IsBelow`, `IsStrictlyBelow`, `IsConsistentBounds`, and finite-graph `Graph.Orientation.indegree` bridges. |
| [`OrientationApp.lean`](Papers/arxiv_2103_14881/OrientationApp.lean) | Section 7 main result: Theorem 7.1 (`exists_orientation_certificate_of_not_exists_above` and `o v ≠ 0` strengthening `exists_orientation_certificate_ne_zero_of_not_exists_above`) for arbitrary countable multigraphs via `hasIntersectionProperty_of_isFinitaryCofinitarySum`. |
| [`OrientationConverse.lean`](Papers/arxiv_2103_14881/OrientationConverse.lean) | Section 7 converse & open problem: finite loopless converse (`not_exists_above_iff_exists_certificate_finite`), sharpness witnesses for loops and `o v = 0`, one-way infinite path counterexample (`exists_certificate_and_above_infinite_path`), and Question 7.2 (`TwoSidedOrientationProblem` + `twoSidedOrientationProblem_finite`). |

## Source-to-Lean Correspondence

All public identifiers live inside `namespace Papers.arxiv_2103_14881`.

### Sections 1–2: Introduction & Basic Definitions
- Conjecture 1.1 (`main.tex:190-193`): `PackingCoveringConjectureFor`, `PackingCoveringConjecture`, `HasPackingCoveringFamily` (`Defs.lean`).
- Theorem 1.2 (`main.tex:198-202`): `hasPackingCoveringFamily_of_isFinitaryCofinitarySum`, `hasPackingCovering_of_isFinitaryCofinitarySum` (`MainTheorems.lean`).
- Conjecture 1.3 (`main.tex:220-224`): `Matroid.NashWilliamsFinitaryIntersectionConjectureFor` (`PaperLib`; generalized form at `main.tex:232-233` is `Matroid.NashWilliamsIntersectionConjectureFor`).
- Theorem 1.4 (`main.tex:248-252`): `hasIntersectionProperty_of_isFinitaryCofinitarySum`, `exists_common_indep_bipartition_of_isFinitaryCofinitarySum` (`MainTheorems.lean`).
- Section 2 (`main.tex:269-335`): `IsFinitaryCofinitarySum` and closure theorems (`Defs.lean`), `commonBases` (`Defs.lean`).

### Section 3: Preliminary Lemmas and Preparation (`Prelims.lean`)
- Proposition 3.1 (`main.tex:342-361`): `simult_exchange_indep_and_closure`.
- Lemma 3.2 (`main.tex:362-375`): `exists_bipartition_or_isAugmentingPath`, disproof `exists_not_edmonds_literal_span`, repaired `edmonds_augmentingPath_xor`.
- Claim 3.3 (`main.tex:385-394`): `circuit_multi_elimination`.
- Corollary 3.4 (`main.tex:397-408`): `exists_mem_fundCircuit_of_subset_closure`.
- Proposition 3.5 (`main.tex:413-440`): `wave_iUnion`, `wave_sUnion`.
- Theorem 3.6 (`main.tex:445-449`): `finitary_cofinitary_intersection`.
- Corollary 3.7 (`main.tex:451-460`): `exists_isBase_indep_of_finitary_cofinitary_hasStrongWaveCondition`.
- Observation 3.8 (`main.tex:462-465`): `coindep_of_hasWaveCondition_loops`, `contractTo_eRank_eq_zero_of_hasWaveCondition_loops`.
- Corollary 3.9 (`main.tex:466-468`): `coindep_properClosure_of_isFeasible`, `contractTo_properClosure_eRank_eq_zero_of_isFeasible`.
- Observation 3.10 (`main.tex:470-473`): `isWave_union_of_contract_delete`.
- Corollary 3.11 (`main.tex:475-478`): `maxWave_contract_delete_eq_empty`, `hasStrongWaveCondition_contract_maxWave_delete`.
- Observation 3.12 (`main.tex:480-482`): `hasStrongWaveCondition_restrict_contractTo`.
- Proposition 3.13 (`main.tex:483-494`): `isFeasible_union_of_contract`, `isNiceFeasible_union_of_contract`.
- Lemma 3.14 (`main.tex:497-530`): `mem_commonBases_contract_singleton_of_isWave`.
- Proposition 3.15 (`main.tex:534-550`): `isNiceFeasible_of_mem_commonBases_maxWave`.
- Corollary 3.16 (`main.tex:551-557`): `isNiceFeasible_union_of_mem_commonBases_maxWave`.
- Observation 3.17 (`main.tex:559-561`): `hasStrongWaveCondition_delete_of_loops`.
- Observation 3.18 (`main.tex:563-566`): `isWave_sdiff_common_loops_and_commonBases_eq`.
- Lemma 3.19 (`main.tex:567-586`): `isWave_delete_and_commonBases_eq`.
- Lemma 3.20 (`main.tex:588-595`): `commonBases_contract_delete_eq_of_closure_eq`.

### Section 4: Reductions (`FinitaryReduction.lean`, `MainTheorems.lean`)
- Lemma 4.1 (`main.tex:609-668`): `hasPackingCoveringFamily_of_countable_index`, `hasPackingCoveringFamily_of_finitary_intersection`, `hasIntersectionProperty_of_finitary_intersection`, `packingCovering_and_intersection_of_finitary_intersection` (`FinitaryReduction.lean`).
- Claim 4.2 (`main.tex:674-677`): `exists_isBase_indep_of_finitary_hasStrongWaveCondition` (`MainTheorems.lean`).
- Lemma 4.3 (`main.tex:678-691`): `packingCovering_and_intersection_of_exists_isBase_indep` (`MainTheorems.lean`).
- Lemma 4.4 (Key Lemma, `main.tex:700-703`): `exists_isNiceFeasible_mem_closure_of_hasStrongWaveCondition` (`MainTheorems.lean`) and `exists_isNiceFeasible_duallySafe_mem_closure_of_hasStrongWaveCondition` (`KeyLemma.lean`).
- Lemma 4.5 (`main.tex:705-745`): `exists_isBase_indep_of_keyLemma`, `packingCovering_and_intersection_of_keyLemma` (`MainTheorems.lean`).

### Section 5: Mixed Augmenting Paths (`Defs.lean`, `MixedAugmentingPath.lean`)
- Definitions (`main.tex:746-806`): `properClosure`, `IsDuallySafe`, `mixedExchangeArc`, `IsMixedAugmentingChain`, `IsMixedAugmentingPath` (`Defs.lean`).
- Lemma 5.1 (`main.tex:758-773`): `isNiceFeasible_duallySafe_union_of_mem_commonBases_maxWave`.
- Proposition 5.2 (`main.tex:774-783`): `isBase_dual_restrict_properClosure_inter`.
- Proposition 5.3 (`main.tex:807-866`): `IsMixedAugmentingChain.duallySafe_and_indep_and_closures`, `IsMixedAugmentingPath.duallySafe_and_indep`.
- Lemma 5.4 (`main.tex:867-899`): `IsMixedAugmentingChain.exists_superset_symmDiff_isNiceFeasible_duallySafe`, `IsMixedAugmentingPath.exists_superset_symmDiff_isNiceFeasible_duallySafe`, `coindep_properClosure_symmDiff`.
- Lemma 5.5 (`main.tex:902-947`): `mixedExchangeArc_symmDiff_of_disjoint`, `IsMixedAugmentingPath.mixedExchangeArc_symmDiff_of_disjoint`.
- Observation 5.6 (`main.tex:948-951`): `mixedExchangeArc_of_subset`.

### Section 6: Proof of the Key Lemma (`KeyLemma.lean`)
- Stabilization (`main.tex:967-1027`):
  - `mixedExchangeReachable` ($E(x, I)$) and reachability API.
  - Proposition 6.2 (`main.tex:995-1001`): `disjoint_range_mixedExchangeReachable`.
  - Corollary 6.3 (`main.tex:1002-1004`), Proposition 6.4 (`main.tex:1005-1007`), and Corollary 6.5 (`main.tex:1012-1015`): `mixedExchangeReachable_inter_eq_of_superset`, `mixedExchangeReachable_fundCircuit_eq_of_inter_eq`, `mixedExchangeReachable_stabilize_step`.
  - Corollary 6.6 (`main.tex:1016-1021`): `mixedExchangeReachable_dual_fundCircuit_eq_of_inter_eq`.
  - Lemma 6.1 (`main.tex:977-987`): `mixedExchangeReachable_stabilize_of_le`.
- Proof of Lemma 4.4 (`main.tex:1028-1063`): `exists_isNiceFeasible_duallySafe_mem_closure_of_hasStrongWaveCondition`.

### Section 7: Degree-Constrained Orientations of Infinite Graphs (`Orientation*.lean`)
- Predicates & finite-graph degree bridge (`main.tex:1074-1087`): `OrientationPreds.lean`.
- Theorem 7.1 (`main.tex:1088-1127`): `exists_orientation_certificate_of_not_exists_above`, `exists_orientation_certificate_ne_zero_of_not_exists_above` (`OrientationApp.lean`).
- Finite converse (`main.tex:1129-1132`): `exists_not_exists_above_of_certificate_finite`, `not_exists_above_iff_exists_certificate_finite` (`OrientationConverse.lean`; sharp repair requiring `[G.Loopless]` and `∀ v ∈ V', o v ≠ 0` — see [Formalization Notes](#formalization-notes)).
- One-way infinite path counterexample (`main.tex:1132-1135`): `oneWayPathGraph`, `oneWayPathGraph_simple`, `exists_certificate_and_above_infinite_path` (`OrientationConverse.lean`).
- Question 7.2 (two-sided orientation question & finite theorem, `main.tex:1137-1151`): `TwoSidedOrientationProblem`, `twoSidedOrientationProblem_finite` (`OrientationConverse.lean`).

## Non-Vacuity & Sharpness Witnesses

- `exists_isFinitaryCofinitarySum_non_finitary_non_cofinitary` (`MainTheorems.lean`): constructs a countable infinite matroid on `ℕ` in $\mathfrak{F} \oplus \mathfrak{F}^*$ that is neither finitary nor cofinitary.
- `exists_witness_isBase_indep_of_finitary_hasStrongWaveCondition` (`MainTheorems.lean`): jointly satisfies all hypotheses of Claim 4.2 and the main theorems with `(M.maxWave N).Nonempty`, `M.Finitary`, `IsFinitaryCofinitarySum N`, `¬ N.Finitary`, `¬ N.Cofinitary`, `M.HasStrongWaveCondition N`, `∃ B, N.IsBase B ∧ M.Indep B`, and `M.HasIntersectionProperty N`.
- `exists_finite_certificate_and_above_of_loop` and `exists_finite_loopless_certificate_and_above_of_zero` (`OrientationConverse.lean`): finite counterexamples (under the standing bound `∀ v, (o v).natAbs ≤ (G.incidentEdges {v}).card`, with `G.Simple` for `o ≡ 0`) showing that `[G.Loopless]` and `∀ v ∈ V', o v ≠ 0` are essential for the finite converse `exists_not_exists_above_of_certificate_finite`.

## Minor Source Typographical Notes

Besides the two repaired source divergences in [Formalization Notes](#formalization-notes), the compiled LaTeX contains several benign typographical slips that are transparently interpreted in the Lean statements:

- Claim 3.3 (`main.tex:387`): writes $C \cap X = \{x\}$ instead of $C_x \cap X = \{x\}$.
- Corollary 3.16 (`main.tex:552`): writes $\mathcal{I}_M \cap \mathcal{I}_M$ instead of $\mathcal{I}_M \cap \mathcal{I}_N$.
- Lemma 4.1 (`main.tex:623`): writes $(M_i \upharpoonright E'.E_c : i \in \Theta')$ for $(M_i \upharpoonright E').E'_c$.
- Lemma 5.1 (`main.tex:759`): writes $\mathcal{I}_n$ for $\mathcal{I}_N$.
- Lemma 5.4 (`main.tex:891-893`): states minor equalities for $M / X_1 - Y_1$ and $M / X_0 - Y_0$ that hold on the restricted/contracted domain $W \setminus (L \cup Y_1)$.
- Section 6 (`main.tex:967, 970, 1016`): writes $E$ instead of $E_0$ in the definitions of $X$ and $n_x$, and writes $E(x,n) \setminus I_n$ in Corollary 6.6 where $E(x,n) \cap I_n \cap E_1$ is meant.
- Section 7 (`main.tex:1076, 1086, 1088-1096, 1129-1132`): the preamble prints $|o(n)| \le d(v)$ for $|o(v)| \le d(v)$ and omits `(strictly)` before `above -o` at line 1086; Theorem 7.1 holds unconditionally for all countable multigraphs `G` and arbitrary `o : G.vertexSet → ℤ` (obtaining `o v ≠ 0` on `V'` via `exists_orientation_certificate_ne_zero_of_not_exists_above`), while the finite converse at lines 1129–1132 requires looplessness and `o v ≠ 0` on `V'` as documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

Source paper: Attila Joó, *"On the Packing/Covering Conjecture of Infinite Matroids"*, `arXiv:2103.14881`, Israel Journal of Mathematics (2023), `https://doi.org/10.1007/s11856-023-2595-4`.

This log documents compiled mathematical statements in `main.tex` whose literal formulation is false under the stated hypotheses, together with their mechanized disproofs and sharp repairs in `Papers.arxiv_2103_14881`.

### 1. Lemma 3.2 (`main.tex:373`, `arXiv:2103.14881`)

- **Compiled statement**: Item (2) of Lemma 3.2 (lines 368–374) asserts that for a common independent set $I \in \mathcal{I}_M \cap \mathcal{I}_N$ failing the optimal bipartition condition (1), there exists an augmenting set $P = \{x_1, \dots, x_{2n+1}\} \subseteq E$ with $x_1 \notin \mathsf{span}_N(I)$, $x_{2n+1} \notin \mathsf{span}_M(I)$, $I \vartriangle P \in \mathcal{I}_M \cap \mathcal{I}_N$, $\mathsf{span}_M(I \vartriangle P) = \mathsf{span}_M(I + x_{2n+1})$, and literally:
  $$\mathsf{span}_{N}(I\vartriangle P) = \mathsf{span}_{M}(I+x_{1}).$$
- **Issue**: The subscript $M$ on the right-hand side is a subscript typo for $N$ (it should read $\mathsf{span}_N(I + x_1)$). Taken literally as written, the claim is false even on finite matroids satisfying all standing and local hypotheses ($E_M = E_N$ and $I \in \mathcal{I}_M \cap \mathcal{I}_N$). Specifically, on $E = \{0, 1\} \subseteq \mathbb{N}$ with $M = U_{2,1}$ (`Matroid.unifOn {0, 1} 1`), $N = F_{\{0,1\}}$ (`Matroid.freeOn {0, 1}`), and $I = \varnothing$, no partition $E = E_M \sqcup E_N$ is spanned by $\varnothing$, while any independent augmenting set $P$ must have $|P| = 1$ (since $\mathrm{rk}(M) = 1$), so $P = \{x_1\}$, $\mathsf{span}_N(I \vartriangle P) = \{x_1\}$, yet $\mathsf{span}_M(\{x_1\}) = \{0, 1\} \neq \{x_1\}$.
- **Formal disproof (`Papers/arxiv_2103_14881/Prelims.lean`)**: `Papers.arxiv_2103_14881.exists_not_edmonds_literal_span` constructs this explicit genuine-matroid counterexample under all standing and local hypotheses (`M.E = N.E`, `M.Indep I`, `N.Indep I`), proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Sharp repair (`Papers/arxiv_2103_14881/Prelims.lean`)**: `Papers.arxiv_2103_14881.edmonds_augmentingPath_xor` establishes the intended `Xor` dichotomy with the corrected right-hand closure equality `N.closure (symmDiff I (range x)) = N.closure (insert (x 0) I)`, matching $\mathsf{span}_N(I + x_1)$. All downstream proofs in the paper use the intended $N$-closure equality and are formalized without modification or weakening.

### 2. Finite Converse to Theorem 7.1 (`main.tex:1129–1132`, `arXiv:2103.14881`)

- **Compiled statement**: Lines 1129–1132 assert that for finite $G$, the existence of $(V', D)$ satisfying the three conditions of Theorem 7.1 (`main.tex:1088–1096`) implies the non-existence of an orientation above $o$ (claiming that for finite $G$, `"if"` can be replaced by `"if and only if"` in Theorem 7.1), under the Section 7 standing convention $o : V \to \mathbb{Z}$ with $|o(v)| \le d(v)$ (`main.tex:1076–1077`).
- **Issue**: As stated literally without excluding loops and $o(v) = 0$ on $V'$, the finite converse admits two obstructions even when $|o(v)| \le d(v)$ holds at every vertex:
  1. **Zero demands ($o(v) = 0$)**: On the finite simple graph $K_2$ (`Graph.banana false true {()}`) with $o \equiv 0$ (where $|o(v)| = 0 \le 1 = d(v)$), orienting the edge from `false` to `true` yields a certificate on $V' = V$ (strictly below $o$ at `false`, since $-o(\mathrm{false}) = 0$ and the reversed orientation has indegree $1 > 0$, and below $o$ at `true`) while the same orientation is also above $o$ at both vertices. (The proof of Theorem 7.1 at `main.tex:1113` puts every vertex with $o(v) = 0$ into $V'' = V \setminus V'$, so the certificate constructed there satisfies $o(v) \neq 0$ for all $v \in V'$.)
  2. **Loops**: On the finite one-loop bouquet (`Graph.bouquet () {()}`) with $o \equiv 1$ (where $|o(v)| = 1 \le 1 = |\delta(v)|$), the unique orientation $D$ is both above $o$ (indegree $1 \ge 1$) and strictly below $o$ at the vertex (since `nonIngoingEdges D.reverse v = ∅` has cardinality $0 < 1$), yielding a certificate with $o(v) \neq 0$ on $V' = V$ while an orientation above $o$ exists.
- **Formal disproofs (`Papers/arxiv_2103_14881/OrientationConverse.lean`)**:
  - `Papers.arxiv_2103_14881.exists_finite_loopless_certificate_and_above_of_zero` formalizes the finite simple (`G.Simple`) $K_2$ counterexample with $o \equiv 0$ and `∀ v : G.vertexSet, (o v).natAbs ≤ (G.incidentEdges {v}).card`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - `Papers.arxiv_2103_14881.exists_finite_certificate_and_above_of_loop` formalizes the finite one-loop bouquet counterexample with $o \equiv 1$, `∀ v ∈ V', o v ≠ 0`, and `∀ v : G.vertexSet, (o v).natAbs ≤ (G.incidentEdges {v}).card`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Sharp repairs (`Papers/arxiv_2103_14881/OrientationApp.lean`, `Papers/arxiv_2103_14881/OrientationConverse.lean`)**:
  - `Papers.arxiv_2103_14881.exists_orientation_certificate_ne_zero_of_not_exists_above` strengthens Theorem 7.1 to explicitly record `∀ v ∈ V', o v ≠ 0`, matching the proof at `main.tex:1113`.
  - `Papers.arxiv_2103_14881.exists_not_exists_above_of_certificate_finite` and `Papers.arxiv_2103_14881.not_exists_above_iff_exists_certificate_finite` establish the sharp finite loopless converse and characterization under `[G.Loopless]` and `∀ v ∈ V', o v ≠ 0`.
