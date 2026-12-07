# Constrained Stochastic Submodular Maximization with State-Dependent Costs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, algorithms, and approximation theorems in **Shaojie Tang**, *Constrained Stochastic Submodular Maximization with State-Dependent Costs* (`arXiv:2111.06037v1`).

## Formalization Notes

The following two minor statement discrepancies were noted in the compiled LaTeX source (`ISR-template-v2.tex`) of Shaojie Tang, *Constrained Stochastic Submodular Maximization with State-Dependent Costs* (`arXiv:2111.06037v1`, 2021-11-10). Neither affects the validity of the main approximation theorem or its proof.

### 1. Lattice Submodularity Inequality Without Order Hypothesis `u ≤ v`

- **Source location**: `arXiv:2111.06037v1`, Section 2 (`ISR-template-v2.tex`, line 223).
- **Note**: A function $f : [0; B]^I \to \mathbb{R}_+$ is defined as *lattice submodular* if
  $$f(u \vee s\mathbf{1}_i) - f(u) \ge f(v \vee s\mathbf{1}_i) - f(v)$$
  holds for all $u, v \in [0; B]^I$, $s \in [0; B]$, and $i \in I$, omitting the order requirement $u \le v$. Without $u \le v$, interchanging $u$ and $v$ forces equality for every pair $(u, v)$, excluding standard monotone lattice-submodular functions.
- **Lean witness**: `Papers.arxiv_2111_06037.erratum_lattice_submodular_requires_le` (`Papers/arxiv_2111_06037/MainTheorem.lean`) verifies on the 2-item, binary-state monotone lattice-submodular function $f(u) = \min\{u(0) + u(1), 1\}$ on $[0; 1]^{\{0, 1\}}$ (satisfying `Monotone f` and `TauCeti.IsSubmodular f`) that the unordered inequality fails at $u = (0, 1)$, $v = (0, 0)$, $i = 0$, $s = 1$.
- **Amended statements**: `Papers.arxiv_2111_06037.IsDRSubmodular` (requiring $u \le v$) and `Papers.arxiv_2111_06037.isSubmodular_iff_isDRSubmodular` (`Papers/arxiv_2111_06037/Preliminaries.lean`), establishing equivalence between `TauCeti.IsSubmodular` and `IsDRSubmodular` for monotone functions on $[0; B]^I$.

### 2. One-Indexed Start-Time Ranges `[C - c_i(B)]` When `c_i(B) = C`

- **Source location**: `arXiv:2111.06037v1`, Section 3 (`ISR-template-v2.tex`, lines 261 and 275) and Section 4.2 (Algorithm 1, lines 420 and 445).
- **Note**: Using the convention $[K] = \{1, 2, \dots, K\}$ established in Section 2 (line 223), the range of feasible starting time slots for item $i$ is written as $[C - c_i(B)]$. Whenever a valid item has maximum processing cost $c_i(B) = C$ (which is permitted by the budget constraint $\sum_{i \in I(\pi, \phi)} c_i(\phi(i)) \le C$ in Definition 1, line 249), the 1-indexed set $\{t \in \mathbb{N} \mid 1 \le t \le C - c_i(B)\} = \{1, \dots, 0\}$ is empty, whereas starting at $t = 0$ satisfies $0 + c_i(B) \le C$ (and in Algorithm 1, line 412 prints $A = \emptyset; i = 1; j = 1$ with $C' = 0$ implicit, and $C'$ is tested via $C' \le t^{io}(\sigma^{io}_i)$ on line 426).
- **Lean witness**: `Papers.arxiv_2111_06037.erratum_one_indexed_start_times_empty` (`Papers/arxiv_2111_06037/MainTheorem.lean`) verifies at $C = 1$ and $c_i(B) = 1$ that $\{t \in \mathbb{N} \mid 1 \le t \wedge t \le C - c_i(B)\} = \emptyset$ while $0 + c_i(B) \le C$.
- **Amended statements**: Time slots are indexed over `Fin (C + 1)` (`{0, 1, ..., C}`) with feasibility guard `t.val + maxItemCost c i ≤ C` in `IsP1Feasible`, `IsScaledP1Feasible`, `startTimePMF`, and `greedySchedulePolicy` (`Papers/arxiv_2111_06037/ContinuousGreedy.lean`, `Papers/arxiv_2111_06037/RoundingPolicy.lean`, and `Papers/arxiv_2111_06037/MainTheorem.lean`).

## Source & Attribution

- **Title**: *Constrained Stochastic Submodular Maximization with State-Dependent Costs*
- **Author(s)**: Shaojie Tang
- **Copyright**: Copyright © 2021 Shaojie Tang (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2111.06037](https://arxiv.org/abs/2111.06037) (`arXiv:2111.06037v1`, posted 2021-11-10; arXiv `cs.LG`, `cs.AI`, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2111_06037/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2111.06037v1`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, intermediate lemmas, and main theorems are proved in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Formalized mathematical content**:
  - Extended state vectors over `[0; B]^I` (`Fin (B + 1)`), diminishing-returns equivalence `isSubmodular_iff_isDRSubmodular` with `TauCeti.IsSubmodular` for monotone functions, subadditivity, monotone state-dependent costs (Assumption 1), deterministic adaptive decision trees `AdaptivePolicy` and randomized policy utility `randExpectedUtility`, inner budget and downward-closed outer feasibility `IsFeasiblePolicy`, optimal policy attainment `exists_optimal_policy`, and the finite-product FKG inequality (Section 2).
  - Characteristic indicator vectors, convex hull outer-constraint polytope `outerPolytope` and scaled polytopes `scaledOuterPolytope`, multilinear extension `multilinearExtension`, coordinatewise discrete partial derivatives `multilinearMarginal`, second-order step lower bound `multilinearExtension_step_lower_bound`, coordinate mixture distribution `mixedCoordPMF` / `mixedStatePMF`, exact expectation identity `multilinearExtension_eq_mixedStateExpectation`, and diminishing-returns marginal comparison (Section 3).
  - Time-indexed continuous relaxation `P1` and scaled relaxation `IsScaledP1Feasible`, adaptive policy-to-schedule embedding `policySchedule_isP1Feasible`, multilinear gradient inequality `expectedUtility_sub_multilinearExtension_le`, discrete-time continuous greedy iterates, and the `(1 - e^{-l} - ε)` guarantee (`continuousGreedy_exists_approx`, Lemma 1) together with its `l = min(β, 1/4)` specialization (`continuousGreedy_min_beta_quarter`, Corollary 1) (Sections 3 and 4.3).
  - Monotone $(\beta, \gamma)$-balanced contention resolution schemes (`IsBalancedCRS`, `IsMonotoneBalancedCRS`), monotone $\alpha$-contention resolution schemes (`IsAlphaCRS`, `IsMonotoneAlphaCRS`), and the FKG-based CRS composition lemma (`isMonotoneAlphaCRS_combineCRS₂` and `exists_monotoneAlphaCRS_iInter`, Lemma 2) (Section 4.1).
  - Outer-constraint CRS $\psi^a$ (`psiA_isMonotoneAlphaCRS`, Lemma 3), start-time CRS $\psi^b$ via Markov's inequality on `(C1)` (`psiB_isMonotoneAlphaCRS`, Lemma 4), intersection CRS $\psi^c$ (`psiC_isMonotoneAlphaCRS`, Lemma 5), self-contained proof of Theorem 4 of Fukunaga et al. (2019) (`monotoneAlphaCRS_expectation_ge`), and the $\psi^c$ expected utility lower bound (`psiC_expectation_ge`, Lemma 6) (Section 4.3).
  - Adaptive policy $\pi^{io}$ (`sortedScheduleList`, `greedySchedulePolicy`, `innerOuterAdaptivePolicy`, Algorithm 1), support feasibility (`innerOuterAdaptivePolicy_feasible`), coupling lower bound (`innerOuterAdaptivePolicy_utility_ge_psiC`, Lemma 7), main approximation theorem (`innerOuterAdaptivePolicy_approx_ratio`, Theorem 2), matroid and multiple-knapsack specializations (`theorem1_matroid_crs`, `theorem1_knapsack_crs`), and a joint non-vacuity witness on a 2-item, 2-state, 1-uniform-matroid instance (`nonvacuity_uniform_matroid_witness`) (Sections 4.2–4.4).
- **Non-theorem narrative remarks outside formal scope**:
  - The brief prose remark in Section 3 noting that the pseudo-polynomial `Ω(|I| × C)` time-indexed linear program can be discretized into polynomial time via the rounding technique of Gupta et al. (2011) is narrative commentary rather than a numbered theorem and is not formalized separately.

## Section-to-Module Mapping

| Paper Section (`arXiv:2111.06037v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Preliminaries and Problem Formulation (Assumption 1, Definition 1) | `Papers/arxiv_2111_06037/Preliminaries.lean` | `unitExtVec`, `IsDRSubmodular`, `isSubmodular_iff_isDRSubmodular`, `subadditive_of_isSubmodular`, `restrictRealization`, `extCost`, `AdaptivePolicy`, `expectedUtility`, `randExpectedUtility`, `IsFeasiblePolicy`, `optPolicyValue`, `exists_optimal_policy`, `prodTypeDist_sum_mul_ge_of_antitone` |
| §3 Continuous Optimization Phase (multilinear extension $F$, polytope $P_{\mathcal{I}^{out}}$) | `Papers/arxiv_2111_06037/MultilinearExtension.lean` | `setIndicatorVec`, `outerPolytope`, `scaledOuterPolytope`, `multilinearExtension`, `multilinearMarginal`, `multilinearExtension_step_lower_bound`, `mixedCoordPMF`, `mixedStatePMF`, `mixedStateExpectation`, `multilinearExtension_eq_mixedStateExpectation`, `expect_join_unitExtVec_sub_le` |
| §4.1 Contention Resolution Scheme (Definitions 2–3, Lemma 2) | `Papers/arxiv_2111_06037/ContentionResolution.lean` | `bernoulliBoolPMF`, `subsetBoolPMF`, `IsBalancedCRS`, `IsMonotoneBalancedCRS`, `IsAlphaCRS`, `IsMonotoneAlphaCRS`, `combineCRS₂`, `isMonotoneAlphaCRS_combineCRS₂`, `exists_monotoneAlphaCRS_iInter` |
| §3 & §4.3 Continuous relaxation `P1` and continuous greedy (Lemma 1, Corollary 1) | `Papers/arxiv_2111_06037/ContinuousGreedy.lean` | `maxItemCost`, `expectedTruncCost`, `scheduleMarginal`, `schedulePrefixSum`, `IsP1Feasible`, `IsScaledP1Feasible`, `policySchedule_isP1Feasible`, `expectedUtility_sub_multilinearExtension_le`, `continuousGreedyIterate`, `continuousGreedy_exists_approx`, `continuousGreedy_min_beta_quarter` |
| §4.3 Rounding schemes $\psi^a, \psi^b, \psi^c$ (Lemmas 3–5) | `Papers/arxiv_2111_06037/RoundingPolicy.lean` | `supportSet`, `maskVec`, `psiA`, `psiA_isMonotoneAlphaCRS`, `startTimePMF`, `psiBDet`, `psiB`, `psiB_isMonotoneAlphaCRS`, `psiC`, `psiC_isMonotoneAlphaCRS` |
| §4.3 Fukunaga et al. (2019) Theorem 4 & $\psi^c$ bound (Lemma 6) | `Papers/arxiv_2111_06037/FukunagaExpectation.lean` | `monotoneAlphaCRS_expectation_ge`, `psiC_expectation_ge` |
| §4.2 Algorithm 1, §4.3 Lemma 7 & Theorem 2, §4.4 Instantiations | `Papers/arxiv_2111_06037/MainTheorem.lean` | `sortedScheduleList`, `greedySchedulePolicy`, `innerOuterAdaptivePolicy`, `innerOuterAdaptivePolicy_feasible`, `innerOuterAdaptivePolicy_utility_ge_psiC`, `innerOuterAdaptivePolicy_approx_ratio`, `theorem1_matroid_crs`, `theorem1_knapsack_crs`, `nonvacuity_uniform_matroid_witness` |

See `## Formalization Notes` for two minor statement discrepancies noted during formalization of `arXiv:2111.06037v1`.
