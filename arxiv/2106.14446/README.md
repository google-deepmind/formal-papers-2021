# Approximately Envy-Free Budget-Feasible Allocation (`arXiv:2106.14446`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiarui Gan, Bo Li, and Xiaowei Wu, *"Approximately Envy-Free Budget-Feasible Allocation"* (`arXiv:2106.14446`).

## Source & Attribution

- **Title**: *Approximately Envy-Free Budget-Feasible Allocation*
- **Author(s)**: Jiarui Gan, Bo Li, Xiaowei Wu
- **Copyright**: Copyright © 2021 Jiarui Gan, Bo Li, Xiaowei Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14446 (`arXiv:2106.14446v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) for explicit polynomial-time operation-count bounds on Algorithms 1–4.
- `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic` (`BundleAllocation`, `AdditiveValuation`, `MonotoneValuation.IsEF1`, `BundleAllocation.giveGood`, `BundleAllocation.relabel`, `BundleAllocation.allAssignments`).
- `CslibFrontier.GameTheory.FairDivision.Indivisible.NashWelfare` (`AdditiveValuation.posAgents`, `AdditiveValuation.nashProduct`).

## Modules & Formalized Results

Package modules under `Papers/arxiv_2106_14446/`: `Defs.lean`, `TryFit.lean`, `HalfEF1.lean`, `SpecialSettings.lean`, `NashWelfare.lean`, and `Examples.lean` (no umbrella file; import individual submodules directly).

| Paper item (`main.tex`) | Module | Lean declaration |
|---|---|---|
| Section 2: Problem instance, budget feasibility, tightness, charity, selectors | `Defs.lean` | `BudgetInstance`, `charity`, `bundlePlus`, `BudgetInstance.IsBudgetFeasible`, `.IsTight`, `.IsMinValAgentSelector`, `.IsDensestItemSelector`, `.densestItemBy` |
| Definition 2.1 ($\alpha$-EF) (`L222–229`) | `Defs.lean` | `BudgetInstance.IsAlphaEF`, `BudgetInstance.IsEF` |
| Definition 2.2 ($\alpha$-EF1) (`L235–241`) | `Defs.lean` | `BudgetInstance.IsAlphaEF1`, `BudgetInstance.IsEF1`, `BudgetInstance.IsEF1.toCslibEF1` |
| Section 3: Table 1 (`L256–268`) | `Examples.lean` | `warmUpInstance1`, `warmUpInstance1_stop_not_ef1`, `warmUpInstance1_continue_not_ef1` |
| Section 3: Density-greedy algorithm & Table 2 (`L272–304`) | `Examples.lean` | `BudgetInstance.densityGreedyAlg`, `warmUpInstance2`, `densityGreedyAlg_warmUpInstance2`, `densityGreedyAlg_not_alphaEF1` |
| Algorithm 1 (`L316–360`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1TimedWith`, `.computeHalfEF1With`, `.computeHalfEF1GeneralTimedWith`, `.computeHalfEF1GeneralWith` (and canonical `.computeHalfEF1Timed`, `.computeHalfEF1`, `.computeHalfEF1GeneralTimed`, `.computeHalfEF1General`) |
| Algorithm 2 (`L363–389`) | `TryFit.lean` | `BudgetInstance.tryFitLoop`, `.tryFitTimed`, `.tryFit`, `.tryFitTimed_time_le` |
| Invariant 4.1 (Level invariant, `L400–402`) | `TryFit.lean` | `LevelInvariant`, `largestAtLevel` |
| Invariant 4.2 (Size invariant, `L404–406`) | `TryFit.lean` | `BudgetInstance.SizeInvariantAt`, `BudgetInstance.SizeInvariant` |
| Definition 4.1 (Feasible configuration, `L418–422`) | `Defs.lean` | `BudgetInstance.IsFeasibleConfig` |
| Lemma 4.2 (`L424–438`) | `TryFit.lean` | `BudgetInstance.tryFit_maintains_invariants` |
| Lemma 4.3 (`L440–458`) | `TryFit.lean` | `BudgetInstance.tryFit_isSome_iff_isFeasibleConfig` |
| Theorem 4.4 (`L465–467`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1With_isHalfEF1`, `.computeHalfEF1GeneralWith_isHalfEF1` (and canonical `.computeHalfEF1_isHalfEF1`, `.computeHalfEF1General_isHalfEF1`) |
| Lemma 4.5 (`L478–486`) | `HalfEF1.lean` | `BudgetInstance.alg1_active_finalize_bound_with`, `.alg1_active_finalize_bound` |
| Lemma 4.6 (`L489–578`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1With_agents_halfEF1`, `.computeHalfEF1_agents_halfEF1` |
| Claim 4.1 (`L497–527`) | `HalfEF1.lean` | `BudgetInstance.alg1_active_ef1_with`, `.alg1_active_ef1` |
| Lemma 4.7 (`L583–605`) | `Defs.lean` | `BudgetInstance.exists_erase_val_le_of_dense_prefix_gt` |
| Lemma 4.8 (`L608–626`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1With_charity_ef1`, `.computeHalfEF1_charity_ef1` |
| Section 4.3: Table 3 tightness (`L629–650`) | `Examples.lean` | `tightApproxInstance`, `computeHalfEF1_tightApprox`, `computeHalfEF1_approx_tight` |
| Algorithm 3 (`L663–691`) | `SpecialSettings.lean` | `BudgetInstance.uniformBudgetTimedWith`, `.uniformBudgetAlgWith`, `.uniformBudgetTimed`, `.uniformBudgetAlg`, `.uniformBudgetTimedWith_time_le` |
| Theorem 5.1 (`L694–717`) | `SpecialSettings.lean` | `BudgetInstance.uniformBudgetAlgWith_isEF1`, `BudgetInstance.uniformBudgetAlg_isEF1` |
| Algorithm 4 (`L731–749`) | `SpecialSettings.lean` | `BudgetInstance.twoAgentsTimedWith`, `.twoAgentsAlgWith`, `.twoAgentsTimed`, `.twoAgentsAlg`, `.twoAgentsLiteralAlgWith`, `.twoAgentsLiteralAlg` |
| Theorem 5.2 (`L752–807`) | `SpecialSettings.lean` / `Examples.lean` | `BudgetInstance.twoAgentsAlgWith_isEF1`, `.twoAgentsAlg_isEF1`; disproofs `twoAgentsLiteralAlgWith_not_ef1`, `twoAgentsLiteralAlg_not_ef1`, `twoAgentsInconsistentTieBreak_not_ef1` |
| Theorem 6.1 (`L826–848`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1With_isAlmostEF1`, `.computeHalfEF1GeneralWith_isAlmostEF1`, `.computeHalfEF1_isAlmostEF1`, `.computeHalfEF1_isAlmostEF1_minBudgetRatio`, `.computeHalfEF1General_isAlmostEF1` |
| Section 6.2: Budget-feasible MNW vs. full Nash product (`L853–860`) | `NashWelfare.lean` | `BudgetInstance.IsBudgetMaxNashWelfare`, `.exists_isBudgetMaxNashWelfare`, `.isBudgetMaxNashWelfare_iff_fullNashProduct_of_exists_pos`, `empty_fullNashProduct_max_not_almostEF1` |
| Theorem 6.2 (`L863–1003`) | `NashWelfare.lean` | `BudgetInstance.isBudgetMaxNashWelfare_isAlmostEF1`, `.isBudgetMaxNashWelfare_isAlmostEF1_minBudgetRatio`, `.fullNashProduct_max_isAlmostEF1`, `.fullNashProduct_max_of_exists_pos_isAlmostEF1` |
| Claim 6.1 (`L890–903`) | `NashWelfare.lean` | `BudgetInstance.minValRemoval_single_val_ge` |
| Claim 6.2 (`L944–965`) | `NashWelfare.lean` | `BudgetInstance.exists_minimal_subset_threshold` |
| Non-degenerate joint-hypothesis witnesses | `Examples.lean` | `witness_thm44_thm61`, `witness_thm51`, `witness_thm52`, `witness_thm62` |

## Formalization Notes

1. **Arbitrary vs. canonical tie-breaking in Algorithms 1, 3, and 4 (`main.tex:330–334, 677–682, 739–744`)**:
   Algorithms 1 and 3 and Theorems 4.4, 5.1, and 6.1 are formalized both over arbitrary valid minimum-value agent and maximum-density item selectors (`BudgetInstance.IsMinValAgentSelector`, `BudgetInstance.IsDensestItemSelector` in `Defs.lean`, via `*With` variants such as `computeHalfEF1With_isHalfEF1`, `computeHalfEF1GeneralWith_isHalfEF1`, `computeHalfEF1With_isAlmostEF1`, `computeHalfEF1GeneralWith_isAlmostEF1`, and `uniformBudgetAlgWith_isEF1`) and specialized to canonical smallest-index tie-breaking (`minValAgent`, `densestItem`). For Algorithm 4 (`Theorem 5.2`), `BudgetInstance.twoAgentsAlgWith_isEF1` proves exact EF1 for any valid Phase-1 agent tie-breaker `pickAgent`, any exact `(bundleVal, bundleSize)` tie flag `preferZero`, and any shared strict total order `itemLt` (`densestItemBy itemLt`) applied consistently across Phases 1 and 2; in `Examples.lean`, `twoAgentsInconsistentTieBreak_not_ef1` (`twoAgentsInconsistentCounterexample`, $B = (2, 2)$) proves that using inconsistent equal-density item tie-breakers between Phase 1 and Phase 2 can violate EF1.

2. **Algorithm 4 Line 741 (`argmin` vs. `argmax`) (`main.tex:741`, `arXiv:2106.14446`)**:
   In Algorithm 4, Line 741 prints $X_1 \leftarrow \arg\min_{X \in \{X'_1, X'_2\}} v(X)$ (breaking ties by smaller size), whereas the accompanying proof of Theorem 5.2 (`main.tex:768, 783, 791`) uses $v(X_1) = v(X'_1) \ge v(X'_2)$, corresponding to $\arg\max$ with the same smaller-size tie-breaker (so the remaining bundle $X'_2$ has larger size and remains tight for charity items). Under literal `argmin`, Algorithm 4 fails EF1 for every valid Phase 1 and Phase 2 tie-breaker and `preferZero` flag: we formalize the literal variant as `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsLiteralAlgWith` (and canonical `.twoAgentsLiteralAlg`) and prove `twoAgentsLiteralAlgWith_not_ef1` and `twoAgentsLiteralAlg_not_ef1` on `twoAgentsCounterexample` ($B = (9, 12)$, $s = (1, 3, 1, 7)$, $v = (26, 30, 9, 26)$), where literal Algorithm 4 outputs $X_1 = \{1\}$ ($v = 30$) and $X_2 = \{0, 2, 3\}$ ($s = 9 \le B_1$) and removing any single item from $X_2$ leaves value at least $35 > 30$. Replacing `argmin` with `argmax` (retaining smaller-size tie-breaking) yields `twoAgentsAlgWith` / `twoAgentsAlg`, for which Theorem 5.2 (`twoAgentsAlgWith_isEF1`, `twoAgentsAlg_isEF1`) holds in full generality (and succeeds on `twoAgentsCounterexample`, verified by `witness_thm52`).

3. **Nash Social Welfare (`main.tex:853–860, 869, 983`)**:
   Theorem 6.2 (`isBudgetMaxNashWelfare_isAlmostEF1`) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for all $\kappa > 0$ without invoking an external bound for $k < 6$: `case2_product_gt_one` verifies the strict product increase for all $k > 4$, while $1 - 4/k \le 0$ for $k \le 4$. To ensure $s(\Delta(Y)) \le s(Y) + B_j / k^4$ even in the presence of zero-value items, `minValRemoval` selects a removal subset minimizing $(v(\Delta), |\Delta|)$ lexicographically. Following `CslibFrontier`, `IsBudgetMaxNashWelfare` uses standard two-stage lexicographic maximization of `(posAgents.card, nashProduct)`; `isBudgetMaxNashWelfare_iff_fullNashProduct_of_exists_pos` proves exact equivalence with literal `fullNashProduct` maximization whenever a positive full product is budget-feasible (yielding `fullNashProduct_max_of_exists_pos_isAlmostEF1`), while `empty_fullNashProduct_max_not_almostEF1` gives an explicit $n = 3, m = 2$ ($m < n$) counterexample showing why literal `fullNashProduct = 0` maximization without the two-stage refinement admits `BundleAllocation.empty` and fails $(1 - 4\kappa^{-1/4})$-EF1.

4. **Proof-level refinements (statements unchanged)**:
   - *Section 4 (`main.tex:549, 552`)*: In Lemma 4.6, rather than relying on the intermediate assertions that items added later to $\overline{X}_j \setminus X_{j'}$ are no denser than every item in $X_i$ or that $l(j') > l(i)$ implies $s(X_{j'}) > B_i$ when $\overline{X}_j = X_{j'}$, the Lean proof directly applies Lemma 4.7 (`exists_erase_val_le_of_dense_prefix_gt`) to the suffix $T \setminus P$ via the maintained density-blocking invariant together with the multiset-replacement feasibility lemma `isFeasibleSizes_update_of_le`.
   - *Runtime accounting*: Explicit polynomial operation-count bounds are formalized via `Cslib.Algorithms.Lean.TimeM ℕ` across Algorithms 1–4.
