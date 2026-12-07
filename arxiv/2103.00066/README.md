# Formalization of `arxiv-2103.00066`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Waiter–Client triangle-factor game on the edges of the complete graph*
- **Author(s)**: Vojtěch Dvořák
- **Copyright**: Copyright © 2021 Vojtěch Dvořák (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00066 (`arXiv:2103.00066v1`); DOI: https://doi.org/10.1016/j.ejc.2021.103356; *European Journal of Combinatorics* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary

This formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open conjectures assumed. It formalizes every compiled theorem, proposition, lemma, observation, strategy, and corollary in `finalversion.tex`—including the Waiter existence statement (Section 1, line 98), the full two-sided Clemens et al. bounds (Theorem 1.1), and the verified asymptotic equality $\tau_{WC}(\mathcal{F}_{n,K_3\text{-fac}}, 1) = \frac{7}{6} n + o(n)$.

## Module Structure

### Reusable Library Modules (`PaperLib/`)
- `PaperLib.Combinatorics.PositionalGame.Duration`: bounded-round winning and delay predicates (`Combinatorics.PickerWinsWithin`, `Combinatorics.ChooserDelays`), finite bounded-round determinacy, optimal round counts (`Combinatorics.pickerMinRounds`, `Combinatorics.waiterClientMinRounds`), and stateful delay invariant lower bounds (`Combinatorics.le_waiterClientMinRounds_of_stateful_invariant_of_pickerWins`).
- `PaperLib.Combinatorics.SimpleGraph.TriangleFactor`: `SimpleGraph.IsTriangleFactor`, `SimpleGraph.HasTriangleFactor`, the connected edge-count lower bound `4|V| ≤ 3|E| + 3`, and full structural rigidity at equality (`3|E| + 3 = 4|V|`).

### Paper Formalization (`Papers/arxiv-2103.00066/`, namespace `Papers.arxiv_2103_00066`)
- `Defs.lean`: `clientGraph`, `triangleFactorFamily`, `pickerWins_triangleFactorFamily_three_dvd`, and `triangleFactor_minEdges_and_cycles` (Observation 2.1).
- `Board.lean`: `componentVerts`, `componentEdges`, `addEdge`, and bridge-component triangle-factor preservation.
- `GoodComponents.lean`: `GoodComponentState`, `IsGoodComponentTracking` (Definition 2.2), `seven_mul_le_six_mul_card_of_goodComponentTracking` (Observation 2.3), `IsCrucialEdge` (Definition 3.1), `reachable_of_isCrucialEdge` (Section 3, line 206), and `eq_of_isCrucialEdge_reachable` (Lemma 3.5).
- `WaiterStrategy.lean`: constructive proof that Waiter (`Picker`) wins for all `n ≥ 1521` with `3 ∣ n` (`pickerWins_triangleFactorFamily_of_large`, `exists_pickerWins_triangleFactorFamily`, Section 1, line 98) and concrete witness `pickerWins_triangleFactorFamily_witness` at `n = 1521`.
- `EssentialLemma.lean`: reverse-chronological play logs `GameRound`, `roundCrucialVerts` ($A_i$), `freshCrucialVerts` ($B_i$), `IsDifficultRound`, `three_le_card_componentVerts_inter_freshCrucialVerts` (Lemma 3.7 with Claims 3.8, 3.9, 3.10, and 3.11), and `six_le_card_freshCrucialVerts_of_isDifficultRound` (Corollary 3.12).
- `ClientStrategy.lean`: `clientStrategyChoice` / `IsClientStrategyLog` (Strategy 3.3), play-log forms of Observation 2.3 (`seven_mul_le_six_mul_card_of_isValidPlayLog`) and Lemma 3.5 (`eq_of_isCrucialEdge_reachable_of_isValidPlayLog`), `declaredGood_le_div_six_of_isClientStrategyLog` (Proposition 3.4), `seven_mul_le_six_mul_length_of_declaredGood_le`, `waiterClientMinRounds_triangleFactorFamily_ge` (Theorem 1.2, generalizing the explicit `3 ∣ n` hypothesis since `PickerWins` implies it), rational/real/`ChooserDelays` forms, and the lower bound of Theorem 1.1.
- `WaiterUpperBound.lean`: constructive `7`-round two-triangle macro-step proving `waiterClientMinRounds_triangleFactorFamily_le_add` ($\tau_{WC} \le \frac{7}{6} n + 1524^2$), the full two-sided Clemens et al. Theorem 1.1 (`clemens_triangleFactorFamily_bounds`), and `O(1)` / `o(n)` asymptotic equality (`isBigO_waiterClientMinRounds_sub_seven_sixths`, `isLittleO_waiterClientMinRounds_sub_seven_sixths`).
- `Main.lean`: integrated large-`n` lower/upper asymptotic theorems (`unbiased_triangleFactor_lower_bound_of_large`, `unbiased_triangleFactor_asymptotic`) and concrete intended-domain joint non-vacuity witness on $K_{1521}$ (`major_joint_witness_1521`).
