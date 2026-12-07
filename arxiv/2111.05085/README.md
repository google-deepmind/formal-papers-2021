# $S$-Unit Values of $G_n + G_m$ in Function Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Sebastian Heintze**, *$S$-unit values of $G_n + G_m$ in function fields*, `arXiv:2111.05085v1`,
> *Publ. Math. Debrecen* 102 (2023), 429–437 (`DOI: 10.5486/PMD.2023.9439`).

## Source & Attribution

- **Title**: *$ S $-unit values of $ G_n + G_m $ in function fields*
- **Author(s)**: Sebastian Heintze
- **Copyright**: Copyright © 2021 Sebastian Heintze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05085v1 (`arXiv:2111.05085v1`); DOI: https://doi.org/10.5486/PMD.2023.9439; Publ. Math. Debrecen 102 (2023), 429-437
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, preliminary lemma, theorem, and the multi-summand generalization of the
compiled source `main.tex` (`arXiv:2111.05085v1`) is formalized
inside `namespace Papers.arxiv_2111_05085` entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`TauCeti.IsFunctionField`, `TauCeti.Place`, `TauCeti.Place.sUnits`, `TauCeti.Divisor.globalHeight`,
`TauCeti.Divisor.extGlobalHeight`, `TauCeti.Divisor.brownawell_masser_isAlgClosed`,
`TauCeti.IsMulIndepModConstants`, and `LinearRecurrence`), and naturally generalized from
$\mathbb{C}$ to any algebraically closed field $k$ of characteristic zero.

## Formalization Notes

1. **Lemma 4 (part (b), `main.tex:195-203`, `arXiv:2111.05085v1`)**:
   Under the paper's explicit convention $\mathcal{H}(0) = \infty$ (`main.tex:195`), Lemma 4(b)
   asserts $\mathcal{H}(f) - \mathcal{H}(g) \le \mathcal{H}(f + g) \le \mathcal{H}(f) + \mathcal{H}(g)$
   for all $f, g \in F^*$ without excluding $f + g = 0$. Whenever $f + g = 0$, both $f$ and $g$
   belong to $F^*$ while $\mathcal{H}(f + g) = \mathcal{H}(0) = \infty \not\le \mathcal{H}(f) + \mathcal{H}(g)$.
   The concrete `RatFunc ℂ` counterexample `Papers.arxiv_2111_05085.height_add_upper_bound_counterexample`
   in [`Heights.lean`](Papers/arxiv_2111_05085/Heights.lean) witnesses $f = X$ and $g = -X$ in $\mathbb{C}(X)^*$, where
   `TauCeti.Divisor.extGlobalHeight` satisfies $\mathcal{H}(f + g) = \top \not\le \mathcal{H}(f) + \mathcal{H}(g)$.
   The lower bound $\mathcal{H}(f) - \mathcal{H}(g) \le \mathcal{H}(f + g)$ holds unconditionally on
   $F^*$ (`extGlobalHeight_le_add_right`), and the upper bound holds under the nonvanishing guard
   $f + g \neq 0$ (`height_properties`, `TauCeti.Divisor.extGlobalHeight_add_le`). All downstream
   applications in the paper avoid $f + g = 0$ and are formalized without modification.
2. **Lemma 4 (part (f), `main.tex:195-207`, `arXiv:2111.05085v1`)**:
   Under the convention $\mathcal{H}(0) = \infty$ (`main.tex:195`), Lemma 4(f) asserts
   $\mathcal{H}(A(f)) = \deg A \cdot \mathcal{H}(f)$ for all $f \in F^*$ and
   $A \in \mathbb{C}[T] \setminus \{0\}$ without requiring $A(f) \neq 0$. If $f \in \mathbb{C}^*$
   is a root of $A$, then $A(f) = 0$ gives $\mathcal{H}(A(f)) = \infty \neq 0 = \deg A \cdot \mathcal{H}(f)$.
   The concrete `RatFunc ℂ` counterexample `Papers.arxiv_2111_05085.height_aeval_counterexample`
   in [`Heights.lean`](Papers/arxiv_2111_05085/Heights.lean) witnesses $f = 1 \in \mathbb{C}(X)^*$ and $A(T) = T - 1 \in \mathbb{C}[T] \setminus \{0\}$.
   Requiring $A(f) \neq 0$ (`height_properties`, `TauCeti.Divisor.extGlobalHeight_aeval`) — which
   holds automatically whenever $f \notin \mathbb{C}$ (`height_aeval_of_notMem_range`) — restores
   the identity.
3. **Remark 3 / Eq. (1) (`main.tex:173-187`, `arXiv:2111.05085v1`)**: When merging two
   summands sharing a characteristic root via $n_1 = n_2 + b$, the combined summand acquires Binet
   coefficients $f_i(1 + \alpha_i^b)$ differing from those of the remaining summands. The formal
   proof in `MultiSummands.lean` (`exists_bound_polyTwisted_add_const_sum_mem_sUnitSet`) carries out
   the induction on $t$ over arbitrary nonzero polynomial twists $A_p(\alpha_i) \in \mathbb{N}[X] \setminus \{0\}$
   and an additive constant shift $c \in F$, specializing cleanly to Remark 3
   (`exists_bound_sum_mem_sUnitSet`, `exists_bound_sup_le_of_sum_mem_sUnitSet`).

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2111_05085/...`) | Main declarations |
| :--- | :--- | :--- |
| Sections 1–2 (`main.tex:97-142`) | `Defs.lean` | `sUnitSet`, `enlargePlacesByUnits`, `sum_ord_eq_zero`, `AreMulIndepModConstants`, `SimpleLinearRecurrence`, `toLinearRecurrence`, `isSolution_toLinearRecurrence`, `SimpleLinearRecurrence.IsNondegenerate`, `SimpleLinearRecurrence.shiftSum` |
| Section 3 (Lemma 4, Theorem 5, Lemma 6, `main.tex:191-237`) | `Heights.lean` | `height_properties`, `height_aeval_of_notMem_range`, `extGlobalHeight_le_add_right`, `height_add_upper_bound_counterexample`, `height_aeval_counterexample`, `IsMinimalVanishingSubsum`, `brownawellMasserBound`, `brownawellMasser_sUnitSet`, `sup_height_le_brownawellMasserBound`, `quotOfIndepBound`, `max_le_quotOfIndepBound`, `exists_bound_of_mulIndep_height_div_le` |
| Section 2 & 4 (Theorem 1, `main.tex:145-155, 243-270`) | `OneSummand.lean` | `exists_partition_minimalVanishingSubsum`, `exists_same_or_cross_part_of_partition`, `sameExpBound`, `oneSummandBound`, `le_oneSummandBound_of_mem_sUnitSet`, `exists_bound_of_mem_sUnitSet` |
| Section 2 & 4 (Theorem 2, `main.tex:159-169, 274-343`) | `TwoSummands.lean` | `maxCoeffHeight`, `maxRootHeight`, `minRootHeight`, `twoSummandsExpDiffBound`, `twoSummandsCrossExpBound`, `enlargePlacesForShiftSum`, `twoSummandsShiftSumBound`, `twoSummandsIndepBound`, `twoSummandsBound`, `le_twoSummandsBound_of_add_mem_sUnitSet`, `exists_bound_add_mem_sUnitSet`, `twoSummands_nonvacuity_witness` |
| Section 2 (Remark 3 / Eq. (1), `main.tex:173-187`) & witnesses | `MultiSummands.lean` | `exists_bound_polyTwisted_add_const_sum_mem_sUnitSet`, `exists_bound_sum_mem_sUnitSet`, `exists_bound_sup_le_of_sum_mem_sUnitSet`, `joint_nonvacuity_ratFunc_complex`, `nondegeneracy_sharpness_ratFunc_complex`, `mulIndep_sharpness_ratFunc_complex` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system Papers.arxiv_2111_05085`
