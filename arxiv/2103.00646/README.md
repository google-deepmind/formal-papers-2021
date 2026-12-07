# Partitioned difference families: the storm has not yet passed (`arXiv:2103.00646`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Partitioned difference families: the storm has not yet passed*
- **Author(s)**: Marco Buratti, Dieter Jungnickel
- **Copyright**: Copyright © 2021 Marco Buratti, Dieter Jungnickel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00646 (`arXiv:2103.00646v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, theorems, corollaries, examples, and counterexamples in `main.tex` (`arXiv:2103.00646`) under standard Lean axioms.

## Module Map

### `Papers/arxiv_2103_00646/`

- `Papers/arxiv_2103_00646.lean` — Top-level export module importing all paper submodules.
- `Papers/arxiv_2103_00646/Defs.lean` — General `(v, K, λ)`-difference families (`IsGeneralDifferenceFamily`), uniform disjoint difference families (`IsDisjointDifferenceFamily`), partitioned difference families (`IsPartitionedDifferenceFamily`), singleton extension (`IsDisjointDifferenceFamily.exists_partitioned_extension`), the direct-product ring `R_v` (`RingOfPrimePowers`), and row-oriented difference matrices / homogeneous difference matrices (`IsRowDifferenceMatrix`, `IsHomogeneousDifferenceMatrix`, `exists_isHomogeneousDifferenceMatrix_iff_exists_isRowDifferenceMatrix_succ`).
- `Papers/arxiv_2103_00646/BurattiFurino.lean` — Section 1: semiregular automorphism actions and orbits (`IsSemiregularOnNonzero`, `nonzeroAutOrbits`), Theorem 1.1 (`buratti_disjointDifferenceFamily`, `buratti_disjointDifferenceFamily_split`), and Corollary 1.2 (`furino_zmod_ddf`, `furino_zmod_ddf_half`, `furino_piFiniteField_ddf`, `furino_piFiniteField_ddf_half`, `furino_ringOfPrimePowers_ddf`, `furino_ringOfPrimePowers_ddf_half`).
- `Papers/arxiv_2103_00646/Result1Composition.lean` — Subsection 2.1: Theorem 2.1 (`isDisjointDifferenceFamily_composition`, `exists_composition_ddf_of_hdm`, `exists_composition_ddf`), Ingredients (i)–(iii) (`isDisjointDifferenceFamily_erase_zero`, `ingredient_i_zmod_ddf`, `ingredient_iii_piFiniteField_dm`, `ingredient_iii_ringOfPrimePowers_dm`), Strengthened Result 1 (`result1_strengthened`, `result1_piFiniteField`), and Result 1 (`result1_paper`).
- `Papers/arxiv_2103_00646/Result2Explicit.lean` — Subsection 2.2: associate classes (`associateClass`, `associated_iff_support_eq`, `card_associateClass`), explicit construction (`explicitGen`, `explicitSubgroup`, `explicitSlice`, `explicitSigma`, `explicitRepSet`, `explicitBlock`, `isDisjointDifferenceFamily_explicitDDF`), Result 2 (`result2`), and the `v = 1729, k = 3` example (`example1729_card_repSet`, `example1729_isDDF`, `example1729_isDDF_ringOfPrimePowers`, `example1729_choice_count`).
- `Papers/arxiv_2103_00646/Result3AndDDS.lean` — Subsection 2.3 and Section 3: proportional difference-set non-existence (`proportional_differenceSet_trivial_or_one`, `proportional_differenceSet_eq_triple_or_one`), refutation of Result 3 of `[AMC]` (`not_exists_result3_differenceSet`, `not_exists_result3_differenceSet_zmodProd`, `not_result3_paper_statement`), validity in the Singer case (`exists_result3_singer_case`), analysis of Example 3.10 of `[AMC]` (`not_exists_isDifferenceSet_170_42_10`, `example_170_dds_involution_count`, `exists_dds_zmod_170`), Theorem 3.1 (`isDivisibleDifferenceSet_prod_univ`, `exists_dds_prod_of_ds`) plus surjective-homomorphism pullback (`isDivisibleDifferenceSet_preimage_of_surjective`), and Result 3* (`result3_star`, `result3_star_paper`).

### Supporting `PaperLib` Modules

- `PaperLib/Combinatorics/DifferenceSet/Divisible.lean` — Canonical `Finset.IsDivisibleDifferenceSet` / `Finset.IsMulDivisibleDifferenceSet` API, counting identity, bridges to relative and ordinary difference sets, translate and isomorphism invariance, and concrete witnesses.
- `PaperLib/Combinatorics/DifferenceSet/SingerHyperplaneExt.lean` — General `d`-dimensional Singer hyperplane `(v, k, λ)`-difference sets in `ZMod ((q ^ d - 1) / (q - 1))` for all prime powers `q` and `d ≥ 2`.
