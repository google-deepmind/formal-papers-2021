# `g`-Invariant on Unary Hermitian Lattices over Imaginary Quadratic Fields with Class Number 2 or 3

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingbo Liu, *g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3* (`arXiv:2111.10825v3`).

## Formalization Notes

No mathematical divergences from the source paper. Every definition, lemma, explicit table entry (all 18 class-number-2 and 16 class-number-3 fields), and appendix classification is formalized faithfully against `arXiv:2111.10825v3`.

## Source & Attribution

- **Title**: *g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
- **Author(s)**: Jingbo Liu
- **Copyright**: Copyright © 2021 Jingbo Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10825v3 (`arXiv:2111.10825v3`); DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007; Journal of Algebra (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Summary

Let $E = \mathbb{Q}(\sqrt{-d})$ be an imaginary quadratic field for a positive squarefree integer $d$, with ring of integers $\mathcal{O}$. For each positive integer $m$, let $I_m$ be the free Hermitian lattice over $\mathcal{O}$ of rank $m$ equipped with an orthonormal basis. Let $\mathfrak{S}_d(1)$ denote the set of positive-definite integral unary Hermitian lattices over $\mathcal{O}$ representable by $I_m$ for some $m \ge 1$, and let $g_d(1)$ be the smallest positive integer $g$ such that every lattice in $\mathfrak{S}_d(1)$ is represented by $I_g$.

The formalization establishes:

- All structural definitions of Hermitian spaces, positive-definite integral lattices, representations, isometries, orthonormal lattices $I_m$, Gram matrices, freeness, scale, volume, discriminant, and unimodularity.
- The unimodular representability criterion (Section 1): a unimodular unary lattice $\mathfrak{U}v$ is representable by some $I_m$ if and only if $\mathfrak{U}$ is principal.
- The class-number-1 classification (Section 1): for all nine Heegner fields, every positive-definite integral unary Hermitian lattice belongs to $\mathfrak{S}_d(1)$, with $g_d(1) = 2$ for $d \in \{1, 2, 3, 7, 11\}$, $g_{19}(1) = 3$, and $g_d(1) = 4$ for $d \in \{43, 67, 163\}$.
- Lemmas 2.1, 2.2, 2.3, and 4.1 (congruence criteria for representations into $I_m$, minimal universal norm count $m_d$, divisibility scaling, and conjugate-ideal symmetry for class number 3).
- **Theorem 3.1 and Appendix 1 (Table 1)**: Complete classification of $\mathfrak{S}_d(1)$, exact values of $g_d(1)$, and unique non-free unimodular unary lattice representatives for all 18 imaginary quadratic fields of class number 2 ($g_d(1) = 3$ for $d \in \{5, 6, 15\}$; $g_d(1) = 4$ for the remaining 15 fields).
- **Theorem 4.2 and Appendix 2 (Table 2)**: Complete classification of $\mathfrak{S}_d(1)$, exact values of $g_d(1)$, and exact pairs of non-isometric non-free unimodular unary lattice representatives for all 16 imaginary quadratic fields of class number 3 ($g_{23}(1) = 3$, $g_{907}(1) = 5$ witnessed by $L_2^{81} \in \mathfrak{S}_{907}(1)$ not representable by $I_4$, and $g_d(1) = 4$ for the remaining 14 fields).

## Axioms

- **Strictly standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  All definitions, Lemmas 2.1–2.3 and 4.1, the unimodular representability criterion, the class-number-1 Heegner theorem (`classNumberOne_unary_summary`, `gInvariantUnary_heegner`), all 34 individual field theorems (`case_<d>_summary`, `gInvariantUnary_<d>`, `idealTwo_<d>_spec`, `idealTwoThree_<d>_spec`), the explicit 18-row and 16-row table theorems (`theorem_3_1_explicit`, `theorem_4_2_explicit`, `appendix_1_explicit`, `appendix_2_explicit`), and the intended-domain non-vacuity witnesses (`nonvacuity_classNumberTwo_witness`, `nonvacuity_classNumberThree_witness`) are proved strictly under standard Lean axioms.
- **Imported classical completeness pillar** (`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.imagQuad_classNumber_two_and_three_complete`):
  The universally quantified global statements over arbitrary positive squarefree $d$ satisfying $h(\mathbb{Q}(\sqrt{-d})) = 2$ or $3$ (`theorem_3_1`, `theorem_3_1_gInvariant`, `appendix_1`, `theorem_4_2`, `theorem_4_2_gInvariant`, `appendix_2`) additionally depend on the single classical completeness classification pillar `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.imagQuad_classNumber_two_and_three_complete` (Baker 1971, Stark 1975 for class number 2; Oesterlé 1985, Arno–Robinson–Wheeler 1998 for class number 3), accessed via `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumber_imagQuad_eq_two_iff` and `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumber_imagQuad_eq_three_iff` in `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber`. The soundness direction (that each of the 18 and 16 listed fields has class number 2 or 3, respectively) is proved directly under standard Lean axioms.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2111_10825`.

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1–2 (Foundations) | `Papers/arxiv_2111_10825/Defs.lean` | `ImagQuadField`, `ringConj`, `conjIdeal`, `omegaInt`, `mkInt`, `quadNormInt` |
| Section 1–2 (Hermitian lattices) | `Papers/arxiv_2111_10825/Basic.lean` | `HermitianSpace`, `IsPosDefIntegralLattice`, `BundledUnaryLattice`, `IsRepresentedBy`, `IsIsometric`, `orthonormalLattice`, `scaleIdeal`, `volumeIdeal`, `discriminant`, `IsUnimodular` |
| Section 1–2 (Unary lattices & `g_d(1)`) | `Papers/arxiv_2111_10825/Unary.lean` | `unarySpace`, `modelUnaryLattice`, `isRepresentedBy_orthonormal_iff_isPrincipal_of_unimodular`, `exists_isIsometric_modelUnaryLattice`, `IsInUnaryRepSet`, `gInvariantUnary` |
| Section 2 & 4 (Lemmas 2.1–2.3, 4.1) | `Papers/arxiv_2111_10825/Preliminaries.lean` | `lemma_2_1_mod_four_ne_three`, `lemma_2_1_mod_four_eq_three`, `minUniversalNormCount`, `minUniversalFreeRank_eq_minUniversalNormCount`, `isRepresentedBy_modelUnaryLattice_of_dvd`, `isRepresentedBy_conjIdeal_iff_of_mod_four_eq_three` |
| Section 3–4 (Representation & closure engines) | `Papers/arxiv_2111_10825/Engines.lean`, `Papers/arxiv_2111_10825/CaseEngines.lean` | Shifted mixed-sum / 3-square / 4-square engines, `not_isInUnaryRepSet_of_closureReach_false`, `not_isRepresentedBy_le_four_of_check`, `rep_of_residue_shifts_and_tables`, `classNumberTwo_case_summary`, `classNumberThree_case_summary` |
| Section 3, Cases 1–10 (`5 ≤ d ≤ 58`) | `Papers/arxiv_2111_10825/ClassNumberTwoA.lean` | `excl_<d>`, `idealTwo_<d>`, `case_<d>_summary`, `gInvariantUnary_<d>` |
| Section 3, Cases 11–18 (`91 ≤ d ≤ 427`) | `Papers/arxiv_2111_10825/ClassNumberTwoB.lean` | `excl_<d>`, `idealTwo_<d>`, `case_<d>_summary`, `gInvariantUnary_<d>` |
| Section 4, Cases 1–10 (`23 ≤ d ≤ 331`) | `Papers/arxiv_2111_10825/ClassNumberThreeA.lean` | `excl_<d>`, `idealTwo_<d>`, `idealThree_<d>`, `case_<d>_summary`, `gInvariantUnary_<d>` |
| Section 4, Cases 11–14 (`379 ≤ d ≤ 643`) | `Papers/arxiv_2111_10825/ClassNumberThreeB.lean` | `excl_<d>`, `idealTwo_<d>`, `idealThree_<d>`, `case_<d>_summary`, `gInvariantUnary_<d>` |
| Section 4, Cases 15–16 (`d = 883, 907`) | `Papers/arxiv_2111_10825/ClassNumberThreeC.lean` | `excl_883`, `case_883_summary`, `gInvariantUnary_883`, `excl_907`, `lattice_907_81_not_representedBy_le_four`, `case_907_summary`, `gInvariantUnary_907` |
| Section 1, Theorems 3.1 & 4.2, Appendices 1 & 2 | `Papers/arxiv_2111_10825/MainTheorems.lean` | `classNumberOne_unary_summary`, `gInvariantUnary_heegner`, `classNumberTwoTable`, `theorem_3_1_explicit`, `theorem_3_1`, `appendix_1`, `classNumberThreeTable`, `theorem_4_2_explicit`, `theorem_4_2`, `appendix_2` |

Reusable supporting theory is factored into:

- `PaperLib/NumberTheory/ClassFieldHecke/SmallClassNumber.lean`: Soundness proofs, sharpness counterexamples, and Baker–Stark / Oesterlé / Arno–Robinson–Wheeler completeness characterization for imaginary quadratic fields of class number 2 and 3.
- `PaperLib/NumberTheory/QuadraticForm/UniversalMixedSums.lean`: Universal mixed sums of polygonal numbers and squares (Sun's $2T_x + y^2 + z^2$, $2T_x + 2T_y + z^2$, $2x^2 + x + 3y^2 + y + 3z^2 + z$, and quaternary diagonal forms) proved under standard Lean axioms.
- `PaperLib/NumberTheory/QuadraticForm/HermiteFifteen.lean`: Hermite reduction at discriminant 15 and ternary quadratic norm representations for $\mathbb{Q}(\sqrt{-15})$ proved under standard Lean axioms.
