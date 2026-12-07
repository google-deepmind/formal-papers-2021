# Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zachary Hoelscher, *Semicomplete Arithmetic Sequences, Division of
Hypercubes, and the Pell Constant*, `arXiv:2102.07083v1` (*The PUMP Journal of Undergraduate
Research*, 4 (2021), 108–116).

## Source & Attribution

- **Title**: *Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant*
- **Author / Creator**: Zachary Hoelscher
- **Source**: `arXiv:2102.07083v1` — https://arxiv.org/abs/2102.07083 (*The PUMP Journal of
  Undergraduate Research*, 4 (2021), 108–116)
- **Copyright**: Copyright © 2021 Zachary Hoelscher (retained under the source license).
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode). Per Section 5 of CC BY 4.0, the source
  work is provided as-is without warranties of any kind (disclaimer of warranties).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2102_07083.lean` and
  `Papers/arxiv_2102_07083/` together with `README.md` constitute an AI-generated formalization in
  Lean 4 adapted from the source paper above.
- **Non-Endorsement Notice**: Attribution to the original author is provided in compliance with
  CC BY 4.0 and does not imply endorsement by Zachary Hoelscher of this formalization or its
  authors.

## Mathematical Scope

All definitions, intermediate identities, and theorems in the compiled LaTeX source
(`main.tex`, `arXiv:2102.07083v1`) are formalized in Lean 4 inside
`namespace Papers.arxiv_2102_07083` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero `megatheorem` or custom axioms:

1. **Semicomplete Sequences and Arithmetic Progression Classification (Theorem 1.0.1, Sections 1–2)**:
   For a strictly increasing sequence of positive integers $\{u_i\}_{i \ge 0}$ and $j > 2$, let
   $G = \sum_{i = 0}^{j - 1} u_i / j \in \mathbb{Q}$. The sequence is *semicomplete*
   (`IsSemicompleteIntSeq`, `IsSemicompleteSeq`) if every positive integer $k < \lfloor G \rfloor$
   is a sum of distinct terms drawn from $\{u_0 / j, \dots, u_{j - 1} / j\}$. Theorem 1.0.1
   (`isSemicompleteSeq_and_isArithmeticSeq_iff`,
   `isSemicompleteIntSeq_and_isArithmeticIntSeq_iff`) proves that the only semicomplete arithmetic
   sequences are $\{1, 3, 5, 7, 9, \dots\}$, $\{2, 3, 4, 5, 6, \dots\}$, and
   $\{1, 2, 3, 4, 5, \dots\}$, and establishes that $\{1, 3, 5, \dots\}$ and $\{2, 3, 4, \dots\}$
   are semicomplete without being complete in Brown's sense (`not_isStronglyCompleteSeq_odd`,
   `not_isStronglyCompleteSeq_add_two`).
2. **Geometric Division of Hypercubes by Hyperplanes (Theorem 1.0.2 & Conjecture 1.0.3, Section 3)**:
   The $M$-dimensional closed unit hypercube $[0, 1]^M \subseteq \mathbb{R}^M$ (`unitHypercube M`)
   and its interior $(0, 1)^M$ (`openUnitHypercube M`) are cut by $N - 1$ genuine affine
   hyperplanes (`IsGenuineArrangement`), counting topological connected components of the open and
   closed cut complements (`hypercubeCutPieceCount`,
   `natCard_connectedComponents_closedHypercubeCutComplement`) and proving closed-polytope coverage
   of $[0, 1]^M$ (`iUnion_closure_strictSignCell_eq_unitHypercube`). Combining Buck's arrangement
   region upper bound (`hypercubeCutPieceCount_le_sum_choose`) with an explicit rescaled
   Vandermonde-polynomial arrangement inside $(0, 1)^M$
   (`exists_isGenuineArrangement_hypercubeCutPieceCount_eq`), we prove that the supremum piece count
   $C_M^N$ (`hypercubePieces M N`) equals $\sum_{k = 0}^M \binom{N - 1}{k}$ for all $M \ge 1$ and
   $N \ge 1$ (`hypercubePieces_eq_sum_choose`), establish all Section 3 recurrence, polynomial,
   prefix-sum, and strict threshold identities for $M = 1, 2, 3, 4$, and prove **unconditionally for
   every $M \ge 1$** that $\{C_M^N\}_{N \ge 1}$ is both Brown-complete and semicomplete
   (`isStronglyCompleteSeq_hypercubePieces`, `isSemicompleteSeq_hypercubePieces`,
   `hypercubeSemicompleteConjecture`), resolving Conjecture 1.0.3 in general and yielding Theorem
   1.0.2 ($M \in \{1, 2, 3, 4\}$,
   `isSemicompleteSeq_hypercubePieces_of_mem_one_two_three_four`).
3. **Odd-Numerator Generating Function and $q$-Series Identity for the Pell Constant (Theorem 1.0.4 &
   Conjecture 1.0.5, Section 4)**:
   Hoelscher's finite double $q$-series $F(q)$ (`pellQSeries`) is defined directly over $\mathbb{C}$
   using complex fractional powers and Gaussian $q$-binomial coefficients (`QAnalogue.qBinom`, with
   finite-product quotient representation `qBinom_eq_prod_one_sub_pow_div`) and proved equal to
   $\frac{q}{q + 1} (-1/q; q^2)_{j + 1} = \prod_{n = 1}^j (1 + q^{2n - 1})$ for all
   $q \in \mathbb{C} \setminus \{0, -1\}$ (`pellQSeries_eq_qPochhammer`, `pellQSeries_eq_prod_odd`).
   Evaluating at $q = -1/2$ yields $\mathcal{P}_{\mathrm{Pell}} = 1 - \lim_{j \to \infty} F(-1/2)$
   (`tendsto_one_sub_pellQSeries_neg_half`, `tendsto_one_sub_re_pellQSeries_neg_half`) together with
   the five-decimal enclosure $0.58057 < \mathcal{P}_{\mathrm{Pell}} < 0.58058$
   (`pellConstant_gt_58057`, `pellConstant_lt_58058`). Conjecture 1.0.5 on unimodality or bimodality
   of the multiple-of-$j$ coefficients of $\prod_{n = 1}^j (1 + q^{2n - 1})$ remains open in general
   and is stated as the explicit `Prop` predicate `OddMultipleModeConjecture`, accompanied by
   palindromic symmetry (`oddSubsetSumCount_symm`), generating-polynomial extraction
   (`oddMultipleGeneratingPoly`, `coeff_oddMultipleGeneratingPoly`,
   `oddMultipleGeneratingPoly_eq_sum_filter`), zero-index mode preservation
   (`isUnimodal_zero_cons_oddMultipleCoeffs_iff`, `isBimodal_zero_cons_oddMultipleCoeffs_iff`), and
   verified unimodal ($j = 4$) and strictly bimodal ($j = 6$) benchmark cases.

## Formalization Notes

None.

## Section-to-Module Mapping

All declarations below reside inside `namespace Papers.arxiv_2102_07083`:

| Source Section (`arXiv:2102.07083v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`Introduction`: Eqs. 1.0.1, 1.0.3, semicomplete definition) | `Papers/arxiv_2102_07083/Defs.lean` | `intFractionSeriesSum`, `fractionSeriesSum`, `floor_intFractionSeriesSum_eq_ediv`, `floor_fractionSeriesSum_eq_div`, `IsSemicompleteIntSeq`, `IsSemicompleteSeq`, `isSemicompleteIntSeq_natCast_iff` |
| Section 1 (`Introduction`: prefix subset-sum, image-subset, and Brown bridges) | `Papers/arxiv_2102_07083/SemicompleteAPI.lean` | `isSemicompleteIntSeq_iff_finset_image`, `isSemicompleteSeq_iff_finset_image`, `isSemicompleteSeq_iff_prefixSubsetSums`, `two_le_floor_fractionSeriesSum_of_strictMono_pos`, `IsStronglyCompleteSeq.isSemicompleteSeq`, `isSemicompleteSeq_two_pow`, `not_isSemicompleteSeq_two_mul_succ` |
| Sections 1–2 (`Theorem 1.0.1` & proof, Eq. 1.0.2, Eqs. 2.0.1–2.0.5) | `Papers/arxiv_2102_07083/ArithmeticSequences.lean` | `IsArithmeticIntSeq`, `IsArithmeticSeq`, `sum_Icc_two_mul_sub_one`, `sum_Icc_two_mul_sub_one_div`, `prefixSubsetSums_add_two`, `fractionSeriesSum_add_two`, `not_exists_intCast_add_two_sum_sub_one_div`, `isSemicompleteSeq_add_two`, `prefixSubsetSums_odd`, `isSemicompleteSeq_odd`, `isSemicompleteSeq_and_isArithmeticSeq_iff`, `isSemicompleteIntSeq_and_isArithmeticIntSeq_iff` |
| Sections 1 & 3 (Geometric hypercube model and Buck/Vandermonde formula) | `Papers/arxiv_2102_07083/HypercubeGeometry.lean` | `unitHypercube`, `openUnitHypercube`, `IsGenuineArrangement`, `hypercubeCutComplement`, `closedHypercubeCutComplement`, `strictSignCell`, `connectedComponentsEquivStrictSignCell`, `hypercubeCutPieceCount`, `iUnion_closure_strictSignCell_eq_unitHypercube`, `hypercubeCutPieceCount_le_sum_choose`, `exists_isGenuineArrangement_hypercubeCutPieceCount_eq`, `hypercubePieces`, `hypercubePieces_eq_sum_choose` |
| Sections 1 & 3 (`Theorem 1.0.2`, `Conjecture 1.0.3`, Eqs. 3.0.1–3.0.15) | `Papers/arxiv_2102_07083/HypercubeDivision.lean` | `hypercubePieces_recurrence`, `hypercubePieces_one`, `hypercubePieces_two_rat`, `hypercubePieces_two_values`, `hypercubePieces_three_rat`, `hypercubePieces_four_rat`, `sum_hypercubePieces_two_rat`, `sum_hypercubePieces_three_rat`, `sum_hypercubePieces_four_rat`, `hypercubePieces_two_succ_lt_sum_iff`, `hypercubePieces_three_succ_lt_sum_iff`, `hypercubePieces_four_succ_lt_sum_iff`, `isStronglyCompleteSeq_hypercubePieces`, `isSemicompleteSeq_hypercubePieces`, `HypercubeSemicompleteConjecture`, `hypercubeSemicompleteConjecture`, `isSemicompleteSeq_hypercubePieces_of_mem_one_two_three_four` |
| Sections 1 & 4 (`Theorem 1.0.4`, Eqs. 1.0.4–1.0.6, `Conjecture 1.0.5`, Eqs. 4.0.1–4.0.13) | `Papers/arxiv_2102_07083/PellConstant.lean` | `qBinom_eq_prod_one_sub_pow_div`, `qBinom_eq_zero_of_lt`, `pellQSeries`, `pellQSeries_eq_qPochhammer`, `pellQSeries_eq_prod_odd`, `pellConstant`, `tendsto_one_sub_pellQSeries_neg_half`, `tendsto_one_sub_re_pellQSeries_neg_half`, `pellConstant_gt_58057`, `pellConstant_lt_58058`, `oddSubsetSumCount`, `prod_one_add_X_pow_odd`, `oddSubsetSumCount_symm`, `IsUnimodal`, `IsBimodal`, `oddMultipleCoeffs`, `oddMultipleGeneratingPoly`, `OddMultipleModeConjecture`, `isUnimodal_oddMultipleCoeffs_four`, `isBimodal_oddMultipleCoeffs_six` |
| Paper umbrella | `Papers/arxiv_2102_07083.lean` | Re-exports all six submodules above |
