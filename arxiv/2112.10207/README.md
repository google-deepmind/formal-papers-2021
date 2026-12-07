# On the Non-Primality of Certain Symmetric Ideals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Bottom-Right Corner Entry in the Conjectured $r = 3$ Betti Table (Section 4.2)

- **Source location**: `main.tex` (`arXiv:2112.10207v1`),
  Section 4.2 (*Betti tables*), third TikZ Betti table ($r = 3$, line 682).
- **Note**: For the graded quotient $R / I_3^{(d)}$ of the $4$-variable polynomial ring
  $R = K[t_0, t_1, t_2, t_3]$ by $I_3^{(d)} = \langle (t_0 + t_S)^d : S \subseteq \{1, 2, 3\} \rangle$,
  the printed $r = 3$ Betti table lists the entry in row $j - i = 2d - 2$ and homological column
  $i = 4$ (i.e. $\beta_{4, 2d + 2}$) as $d(d - 1)/2$.
- **Explanation**: For every $d \ge 1$, the ideal $I_3^{(d)}$ contains $t_j^{2d - 1}$ for each
  $j \in \{0, 1, 2, 3\}$ (`X_pow_two_mul_sub_one_mem_subsetPowerIdeal`), so $R / I_3^{(d)}$ is
  finite-dimensional over $K$ (`moduleFinite_quotient_subsetPowerIdeal`). Consequently, the
  alternating sum of all graded Betti numbers in the minimal free resolution of $R / I_3^{(d)}$
  over $K[t_0, t_1, t_2, t_3]$ vanishes (`polyBettiMoment_zero_eq_zero_of_moduleFinite`). With the
  printed entries
  $$1 - 8 + \left(\frac{(d - 1)d}{2} + 4d + 6\right) - \bigl((d - 1)(d + 1) + 4d\bigr) + \frac{d(d - 1)}{2} = -d,$$
  the alternating sum is $-d \ne 0$ for every $d \ge 1$. Replacing the $(2d - 2, 4)$ corner entry
  $d(d - 1)/2$ with $d(d + 1)/2$ yields alternating sum $0$ for all $d \ge 1$ (and matches the
  Hilbert series numerator $(1 - t)^4 \sum_{m \ge 0} \dim_K (R / I_3^{(d)})_m t^m$ at $t^{2d + 2}$).
- **Lean counterexample & amended statement** (`Papers/arxiv-2112.10207/BettiTables.lean`):
  - `not_printedBettiTableR3At` proves `¬ PrintedBettiTableR3At K d` over every field `K` and
    every `1 ≤ d` (instantiated concretely at `K = ℚ` and `d = 3` in
    `not_printedBettiTableR3At_rat_three`).
  - `bettiTableR3Formula` and `BettiTableR3Conjecture` state the repaired $r = 3$ Betti table
    with `d * (d + 1) / 2` in row `2 * d - 2` and column `4`, whose alternating sum vanishes for
    every `1 ≤ d` (`alternatingSum_bettiTableR3Formula_eq_zero`).

### 2. Typographical Note in Lemma 2.3 (Section 2.2)

- **Source location**: `main.tex` (`arXiv:2112.10207v1`),
  Section 2.2, Lemma 2.3 (Anti-diagonal transposition, line 195).
- **Note**: In the illustrative display for the $m \times m$ upper-right submatrix $A_m$ of an
  $n \times n$ matrix $A$, the $(m, 2)$ entry is printed as $a_{m, n + m + 2}$ instead of
  $a_{m, n - m + 2}$. The formalization uses the exact index $(i, n - m + j)$ in
  `upperRightSubmatrix` (`Papers/arxiv-2112.10207/LinearAlgebra.lean`).

## Source & Attribution

- **Title**: *On the non primality of certain symmetric ideals*
- **Author(s)**: Hyung Kyu Jun
- **Copyright**: Copyright © 2021 Hyung Kyu Jun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10207 (`arXiv:2112.10207`, formalized version `arXiv:2112.10207v1`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, examples, and open
conjectures in Hyung Kyu Jun, *"On the non primality of certain symmetric ideals"*
(`arXiv:2112.10207v1`), isolated inside `namespace Papers.arxiv_2112_10207` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Main results**: Over any field $k$ of characteristic zero and any positive integer $n \ge 1$,
  for $f = g = (x_1 - x_2)^{2n - 1} \in R = k[x_0, x_1, \dots]$ and every finitary permutation
  $\sigma \in \mathfrak{S}$, we have $f \cdot \sigma(g) \in I(2n) = \langle (x_i - x_j)^{2n} \rangle$
  (`mul_rename_pow_sub_mem_symmetricDiffIdeal`) while $f \notin I(2n)$
  (`pow_sub_X_notMem_symmetricDiffIdeal`), showing directly that $I(2n)$ is not
  $\mathfrak{S}$-prime (`not_isSPrime_symmetricDiffIdeal_two_mul`). Combining this with the
  Nagpal–Snowden translation-elimination proof for odd exponents
  (`isSPrime_symmetricDiffIdeal_of_odd`) yields the full dichotomy
  `IsSPrime (symmetricDiffIdeal k N) ↔ Odd N` for all $N \ge 1$
  (`isSPrime_symmetricDiffIdeal_iff_odd`).
- **Contracted ideals & open conjectures**: All open conjectures in the preprint are stated as
  explicit `Prop` predicates (`ContractedIdealConjecture`, `MoreVariablesConjecture`,
  `BettiTableR2Conjecture`, and the repaired `BettiTableR3Conjecture`), accompanied by
  unconditional proofs for the base cases established in the paper ($N = 1, 2$ for the contracted
  ideal; $r = 1, 2$ for the subset-sum power conjecture; $r = 1$ for the graded Betti table).
  In Section 4.2, the printed $r = 3$ Betti table corner entry $d(d - 1)/2$ is refuted for every
  field $K$ and every $d \ge 1$, and replaced by $d(d + 1)/2$ (see `## Formalization Notes`).

## Module Map

| Source section (`arXiv:2112.10207v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1.1–1.2 (Def. 1.1, Thm. 1.2 setup, Ex. 1.4) | `Papers/arxiv-2112.10207/SymmetricIdeal.lean` | `boundedPermSubgroup`, `iSup_boundedPermSubgroup_eq_finitary`, `IsSIdeal`, `IsSPrime`, `symmetricDiffIdeal`, `pow_sub_X_notMem_symmetricDiffIdeal`, `four_squares_diff_identity`, `not_isSPrime_symmetricDiffIdeal_two` |
| §2.1–2.2 (Prop. 2.1, Rem. 2.2, Lem. 2.3) | `Papers/arxiv-2112.10207/LinearAlgebra.lean` | `binomialLowerMatrix`, `binomialLowerLeftSubmatrix`, `isUnit_binomialLowerLeftSubmatrix`, `binomialToeplitzMatrix`, `det_binomialToeplitzMatrix_pos`, `antiTranspose`, `upperRightSubmatrix`, `IsStrictlyLowerTriangular`, `existsUnique_strictlyLowerTriangular_sub_antiTranspose`, `exists_strictlyLowerTriangular_binomial_sylvester` |
| §1.1 (Thm. 1.2 odd direction: evaluation & translation elimination) | `Papers/arxiv-2112.10207/OddTranslation.lean` | `finTruncIdeal`, `finrank_finTruncQuot`, `ωIdeal`, `phiOdd`, `symmetricDiffIdeal_le_ker_phiOdd`, `exists_finitary_mul_phiOdd_ne_zero`, `localDiffIdeal`, `phiBarAlg`, `ker_phiOdd_le_symmetricDiffIdeal_of_ker_phiBar` |
| §1.1 (Thm. 1.2 odd direction: upper dimension bound) | `Papers/arxiv-2112.10207/OddDimensionBound.lean` | `localDiffIdeal_le_ker_phiBarAlg`, `phiBarQuot`, `finrank_localDiffQuot_le` |
| §1.1 (Thm. 1.2 odd direction: total derivation & odd primality) | `Papers/arxiv-2112.10207/OddPrimality.lean` | `ker_phiBarAlg_le_localDiffIdeal`, `isSPrime_symmetricDiffIdeal_of_odd` |
| §3.1–3.2 (Lem. 3.2, Rem. 3.3, Ex. 3.4, Rem. 3.5, Thm. 3.6, Conj. 3.7, §4.1 $r = 2$) | `Papers/arxiv-2112.10207/ContractedIdeal.lean` | `shiftedPowerIdeal`, `contractedShiftedIdeal`, `phiSymmetry`, `map_phiSymmetry_shiftedPowerIdeal`, `mem_contractedShiftedIdeal_of_isUnit_minors`, `monomialIdeal_le_contractedShiftedIdeal`, `xy_pow_mem_shiftedPowerIdeal`, `moreVariablesConjectureAt_two`, `example_four_identity`, `ContractedIdealConjecture`, `contractedIdealConjectureAt_one`, `contractedIdealConjectureAt_two` |
| §4.1–4.2 (Conj. 4.1, Betti tables for $r = 1, 2, 3$) | `Papers/arxiv-2112.10207/BettiTables.lean` | `subsetSumVar`, `shiftedSubsetSumVar`, `subsetPowerIdeal`, `MoreVariablesConjecture`, `prod_vars_pow_mem_subsetPowerIdeal_one`, `moduleFinite_quotient_subsetPowerIdeal`, `subsetPowerQuotientObj`, `subsetPowerBettiTableEntry`, `subsetPowerBettiTableEntry_one`, `BettiTableR2Conjecture`, `polyBettiMoment_zero_eq_zero_of_moduleFinite`, `not_printedBettiTableR3At`, `BettiTableR3Conjecture` |
| §1.1–1.2, §3.1 (Prop. 3.1, Thm. 1.3, Thm. 1.2 iff) | `Papers/arxiv-2112.10207/NonPrimality.lean` | `sub_pow_mul_sub_pow_mem_span_four_diff`, `prod_sub_pow_mem_four_diff_span`, `mul_rename_pow_sub_mem_symmetricDiffIdeal`, `not_isSPrime_symmetricDiffIdeal_two_mul`, `not_isSPrime_symmetricDiffIdeal_of_even`, `isSPrime_symmetricDiffIdeal_iff_odd` |
| Root re-export | `Papers/arxiv-2112.10207.lean` | Re-exports all modules in `Papers.arxiv_2112_10207` |
