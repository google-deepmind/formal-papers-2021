# The Pre-Pieri Rules (`arXiv:2110.03108`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Darij Grinberg, *The pre-Pieri
rules* (`arXiv:2110.03108v2`, staged preprint `prepieri.tex`, revised
2026-05-21), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor discrepancies and sharpness checks relative to the compiled LaTeX
source `prepieri.tex` (Darij Grinberg, *The pre-Pieri rules*, `arXiv:2110.03108v2`, staged
preprint revised 2026-05-21; active short-version compilation with `verlong` and `noncompile`
excluded).

### 1. Literal third-row subscript in Example 4.2 (Section 4.1)

- **Source location**: `prepieri.tex`, lines 4397–4404 (specifically line 4402, Example 4.2,
  $n = 3, p = 2$, Section 4.1).
- **Note**: In the second display of the right-hand $3 \times 3$ matrix (lines 4397–4404), the
  third row literally prints second subscript `2`
  ($h_{\alpha_3 + 1,\, 2},\ h_{\alpha_3 + 3,\, 2},\ h_{\alpha_3 + 4,\, 2}$) rather than `3`
  ($h_{\alpha_3 + 1,\, 3},\ h_{\alpha_3 + 3,\, 3},\ h_{\alpha_3 + 4,\, 3}$), whereas the first
  display (lines 4274–4281) and lines 4272–4273 specify $(h_{\alpha_i + \xi_j,\, i})_{i,j \in [3]}$.
- **Lean counterexample**: `Papers.arxiv_2110_03108.second_pre_pieri_example_three_two_literal_counterexample`
  in [`SecondPrePieri.lean`](Papers/arxiv_2110_03108/SecondPrePieri.lean). Taking $R = \mathbb{Z}$, $\alpha = (0, 0, 0)$,
  and setting $h_{1, 1} = h_{3, 2} = h_{4, 3} = 1$ with all other $h_{k, i} = 0$, the first two
  left-hand row-determinants vanish (row $1$ is zero) and the third equals
  $\mathrm{rowdet}(I_3) = 1$, whereas the literally printed right-hand matrix has identical second
  and third rows $(0, 1, 0)$ and hence row-determinant $0 \neq 1$.
- **Intended statement**: `Papers.arxiv_2110_03108.second_pre_pieri_example_three_two` in
  [`SecondPrePieri.lean`](Papers/arxiv_2110_03108/SecondPrePieri.lean) proves the $3 \times 3$ identity over an arbitrary
  associative ring $R$ with the intended third-row second subscript `3` (`0`-based row index `2`).

### 2. Sharpness of the tail-row vanishing hypothesis in Corollary 4.12

- **Source location**: `prepieri.tex`, lines 7526–7563 (Corollary 4.12, Section 4.3).
- **Note**: Corollary 4.12 assumes $h_{k, i} = 0$ for all $k < 0$ and all $i > q$ (where
  $q = n - p$), matching the hypothesis of Corollary 4.9. For $p \ge 2$, this condition cannot
  be weakened to the single-row condition $h_{k, n} = 0$ ($k < 0$).
- **Lean sharpness check**: `Papers.arxiv_2110_03108.cor_pre_pieri2_4_counterexample` in
  [`SecondCorollaries.lean`](Papers/arxiv_2110_03108/SecondCorollaries.lean). Taking $R = \mathbb{Z}$, $n = 3$, $p = 2$,
  $q = 1$, $\mu = (0, 0, 0)$, and setting $h_{2, 1} = h_{-1, 2} = h_{1, 3} = 1$ with all other
  $h_{k, i} = 0$ satisfies $h_{k, 3} = 0$ for every $k < 0$ and $\mu_2 = \mu_3 = 0$, while
  $s_{\overline{\mu}} \cdot e_{2, 1} = 0 \cdot 0 = 0$ and
  $\sum_{\beta \in \{0, 1\}^3,\, |\beta| = 2} s_{\mu + \beta} = 0 + (-1) + 0 = -1 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2110_03108.second_pre_pieri_schur` (and its commutative
  specialization `Papers.arxiv_2110_03108.second_pre_pieri_schur_comm`) in
  [`SecondCorollaries.lean`](Papers/arxiv_2110_03108/SecondCorollaries.lean) proves Corollary 4.12 over an arbitrary
  associative ring $R$ under $h_{k, i} = 0$ for all $k < 0$ and all $i > q$ (in `0`-based
  indexing, `n - p ≤ (i : ℕ)`).

### Minor typographical notes (no effect on formal statements)

The following typographical slips in compiled prose do not affect any formal statement:

- `prepieri.tex`, line 4340 (Example 4.2, Section 4.1): writes "$2$-tuples" instead of
  "$3$-tuples".
- `prepieri.tex`, line 3846 (Proof of Proposition 3.8): writes $m \in \{0, 1, \dots, n\}$ where
  Corollary 3.5 is applied with $n + 1$, so $m \in \{0, 1, \dots, n + 1\}$ is used in the
  expansion.

## Source & Attribution

- **Title**: *The pre-Pieri rules*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication (no copyright claimed in the source preprint).
- **Source**: https://arxiv.org/abs/2110.03108 (`arXiv:2110.03108v2`; arXiv math.CO (2026); staged
  TeX source `prepieri.tex` revised 2026-05-21, active short version with `verlong` and `noncompile`
  excluded)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

Every compiled definition, lemma, proposition, theorem, and corollary in Sections 1–5 of
`prepieri.tex` is formalized faithfully over arbitrary associative rings
`[Ring R]` (specializing to `[CommRing R]` only where the paper does), using:

- `PaperLib.LinearAlgebra.Matrix.NoncommDet` for the row-ordered noncommutative determinant
  `Matrix.ncDet`, and
- `PaperLib.Combinatorics.NoncommSymmetricFunction.Immaculate` for the algebra `NSym k` of
  noncommutative symmetric functions, its generators `NSym.HGen`, and immaculate functions
  `NSym.immaculate`.

All paper-specific declarations live in `namespace Papers.arxiv_2110_03108` and are re-exported
by the root module [`Papers/arxiv_2110_03108.lean`](Papers/arxiv_2110_03108/)
(`Papers.arxiv_2110_03108`).

| Module | Source section (`prepieri.tex`) | Key Lean declarations (`Papers.arxiv_2110_03108.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2110_03108/Defs.lean) | Section 1 (`Notations`), Section 2.2 (Definition 2.3, Proposition 2.4, Proposition 2.5, Definition 2.6, Lemma 2.7, Lemma 2.12), Section 4.2 (Definition 4.4) | `tupleSum`, `tupleSum_add`, `permAct`, `tupleSum_permAct`, `permAct_ne_of_injective`, `iverson`, `iverson_ge_eq_ge_add_one`, `covers01`, `permTuple`, `natTupleSum`, `intTupleNatSum`, `zeroOneTupleSum`, `prePieriMatrix`, `prePieriT`, `schurDet`, `firstShiftTuple`, `secondShiftTuple` |
| [`BlockTriangular.lean`](Papers/arxiv_2110_03108/BlockTriangular.lean) | Section 3.1 (Lemma 3.2 + Example 3.3), Section 4.3 (Lemma 4.10 + footnote + Example 4.11) | `ncDet_succ_row_last`, `ncDet_succ_eq_mul_last_of_last_row_zero`, `ncDet_eq_mul_last_of_last_row_zero`, `ncDet_block_upperTriangular`, `ncDet_fin_three_last_row_zero`, `ncDet_fin_four_block_upperTriangular` |
| [`FirstPrePieri.lean`](Papers/arxiv_2110_03108/FirstPrePieri.lean) | Section 2 (Theorem 2.1, Example 2.2, Lemma 2.8, Lemma 2.9, Lemma 2.11) | `exists_permAct_of_subset_init`, `det_iverson_ge_eq_sum_perm`, `det_iverson_ge_eq_sum_nonneg`, `first_pre_pieri_rule`, `first_pre_pieri_rule_nat`, `first_pre_pieri_example_two_two` |
| [`FirstCorollaries.lean`](Papers/arxiv_2110_03108/FirstCorollaries.lean) | Section 3 (Corollary 3.1, Corollary 3.4, Corollary 3.5, Corollary 3.6, Intro Eq. (5), Proposition 3.7, Proposition 3.8) | `first_pre_pieri_vanish_last`, `first_pre_pieri_vanish_last_comm`, `first_pre_pieri_schur`, `first_pre_pieri_schur_comm`, `first_pieri_jacobiTrudi`, `funSchurDet`, `fun_pieri_rule`, `immaculatePieriSet`, `immaculate_eq_sum_perm_HSeq`, `immaculate_eq_schurDet`, `immaculate_right_pieri_rule`, `immaculate_right_pieri_two_one_one_noncomm` |
| [`SecondPrePieri.lean`](Papers/arxiv_2110_03108/SecondPrePieri.lean) | Section 4.1–4.2 (Theorem 4.1, Example 4.2, Lemma 4.3, Lemma 4.5, Lemma 4.6, Lemma 4.8) | `exists_permAct_of_subset_insert`, `prod_iverson_covers01_eq_zero_of_ne_one`, `det_iverson_covers01_eq_sum_perm`, `det_iverson_covers01_eq_sum_zeroOne`, `second_pre_pieri_rule`, `second_pre_pieri_example_three_two`, `second_pre_pieri_example_three_two_literal_counterexample` |
| [`SecondCorollaries.lean`](Papers/arxiv_2110_03108/SecondCorollaries.lean) | Section 4.3 (Corollary 4.9, Corollary 4.12 + sharpness check, Intro Eq. (6)) | `second_pre_pieri_vanish_tail`, `elemDet`, `second_pre_pieri_schur`, `second_pre_pieri_vanish_tail_comm`, `second_pre_pieri_schur_comm`, `second_pieri_jacobiTrudi`, `cor_pre_pieri2_4_counterexample`, `second_pre_pieri_schur_noncomm_witness` |
| [`PreLR.lean`](Papers/arxiv_2110_03108/PreLR.lean) | Section 5 (Proposition 5.2) | `preLRMultiplicity`, `preLRMultiplicity_permAct`, `preLRMultiplicity_eq_zero_of_not_injective`, `preLRSupport`, `preLRCoeffs`, `sum_prePieriT_eq_sum_preLRCoeffs`, `exists_preLR_expansion`, `exists_universal_preLR_expansion`, `preLR_zeroOneTupleSum_two_one`, `preLR_noncomm_two_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2110_03108
lake exe axioms --module Papers.arxiv_2110_03108
```
