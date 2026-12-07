# `arxiv-2112.04019` — *The $b$-symbol weight hierarchy of the Kasami codes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The b-symbol weight hierarchy of the Kasami codes*
- **Author(s)**: Hongwei Zhu, Minjia Shi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.04019 (`arXiv:2112.04019v1`); DOI: https://doi.org/10.1016/j.disc.2023.113774; *Discrete Mathematics*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2112.04019v1` (`main.tex`), covering every compiled definition, construction, lemma, proposition, theorem, corollary, and example across Sections 1–4. All paper-specific declarations live inside `namespace Papers.arxiv_2112_04019` on top of shared coding-theory foundations in `TauCeti` (`TauCeti.LinearCode`, `TauCeti.shorten`, `TauCeti.griesmerBound`) and `PaperLib` (`PaperLib.InformationTheory.Coding.{CyclicCode,GeneralizedHamming,BSymbol,BSymbolBounds,BSymbolSingleton,BSymbol.Support,BSymbol.Hierarchy}`, `PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy`).

Noticeable features of the formalization:
- **Direct proofs of cited background**: Both cited external theorems in Section 1 — Theorem 1 (`genHammingWeight_le_bSymbolMinDist_kasamiCode`) and Theorem 2 (Helleseth–Kumar generalized Hamming weight hierarchy of Kasami codes, `genHammingWeight_kasamiCode`) — are proved directly from first principles.
- **Counterexamples and sharp repairs**: Six localized mathematical discrepancies in the preprint (in Lemma 5, Theorem 13, Lemma 19 $\Delta_4$, Lemma 24 $\Delta_7$, Theorem 25, and Example 26 (ii) for $m=3, b=7$) are refuted in their printed forms via explicit canonical-carrier counterexamples and sharply repaired with all downstream theorems proved (see `## Formalization Notes`).

## Module Map

| File | Contents | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2112_04019.lean`](Papers/arxiv_2112_04019/) | Umbrella re-export | Imports all 8 paper modules |
| [`Defs.lean`](Papers/arxiv_2112_04019/Defs.lean) | Section 2 definitions & cyclicity | `kasamiLength`, `kasamiEta`, `kasamiWord`, `kasamiCode`, `isCyclicCode_kasamiCode`, `kasamiCharSum` |
| [`Basic.lean`](Papers/arxiv_2112_04019/Basic.lean) | Lemma 4, $[2^{2m}-1, 3m, 2^{2m-1}-2^{m-1}]$ parameters, non-vacuity | `kasamiCharSum_eq`, `finrank_kasamiCode`, `hammingMinDist_kasamiCode`, `exists_kasamiFields` |
| [`Invariants.lean`](Papers/arxiv_2112_04019/Invariants.lean) | Section 3 sets & binary root-counting | `kasamiTheta`, `kasamiOmega`, `kasamiGamma1`, `kasamiGamma2`, `kasamiT1..T3`, `kasamiA1..A3`, `card_filter_monic_const_one_aeval_eq_zero` |
| [`GeneralizedHierarchy.lean`](Papers/arxiv_2112_04019/GeneralizedHierarchy.lean) | Theorems 1, 2, 6 & repaired Lemma 5 | `genHammingWeight_le_bSymbolMinDist_kasamiCode`, `genHammingWeight_kasamiCode`, `sum_hammingNorm_span_leftCyclicShift_repaired`, `two_pow_mul_bSymbolNorm_kasamiWord` |
| [`SmallRange.lean`](Papers/arxiv_2112_04019/SmallRange.lean) | Case $1 \le b \le m$ & Case $3m < b \le n$ | `bSymbolNorm_kasamiWord_small_rat`, `bSymbolWeightPolynomial_two_kasamiCode`, `kasamiMb`, `bSymbolMinDist_kasamiCode_le_of_small`, `not_printed_thm11_ge_m3_b3`, `isGriesmerCode_shorten_kasamiCode_of_kasamiMb_eq_pred`, `bSymbolWeightPolynomial_kasamiCode_large` |
| [`MiddleRange.lean`](Papers/arxiv_2112_04019/MiddleRange.lean) | Case $m < b \le 2m$ | `card_kasamiGamma1`, `kasamiDelta1..5_eq`, `kasamiDelta4_ne_printed`, `bSymbolNorm_kasamiWord_middle_rat`, `bSymbolNorm_eq_genHammingWeight_of_T2_eq_bound`, `isGriesmerCode_shorten_kasamiCode_middle`, `bSymbolMinDist_three_kasamiCode_m2`, `bSymbolMinDist_four_kasamiCode_m2` |
| [`UpperRange.lean`](Papers/arxiv_2112_04019/UpperRange.lean) | Case $2m < b \le 3m$ | `card_kasamiGamma2`, `disjoint_kasamiGamma1_kasamiGamma2`, `kasamiDelta6..14_eq`, `kasamiDelta7_ne_printed`, `bSymbolNorm_kasamiWord_upper_rat`, `exists_kasamiWord_thm19_printed_ne`, `card_kasamiT3_le`, `bSymbolMinDist_and_weightPolynomial_kasamiCode_m2_b5`, `not_weightDistribution_kasamiCode_m3_b7_printed` |
| [`Conclusion.lean`](Papers/arxiv_2112_04019/Conclusion.lean) | Section 4 (Theorem 28), monotonicity, $m=2, b=3,4$ enumerators | `kasamiT3_eq_kasamiT2_eq_kasamiT1_small`, `bSymbolMinDist_kasamiCode_strictMonoOn`, `thm30_bSymbolNorm_kasamiWord`, `thm30_bSymbolMinDist_range`, `bSymbolWeightPolynomial_three_kasamiCode_m2`, `bSymbolWeightPolynomial_four_kasamiCode_m2` |

## Companion `PaperLib` Modules

Reusable, paper-independent coding-theory foundations built for this formalization reside in:
- `PaperLib.InformationTheory.Coding.CyclicCode`
- `PaperLib.InformationTheory.Coding.GeneralizedHamming`
- `PaperLib.InformationTheory.Coding.BSymbol`
- `PaperLib.InformationTheory.Coding.BSymbolBounds`
- `PaperLib.InformationTheory.Coding.BSymbolSingleton`
- `PaperLib.InformationTheory.Coding.BSymbol.Support`
- `PaperLib.InformationTheory.Coding.BSymbol.Hierarchy`
- `PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy`

## Formalization Notes

Six localized mathematical discrepancies in `arXiv:2112.04019v1` (`main.tex`) are refuted in their printed forms via explicit canonical-carrier counterexamples and sharply repaired with all downstream claims verified:

1. **Lemma 5 (`main.tex:263-266`, `arXiv:2112.04019v1`)**:
   - *Printed statement*: For $\mathbf{c} \in F^n$ and $V_b(\mathbf{c})$ the subspace spanned by $\mathbf{c}$ and its first $b - 1$ cyclic shifts, prints $w_b(\mathbf{c}) = \frac{1}{|F|^{b-1}(|F|-1)} \sum_{\mathbf{c}' \in V_b(\mathbf{c})} w_1(\mathbf{c}')$.
   - *Discrepancy & repair*: When the shifts $\mathbf{c}, \tau(\mathbf{c}), \dots, \tau^{b-1}(\mathbf{c})$ are linearly dependent, summing over $V_b(\mathbf{c})$ omits the multiplicity $|F|^{b - \dim V_b(\mathbf{c})}$. Refuted at $m = 1, b = 2, \mathbf{c}(0, 1) = (1, 1, 1)$ (`Papers.arxiv_2112_04019.exists_kasamiWord_lemma3_unweighted_ne` and `InformationTheory.sum_hammingNorm_span_leftCyclicShift_dependent_ne`), and repaired with the multiplicity factor in `Papers.arxiv_2112_04019.sum_hammingNorm_span_leftCyclicShift_repaired`, `sum_hammingNorm_span_leftCyclicShift_kasamiWord`, and `two_pow_pred_mul_bSymbolNorm_kasamiWord_eq_sum_hammingNorm`.

2. **Theorem 13 (`main.tex:575, 588-593, 607`, `arXiv:2112.04019v1`)**:
   - *Printed statement*: Line 575 specifies $2 \le m(b) \le b - 1$, and lines 588–593 print $d_b(C) \ge 2^{2m} - 2^{2m-b} + 2^{m-b} + 2^m(1 - (b - m(b) + 1)2^{1 + m(b) - b})$ for $1 \le b \le m$.
   - *Discrepancy & repair*: First, $2 \le m(b)$ fails at $b = 2$ ($m(2) = 1$) and at $(m, b) = (3, 3)$ where the paper's own table (`main.tex:627`) gives $m(3) = 1$ (`Papers.arxiv_2112_04019.kasamiMb_m3_b3_eq_one`, `kasamiMb_m2_b2_eq_one`). Second, omitting $-2^{m+1}\sum_{j = m(b)+1}^{b-1}(b - j)\#\mathcal{T}_1(j; \alpha, \beta) \le 0$ in `main.tex:605-608` yields an upper bound (`≤`) rather than a lower bound (`≥`). Refuted at $(m, b) = (3, 3)$, where the printed right-hand side equals $53$ while $d_3(C) \le 51$ (`Papers.arxiv_2112_04019.not_printed_thm11_ge_m3_b3`), and repaired as `Papers.arxiv_2112_04019.bSymbolMinDist_kasamiCode_le_of_small` and `bSymbolMinDist_kasamiCode_le_of_small_rat`. The equality case $m(b) = b - 1$ (`bSymbolMinDist_kasamiCode_of_kasamiMb_eq_pred`) and Corollary 16 (`isGriesmerCode_shorten_kasamiCode_of_kasamiMb_eq_pred`) hold as stated.

3. **Lemma 19 ($\Delta_4$, `main.tex:792`, `arXiv:2112.04019v1`)**:
   - *Printed statement*: Prints $\Delta_4 = -(b - m)2^{2m-1} - (b - m)2^{m-1} + (b - m)2^{m+1}\#\mathcal{T}_2(m; \alpha, \beta)$.
   - *Discrepancy & repair*: Since $\Delta_4 = (b - m)\Delta_2$ (`main.tex:771, 777, 787`), the middle term has coefficient $+(b - m)2^{m-1}$. Refuted in `Papers.arxiv_2112_04019.kasamiDelta4_ne_printed` and `exists_kasamiDelta4_ne_printed` ($m = 2, b = 3$), and repaired in `Papers.arxiv_2112_04019.kasamiDelta4_eq` (used in Theorem 20).

4. **Lemma 24 ($\Delta_7$, `main.tex:1186, 1210`, `arXiv:2112.04019v1`)**:
   - *Printed statement*: Line 1210 prints $\Delta_7 = -(m + 1)(2^{2m-1} - 2^{m-1} + 1) + 2^{m+1}(m + 1)\#\mathcal{T}_3(m; \alpha, \beta)$, and line 1186 prints `$6 \le i \le 11$` when introducing $\Delta_6, \dots, \Delta_{14}$.
   - *Discrepancy & repair*: Since $\Delta_7 = (m + 1)\Delta_2$ (`main.tex:1190, 771, 787`), the $+1$ inside the first parenthesized factor is extraneous (matching $\Delta_{11}$ in `main.tex:1216` at $b = 2m + 1$). Refuted in `Papers.arxiv_2112_04019.kasamiDelta7_ne_printed` and `exists_kasamiDelta7_ne_printed` ($m = 1$), and repaired in `Papers.arxiv_2112_04019.kasamiDelta7_eq` (used in Theorem 25).

5. **Theorem 25 (`main.tex:1335, 1455`, `arXiv:2112.04019v1`)**:
   - *Printed statement*: Prints $w_b(\mathbf{c}(\alpha, \beta)) = 2^{2m} + 2^m - 1 - \frac{1}{2^{b-2m}} - \frac{1}{2^b}\bigl(b(S(\alpha, \beta) + 2^m + 1) - 2^{m+1}\sum_{j=1}^{b-1}(b-j)\#\mathcal{T}_3(j; \alpha, \beta)\bigr)$.
   - *Discrepancy & repair*: Distributing the outer minus sign reverses the $\mathcal{T}_3$ sum sign to $+2^{m+1-b}\sum$, whereas `main.tex:1403` and Theorem 28 (`main.tex:1581`) require $+2^{m+1}\sum_{j=1}^{b-1}(b-j)\#\mathcal{T}_3(j; \alpha, \beta)$ inside the parentheses. Refuted at $m = 2, b = 5$ in `Papers.arxiv_2112_04019.exists_kasamiWord_thm19_printed_ne` and repaired in `Papers.arxiv_2112_04019.two_pow_mul_bSymbolNorm_kasamiWord_upper` and `bSymbolNorm_kasamiWord_upper_rat`.

6. **Example 26 (ii) (`main.tex:1485-1487`, `arXiv:2112.04019v1`)**:
   - *Printed statement*: For $m = 3, b = 7$ ($n = 63$), prints the $7$-symbol weight enumerator $1 + 61 T^{61} + 64 T^{62} + 386 T^{63}$ and $d_7(C) = 61 > 60 = \mathrm{d}_5(C)$.
   - *Discrepancy & repair*: Because $b = 7 > 2m = 6$, all non-zero codewords of weight $< 63$ have $\alpha \neq 0$ and therefore lie in free cyclic-shift orbits of cardinality $63$, implying $63 \mid A_w^{(7)}(C)$ for $1 \le w < 63$ (the true enumerator is $1 + 63 T^{61} + 63 T^{62} + 385 T^{63}$, and $\mathrm{d}_5(C)$ is a misprint for $\mathrm{d}_7(C) = 60$). Proved in `Papers.arxiv_2112_04019.dvd_bSymbolWeightDistribution_of_two_mul_lt` and `not_weightDistribution_kasamiCode_m3_b7_printed`.

7. **Minor notation and display notes**:
   - *Cyclic shift convention (`main.tex:242, 294`)*: Line 242 defines $\tau$ as right cyclic shift whereas line 294 writes $\tau(\mathbf{c}(\alpha, \beta)) = \mathbf{c}(\alpha \theta, \beta \eta)$, which is left cyclic shift under $\theta^1, \dots, \theta^{q^2-1}$. Both define the same $b$-symbol weights; the formalization uses left cyclic shift (`leftCyclicShift_kasamiWord`).
   - *Display slips*: `main.tex:430` writes $1 \le i \le s$ for $1 \le i \le m$; `main.tex:1074` writes `12 = \dd_3(C)` for `12 = \dd_4(C)` (`genHammingWeight_three_four_kasamiCode_m2`); `main.tex:1368, 1423, 1426, 1430, 1437` contain minor typographical slips ($w_b(\mathbf{c}(\alpha, 0))$ for $w_b(\mathbf{c}(0, \beta))$, index bounds $1m-1$ / $2m-1$ for $m-1$, and $2^{2m+1}-1$ for $2^b-1$ in line 1437); `main.tex:1474` writes $\mathcal{A}_2(j)$ for $\mathcal{A}_3(j)$; and the $(m, b) = (3, 4)$ numerical example in `main.tex:1076-1078` depends on the choice of primitive polynomial over $\mathbb{F}_2$ (giving $d_4(C) \in \{54, 55, 56\}$ across all primitive roots of $\mathbb{F}_{64}$, and $55$ for Magma's default primitive polynomial).
