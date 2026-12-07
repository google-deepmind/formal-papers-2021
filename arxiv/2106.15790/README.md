# Generalized Fibonacci Sequences and Their Properties (`arXiv:2106.15790v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Bunder and Joseph Tonien, *Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`, 2021), inside `namespace Papers.arxiv_2106_15790` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified when formalizing Martin Bunder and Joseph Tonien, *Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`, `main.tex`). All formalizations and counterexamples below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing `a ≥ 1` Hypothesis in Theorem 5(ii), Definition 2(ii), and Theorem 6(iii)

- **Compiled location**: Section 3, Theorem 5(ii) (``, `main.tex:328–340`), Definition 2(ii) (``, `main.tex:370–393`), and Theorem 6(iii) (``, `main.tex:417–426`) in `arXiv:2106.15790v1`.
- **Note**: Under the standing assumptions $k \ge 2$, $0 \le j \le k - 1$, and $n = a(k + 1) + r$ with $j \le r \le k - 1$, Theorem 5(ii) states without assuming $a \ge 1$ that
  $$B_n(k, j) = 2^{r + k + 2} C_1 + 2^{r + k + 1 - j} C_2 - (-1)^a \binom{a + r}{a - 1} 2^{r + 1} + (-1)^a \binom{a + r - j - 1}{a - 1} 2^{r - j}$$
  for some integers $C_1, C_2$, and Definition 2(ii) / Theorem 6(iii) likewise use $\binom{a + r}{a - 1}$ and $\binom{a + r - j - 1}{a - 1}$ without stating $a \ge 1$. When $a = 0$, the literal lower index $a - 1$ equals $-1$. Under the standard convention $\binom{m}{-1} = 0$, Theorem 5(ii) fails whenever $a = 0$ and $r = j$: then $n = j$, so $B_j(k, j) = 1$ is odd, whereas $2^{j + k + 2} C_1 + 2^{j + k + 1 - j} C_2$ is divisible by $2^{k + 1} \ge 8$ and hence even for every pair of integers $C_1, C_2$.
- **Lean counterexample**: `Papers.arxiv_2106_15790.basisSeq_decomp_ge_zero_counterexample` in [`BasisValuation.lean`](Papers/arxiv_2106_15790/BasisValuation.lean) disproves the $a = 0, r = j$ instance at $k = 2, j = 0, a = 0, r = 0, n = 0$ under $\binom{m}{-1} = 0$.
- **Formalization**:
  1. Adding the intended domain hypothesis $a \ge 1$ (`ha : 1 ≤ a`) makes the literal natural-binomial statements hold (`basisSeq_decomp_ge`, `delta3_eq`, `delta4_eq`, `twoAdicValInt_basisSeq_of_gt`).
  2. Rewriting the binomial coefficients in complementary upper-index form $\binom{a + r}{r + 1}$ and $\binom{a + r - j - 1}{r - j}$ via `Ring.choose` yields unconditional versions valid for all $a \in \mathbb{N}$ (`basisSeq_decomp_ge_ringChoose` and `twoAdicValInt_basisSeq_of_gt_ringChoose` in [`BasisValuation.lean`](Papers/arxiv_2106_15790/BasisValuation.lean)): at $a = 0$ and $r = j$, `Ring.choose ((0 : ℤ) + j - j - 1) 0 = Ring.choose (-1 : ℤ) 0 = 1`, matching $B_j(k, j) = 1$ with $C_1 = C_2 = 0$, and in Theorem 6(iii) for $j + 1 \le r < k$, `Ring.choose ((0 : ℤ) + r - j - 1) (r - j) = 0` gives $v_2(0) = \top$, making the $\Delta_3 > 0$ hypothesis cleanly vacuous at $a = 0$.

### 2. Formalization Notes on Proofs and Binomial Conventions

- **Proof typos in Section 6 (statements unaffected)**: The proofs of Theorem 14 (``, `main.tex:1613,1618`) and Theorem 16 (``, `main.tex:1820`) write "$k = 5$" instead of "$k = 4$" when citing Theorem 7 (``). The theorem statements themselves concern $B_n(4, 1)$ and $B_n(4, 3)$ and are proved faithfully in [`SmallOrdersK4.lean`](Papers/arxiv_2106_15790/SmallOrdersK4.lean).
- **Extended binomial coefficients at $a = 0$ in Section 4**: Theorem 9(ii) (``, `main.tex:1055–1065`) and Corollary 1(iii)–(iv) (`main.tex:1101–1110`) write binomials of the form $\binom{a + m - 1}{a - 1}$ while citing Theorem 8(ii) (``), whose proof assumes $a \ge 2$. In [`GeneralValuation.lean`](Papers/arxiv_2106_15790/GeneralValuation.lean), we formalize both the all-$a \in \mathbb{N}$ versions in complementary `Ring.choose` form (`genFibSeq_eq_two_pow_mul_add_sum`, `twoAdicValInt_genFibSeq_eq_of_le`, `twoAdicValInt_genFibSeq_eq_of_le_two`, `twoAdicValInt_genFibSeq_eq_of_le_step`) and the $a \ge 1$ natural-number binomial forms (`twoAdicValInt_genFibSeq_eq_of_le_choose`, `twoAdicValInt_genFibSeq_eq_of_le_two_choose`, `twoAdicValInt_genFibSeq_eq_of_le_step_choose`).

## Source & Attribution

- **Title**: *Generalized Fibonacci sequences and their properties*
- **Author(s)**: Martin Bunder, Joseph Tonien
- **Copyright**: Copyright © 2021 Martin Bunder, Joseph Tonien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15790 (`arXiv:2106.15790v1`); arXiv math.NT (2021-06-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All 26 compiled definitions, lemmas, theorems, and corollaries across Sections 1–6 of `main.tex` (`arXiv:2106.15790v1`) are formalized:
  - Recurrence equation (1) and solution-space dimension over $\mathbb{C}$ (and nontrivial commutative rings satisfying the strong rank condition), Theorem 1, Definition 1, and Lemmas 1–4, Theorems 2–4 (Sections 1–2);
  - Modulo-power-of-two decompositions, valuation-gap definitions, general valuation criteria, principal residue-class formulas, and supplementary boundary lemmas: Theorem 5, Definition 2, Theorems 6–7, and Lemmas 5–7 (Section 3);
  - Decompositions and truncated-sum 2-adic valuation criteria for general $k$-order Fibonacci sequences: Theorems 8–9 and Corollary 1(i)–(iv), plus infinite-family instantiations (Section 4);
  - Complete 2-adic valuation tables for order $k = 3$ (Theorems 10–12, Section 5) and order $k = 4$ (Theorems 13–16, Section 6).
- **Canonical Upstream Carriers**: Built on Mathlib's `LinearRecurrence` (`IsSolution`, `mkSol`, `solSpace`), `Nat.digits`, `padicValNat`, `padicValInt`, `emultiplicity : ℕ∞`, `Nat.choose`, and `Ring.choose`.
- **Discrepancy Note**: Theorem 5(ii) (``), Definition 2(ii) (``), and Theorem 6(iii) (``) omit the domain hypothesis $a \ge 1$ required for the literal lower binomial index $a - 1$. Both the $a \ge 1$ natural-binomial statements and the unconditional-in-$a$ complementary `Ring.choose` versions are proved, alongside a counterexample at $a = 0, r = j$ documented in `## Formalization Notes`.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2106_15790.lean`](Papers/arxiv_2106_15790/) | Root export | Imports and re-exports all seven leaf modules |
| [`RecurrenceFormulas.lean`](Papers/arxiv_2106_15790/RecurrenceFormulas.lean) | Sections 1–2 | `genFibRec`, `IsGenFibSeq`, `basisSeq`, `onesSeq`, `tSeq`, `binaryDigitSum`, `twoAdicValInt`, `genFibSeq_eq_sum_basisSeq`, `onesSeq_eq_alternating_sum`, `basisSeq_eq_alternating_sum`, `genFibSeq_eq_alternating_sum` |
| [`BasisValuation.lean`](Papers/arxiv_2106_15790/BasisValuation.lean) | Section 3 (part 1) | `basisSeq_decomp_lt`, `basisSeq_decomp_ge`, `basisSeq_decomp_ge_ringChoose`, `basisSeq_decomp_ge_zero_counterexample`, `delta1`–`delta4`, `twoAdicValInt_basisSeq_eq_zero_of_pred`, `twoAdicValInt_basisSeq_eq_zero_of_eq`, `twoAdicValInt_basisSeq_of_lt`, `twoAdicValInt_basisSeq_of_gt`, `twoAdicValInt_basisSeq_of_gt_ringChoose` |
| [`BasisValuationCases.lean`](Papers/arxiv_2106_15790/BasisValuationCases.lean) | Section 3 (part 2) | `twoAdicValInt_basisSeq_of_zero_odd`, `_of_zero_even`, `_of_one_odd`, `_of_one_even`, `_of_one_zero_odd`, `_of_succ_j` |
| [`BasisValuationBoundary.lean`](Papers/arxiv_2106_15790/BasisValuationBoundary.lean) | Section 3 (part 3) | `twoAdicValInt_basisSeq_of_zero_eq_add_one`, `twoAdicValInt_basisSeq_of_zero_top`, `twoAdicValInt_basisSeq_of_one_zero_even` |
| [`GeneralValuation.lean`](Papers/arxiv_2106_15790/GeneralValuation.lean) | Section 4 | `genFibSeq_decomp_pred`, `genFibSeq_decomp_nonneg`, `genFibSeq_eq_two_pow_mul_add_sum`, `twoAdicValInt_genFibSeq_eq_zero_of_pred`, `twoAdicValInt_genFibSeq_eq_of_le`, `twoAdicValInt_genFibSeq_eq_zero_of_nonneg`, `twoAdicValInt_genFibSeq_eq_one`, `twoAdicValInt_genFibSeq_eq_of_le_two`, `twoAdicValInt_genFibSeq_eq_of_le_step`, `twoAdicValInt_onesSeq_of_odd`, `twoAdicValInt_tetranacci_benchmark` |
| [`SmallOrdersK3.lean`](Papers/arxiv_2106_15790/SmallOrdersK3.lean) | Section 5 ($k = 3$) | `twoAdicValInt_basisSeq_three_zero`, `twoAdicValInt_basisSeq_three_one`, `twoAdicValInt_basisSeq_three_two` (and branch theorems) |
| [`SmallOrdersK4.lean`](Papers/arxiv_2106_15790/SmallOrdersK4.lean) | Section 6 ($k = 4$) | `twoAdicValInt_basisSeq_four_zero`, `twoAdicValInt_basisSeq_four_one`, `twoAdicValInt_basisSeq_four_two`, `twoAdicValInt_basisSeq_four_three` (and branch theorems) |

## Source Correspondence

| Compiled Source Item | Label (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2106_15790`) |
|:--- |:--- |:--- |
| Section 1, Eq. (1) & rank | — | `genFibRec`, `IsGenFibSeq`, `isGenFibSeq_iff_isSolution`, `genFibRec_solSpace_rank`, `genFibRec_complex_solSpace_rank` |
| Theorem 1 | `Bkj:theorem0` | `genFibSeq_eq_sum_basisSeq`, `genFibSeq_int_eq_sum_basisSeq`, `genFibSeq_complex_eq_sum_basisSeq` |
| Definition 1 | `Bkj:def1` | `binaryDigitSum`, `binaryDigitSum_zero`, `binaryDigitSum_sum_two_pow_strictAnti` |
| Lemma 1(i)–(v) | `Bkj:lemma1` | `padicValNat_two_factorial`, `padicValNat_two_choose`, `binaryDigitSum_sub_of_lt_two_pow_padicValNat`, `binaryDigitSum_sub_one`, `binaryDigitSum_sub_eq_sub_sum_padicValNat` |
| Lemma 2(i)–(ii) | `Bkj:lemma2` | `IsGenFibSeq.two_mul_sub`, `IsGenFibSeq.two_pow_mul_sub_sum` |
| Theorem 2 | `Bkj:theorem1` | `onesSeq_eq_alternating_sum` |
| Lemma 3(i)–(iii) | `Bkj:lemma3` | `tSeq_eq_sum_basisSeq`, `onesSeq_eq_sum_basisSeq`, `mul_basisSeq_eq_onesSeq_sub`, `basisSeq_rat_eq_one_div_mul_onesSeq_sub` |
| Theorem 3 | `Bkj:theorem2` | `basisSeq_eq_alternating_sum` |
| Lemma 4(i)–(v) | `Bkj:lemma4` | `basisSeq_eq_two_pow`, `basisSeq_eq_two_pow_sub`, `basisSeq_eq_range_three`, `basisSeq_eq_range_four`, `basisSeq_eq_range_five`, `basisSeq_rat_eq_range_five` |
| Theorem 4 | `Bkj:theorem0B` | `genFibSeq_eq_alternating_sum`, `genFibSeq_int_eq_alternating_sum` |
| Theorem 5(i)–(ii) | `Bkj:theorem3` | `basisSeq_decomp_lt`, `basisSeq_decomp_lt_nat`, `basisSeq_decomp_ge`, `basisSeq_decomp_ge_ringChoose`, `basisSeq_decomp_ge_zero_counterexample` |
| Definition 2(i)–(ii) | `Bkj:def2` | `delta1`, `delta2`, `delta3`, `delta4` (with `delta1_eq`–`delta4_eq`) |
| Theorem 6(i)–(iii) | `Bkj:theorem4` | `twoAdicValInt_basisSeq_eq_zero_of_pred`, `twoAdicValInt_basisSeq_eq_zero_of_eq`, `twoAdicValInt_basisSeq_of_lt`, `twoAdicValInt_basisSeq_of_gt`, `twoAdicValInt_basisSeq_of_gt_ringChoose` |
| Theorem 7(i)–(vi) | `Bkj:theorem5` | `twoAdicValInt_basisSeq_of_zero_odd`, `_of_zero_even`, `_of_one_odd`, `_of_one_even`, `_of_one_zero_odd`, `_of_succ_j` |
| Lemma 5 | `Bkj:lemma5` | `twoAdicValInt_basisSeq_of_zero_eq_add_one` |
| Lemma 6 | `Bkj:lemma6` | `twoAdicValInt_basisSeq_of_zero_top` |
| Lemma 7 | `Bkj:lemma7` | `twoAdicValInt_basisSeq_of_one_zero_even` |
| Theorem 8(i)–(ii) | `Bkj:thmFn1` | `genFibSeq_decomp_pred`, `genFibSeq_decomp_nonneg` |
| Theorem 9(i)–(ii) | `Bkj:thmFn2` | `twoAdicValInt_genFibSeq_eq_zero_of_pred`, `twoAdicValInt_genFibSeq_eq_of_le`, `twoAdicValInt_genFibSeq_eq_of_le_choose` |
| Corollary 1(i)–(iv) | — | `twoAdicValInt_genFibSeq_eq_zero_of_nonneg`, `twoAdicValInt_genFibSeq_eq_one`, `twoAdicValInt_genFibSeq_eq_of_le_two`, `twoAdicValInt_genFibSeq_eq_of_le_step` |
| Theorem 10 | `Bkj:theoremk3j0` | `twoAdicValInt_basisSeq_three_zero` (and five branch theorems) |
| Theorem 11 | `Bkj:theoremk3j1` | `twoAdicValInt_basisSeq_three_one` (and three branch theorems) |
| Theorem 12 | `Bkj:theoremk3j2` | `twoAdicValInt_basisSeq_three_two` (and five branch theorems) |
| Theorem 13 | `Bkj:theoremk4j0` | `twoAdicValInt_basisSeq_four_zero` (and five branch theorems) |
| Theorem 14 | `Bkj:theoremk4j1` | `twoAdicValInt_basisSeq_four_one` (and five branch theorems) |
| Theorem 15 | `Bkj:theoremk4j2` | `twoAdicValInt_basisSeq_four_two` (and five branch theorems) |
| Theorem 16 | `Bkj:theoremk4j3` | `twoAdicValInt_basisSeq_four_three` (and five branch theorems) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_15790'
lake exe axioms --module 'Papers.arxiv_2106_15790'
```
