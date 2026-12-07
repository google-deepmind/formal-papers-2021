# Formalization of `arXiv:2103.02427v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and formula errors identified in the compiled LaTeX source `main.tex` (`arXiv:2103.02427v1`, Galamo Monkam, *"The generalization of Schr\"oder's theorem (1871): The multinomial theorem for formal power series under composition"*). Every entry is accompanied by a compiling counterexample in Lean 4 under the paper's standing hypotheses together with the amended theorem.

### 1. Cohen's Lemma (``) and Main Recursive Lemma (``) at $k = 1$

- **Source location**: Section 2.4, Lemma 2.4.2 (``, `main.tex:183-190`) and Section 3.1, Lemma 3.1.1 (``, `main.tex:198-205`).
- **Note**: Both lemmas are stated for all positive integers $k \ge 1$ (and Lemma 3.1.1 omits an explicit $n \ge 1$ condition for the unadjusted summation indices). At $k = 1$, $n = 2$, and $f(x) = x$, the true coefficient is $f_1^{(2)} = 1$, whereas $a_1 C_{1,2} + P_1^{(2)} = 1 \cdot (1 + 1) + 0 = 2 \ne 1$. Likewise, for $k = 1, n = 2$, no constant polynomial $P \in \mathbb{Z}[\emptyset]$ can simultaneously satisfy Lemma 2.4.2 for both $f(x) = x$ (which requires $1 = 2 + P$) and $f(x) = 2x$ (which requires $4 = 8 + P$).
- **Counterexamples**:
  - `Papers.arxiv_2103_02427.recursiveFormula_counterexample_k_one` and `recursiveFormula_counterexample_k_one_rat` in [RecursiveLemma.lean](Papers/arxiv_2103_02427/RecursiveLemma.lean)
  - `Papers.arxiv_2103_02427.cohen_counterexample_k_one` and `cohen_counterexample_k_one_rat` in [RecursiveLemma.lean](Papers/arxiv_2103_02427/RecursiveLemma.lean)
- **Amended theorems**: `Papers.arxiv_2103_02427.coeff_compIter_eq_recursive` and `Papers.arxiv_2103_02427.cohen_lemma` in [RecursiveLemma.lean](Papers/arxiv_2103_02427/RecursiveLemma.lean) require $k \ge 2$ and $n \ge 1$ (while `coeff_one_compIter` establishes $f_1^{(n)} = a_1^n$ for all $n$).

### 2. Remark 3.1.2 Closed Forms and Case Partition for $C_{k,n}$

- **Source location**: Section 3.1, Remark (`main.tex:211-220`).
- **Note**:
  1. The third branch (`main.tex:218`) prints $C_{k,n} = \frac{a_1^{(k-1)n} - 1}{a_1^{k-1} - 1}$ when $a_1^{(k-1)n} \ne 1$, omitting the leading factor $a_1^{n-1}$ present in the definition $C_{k,n} = a_1^{n-1} \sum_{i=0}^{n-1} a_1^{i(k-1)}$. At $a_1 = 2$, $k = 2$, $n = 2$, the actual multiplier is $C_{2,2} = 6$, whereas the printed fraction evaluates to $(2^2 - 1)/(2 - 1) = 3$.
  2. The three listed branches (`a_1 = 1`, `a_1^{k-1} \ne 1 \land a_1^{(k-1)n} = 1`, and `a_1^{(k-1)n} \ne 1`) omit the case $a_1 \ne 1$ with $a_1^{k-1} = 1$. At $a_1 = -1$, $k = 3$, $n = 2$, we have $a_1^{k-1} = (-1)^2 = 1$ and $C_{3,2} = (-1)^{2-1}(1 + (-1)^2) = -2$, which matches neither $n = 2$ nor $0$.
- **Counterexamples**: `Papers.arxiv_2103_02427.remark312_missing_factor_counterexample` and `remark312_minus_one_counterexample` in [RecursiveLemma.lean](Papers/arxiv_2103_02427/RecursiveLemma.lean).
- **Amended theorems**: `Papers.arxiv_2103_02427.iterLeadFactor_eq_of_pow_eq_one` (giving $C_{k,n} = n \cdot a_1^{n-1}$ whenever $a_1^{k-1} = 1$) and `Papers.arxiv_2103_02427.iterLeadFactor_eq_of_pow_ne_one` (restoring the factor $a_1^{n-1}$) in [RecursiveLemma.lean](Papers/arxiv_2103_02427/RecursiveLemma.lean).

### 3. Proposition 8.3.1 Monomial-Summand Characterization of $B_{\alpha,k}$

- **Source location**: Section 8.3, Proposition (`main.tex:789-792`).
- **Note**: The proposition states that *"the set of all the $B_{\alpha,k}$ in Theorem \ref{th41} are together the sum of $2^{k-2} - 1$ non-constant summands of the form $a_1^{n_1} a_2^{n_2} \cdots a_{k-1}^{n_{k-1}}$ ($n_i \ge 0$)"*. While the strictly decreasing chains across $2 \le \alpha \le k - 1$ indeed number $\sum_{\alpha=2}^{k-1} \binom{k-2}{\alpha-1} = 2^{k-2} - 1$, individual factors $B_{\alpha,k}(j)$ are in general multi-monomial, non-monic integer polynomials in $a_1, \dots, a_{k-1}$ rather than single monic monomials:
  - At $k = 3$, $n = 2$, the unique chain gives $B_{2,3}((3,2)) = 2 a_1 a_2^2$, which has coefficient $2 \ne 1$.
  - At $k = 4$, $n = 3$, the three chains give $B_{2,4}((4,2)) + B_{2,4}((4,3)) + B_{3,4}((4,3,2)) = 6 a_1^3 a_2^3 + a_1 a_2^3 + 3 a_1^3 a_2 a_3 + 2 a_1^2 a_2 a_3$, which has $4$ distinct nonzero monomials in $\mathbb{Z}[a_1, a_2, a_3]$ rather than $2^{4-2} - 1 = 3$.
- **Counterexample**: `Papers.arxiv_2103_02427.prop831_counterexample` in [SchroderMultinomial.lean](Papers/arxiv_2103_02427/SchroderMultinomial.lean).
- **Amended theorems**: `Papers.arxiv_2103_02427.prop831_chain_count_total` (exact chain count $2^{k-2} - 1$) and `Papers.arxiv_2103_02427.prop831_chainLeadTerm_poly` (showing each $B_{\alpha,k}(j)$ is a non-constant integer polynomial in $a_1, \dots, a_{k-1}$ with zero constant term) in [SchroderMultinomial.lean](Papers/arxiv_2103_02427/SchroderMultinomial.lean).

### 4. Section 9.2 Displayed Formulas for $f_5^{(n)}$ when $a_1 = 1$

- **Source location**: Section 9.2 (`main.tex:902, 916, 917, 927`).
- **Note**: Three typographical slips appear in the displayed computation of $f_5^{(n)}$ from Theorem 9.1.1:
  1. `main.tex:902` and `main.tex:927` print $\binom{n}{2}(5a_2^2 + 6a_2a_4 + 3a_3^2)$, omitting the factor $a_3$ from the first term $5a_2^2 a_3$ (contrast Theorem 6.1.1 at `main.tex:471`, which prints $5a_2^2 a_3$ correctly).
  2. `main.tex:916` writes $a_{j_3}^{[2]}$ instead of $a_{j_3}^{[1]}$ at the right end of the chain product in $A_{4,5}$.
  3. `main.tex:917` writes $a_3^{[1]}$ instead of $a_3^{[2]}$ in $a_5^{[4]} a_4^{[3]} a_3^{[2]} a_2^{[1]}$.
- **Counterexample**: `Papers.arxiv_2103_02427.sec92_display_typo_counterexamples` in [SchroderMultinomial.lean](Papers/arxiv_2103_02427/SchroderMultinomial.lean), evaluated on $f(x) = x + 2x^2 + 3x^3$ at $n = 4$.
- **Formalized statement**: `Papers.arxiv_2103_02427.sec92_schroder_five` in [SchroderMultinomial.lean](Papers/arxiv_2103_02427/SchroderMultinomial.lean) (and `schroder_small_degrees` in [SmallDegreeIterates.lean](Papers/arxiv_2103_02427/SmallDegreeIterates.lean)).

## Source & Attribution

- **Title**: *The generalization of Schr\"oder's theorem (1871): The multinomial theorem for formal power series under composition*
- **Author(s)**: Galamo Monkam
- **Copyright**: Copyright © 2021 Galamo Monkam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02427 (`arXiv:2103.02427v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries compiled in `main.tex` (`arXiv:2103.02427v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2103_02427` on canonical `Mathlib` (`PowerSeries`, `PowerSeries.subst`, `Nat.multinomial`, `Nat.choose`, `MvPolynomial`) and `TauCeti` (`TauCeti.FormalCoordinate`, `PowerSeries.coeff_subst_eq_sum_range`) carriers.

Every declaration in this formalization is proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses. Where `arXiv:2103.02427v1` omits hypotheses or contains display discrepancies (see `## Formalization Notes`), the Lean theorems carry the sharp corrected hypotheses and are paired with compiling counterexamples to the unamended statements.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2103_02427/Defs.lean) | Zero-constant power series $\mathbb{X}(R)$, composition and product coefficient formulas, $n$-fold iteration $f^{(n)}$ and conjugation invariance, Multinomial Theorem under multiplication (Theorem ``), and nested simplex sums `nestedRangeSum`. |
| [SimplexCombinatorics.lean](Papers/arxiv_2103_02427/SimplexCombinatorics.lean) | Rising-factorial summation (Theorem 6.0.2), combinatorial lemma for $\binom{n}{\alpha}$ (Lemma 6.0.1), equivalence with flat `simplexTuples`, and decreasing-chain gap bounds (Lemma 8.2.1 & Remark 8.2.2). |
| [RecursiveLemma.lean](Papers/arxiv_2103_02427/RecursiveLemma.lean) | Main Recursive Lemma (Lemma 3.1.1), universal polynomiality of $P_k^{(n)}$, Remark 3.1.2 closed forms for $C_{k,n}$, Muckenhoupt's Lemma (Lemma 2.4.1), Cohen's Lemma (Lemma 2.4.2), and counterexamples at $k = 1$ and for Remark 3.1.2. |
| [SmallDegreeIterates.lean](Papers/arxiv_2103_02427/SmallDegreeIterates.lean) | Closed forms of $f_k^{(n)}$ for $1 \le k \le 5$ (Corollaries 4.1.1, 4.2.1, 4.2.2; Theorem 5.0.1) and specialization to Schr\"oder's theorem when $a_1 = 1$ (Theorem 6.1.1; Corollary 6.1.2). |
| [CompositionMultinomial.lean](Papers/arxiv_2103_02427/CompositionMultinomial.lean) | Compact and expanded forms of the General Multinomial Theorem for composition (Theorem 7.1.1), Remark 7.1.2, and polynomiality of $A_{\alpha, k}$ in $a_1, \dots, a_{k - \alpha + 1}$. |
| [SchroderMultinomial.lean](Papers/arxiv_2103_02427/SchroderMultinomial.lean) | Recovery of $f_3^{(n)}, f_4^{(n)}, f_5^{(n)}$ from Theorem 7.1.1 (Sections 8.1–8.2), Proposition 8.3.1 chain count and counterexamples, General Schr\"oder's Theorem (Theorem 9.1.1), Section 9.2 derivation of $f_5^{(n)}$, display-typo counterexamples, and independent non-vacuity checks. |

## Source-to-Lean Result Index

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Def 2.1.1 (`107-115`), Def 2.1.2 (`116-124`) | `zeroConstSeries`, `coeff_subst_zeroConst`, `coeff_mul_zeroConst` |
| Sec 1 & 2.3 (`98-99`, `167`) | `compIter`, `compIter_subst_compIter`, `compIter_conj`, `compIter_formalCoordinate` |
| Def 2.2.1 (`131-141`), Thm 2.2.2 `` (`142-157`) | `coeff_pow_eq_zero_of_lt`, `coeff_pow_self`, `coeff_pow_one_eq`, `coeff_pow_eq_sum_multinomial`, `coeff_pow_eq_sum_multinomial_div`, `coeff_sq_eq_sum`, `coeff_pow_eq_eval_multinomialMvPoly` |
| Lem 2.4.1 `` (`177-180`) | `muckenhoupt_coeff_two_mul`, `muckenhoupt_lemma` |
| Lem 2.4.2 `` (`183-190`) | `cohen_lemma_explicit`, `cohen_lemma`, `cohen_counterexample_k_one`, `cohen_counterexample_k_one_rat` |
| Lem 3.1.1 `` (`198-205`), Rem 3.1.2 (`206-222`) | `coeff_compIter_step`, `coeff_compIter_eq_recursive`, `recursiveFormula_counterexample_k_one`, `recursiveFormula_counterexample_k_one_rat`, `iterPolyTerm_eq_eval_mvPoly`, `iterPolyTermMvPoly_eval_zero_tail`, `iterLeadFactor_eq_of_pow_eq_one`, `iterLeadFactor_eq_of_pow_ne_one`, `remark312_missing_factor_counterexample`, `remark312_minus_one_counterexample` |
| Cor 4.1.1 `` (`255-270`) | `coeff_one_compIter`, `coeff_two_compIter`, `coeff_three_compIter`, `cor411_coeff_one_two_three` |
| Cor 4.2.1 `` (`275-284`) | `coeff_four_compIter`, `coeff_four_compIter_field` |
| Cor 4.2.2 `` (`296-314`) | `coeff_five_compIter`, `coeff_five_compIter_field` |
| Thm 5.0.1 `` (`320-334`) | `thm_5_0_1`, `thm_5_0_1_field` |
| Lem 6.0.1 `` (`339-356`, `817-831`) | `nestedRangeSum_const_one_nat`, `nestedRangeSum_const_one`, `nestedRangeSum_eq_sum_simplexTuples`, `simplexTuples_card` |
| Thm 6.0.2 `` (`361-368`) | `risingFactorialSum_mul`, `risingFactorialSum_div`, `risingFactorialSum_eq_factorial_mul_choose` |
| Thm 6.1.1 `` (`455-472`), Cor 6.1.2 (`474-476`) | `schroder_small_degrees`, `cor612_coeff_one_eq_one_equiv`, `cor612_thm501_iff_schroder` |
| Thm 7.1.1 `` (`539-566`), Rem 7.1.2 `` (`579-612`) | `compIter_coeff_eq_multinomial`, `compIter_coeff_eq_multinomial_compact`, `compMultinomialTerm_eq_eval_mvPoly`, `rem712_explicit_terms` |
| Sec 8.1 (`616-670`), Sec 8.2 (`672-712`) | `sec81_coeff_three_compIter`, `sec81_coeff_four_compIter`, `sec81_coeff_four_compIter_expanded`, `sec82_coeff_five_compIter`, `sec82_coeff_five_compIter_expanded` |
| Lem 8.2.1 `` (`713-717`), Rem 8.2.2 (`743-745`) | `decreasingChain_gap_le`, `decreasingChain_gap_le'`, `decreasingChain_gap_sharp` |
| Prop 8.3.1 (`789-792`) | `decreasingChains_card`, `prop831_chain_count_total`, `prop831_chainLeadTerm_poly`, `prop831_counterexample` |
| Thm 9.1.1 `` (`833-843`), Sec 9.2 (`889-927`) | `schroder_general_theorem`, `sec92_schroder_five`, `sec92_display_typo_counterexamples`, `nonvacuity_multinomial_witness` |
