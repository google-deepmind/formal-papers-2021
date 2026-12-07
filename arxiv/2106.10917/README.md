# Multi-Lah Numbers and Multi-Stirling Numbers of the First Kind

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Multi-Lah numbers and multi-Stirling numbers of the first kind* (`arXiv:2106.10917`).

## Formalization Notes

Source: Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park, *Multi-Lah numbers and multi-Stirling numbers of the first kind*, `arXiv:2106.10917v1` (2021-06-21), `main.tex`.

All formalizable definitions, generating-function identities, lemmas, and theorems in Sections 1–2 hold as stated under standard mathematical conventions (with the implicit depth bound $r \ge 2$ required by the penultimate index $k_{r-1}$ in Theorem 3 made explicit via weight lists `k ++ [a, -(b : ℤ)]`, alongside the companion `Papers.arxiv_2106_10917.multiLah_singleton_neg` for $r = 1$). Minor prose and intermediate display typos (such as writing "unsigned Stirling numbers $L(n, k)$" on line 96 and writing $1 - e^t$ instead of $1 - e^{-t}$ in intermediate steps of Eq. `(20)`) do not affect the theorem statements.

## Source & Attribution

- **Title**: *Multi-Lah numbers and multi-Stirling numbers of the first kind*
- **Authors**: Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park
- **Copyright**: Copyright © 2021 the authors, retained under the license below.
- **Source**: https://arxiv.org/abs/2106.10917 (`arXiv:2106.10917v1`, dated 2021-06-21; staged source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind (see CC BY 4.0 Section 5).
- **Modifications / Adaptation Notice**: The Lean 4 formalization files (`Papers/arxiv_2106_10917.lean` and `Papers/arxiv_2106_10917/*.lean`) and this documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This formalization covers all definitions, generating-function identities, analytic Taylor expansions, all-ones specializations, Lemma 1, and Theorems 2–5 in Sections 1–2 of `main.tex` (`arXiv:2106.10917v1`, 2021-06-21), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All paper declarations live strictly inside `namespace Papers.arxiv_2106_10917` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Stirling and Lah numbers: `Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.signedStirlingFirst`, `Nat.lahNumber` (`PaperLib.Combinatorics.Enumerative.Stirling`), `PowerSeries.stirlingFirstPow`, `PowerSeries.stirlingSecondPow` (`PaperLib.Combinatorics.Enumerative.StirlingGenerating`), and `PowerSeries.lahPow` (`PaperLib.Combinatorics.Enumerative.LahBell`).
- Higher-order Bernoulli numbers and generating kernel: `higherOrderBernoulli`, `PowerSeries.higherOrderBernoulli` (`PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli`), and `Bernoulli.bernoulliGenKernel` (`PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel`).
- Multiple logarithm and multi-Stirling numbers of the first kind: `MultiLogarithm.multiLogCoeff`, `MultiLogarithm.multiStirlingFirst`, `PowerSeries.multiLog` (`PaperLib.NumberTheory.MultiLogarithm.MultiStirling`), bridged to `MultipleZeta.multiplePolylog` (`PaperLib.NumberTheory.MultipleZeta.MultiplePolylog`).

Notable generalizations and formalization details:

- **Arbitrary integer weight lists $k : \mathrm{List}\,\mathbb{Z}$ and arbitrary indices $n \in \mathbb{N}$**: `MultiLogarithm.multiStirlingFirst`, `Papers.arxiv_2106_10917.multiBernoulli`, `Papers.arxiv_2106_10917.multiLah`, Theorems 2, 4, and 5, and the analytic disk/interval Taylor expansions hold across all `k : List ℤ` and `n : ℕ` (including `k = []`, nonpositive weights, and `n < |k|`), generalizing the paper's $k_i \ge 1$ and $n \ge r$ hypotheses where applicable.
- **Theorem 3 depth assumption**: Writing the weight list as `k ++ [a, -(b : ℤ)]` (`k : List ℤ`, `a : ℤ`, `b : ℕ`) makes the implicit depth requirement $r \ge 2$ (needed for the penultimate weight $k_{r-1}$ in Theorem 3) explicit while preserving all out-of-range terms and providing the companion `Papers.arxiv_2106_10917.multiLah_singleton_neg` for depth $r = 1$.
- **Exact integer parity signs**: Factors $(-1)^{n - r - m}$ in Theorem 2 and $(-1)^{m - l}$ in Theorem 5 use integer exponentiation (`ℤ`), avoiding truncated natural-number subtraction when $m > n - r$ or $m < l$.

## Module Structure & Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2106_10917`.

| Module | Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2106_10917.*`) |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2106_10917/Preliminaries.lean) | Section 1 (`lines 96–146`, Eqs. `(1)–(7)`, `(9)`) | `ascPochhammer_eq_sum_lahNumber_descPochhammer_eq1`, `lahNumber_eq_choose_mul_factorial_div`, `lahPow_eq_inv_factorial_smul`, `hasSum_lahNumber_div_factorial_complex`, `hasSum_lahNumber_div_factorial_real`, `hasSum_higherOrderBernoulli_div_factorial_complex`, `oneSubExpNeg`, `oneSubExpNeg_pow_eq_factorial_smul`, `oneSubExpNeg_pow_mul_rescale_higherOrderBernoulli`, `norm_one_sub_exp_neg_lt_one`, `hasFPowerSeriesOnBall_subst_oneSubExpNeg_of_summable` |
| [`MultiLog.lean`](Papers/arxiv_2106_10917/MultiLog.lean) | Sections 1–2 (`lines 130–134`, `155–186`, Eqs. `(8)`, `(11)–(15)`) | `multiLogDivXPow`, `multiLog_eq_X_pow_mul_divXPow`, `X_mul_derivative_multiLog_concat_eq11`, `one_sub_X_mul_derivative_multiLog_concat_one_eq12`, `multiLog_replicate_one_eq13`, `multiLogC`, `multiLogR`, `hasSum_multiLogC`, `hasSum_multiLogR`, `multiLogC_map_natCast_eq_multiplePolylog`, `hasDerivAt_multiLogC_concat`, `hasDerivAt_multiLogC_concat_one`, `multiLogC_replicate_one`, `multiLogR_replicate_one` |
| [`MultiBernoulli.lean`](Papers/arxiv_2106_10917/MultiBernoulli.lean) | Sections 1–2 (`lines 136–146`, `150–154`, `184–194`, Eqs. `(9)–(10)`, `(16)`, Lemma `1`) | `multiStirlingFirst_replicate_one`, `multiStirlingFirst_replicate_one_eq_signed`, `multiLog_eq_mk_multiStirlingFirst`, `hasSum_multiStirlingFirst_div_factorial_complex`, `multiBernoulliSeries`, `multiBernoulli`, `multiBernoulli_replicate_one`, `hasSum_multiBernoulli_div_factorial_complex`, `hasSum_multiBernoulli_div_factorial_real`, `exists_multiBernoulli_witness` |
| [`MultiLah.lean`](Papers/arxiv_2106_10917/MultiLah.lean) | Section 2 (`lines 210–223`, Eqs. `(18)–(19)`) | `multiLahSeries`, `multiLah`, `multiLah_eq_zero_of_lt`, `multiLahSeries_replicate_one`, `multiLah_replicate_one`, `hasSum_multiLah_div_factorial_complex`, `hasSum_multiLah_div_factorial_real`, `exists_multiLah_witness` |
| [`MainTheorems.lean`](Papers/arxiv_2106_10917/MainTheorems.lean) | Section 2 (`lines 195–209`, `254–287`, Eqs. `(17)`, `(22)–(24)`, Theorems `2`, `4`, `5`) | `coeff_subst_oneSubExpNeg_multiLog`, `multiBernoulliSeries_eq_rescale_higherOrderBernoulli_mul`, `multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst`, `multiLogDivXPow_eq_subst_multiBernoulliSeries`, `multiStirlingFirst_add_eq_sum_multiBernoulli_stirlingFirst`, `multiLah_eq_sum_multiStirlingFirst_stirlingSecond`, `exists_mainTheorems_witness` |
| [`MultiLahRecurrence.lean`](Papers/arxiv_2106_10917/MultiLahRecurrence.lean) | Section 2 (`lines 224–253`, Eqs. `(20)–(21)`, Theorem `3`) | `multiLogCoeff_append_neg`, `multiLog_append_neg`, `multiLahSeries_append_neg`, `multiLah_append_neg`, `multiLah_singleton_neg`, `exists_multiLahRecurrence_witness` |
| [`../arxiv-2106.10917.lean`](Papers/arxiv_2106_10917/) | Umbrella re-export | Re-exports all six modules above |

## Main Results Formalized

1. **Lemma 1** (`Papers.arxiv_2106_10917.multiStirlingFirst_replicate_one`, `Papers.arxiv_2106_10917.multiStirlingFirst_replicate_one_eq_signed`):
   $S_1^{(1,\dots,1)}(n, r) = \genfrac{[}{]}{0pt}{}{n}{r} = (-1)^{n-r} s(n, r)$ for all $n, r \in \mathbb{N}$.
2. **Theorem 2** (`Papers.arxiv_2106_10917.multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst`):
   Expresses $B_n^{(k)}$ for any $k : \mathrm{List}\,\mathbb{Z}$ and $n \in \mathbb{N}$ in terms of higher-order Bernoulli numbers $B_{n-l}^{(|k|)}$, Stirling numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{l + |k|}{m}$, and multi-Stirling numbers $S_1^{(k)}(m, |k|)$.
3. **Theorem 3** (`Papers.arxiv_2106_10917.multiLah_append_neg`, with depth-$1$ companion `Papers.arxiv_2106_10917.multiLah_singleton_neg`):
   Establishes the recurrence for $L^{(k \mathbin{+\!+} [a, -b])}(n, |k| + 2)$ in terms of Stirling numbers of the second kind and $L^{(k \mathbin{+\!+} [a - j])}(p - l, |k| + 1)$.
4. **Theorem 4** (`Papers.arxiv_2106_10917.multiStirlingFirst_add_eq_sum_multiBernoulli_stirlingFirst`):
   Expresses $S_1^{(k)}(n + |k|, |k|)$ in terms of multi-Bernoulli numbers $B_m^{(k)}$ and unsigned Stirling numbers of the first kind $\genfrac{[}{]}{0pt}{}{n}{m}$.
5. **Theorem 5** (`Papers.arxiv_2106_10917.multiLah_eq_sum_multiStirlingFirst_stirlingSecond`):
   Expresses $L^{(k)}(n, |k|)$ in terms of multi-Stirling numbers of the first kind $S_1^{(k)}(m, |k|)$ and Stirling numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{l}{m}$.

## Non-Vacuity & Numerical Witnesses

The witness theorems verify nontriviality of `PowerSeries ℚ` together with exact rational identities evaluated directly from the theorems and defining series:
- `Papers.arxiv_2106_10917.exists_preliminaries_witness`: $L(3, 2) = 6$, $B_1^{(2)} = -1$, $B_2^{(2)} = 5/6$.
- `Papers.arxiv_2106_10917.exists_multiBernoulli_witness`: $S_1^{(1,1)}(3, 2) = 3$, $B_1^{(1,1)} = 1/2$, $S_1^{(2)}(2, 1) = 1/2$.
- `Papers.arxiv_2106_10917.exists_multiLah_witness`: $L^{(1,1)}(3, 2) = 6$, $L^{(1)}(2, 1) = 2$, $L^{\varnothing}(0, 0) = 1$.
- `Papers.arxiv_2106_10917.exists_mainTheorems_witness`: $S_1^{(1,2)}(4, 2) = 11/4$, $B_1^{(1,2)} = 1/6$, $B_2^{(1,2)} = 1/16$, $L^{(1,2)}(3, 2) = 5/2$, $L^{(1,-1)}(3, 2) = 39$.
- `Papers.arxiv_2106_10917.exists_multiLahRecurrence_witness`: $L^{(1,-1)}(2, 2) = 4$, $L^{(1,-1)}(3, 2) = 39$, $L^{(-1)}(2, 1) = 5$, $L^{(1,1,-1)}(3, 3) = 9$.
