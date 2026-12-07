# Formalization of `arXiv:2106.14751`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *A New Approach to Bell and poly-Bell Numbers and Polynomials*
**Authors:** Dae San Kim, Dmitry V. Dolgy, Hye-Kyung Kim, Hyunseok Lee, and Taekyun Kim (2021)
**Source:** [https://arxiv.org/abs/2106.14751v1](https://arxiv.org/abs/2106.14751v1) (`arXiv:2106.14751v1`)
**Umbrella module:** `Papers.arxiv_2106_14751` (`Papers/arxiv_2106_14751.lean`)

## Formalization Notes

Source: `main.tex`
(*"A New Approach to Bell and poly-Bell Numbers and Polynomials"*, Dae San Kim, D. V. Dolgy,
Hye Kyoung Kim, Hyunseok Lee, and Taekyun Kim, `arXiv:2106.14751v1`).

### 1. Statement Discrepancy and Poles in Theorem 6 (`main.tex`, line 307)

1. **Exact source location**: `main.tex`, Section 3 (*Degenerate Bell
   Polynomials of the second kind*), Theorem 6, lines 304–313 (following Eqs. (33)–(34)):
   > For $n \ge 1$, we have
   > $$x^n = \frac{\lambda^{1-n}}{(1)_{n, 1/\lambda}} = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x) S_{2, \lambda}(n, k).$$
   > In particular,
   > $$\lambda^{n-1} (1)_{n, 1/\lambda} = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda} S_{2, \lambda}(n, k).$$

2. **Explanation of the discrepancy**:
   Comparing coefficients of $t^n / n!$ in Eqs. (33) and (34) yields the
   cleared identity
   $$\lambda^{n-1} (1)_{n, 1/\lambda}\, x^n = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)\, S_{2, \lambda}(n, k),$$
   consistent with the $x = 1$ specialization on line 311. In the display on line 307:
   - the second equals sign (`=`) appears in place of multiplication (`\cdot` or juxtaposition)
     between $\frac{\lambda^{1-n}}{(1)_{n, 1/\lambda}}$ and the right-hand sum; and
   - dividing by $\lambda^{n-1} (1)_{n, 1/\lambda}$ omits the zeros $\lambda \in \{1, \dots, n - 1\}$
     of $(1)_{n, 1/\lambda} = \prod_{j=0}^{n-1} (1 - j / \lambda)$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2106_14751/DegenerateBellSecondKind.lean`):
   - `degBellSecond_theorem6_typo_counterexample`: at the regular parameter values $\lambda = 3$,
     $n = 2$, $x = 1$ (where $\lambda \neq 0$ and $(1)_{2, 1/3} = 2/3 \neq 0$), the three expressions
     $x^n$, $\frac{\lambda^{1-n}}{(1)_{n, 1/\lambda}}$, and
     $\sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x) S_{2, \lambda}(n, k)$ evaluate to $1$, $1/2$, and
     $2$, respectively, which are pairwise distinct.
   - `not_exists_scalar_degBellSecond_at_pole`: at the pole $\lambda = 1$, $n = 2$, $x = 1$, both
     $(1)_{2, 1} = 0$ and $\sum_{k=1}^{2} \mathrm{bel}_{k, 1}(1) S_{2, 1}(2, k) = 0$, so there is
     no scalar $c \in \mathbb{R}$ for which $1^2 = c \sum_{k=1}^{2} \mathrm{bel}_{k, 1}(1) S_{2, 1}(2, k)$.

4. **Amended statements** (`Papers/arxiv_2106_14751/DegenerateBellSecondKind.lean`):
   - `pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond` proves the cleared
     identity $\lambda^{n-1} (1)_{n, 1/\lambda}\, x^n = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x) S_{2, \lambda}(n, k)$
     for all $\lambda \neq 0$, $x \in \mathbb{R}$, and $n \ge 1$ (together with its polynomial
     form `Polynomial.pow_mul_degenerateDescFactorial_smul_X_pow_eq_sum_degBellSecond` and $x = 1$
     specialization `pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber` matching line 311).
   - `pow_eq_inv_mul_sum_eval_degBellSecond` proves the divided formula
     $x^n = \frac{1}{\lambda^{n-1} (1)_{n, 1/\lambda}} \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x) S_{2, \lambda}(n, k)$
     under the sharp hypothesis $\lambda \neq 0$, $n \ge 1$, and $\lambda \notin \{1, \dots, n - 1\}$
     (characterized via `degenerateDescFactorial_inv_one_ne_zero_iff` in `Preliminaries.lean`).

## Source & Attribution

- **Title**: *A New Approach to Bell and poly-Bell Numbers and Polynomials*
- **Author(s)**: Dae San Kim, Dmitry V. Dolgy, Hye-Kyung Kim, Hyunseok Lee, and Taekyun Kim
- **Source**: [https://arxiv.org/abs/2106.14751](https://arxiv.org/abs/2106.14751) (archived arXiv record: [`arXiv:2106.14751v1`](https://arxiv.org/abs/2106.14751v1), 2021-06-28)
- **Copyright**: Copyright © 2021 Dae San Kim, Dmitry V. Dolgy, Hye-Kyung Kim, Hyunseok Lee, and Taekyun Kim (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2106_14751.lean` and `Papers/arxiv_2106_14751/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2106.14751v1` in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on `Mathlib` and
`TauCeti` formal power series (`PowerSeries`), polynomials (`Polynomial`), and real analysis
(`HasSum`, `Filter.Tendsto`), together with enumerative Stirling, degenerate falling factorial, and
derangement libraries.

All formal generating-function identities are formalized unconditionally in $A\llbracket X \rrbracket$
(over $\mathbb{R}[X]$, $\mathbb{R}$, or general commutative $\mathbb{Q}$- and $\mathbb{R}$-algebras
$A$), and degenerate logarithm and polylogarithm definitions extend continuously at $\lambda = 0$ to
their classical counterparts. Real-analytic definitions (`Real.degLogOneAdd`, `Real.polylogInt`,
`Real.degPolylog`, real compositional inverses) and identities involving $1/\lambda$ or denominator
poles ($\lambda \neq 0$, $\lambda \notin \{1, \dots, n - 1\}$ in Theorem 6, Theorems 5/7/10/11, and
the $1/\lambda$ series expansions) carry their natural domain guards explicitly. Section 6 contains
concluding prose remarks with no mathematical theorems.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2106_14751.lean` | Umbrella module re-exporting all five paper modules below. |
| `Papers/arxiv_2106_14751/Preliminaries.lean` | Section 1 (Eqs. (1)–(12)): formal substitution finite-sum formula, classical Touchard–Bell polynomials and EGF, degenerate logarithm $\log_\lambda(1 + t)$ (formal and real, extending continuously at $\lambda = 0$), degenerate Stirling numbers $S_{1, \lambda}(n, k)$ and $S_{2, \lambda}(n, k)$ with orthogonality and $\lambda \to 0$ limits, degenerate Bell polynomials and numbers, and formal/real polylogarithms $\mathrm{Li}_k$ and $\mathrm{Li}_{k, \lambda}$. |
| `Papers/arxiv_2106_14751/BellSecondKind.lean` | Section 2 (Eqs. (13)–(25), Theorems 1–4): compositional inversions between $e^{e^t - 1} - 1$ and $\log(1 + \log(1 + t))$, Bell numbers and polynomials of the second kind $\mathrm{bel}_n$, $\mathrm{bel}_n(x)$, explicit unsigned Stirling expansions, differential/derangement convolution identity (`numDerangements`), iterated Stirling orthogonality, and monomial inversion for $x^n$. |
| `Papers/arxiv_2106_14751/DegenerateBellSecondKind.lean` | Section 3 (Eqs. (26)–(35), Theorems 5–7): compositional inversions between $e_\lambda(e_\lambda(t) - 1) - 1$ and $\log_\lambda(1 + \log_\lambda(1 + t))$, degenerate Bell numbers and polynomials of the second kind $\mathrm{bel}_{n, \lambda}$, $\mathrm{bel}_{n, \lambda}(x)$ (with $\lambda = 0$ specializations and $\lambda \neq 0$ $1/\lambda$-series expansions), cleared and pole-guarded Theorem 6 monomial inversion alongside concrete counterexamples (`## Formalization Notes`), and iterated degenerate Stirling orthogonality. |
| `Papers/arxiv_2106_14751/PolyBellSecondKind.lean` | Section 4 (Eqs. (36)–(39), Theorems 8–9): poly-Bell polynomials and numbers of the second kind $\mathrm{bel}_n^{(k)}(x)$, $\mathrm{bel}_n^{(k)}$, signed and unsigned Stirling expansions, $k = 1$ reduction to $(-1)^{n-1} \mathrm{bel}_n(x)$, and polylogarithm Stirling-convolution monomial inversion. |
| `Papers/arxiv_2106_14751/DegeneratePolyBellSecondKind.lean` | Section 5 (Eqs. (40)–(43), Theorems 10–11): degenerate poly-Bell polynomials and numbers of the second kind $\mathrm{bel}_{n, \lambda}^{(k)}(x)$, $\mathrm{bel}_{n, \lambda}^{(k)}$ (with $\lambda = 0$ specializations and $\lambda \neq 0$ $1/\lambda$-expansions), degenerate Stirling expansions, $k = 1$ reduction to $(-1)^{n-1} \mathrm{bel}_{n, \lambda}(x)$, degenerate polylogarithm monomial inversion, $\lambda \to 0$ limit bridges, and a joint witness across all sections. |
| `## Formalization Notes` | Formalization notes, compiling counterexamples, and amended statements for Theorem 6 (`main.tex`, line 307). |

## Paper-to-Lean Correspondence

All paper-specific Lean declarations below live in `namespace Papers.arxiv_2106_14751` (omitted as a common prefix in the table, except for re-exported `PaperLib` Stirling EGFs).

| Paper item (`arXiv:2106.14751v1`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1: Eqs. (1)–(4) | `PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow`, `PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow`, `Polynomial.touchardBell`, `PowerSeries.exp_subst_C_mul_exp_sub_one`, `PowerSeries.exp_subst_exp_sub_one` | Classical Stirling EGFs and Touchard–Bell polynomials. |
| Section 1: Eqs. (5)–(10) | `PowerSeries.degLogOneAdd`, `PowerSeries.degLogOneAdd_zero_left_eq_log`, `Real.degLogOneAdd`, `PowerSeries.subst_degLogOneAdd_degExp_sub_one`, `PowerSeries.subst_degExp_sub_one_degLogOneAdd`, `degLogStirlingFirst`, `degLogStirlingFirst_zero_left`, `degStirlingSecond`, `sum_degStirlingSecond_mul_degLogStirlingFirst`, `sum_degLogStirlingFirst_mul_degStirlingSecond`, `Polynomial.degTouchardBell`, `degTouchardBellNumber` | Continuous $\lambda = 0$ extensions, convergent `HasSum` expansions ($\lambda \neq 0$, $|t| < 1$), and $\lambda \to 0$ limits. |
| Section 1: Eqs. (11)–(12) | `PowerSeries.polylogSeries`, `PowerSeries.polylogSeries_one`, `Real.polylogInt`, `Real.polylogInt_one`, `PowerSeries.degPolylogSeries`, `PowerSeries.degPolylogSeries_zero_left`, `PowerSeries.degPolylogSeries_one`, `Real.degPolylog`, `Real.degPolylog_zero_left`, `Real.hasSum_degPolylog`, `Real.degPolylog_one` | Formal and convergent ($|x| < 1$; $\lambda \neq 0$ for `hasSum_degPolylog`) polylogarithms and $k = 1$ specializations. |
| Section 2: Eqs. (13)–(14) | `PowerSeries.exp_subst_exp_sub_one_sub_one`, `PowerSeries.subst_log_log_exp_exp_sub_one`, `PowerSeries.subst_exp_exp_sub_one_log_log`, `Real.log_one_add_log_one_add_exp_exp_sub_one`, `Real.exp_exp_sub_one_log_one_add_log_one_add` | Formal compositional inversion and real-analytic inverse on $t > e^{-1} - 1$. |
| Section 2: Eqs. (15)–(16), Theorem 1 | `bellSecondNumber`, `PowerSeries.log_subst_log`, `bellSecondNumber_eq_sum_signedStirlingFirst`, `neg_one_pow_mul_bellSecondNumber` | Bell numbers of the second kind and unsigned Stirling expansion. |
| Section 2: Eqs. (17)–(19) | `Polynomial.bellSecond`, `PowerSeries.log_subst_C_mul_log`, `PowerSeries.log_subst_X_mul_log`, `PowerSeries.log_subst_C_mul_log_real`, `Polynomial.eval_bellSecond_one` | Bell polynomials of the second kind and their EGF. |
| Section 2: Eqs. (20)–(22), Theorem 2 | `PowerSeries.derivative_log_subst_C_mul_log`, `PowerSeries.derivative_log_subst_C_mul_log_eq_inv`, `PowerSeries.C_mul_exp_neg_div_one_add_C_mul_X`, `PowerSeries.neg_inv_one_sub_X_mul_exp_neg`, `sum_eval_bellSecond_neg_one_mul_stirlingSecond` | Differential identity and derangement identity $\sum_{k=0}^n \mathrm{bel}_{k+1}(-1) S_2(n, k) = -d_n$. |
| Section 2: Eq. (23), Theorem 3 | `PowerSeries.X_eq_mk_sum_sum_bellSecondNumber_mul_stirlingSecond`, `sum_sum_bellSecondNumber_mul_stirlingSecond`, `bellSecondNumber_one` | Iterated Stirling orthogonality for $n \ge 2$. |
| Section 2: Eqs. (24)–(25), Theorem 4 | `PowerSeries.log_subst_C_mul_X_eq_mk_sum_bellSecond`, `PowerSeries.log_subst_C_mul_X`, `Polynomial.X_pow_eq_sum_bellSecond_mul_stirlingSecond`, `pow_eq_sum_eval_bellSecond_mul_stirlingSecond`, `one_eq_sum_bellSecondNumber_mul_stirlingSecond` | Monomial inversion for $x^n$ and $x = 1$ specialization. |
| Section 3: Eqs. (26)–(27) | `PowerSeries.degExp_one_subst_degExp_sub_one_sub_one`, `PowerSeries.subst_degLogOneAdd_degLogOneAdd_degExp_degExp_sub_one`, `PowerSeries.subst_degExp_degExp_sub_one_degLogOneAdd_degLogOneAdd` | Degenerate mutual compositional inverses for $\lambda \neq 0$. |
| Section 3: Eqs. (28)–(29), Theorem 5 | `degBellSecondNumber`, `degBellSecondNumber_zero_left`, `PowerSeries.degLogOneAdd_subst_degLogOneAdd_real`, `PowerSeries.degLogOneAdd_subst_degLogOneAdd`, `degBellSecondNumber_eq_sum` | Degenerate Bell numbers of the second kind and Stirling formula ($\lambda \neq 0$). |
| Section 3: Eqs. (30)–(32) | `Polynomial.degBellSecond`, `Polynomial.degBellSecond_zero_left`, `PowerSeries.degLogOneAdd_subst_C_mul_degLogOneAdd`, `PowerSeries.degLogOneAdd_subst_X_mul_degLogOneAdd`, `PowerSeries.degLogOneAdd_subst_C_mul_degLogOneAdd_real` | Degenerate Bell polynomials of the second kind ($\lambda \neq 0$ sum formulas, $\lambda = 0$ specialization) and EGF. |
| Section 3: Eqs. (33)–(34), Theorem 6 | `PowerSeries.degLogOneAdd_rescale_eq_mk_sum_degBellSecond`, `PowerSeries.degLogOneAdd_rescale`, `pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond`, `pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber`, `pow_eq_inv_mul_sum_eval_degBellSecond`, `degBellSecond_theorem6_typo_counterexample`, `not_exists_scalar_degBellSecond_at_pole` | Cleared ($\lambda \neq 0$) and pole-guarded Theorem 6 identities plus compiling counterexamples (see `## Formalization Notes`). |
| Section 3: Eq. (35), Theorem 7 | `sum_sum_degBellSecondNumber_mul_degStirlingSecond_eq_ite`, `sum_sum_degBellSecondNumber_mul_degStirlingSecond`, `degBellSecondNumber_one` | Iterated degenerate Stirling orthogonality for $\lambda \neq 0$, $n \ge 2$. |
| Section 4: Eqs. (36)–(37), Theorem 8, $k = 1$ reduction | `Polynomial.polyBellSecond`, `polyBellSecondNumber`, `PowerSeries.polylogSeries_subst_neg_X_mul_log_neg`, `Polynomial.polyBellSecond_eq_sum_signedStirlingFirst`, `Polynomial.polyBellSecond_eq_sum`, `Polynomial.eval_polyBellSecond`, `polyBellSecondNumber_eq_sum`, `Polynomial.polyBellSecond_one_left`, `PowerSeries.neg_log_subst_C_mul_log_neg` | Poly-Bell polynomials and numbers of the second kind and $k = 1$ reduction. |
| Section 4: Eqs. (38)–(39), Theorem 9 | `PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond`, `div_zpow_eq_inv_factorial_mul_sum_eval_polyBellSecond`, `Polynomial.X_pow_eq_zpow_div_factorial_smul_sum_polyBellSecond`, `pow_eq_zpow_div_factorial_mul_sum_eval_polyBellSecond`, `one_eq_zpow_div_factorial_mul_sum_polyBellSecondNumber` | Polylogarithm monomial inversion for $x^n$ and $1$. |
| Section 5: Eqs. (40)–(41), Theorem 10, $k = 1$ reduction | `Polynomial.degPolyBellSecond`, `Polynomial.degPolyBellSecond_zero_left`, `degPolyBellSecondNumber`, `degPolyBellSecondNumber_zero_left`, `PowerSeries.degPolylogSeries_subst_neg_X_mul_degLogOneAdd_neg`, `Polynomial.neg_one_pow_smul_degPolyBellSecond`, `neg_one_pow_mul_eval_degPolyBellSecond`, `neg_one_pow_mul_degPolyBellSecondNumber`, `Polynomial.neg_one_pow_smul_degPolyBellSecond_one_left`, `PowerSeries.neg_degLogOneAdd_subst_C_mul_degLogOneAdd_neg` | Degenerate poly-Bell polynomials and numbers of the second kind ($\lambda \neq 0$ sum expansions, $\lambda = 0$ specialization) and $k = 1$ reduction. |
| Section 5: Eqs. (42)–(43), Theorem 11, $\lambda \to 0$ limits | `PowerSeries.degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond`, `PowerSeries.degPolylogSeries_rescale`, `pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond`, `Polynomial.neg_pow_mul_degenerateDescFactorial_div_zpow_smul_X_pow_eq_sum_degPolyBellSecond`, `neg_pow_mul_degenerateDescFactorial_div_zpow_eq_sum_degPolyBellSecondNumber`, `Polynomial.tendsto_eval_degPolyBellSecond_zero`, `exists_polyBell_section5_witness` | Degenerate polylogarithm monomial inversion ($\lambda \neq 0$), classical limits, and joint witness. |
