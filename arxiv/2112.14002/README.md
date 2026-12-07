# Optimal Polynomial Approximants in $L^p$

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Raymond Centner's paper *"Optimal Polynomial Approximants in $L^p$"* ([arXiv:2112.14002v3](https://arxiv.org/abs/2112.14002)).

## Source & Attribution

- **Title:** Optimal Polynomial Approximants in $L^p$
- **Author:** Raymond Centner
- **Source:** [https://arxiv.org/abs/2112.14002](https://arxiv.org/abs/2112.14002) (`arXiv:2112.14002v3`)
- **Copyright & License:** Original paper copyright © 2021 Raymond Centner, licensed under Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer (CC BY 4.0 §5):** The original work is provided without warranties of any kind ("as-is").
- **Adaptation Notice:** This directory contains an independent, AI-generated Lean 4 formalization adapting and formalizing the mathematical definitions, theorem statements, examples, and proofs into Lean 4 under the Apache 2.0 license. No endorsement by the original author is implied.

## Overview & Module Map

Every mathematical definition, proposition, theorem, corollary, conjecture, and computational example in `arXiv:2112.14002v3` is formalized in `namespace Papers.arxiv_2112_14002` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- [Papers/arxiv-2112.14002.lean](Papers/arxiv_2112_14002/): top-level umbrella module exporting all formalization leaves.
- [Defs.lean](Papers/arxiv_2112_14002/Defs.lean): normalized circle measure `circleMeasure` (`Complex.PolydiscHardyCore.unitCircleMeasure`), circle coordinate character `circleZ` (`Complex.PolydiscHardyCore.circleChar`), $L^p(\mathbb{T})$ carrier `LpCircle`, polynomial subspaces `polySubspace`, multiplication operators `polyMulLp`, best-approximation predicate `IsOPA`, **Proposition 2.1** (`exists_isOPA`), **Proposition 2.2** (`existsUnique_isOPA`), **Definition 2.5** (`opa`), Hardy-space compatibility (`polyMulHardy`, `boundaryLp_polyMulHardy`), complex signum `complexSgn`, and $L^2$ weight `opaWeight` / `opaWeightMul`.
- [NonUniqueness.lean](Papers/arxiv_2112_14002/NonUniqueness.lean): non-uniqueness of OPAs at the endpoint exponents $p = 1$ (**Proposition 2.3**, `exists_not_unique_isOPA_one`) and $p = \infty$ (**Proposition 2.4**, `exists_not_unique_isOPA_top`).
- [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean): Hilbert-space OPA theory in $L^2(\mathbb{T})$, including linearity (**Proposition 3.1**), inner-product orthogonality (**Proposition 3.2**), Gram-matrix linear system and nonsingularity (**Theorem 3.3**), **Example 3.4**, the degree-1 zero-location criterion $|\langle g, f \rangle| > |\langle g, z f \rangle|$ (**Theorem 3.5**), **Example 3.6**, and **Example 4.4**.
- [Orthogonality.lean](Papers/arxiv_2112_14002/Orthogonality.lean): Shapiro $L^p$ orthogonality characterization (**Proposition 4.1**, `eq_opa_iff_integral_eq_zero`), boundary/disk zero-freeness when $g \equiv 0$ (**Remark 4.2**), a Case-1 counterexample (`cor4_counterexample_fg_eq_zero`) to literal **Theorem 4.3**, and the repaired **Theorem 4.3** (`opa_eq_opaTwo_weightMul`, assuming $fg \neq 0$).
- [HardyReduction.lean](Papers/arxiv_2112_14002/HardyReduction.lean): nonvanishing boundary logs, direct Herglotz outer-function construction in `exists_outer_diskHardySpace_two`, and **Theorem 4.5** (`opa_eq_opaTwo_hardy_outer`).
- [ZeroLocations.lean](Papers/arxiv_2112_14002/ZeroLocations.lean): weighted Möbius subharmonicity and lower bound on disk zeros (**Proposition 5.1**), TFAE equivalence $f(0) = 0 \iff q_{n,p}[f, 1] \equiv 0 \iff q_{n,p}[f, 1](0) = 0$ (**Proposition 5.2**), uniform zero-free disk $|z| < \sqrt{1 - \|q_{0,p}[f, 1] f - 1\|_p^p}$ (**Theorem 5.3**), and reduction of the infimal zero modulus $M_n$ to $M_1$ (**Proposition 5.4**).
- [NonnegZeroLocations.lean](Papers/arxiv_2112_14002/NonnegZeroLocations.lean): zero-freeness of $q_{1,p}[f, 1]$ on $\overline{\mathbb{D}}$ for nonnegative $f \in L^p(\mathbb{T}) \setminus \{0\}$ with $2 \le p < \infty$ (**Proposition 5.5**), **Example 5.6**, and **Conjecture 7.1** (`ShanksLpConjecture`, `shanksLpConjecture_iff_degree_one`, passed as an explicit `Prop` definition without axioms).
- [Computations.lean](Papers/arxiv_2112_14002/Computations.lean): Fourier/Cauchy integration on $\mathbb{T}$, **Example 6.1** ($q_{0,p}[1 - z, 1] = 1/2$ for all integers $p > 1$), reality of coefficients when $\widehat{f}(k) \in \mathbb{R}$ (**Proposition 6.2**), and the higher-order derivative polynomial characterization for even $p \ge 2$ (**Theorem 6.3**, `eq_opa_iff_iteratedDeriv_poly_eq_zero`).
- [ExampleComputations.lean](Papers/arxiv_2112_14002/ExampleComputations.lean) & [ExampleComputationsEven.lean](Papers/arxiv_2112_14002/ExampleComputationsEven.lean): **Example 6.4** ($f(z) = 1 - z$, $n = 1$), covering Part (i) ($p = 2$ exact formula), the exact symmetry identity $a_0 + a_1 = 1$, $a_1 \in (0, 1/2)$, $a_0 \in (1/2, 1)$, and zero-freeness in $\overline{\mathbb{D}}$ for every real $1 < p < \infty$ (`example_one_sub_X_deg_one_real_and_sum_eq_one`, `example_one_sub_X_deg_one_bounds_and_zeroFree`), the exact $p = 4$ Theorem 6.3 auxiliary polynomial and coupled nonlinear cubic system (`example_one_sub_X_deg_one_four_poly`, `example_one_sub_X_deg_one_four_system`), and exact even-$p$ univariate polynomial reduction (`evenOpaPoly`, `evenOpaPoly_coeff_one_eq_zero`, `example_one_sub_X_deg_one_even_bracket`) yielding verified 11-decimal-place rational brackets for Parts (ii)–(vii) ($p \in \{4, 6, 8, 10, 20, 30\}$) alongside verification of the Case-1 numerical inaccuracies for $p = 20$ and $p = 30$.

## Formalization Notes

1. **Theorem 4.3 (`main.tex:560-565` in `arXiv:2112.14002v3`):**
   - **Observation:** Theorem 4.3 states that for $2 \le p < \infty$, $f \in L^p(\mathbb{T}) \setminus \{0\}$, and $n \in \mathbb{N}$, if $g := \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2} \not\equiv 0$, then $q_{n,p}[f, 1] = q_{n,2}[f g, g]$. However, $q_{n,2}[f g, g]$ is only well-defined (unique) when the multiplier $f g \in L^2(\mathbb{T})$ is nonzero (`f * g ≠ 0`), which is not guaranteed by $f \not\equiv 0$ and $g \not\equiv 0$ alone when $f$ vanishes on a set of positive measure.
   - **Formalized counterexample & sharp repair:** In [Orthogonality.lean](Papers/arxiv_2112_14002/Orthogonality.lean), `cor4_counterexample_fg_eq_zero` constructs $p = 4$, $n = 0$, and $f = \mathbf{1}_{\{\mathrm{Im}(z) > 0\}} \in L^4(\mathbb{T}) \setminus \{0\}$, proving $q_{0,4}[f, 1] = 1$ and $g = q_{0,4}[f, 1] f - 1 = -\mathbf{1}_{\{\mathrm{Im}(z) \le 0\}} \neq 0$, yet $f g = 0$ almost everywhere so every $q \in \mathcal{P}_0$ minimizes $\|q f g - g\|_2 = \|g\|_2$. Adding the sharp hypothesis $f g \neq 0$ (`hfg : opaWeightMul p hp2 n f hf ≠ 0`) yields the complete proof `opa_eq_opaTwo_weightMul`. Every downstream invocation in the paper—**Theorem 4.5** ($f \in H^p(\mathbb{D}) \setminus \{0\}$, which vanishes at most on a null set by Szegő integrability `ae_ne_zero_boundaryLp_of_ne_zero`), **Open Question 3**, and **Proposition 5.5** ($f \ge 0$ in $L^p(\mathbb{T}) \setminus \{0\}$, where $\{q_{1,p}[f, 1] f - 1\} f = 0$ a.e. would force $f = 0$ a.e.)—satisfies $f g \neq 0$ automatically and is formalized without extra hypotheses.

2. **Example 6.4(vi)–(vii) (`main.tex:922-923` in `arXiv:2112.14002v3`):**
   - **Observation:** For $f(z) = 1 - z$ and any real $1 < p < \infty$, the reflection $Q^*(z) = z \overline{Q(1/\bar{z})} = (1 - \bar{a}_0) z + (1 - \bar{a}_1) \in \mathcal{P}_1$ has identical approximation error $\|Q^* f - 1\|_p = \|Q f - 1\|_p$, so uniqueness forces $a_0 + a_1 = 1$ (`example_one_sub_X_deg_one_real_and_sum_eq_one`). While the numerical approximations printed for Parts (i)–(v) ($p = 2, 4, 6, 8, 10$) match this identity (up to $10^{-10}$ rounding in $a_0$ for $p = 4$, where the true value rounds to $0.6265611581$), the numerical values printed in Example 6.4(vi) ($p = 20$: $0.4336619002 z + 0.5313377953$, sum $0.9649996955 \neq 1$, $z_0 \approx -1.22524$) and Example 6.4(vii) ($p = 30$: $0.2117474393 z + 0.2701449218$, sum $0.4818923611 \neq 1$, $z_0 \approx -1.27578$) are inaccurate.
   - **Formalized verification:** In [ExampleComputationsEven.lean](Papers/arxiv_2112_14002/ExampleComputationsEven.lean), `example_one_sub_X_deg_one_parts_vi_vii_erratum` proves that the printed approximations violate $a_0 + a_1 = 1$ and establishes exact rational brackets giving $q_{1,20}[1 - z, 1](z) \approx 0.4507588820 z + 0.5492411180$ ($z_0 \approx -1.21848$) and $q_{1,30}[1 - z, 1](z) \approx 0.4631054204 z + 0.5368945796$ ($z_0 \approx -1.15934$).

3. **Non-English / Figure Notes:** All source text is in English. Figure `Zeros_1.jpg` (`main.tex:1007`) is a numerical plot illustrating the seven roots of Example 6.4(i)–(vii); no definitions or proofs depend on figures.

## Statement-by-Statement Correspondence

| Paper Item | Source Location | Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| $L^p(\mathbb{T})$, $\mathcal{P}_n$, $f \mathcal{P}_n$ | Section 1 (`main.tex:113-128`) | `circleMeasure`, `circleZ`, `LpCircle`, `polySubspace`, `polyMulLp`, `polyMulSubspace` | [Defs.lean](Papers/arxiv_2112_14002/Defs.lean) | Proved |
| Proposition 2.1 (Existence) | `main.tex:154-162` | `IsOPA`, `exists_isOPA` | [Defs.lean](Papers/arxiv_2112_14002/Defs.lean) | Proved |
| Proposition 2.2 (Uniqueness) | `main.tex:175-183` | `existsUnique_isOPA` | [Defs.lean](Papers/arxiv_2112_14002/Defs.lean) | Proved |
| Proposition 2.3 ($L^1$ non-uniqueness) | `main.tex:187-216` | `isOPA_one_of_mem_Icc`, `exists_not_unique_isOPA_one` | [NonUniqueness.lean](Papers/arxiv_2112_14002/NonUniqueness.lean) | Proved |
| Proposition 2.4 ($L^\infty$ non-uniqueness) | `main.tex:220-265` | `isOPA_top_one_sub_X_iff`, `exists_not_unique_isOPA_top` | [NonUniqueness.lean](Papers/arxiv_2112_14002/NonUniqueness.lean) | Proved |
| Definition 2.5 ($n$th OPA $q_{n,p}[f, g]$) | `main.tex:269-273` | `opa`, `opa_isOPA`, `eq_opa_iff` | [Defs.lean](Papers/arxiv_2112_14002/Defs.lean) | Proved |
| Proposition 3.1 (Linearity in $L^2$) | `main.tex:296-306` | `opaTwo_add`, `opaTwo_smul`, `opaTwo_linear_comb` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Proposition 3.2 ($L^2$ orthogonality) | `main.tex:310-319` | `eq_opaTwo_iff_inner_eq_zero` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Theorem 3.3 (Coefficients in $L^2$) | `main.tex:325-356` | `opaGramMatrix`, `opaRhsVec`, `opaTwo_gram_mulVec`, `eq_opaTwo_of_gram_mulVec`, `opaGramMatrix_det_ne_zero` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Example 3.4 ($q_{1,2}[1 - z, 1]$) | `main.tex:362-384` | `example_opaTwo_one_sub_X` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Theorem 3.5 (Degree-1 zero test in $L^2$) | `main.tex:398-455` | `opaTwo_one_zeroFree_closedBall_iff` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Example 3.6 (Zero in $\overline{\mathbb{D}}$) | `main.tex:459-483` | `example_zero_in_closedBall` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Proposition 4.1 ($L^p$ orthogonality) | `main.tex:530-544` | `eq_opa_iff_integral_eq_zero` | [Orthogonality.lean](Papers/arxiv_2112_14002/Orthogonality.lean) | Proved |
| Remark 4.2 ($g \equiv 0$ zero-freeness) | `main.tex:554-556` | `opa_zeroFree_sphere_of_weight_eq_zero`, `opa_zeroFree_closedBall_of_hardy_weight_eq_zero` | [Orthogonality.lean](Papers/arxiv_2112_14002/Orthogonality.lean) | Proved |
| Theorem 4.3 ($q_{n,p}[f, 1] = q_{n,2}[f g, g]$) | `main.tex:560-581` | `cor4_counterexample_fg_eq_zero`, `opa_eq_opaTwo_weightMul` | [Orthogonality.lean](Papers/arxiv_2112_14002/Orthogonality.lean) | Case-1 counterexample + sharp repair proved |
| Example 4.4 (Weighted $q_{1,2}[f g, g]$ zero in $\mathbb{D}$) | `main.tex:587-589` | `example_opaTwo_weighted_eq`, `example_opaTwo_weighted_zero_in_ball` | [L2Theory.lean](Papers/arxiv_2112_14002/L2Theory.lean) | Proved |
| Theorem 4.5 (Reduction to outer $h \in H^2$) | `main.tex:601-618` | `opa_eq_opaTwo_hardy_outer` | [HardyReduction.lean](Papers/arxiv_2112_14002/HardyReduction.lean) | Proved |
| Proposition 5.1 (Zero modulus lower bound) | `main.tex:670-690` | `sqrt_one_sub_norm_rpow_le_norm_zero` | [ZeroLocations.lean](Papers/arxiv_2112_14002/ZeroLocations.lean) | Proved |
| Proposition 5.2 (Vanishing at $0$ TFAE) | `main.tex:694-721` | `eval_zero_eq_zero_tfae`, `opa_eq_zero_iff_eval_zero_eq_zero`, `opa_eval_zero_eq_zero_iff` | [ZeroLocations.lean](Papers/arxiv_2112_14002/ZeroLocations.lean) | Proved |
| Theorem 5.3 (Uniform zero-free disk) | `main.tex:725-738` | `sqrt_one_sub_norm_opa_zero_pos`, `opa_zeroFree_ball_sqrt_one_sub_norm_opa_zero` | [ZeroLocations.lean](Papers/arxiv_2112_14002/ZeroLocations.lean) | Proved |
| Proposition 5.4 ($M_1 \le M_n$) | `main.tex:743-772` | `opaZeroModuli`, `infZeroModulus`, `opaZeroModuli_subset_one`, `infZeroModulus_one_le` | [ZeroLocations.lean](Papers/arxiv_2112_14002/ZeroLocations.lean) | Proved |
| Proposition 5.5 (Nonnegative $f \in L^p \setminus \{0\}$) | `main.tex:784-798` | `opa_one_zeroFree_closedBall_of_nonneg` | [NonnegZeroLocations.lean](Papers/arxiv_2112_14002/NonnegZeroLocations.lean) | Proved |
| Example 5.6 ($f(z) = \lvert 1 - z \rvert^2$) | `main.tex:800-802` | `example_abs_one_sub_sq_zeroFree`, `example_abs_one_sub_sq_opaTwo` | [NonnegZeroLocations.lean](Papers/arxiv_2112_14002/NonnegZeroLocations.lean) | Proved |
| Example 6.1 ($q_{0,p}[1 - z, 1] = 1/2$) | `main.tex:826-858` | `example_opa_zero_one_sub_X`, `example_opa_zero_one_sub_X_nat` | [Computations.lean](Papers/arxiv_2112_14002/Computations.lean) | Proved |
| Proposition 6.2 (Real Fourier coeffs) | `main.tex:864-875` | `opa_coeff_im_eq_zero_of_fourierCoeff_real` | [Computations.lean](Papers/arxiv_2112_14002/Computations.lean) | Proved |
| Theorem 6.3 (Even-$p$ derivative test) | `main.tex:879-904` | `conjReversePoly`, `eq_opa_iff_iteratedDeriv_poly_eq_zero` | [Computations.lean](Papers/arxiv_2112_14002/Computations.lean) | Proved |
| Example 6.4 ($f(z) = 1 - z$, $n = 1$, Parts i–vii) | `main.tex:914-968` | `example_one_sub_X_deg_one_two`, `example_one_sub_X_deg_one_real_and_sum_eq_one`, `example_one_sub_X_deg_one_bounds_and_zeroFree`, `example_one_sub_X_deg_one_four_poly`, `example_one_sub_X_deg_one_four_system`, `evenOpaPoly_coeff_one_eq_zero`, `example_one_sub_X_deg_one_even_bracket`, `example_one_sub_X_deg_one_parts_ii_to_v_approx`, `example_one_sub_X_deg_one_parts_vi_vii_erratum` | [ExampleComputations.lean](Papers/arxiv_2112_14002/ExampleComputations.lean), [ExampleComputationsEven.lean](Papers/arxiv_2112_14002/ExampleComputationsEven.lean) | Proved (+ Case-1 numerical brackets for Parts vi–vii) |
| Conjecture 7.1 ($H^p$ Shanks Conjecture) | `main.tex:1029-1031` | `ShanksLpConjecture`, `shanksLpConjecture_def`, `shanksLpConjecture_iff_degree_one` | [NonnegZeroLocations.lean](Papers/arxiv_2112_14002/NonnegZeroLocations.lean) | Stated as `Prop` + equivalence proved |

## Build Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2112_14002'
```
