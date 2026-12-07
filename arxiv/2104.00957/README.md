# Formalization of `arXiv:2104.00957v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization, verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), of every mathematical definition, formula, derivation, and theorem in the compiled body (`main.tex`, lines 1–342 up to `\end{document}`) of R. B. Paris, *"A note on some infinite sums of Hurwitz zeta functions"*.

## Source & Attribution

- **Title**: *A note on some infinite sums of Hurwitz zeta functions*
- **Author(s)**: R B Paris
- **Copyright**: Copyright © 2021 R B Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00957 (`arXiv:2104.00957v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and its accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: All proofs use **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axiomatized pillars, and zero open-conjecture hypotheses. Trailing draft material after `\end{document}` in `main.tex` (lines 343–411) is uncompiled and outside the scope of the paper.
- **Canonical carriers**: Uses `PaperLib.NumberTheory.LSeries.HurwitzLerchZeta`, `PaperLib.NumberTheory.LSeries.HurwitzLerchContinuation` (`Complex.hurwitzLerchPhi`, `hurwitzLerchZeta`), `PaperLib.Analysis.Prestarlike.Basic` (`Complex.slitPlaneOne`), `PaperLib.Analysis.SpecialFunctions.LerchTranscendent` (`Real.lerchPhi`), `PaperLib.Combinatorics.Derangements.EulerianSeries` (`Polynomial.hirzebruchEulerianPoly`), `PaperLib.NumberTheory.DirichletEta.Series` (`dirichletEtaTerm`), `ascPochhammer`, `riemannZeta`, and `TauCeti.MeasureTheory.Integral.RpowLaplace`.
- **Source discrepancies repaired and witnessed**: Four localized formula discrepancies in `arXiv:2104.00957v2` (`main.tex` lines 76, 181, 231, and 303) are formalized with concrete counterexample theorems and repaired statements documented in [Formalization Notes](#formalization-notes). All downstream equations (Eqs. (2.1)–(2.4), (3.1), (3.6)–(3.7), and (4.2)–(4.4)) are unaffected and proved in full.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2104_00957` and are re-exported by [`Papers/arxiv_2104_00957.lean`](Papers/arxiv_2104_00957/):

- [`HurwitzZeta.lean`](Papers/arxiv_2104_00957/HurwitzZeta.lean): Two-variable Hurwitz zeta function `hurwitzZeta`, series representation (`hasSum_hurwitzZeta`, `hurwitzZeta_eq_tsum`), shift identity (`hurwitzZeta_add_one`), bridge to `hurwitzLerchZeta`, and half-parameter identity `hurwitzZeta_one_half_of_ne_one`.
- [`LaplaceIntegrals.lean`](Papers/arxiv_2104_00957/LaplaceIntegrals.lean): Complex Gamma Laplace integral (`integral_cpow_mul_exp_neg_Ioi`), repaired Eq. (1.1) (`hurwitzZeta_eq_integral` for $\mathrm{Re}(s) > 1$) with Note 1 divergence witnesses (`not_integrableOn_hurwitzKernel_of_re_le_one`, `lintegral_hurwitzKernel_half_one_eq_top`), Pochhammer binomial expansion Eq. (1.3) (`hasSum_one_sub_cpow_neg`), and alternating Laplace integral Eq. (3.5) (`hurwitzAltIntegral_eq`).
- [`Asymptotics.lean`](Papers/arxiv_2104_00957/Asymptotics.lean): Euler–Maclaurin large-parameter asymptotics Eq. (1.2) (`isBigO_hurwitzZeta_sub_leading`), explicit upper bound (`norm_hurwitzZeta_le_of_one_lt_re`), decay (`tendsto_hurwitzZeta_atTop_zero`), and moment series summability (`summable_pow_mul_hurwitzZeta_add`).
- [`ClosedFormSums.lean`](Papers/arxiv_2104_00957/ClosedFormSums.lean): Section 2 closed-form sums Eqs. (1.4) and (2.1)–(2.4): `kappa` (`kappa_eq_riemannZeta_sub_one`), `kappaTilde` (`tendsto_sum_range_kappaTilde`, `kappaTilde_eq_one_sub_two_cpow_mul_riemannZeta`), shifted sum (`tsum_hurwitzZeta_add_nat`), and alternating shifted sum (`tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat`, `tsum_neg_one_pow_mul_hurwitzZeta_add_nat`).
- [`MomentSums.lean`](Papers/arxiv_2104_00957/MomentSums.lean): Section 3 non-alternating moment sums `kappaMoment`, Eulerian generating identity (`tsum_nat_pow_mul_pow_eq_hirzebruchEulerianPoly`), integral representation (`kappaMoment_eq_integral`), Note 2 witness (`unrepaired_kappaMoment_one_four_not_summable`), and closed forms `kappaMoment_one_eq` (Eq. (3.1)), `kappaMoment_two_eq`, and `kappaMoment_three_eq`.
- [`AlternatingMoments.lean`](Papers/arxiv_2104_00957/AlternatingMoments.lean): Section 3 alternating moment sums `kappaMomentTilde`, alternating Eulerian generating identity (`tsum_neg_one_pow_mul_nat_pow_mul_pow_eq_hirzebruchEulerianPoly`), sharp partial-sum integral convergence (`tendsto_sum_range_kappaMomentTilde` for $\mathrm{Re}(s) > m + 1$), unconditional integral representation (`kappaMomentTilde_eq_integral` for $\mathrm{Re}(s) > m + 2$), closed forms Eq. (3.6) (`tendsto_sum_range_kappaMomentTilde_one`, `kappaMomentTilde_one_eq`) and Eq. (3.7) (`kappaMomentTilde_two_integral_eq`, `tendsto_sum_range_kappaMomentTilde_two`, `kappaMomentTilde_two_eq`), Note 3 witnesses (`unrepaired_kappaMomentTilde_two_four_ne`, `unrepaired_kappaMomentTilde_two_five_ne`), and even-index evaluations (`tsum_pow_mul_hurwitzZeta_two_mul`, `tsum_nat_succ_mul_hurwitzZeta_two_mul`, `tsum_nat_succ_sq_mul_hurwitzZeta_two_mul`).
- [`TransformationFormulas.lean`](Papers/arxiv_2104_00957/TransformationFormulas.lean): Section 4 parameter-inversion formulas `kappaParam` / Eq. (4.2) (`kappaParam_eq`, `kappaParam_eq_integral`), `kappaParamTilde` / Eq. (4.3) (`tendsto_sum_range_kappaParamTilde`, `kappaParamTilde_integral_eq`, `kappaParamTilde_eq_of_two_lt_re`), and $b = a$ corollaries (`tsum_hurwitzZeta_mul_nat_succ`, `tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_mul_nat_succ`, `tsum_neg_one_pow_mul_hurwitzZeta_mul_nat_succ`).
- [`LerchTransformations.lean`](Papers/arxiv_2104_00957/LerchTransformations.lean): Section 4 slit-plane Lerch transcendent extension `hurwitzLerchPhiSlit` on $\mathbb{C} \setminus [1, \infty)$ and bridges (`hurwitzLerchPhiSlit_eq_complex`, `hurwitzLerchPhiSlit_ofReal_eq_real_lerchPhi`, `hurwitzLerchPhiSlit_eq_tsum`, `hurwitzLerchPhi_eq_tsum`, `hurwitzLerchPhiSlit_eq_integral`), Note 4 witnesses (`hurwitzLerchPhi_zero_three_one_ne_unscaled_integral`, `hurwitzLerchPhi_half_three_one_ne_unscaled_integral`, `hurwitzLerchPhiSlit_neg_two_three_one_ne_unscaled_integral`, `hurwitzLerchPhiSlit_neg_two_two_one_ne_complex`), exponentially damped sums `expSumPlus` and `expSumMinus` / Eq. (4.4) (`expSumPlus_eq_integral`, `expSumMinus_eq_integral`, `expSumPlus_eq`, `expSumMinus_eq`), and $c = 0$ specializations (`hurwitzLerchPhi_one_eq_hurwitzZeta`, `hurwitzLerchPhiSlit_one_eq_hurwitzZeta`, `hurwitzLerchPhi_neg_one_eq`, `hurwitzLerchPhiSlit_neg_one_eq`, `expSumPlus_zero_eq_kappaParam`, `expSumMinus_zero_eq_kappaParamTilde`, `tendsto_sum_range_expSumMinus_zero`, `expSumPlus_zero_rhs_eq`, `expSumMinus_zero_rhs_eq`).

## Formalization Notes

This note records four localized mathematical statement discrepancies identified while formalizing R. B. Paris, *"A note on some infinite sums of Hurwitz zeta functions"*, `arXiv:2104.00957v2` (`main.tex`, compiled body lines 1–342). All four discrepancies are repairable without affecting any of the paper's main evaluations (Eqs. (2.1)–(2.4), (3.1), (3.6)–(3.7), and (4.2)–(4.4)), and each has been proved under standard Lean axioms together with concrete counterexample witnesses.

### 1. Domain of Convergence in Eq. (1.1) (`main.tex` line 76)

- **Compiled claim (Eq. (1.1), `main.tex:76`, `arXiv:2104.00957v2`)**: States the Laplace integral representation
  $$\zeta(s, \alpha) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-\alpha x}}{1 - e^{-x}}\,dx \qquad (\mathrm{Re}(s) > 0,\ \mathrm{Re}(\alpha) > 0).$$
- **Discrepancy**: As $x \to 0^+$, $(1 - e^{-x})^{-1} \sim x^{-1}$, so the integrand has magnitude $\sim x^{\mathrm{Re}(s) - 2}$ near $0$ and is non-integrable whenever $0 < \mathrm{Re}(s) \le 1$ (e.g., at $s = 1/2, \alpha = 1$). The sharp validity domain (DLMF 25.11.25) is $\mathrm{Re}(s) > 1$ and $\mathrm{Re}(\alpha) > 0$.
- **Witnesses & repair (`LaplaceIntegrals.lean`)**:
  - `Papers.arxiv_2104_00957.not_integrableOn_hurwitzKernel_of_re_le_one`: proves non-integrability on $(0, \infty)$ for every $0 < \mathrm{Re}(s) \le 1$ and $a > 0$.
  - `Papers.arxiv_2104_00957.lintegral_hurwitzKernel_half_one_eq_top`: explicit divergence witness (`∫⁻ ... = ⊤`) at $s = 1/2, \alpha = 1$.
  - `Papers.arxiv_2104_00957.integrableOn_hurwitzKernel` and `Papers.arxiv_2104_00957.hurwitzZeta_eq_integral`: sharp repaired theorem for $\mathrm{Re}(s) > 1, \mathrm{Re}(\alpha) > 0$.

### 2. Omitted $e^{-nx}$ Factor in Section 3 Termwise Expansion (`main.tex` line 181)

- **Compiled claim (`main.tex:181`, `arXiv:2104.00957v2`)**: The unnumbered intermediate identity in the derivation of $\kappa(s; m)$ writes
  $$\kappa(s; m) = \frac{1}{\Gamma(s)} \sum_{n=0}^{\infty} \frac{(m + 2)_n}{n!} \int_0^\infty x^{s-1} e^{-x} P_m(e^{-x})\,dx,$$
  omitting the factor $e^{-nx}$ arising from $(1 - e^{-x})^{-(m+2)} = \sum_{n=0}^{\infty} \frac{(m + 2)_n}{n!} e^{-nx}$.
- **Discrepancy**: Because the integral is independent of $n$ while $\frac{(m+2)_n}{n!} = \binom{n + m + 1}{m + 1} \ge 1$, the displayed series diverges whenever the integral is nonzero—in particular, for every $m \ge 1$ and every real $s > 0$ (and every complex $s$ with $\mathrm{Re}(s) > m + 2$). (For $m \ge 3$ and complex $s$ with $0 < \mathrm{Re}(s) \le m + 2$, the integral can vanish at complex zeros; for example, at $m = 3$, where $P_3(t) = 1 + 4t + t^2$, the integral $\Gamma(s)(1 + 4 \cdot 2^{-s} + 3^{-s})$ vanishes at $s_0 \approx 1.976314462270 + 4.370823578272\,i$.)
- **Witness & repair (`MomentSums.lean`)**:
  - `Papers.arxiv_2104_00957.unrepaired_kappaMoment_one_four_not_summable`: proves non-summability of the literal displayed series at $m = 1, s = 4$.
  - `Papers.arxiv_2104_00957.kappaMoment_eq_integral` and `Papers.arxiv_2104_00957.integral_exp_shift_choose_eq`: formalized with the $e^{-nx}$ factor restored, establishing all downstream closed forms (`kappaMoment_one_eq`, `kappaMoment_two_eq`, `kappaMoment_three_eq`).

### 3. Spurious $1/2$ Factor in Section 3 $m = 2$ Derivation (`main.tex` line 231)

- **Compiled claim (`main.tex:231`, `arXiv:2104.00957v2`)**: The unnumbered intermediate equality between the integral for $\tilde{\kappa}(s; 2)$ and Eq. (3.7) writes
  $$\tilde{\kappa}(s; 2) = \frac{1}{2} \sum_{n=0}^{\infty} \frac{(-1)^n (3)_n}{n!} (n + 1)^{-s} = \frac{1}{2} \sum_{n=1}^{\infty} (-1)^{n-1} (n + 1) n^{1 - s}.$$
- **Discrepancy**: Since $\frac{(3)_n}{n!} = \frac{(n + 2)(n + 1)}{2}$, the Pochhammer series $\sum_{n=0}^{\infty} \frac{(-1)^n (3)_n}{n!} (n + 1)^{-s}$ already equals $\frac{1}{2} \sum_{n=1}^{\infty} (-1)^{n-1} (n + 1) n^{1 - s}$; the leading factor $\frac{1}{2}$ in front of the $(3)_n$ sum makes that intermediate expression equal to $\frac{1}{2}\tilde{\kappa}(s; 2)$ rather than $\tilde{\kappa}(s; 2)$. Eq. (3.7) (line 232) itself does not carry the extra factor and holds as stated.
- **Witnesses & repair (`AlternatingMoments.lean`)**:
  - `Papers.arxiv_2104_00957.unrepaired_kappaMomentTilde_two_four_ne`: proves inequality at $s = 4$ against the true $m = 2$ Laplace integral representation.
  - `Papers.arxiv_2104_00957.unrepaired_kappaMomentTilde_two_five_ne`: proves inequality at $s = 5$ directly against `kappaMomentTilde 5 2`.
  - `Papers.arxiv_2104_00957.kappaMomentTilde_two_integral_eq` and `Papers.arxiv_2104_00957.kappaMomentTilde_two_eq`: formalized without the spurious $\frac{1}{2}$, yielding Eq. (3.7) in full.

### 4. Omitted $1/\Gamma(s)$ Prefactor in Lerch Integral Representation (`main.tex` line 303)

- **Compiled claim (`main.tex:303`, `arXiv:2104.00957v2`)**: States the integral representation for the Lerch transcendent as
  $$\Phi(z, s, \alpha) = \int_0^\infty \frac{x^{s-1} e^{-\alpha x}}{1 - z e^{-x}}\,dx \qquad (\mathrm{Re}(s) > 0,\ \mathrm{Re}(\alpha) > 0,\ z \in \mathbb{C} \setminus [1, \infty)).$$
- **Discrepancy**: By DLMF 25.14.5, the Laplace–Mellin integral requires a leading prefactor of $1 / \Gamma(s)$. Without $1/\Gamma(s)$, the formula fails whenever $\Gamma(s) \neq 1$. Notice that line 298 retains $1/\Gamma(s)$ and therefore Eq. (4.4) (line 306) is unaffected.
- **Witnesses & repair (`LerchTransformations.lean`)**:
  - `Papers.arxiv_2104_00957.hurwitzLerchPhi_zero_three_one_ne_unscaled_integral`: counterexample at $z = 0, s = 3, \alpha = 1$ (where $\Phi(0, 3, 1) = 1 \neq 2 = \Gamma(3)$).
  - `Papers.arxiv_2104_00957.hurwitzLerchPhi_half_three_one_ne_unscaled_integral`: counterexample at $z = 1/2, s = 3, \alpha = 1$.
  - `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_neg_two_three_one_ne_unscaled_integral` (with non-triviality witness `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_neg_two_two_one_ne_complex`): counterexample strictly outside the unit disk at $z = -2, s = 3, \alpha = 1$ on the slit-plane extension `hurwitzLerchPhiSlit` (which agrees with `Complex.hurwitzLerchPhi` on $\|z\| \le 1, z \neq 1$ and with `Real.lerchPhi` for real $z < 1$, whereas `Complex.hurwitzLerchPhi (-2) 2 1` is totalized to $0$).
  - `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_eq_integral` (with `Papers.arxiv_2104_00957.integrableOn_hurwitzLerchKernel`): repaired DLMF 25.14.5 identity with $1 / \Gamma(s)$ restored across the full slit plane $z \in \mathbb{C} \setminus [1, \infty)$ (`Complex.slitPlaneOne`), $\mathrm{Re}(s) > 0$, $\mathrm{Re}(\alpha) > 0$. On $z = \pm e^{-c}$ ($c > 0$), this feeds into Eq. (4.4) (`expSumPlus_eq`, `expSumMinus_eq`) and its $c = 0$ reductions (`expSumPlus_zero_eq_kappaParam`, `expSumPlus_zero_rhs_eq` on Eq. (4.2)'s domain $\mathrm{Re}(s) > 2$; `expSumMinus_zero_eq_kappaParamTilde` for $\mathrm{Re}(s) > 2$; `tendsto_sum_range_expSumMinus_zero` and `expSumMinus_zero_rhs_eq` for $\mathrm{Re}(s) > 1$).
