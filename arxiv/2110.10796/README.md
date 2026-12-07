# Distribution and Moments of the Error Term in the Lattice Point Counting Problem for 3-Dimensional Cygan–Korányi Balls (`arXiv:2110.10796v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and main theorems of `arXiv:2110.10796v1` in `namespace Papers.arxiv_2110_10796`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distribution and Moments of the Error Term in the Lattice Point Counting Problem for 3-Dimensional Cygan-Korányi Balls*
- **Author(s)**: Yoav A. Gath
- **Copyright**: Copyright © 2021 Yoav A. Gath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10796 (`arXiv:2110.10796v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For $q \ge 1$, the Cygan–Korányi norm on $\mathbb{R}^{2q+1} \cong \mathbb{H}_q$ is given by
$$|\mathbf{u}|_{\mathrm{Cyg}} = \bigl((u_1^2 + \cdots + u_{2q}^2)^2 + u_{2q+1}^2\bigr)^{1/4},$$
and $N_q(x) = |\{\mathbf{z} \in \mathbb{Z}^{2q+1} : |\mathbf{z}|_{\mathrm{Cyg}} \le x\}|$ counts integer lattice points in the dilated Cygan–Korányi ball $\delta_x \mathcal{B}$, with error term $\mathcal{E}_q(x) = N_q(x) - \mathrm{vol}(\mathcal{B})\,x^{2q+2}$.

In dimension $3$ ($q = 1$, $\mathrm{vol}(\mathcal{B}) = \pi^2 / 2$), the suitably normalized error term $\widehat{\mathcal{E}}_1(x) = \mathcal{E}_1(x) / x^2$ exhibits qualitatively sharper tail behavior than in higher dimensions $q \ge 3$:

1. **Theorem 1 (`tendsto_dyadicAvg_comp_normalizedCyganError`, `exists_iteratedDeriv_limitingDensity_decay`, `exists_limitingDensity_distribution`)**: $\widehat{\mathcal{E}}_1(x)$ admits a smooth limiting probability density $\mathcal{P}_1 : \mathbb{R} \to \mathbb{R}$ ($\mathcal{P}_1 \ge 0$, $\int_{\mathbb{R}} \mathcal{P}_1(\alpha)\,d\alpha = 1$) such that for every piecewise-continuous function $\mathcal{F} : \mathbb{R} \to \mathbb{R}$ of polynomial growth,
   $$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \mathcal{F}\bigl(\widehat{\mathcal{E}}_1(x)\bigr)\,dx = \int_{-\infty}^{\infty} \mathcal{F}(\alpha)\,\mathcal{P}_1(\alpha)\,d\alpha,$$
   and every derivative $\mathcal{P}_1^{(j)}$ satisfies the double-exponential decay bound
   $$|\mathcal{P}_1^{(j)}(\alpha)| \le \exp\Bigl(-\frac{\pi}{2}\,|\alpha|\,\exp(\rho\,|\alpha|)\Bigr)$$
   for an absolute constant $\rho > 0$ (`limitingDensityRho`) and $|\alpha|$ sufficiently large in terms of $j$.
2. **Theorem 2 (`integral_pow_mul_limitingDensity_eq_momentSeriesValue`, `integral_mul_limitingDensity_eq_zero`, `integral_pow_mul_limitingDensity_lt_zero_of_odd`)**: For every integer $j \ge 1$, the $j$-th integral moment of $\mathcal{P}_1$ equals the absolutely convergent series `momentSeriesValue j` built from the arithmetic kernel $\Xi(m, \ell)$ (`momentXi`); in particular $\int_{\mathbb{R}} \alpha\,\mathcal{P}_1(\alpha)\,d\alpha = 0$, and $\int_{\mathbb{R}} \alpha^j\,\mathcal{P}_1(\alpha)\,d\alpha < 0$ for every odd integer $j \ge 3$.

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Module | Principal Lean Declarations |
| :--- | :--- | :--- |
| §1.1 Definitions ($N_q$, $\mathcal{E}_q$, $\kappa_q$, $\widehat{\mathcal{E}}_1$) | `Geometry`, `Counting` | `cyganKoranyiNorm`, `cyganKoranyiDilation`, `cyganKoranyiUnitBall`, `volume_real_cyganKoranyiUnitBall_one`, `cyganKoranyiCount`, `cyganKoranyiError`, `cyganKoranyiExponent`, `normalizedCyganError` |
| §1.2 Theorem 1 (``, ``) | `DensityDecay`, `MainResults` | `limitingDensity`, `limitingDensityRho`, `limitingDensity_nonneg`, `integral_limitingDensity_eq_one`, `tendsto_dyadicAvg_comp_normalizedCyganError`, `exists_iteratedDeriv_limitingDensity_decay`, `exists_limitingDensity_distribution` |
| §1.2 Remark (existence of moments) | `MainResults` | `tendsto_dyadicAvg_pow_eq_integral_limitingDensity` |
| §1.2 Theorem 2 (``, ``) | `MomentSeries`, `MainResults` | `momentXi`, `momentXi_one`, `momentSeriesValue`, `summable_norm_momentSeries`, `integral_pow_mul_limitingDensity_eq_momentSeriesValue`, `integral_mul_limitingDensity_eq_zero`, `integral_pow_mul_limitingDensity_lt_zero_of_odd` |
| §2–§5 Arithmetic & tail bounds for $r_2$ (``, ``, ``–``, ``, ``–``, ``–``, ``) | `ArithmeticBounds`, `CircleArithmeticTails` | `sumTwoSquares_le_four_mul_divisors`, `exists_sumTwoSquares_le_rpow_div_log_log`, `exists_abs_sum_sumTwoSquares_sub_pi_mul_le`, `exists_sum_sumTwoSquares_sq_le`, `exists_sum_offDiag_sumTwoSquares_div_abs_sq_sub_sq_le`, `exists_tsum_tail_sumTwoSquares_sq_div_sq` |
| §2 Proposition 1 (``) | `VoronoiExpansion` | `exists_normalizedCyganError_voronoi_expansion`, `exists_abs_normalizedCyganError_le_log`, `abs_inv_sq_mul_sawtoothCircleSum_le` |
| §2.1 Lemma 1 (``), Def ($S_n, c_n, R_n$), Lemma 2 (``) | `CircleDefs`, `ZetaCircle`, `BesselMellin`, `BesselContourBounds`, `VoronoiCircle`, `VoronoiExpansion` | `circleWeightedError`, `exists_circleWeightedError_voronoi_approx`, `taylorCircleCoeff`, `taylorCircleSum`, `taylorCircleError`, `exists_abs_taylorCircleError_le` |
| §2.2 Lemma 3 (``) | `TaylorDecomp` | `summable_taylorCircleSum`, `two_mul_tsum_taylorCircleCoeff`, `cyganKoranyiCount_one_eq` |
| §3 Proposition 2 (``) | `SawtoothMeanSquare`, `AlmostPeriodicity` | `almostPeriodicComponent`, `tendsto_limsup_dyadicAvg_sub_almostPeriodic`, `exists_limsup_dyadicAvg_sub_almostPeriodic_le`, `exists_abs_normalizedCyganError_sub_almostPeriodic_le` |
| §3.1 Lemma 4 (``), Vaaler & Hilbert | `HilbertVaaler`, `SawtoothMeanSquare` | `exists_dyadicAvg_sawtoothCircleSum_sq_le`, `exists_dyadicAvg_inv_sq_abs_sawtoothCircleSum_le`, `exists_vaaler_trig_approx`, `norm_offDiag_hilbert_finset_le`, `norm_offDiag_sqrt_hilbert_le` |
| §4 Defs ($\mathfrak{M}_X, \Phi_{1,m}, \mathfrak{M}, \Phi_1$), Lemma 5 (``), Proposition 3 (``–``) | `DiophantineEquidist`, `SquarefreeMeanSquare`, `CharFunction`, `DensityDecay` | `tendsto_dyadicAvg_prod_periodic`, `exists_abs_signedSum_sqrt_ge`, `finiteApproxCharFun`, `componentCharFun`, `partialCharFun`, `limitingCharFun`, `tendsto_finiteApproxCharFun`, `differentiable_limitingCharFun`, `exists_norm_limitingCharFun_le`, `contDiff_limitingDensity`, `exists_iteratedDeriv_limitingDensity_decay` |
| §5 Proposition 4 (``) | `MomentSeries`, `PowerMoments` | `powerMomentExponent`, `exists_dyadicAvg_pow_normalizedCyganError_approx`, `tendsto_dyadicAvg_pow_normalizedCyganError`, `exists_dyadicAvg_abs_pow_normalizedCyganError_le` |

## Formalization Notes

None.
