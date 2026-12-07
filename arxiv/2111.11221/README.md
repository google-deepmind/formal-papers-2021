# Formalization of `arXiv:2111.11221v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Swaine L. Chen and Nico M. Temme, *"A distribution function from population genetics statistics using Stirling numbers of the first kind: Asymptotics, inversion and numerical evaluation"* (`arXiv:2111.11221v1`, `SumAsy02-Rev.tex`, published in *Mathematics of Computation*, DOI `10.1090/mcom/3711`).

## Source & Attribution

- **Title**: *A distribution function from population genetics statistics using Stirling numbers of the first kind: Asymptotics, inversion and numerical evaluation*
- **Author(s)**: Swaine Chen, Nico Temme
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.11221 (`arXiv:2111.11221v1`); DOI: https://doi.org/10.1090/mcom/3711; Mathematics of Computation
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, remark, and analytical identity in the compiled source `SumAsy02-Rev.tex` (`arXiv:2111.11221v1`) is formalized and proved in Lean 4 inside `namespace Papers.arxiv_2111_11221` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom postulates.

Empirical Maple numerical tables and plots (``, ``–``, ``) are not duplicated as floating-point tables; their underlying theoretical monotonicity, error-check recursion (``), near-saddle Taylor expansion (``), and Example 4.4 (``) parameter-localization bounds are formally proved. Minor statement discrepancies identified in the preprint (``, ``, and the `n = 0, m = 1` boundary remark on line 175) are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2111_11221.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §§1–2, ``, ``–``, ``, `` | `stirlingSumS`, `stirlingSumT`, `fuFs`, `shiftedStirlingSumS`, `shiftedStirlingSumT`, `signedStirlingFirst_eq_circleIntegral`, `stirlingSumS_rec`, `stirlingSumS_init_values`, `stirlingSumT_rec`, `stirlingSumS_recursion_ratio_sub_one` |
| `Monotonicity.lean` | §§2, 4, ``(2), ``, ``, ``, `` | `strictMonoOn_stirlingSumS`, `tendsto_stirlingSumS_zero_and_atTop`, `existsUnique_stirlingSumS_eq`, `invertStirlingSumS`, `transitionPoint`, `transitionPoint_spec`, `stirlingSumS_eq_iff_stirlingSumT_eq`, `fuFs_eq_iff` |
| `NewtonIteration.lean` | §4.1, ``, ``, ``, ``–`` | `reducedBetaRootX`, `reducedTau0`, `stirlingSumSHat`, `digamma_add_nat_eq_sum`, `hasDerivAt_inv_ascPochhammer`, `hasDerivAt_stirlingSumS`, `deriv_stirlingSumS_pos`, `stirlingSumSHat_rec`, `stirlingSumSHat_init_values`, `newtonStep`, `newtonIter`, `newtonStep_fixedPoint_iff` |
| `BetaContour.lean` | §3, ``, ``, ``–``, ``–`` | `stirlingSumS_succ_eq_circleIntegral`, `stirlingSumT_succ_eq_circleIntegral`, `complexPhi`, `stirlingSumS_succ_eq_phase_circleIntegral`, `regularizedIncompleteBeta_integral_and_beta`, `regularizedIncompleteBeta_tau_eq_sum`, `regularizedIncompleteBeta_inv_tau_eq_sum`, `regularizedIncompleteBeta_eq_circleIntegral_gt`, `regularizedIncompleteBeta_sub_one_eq_circleIntegral_lt`, `choose_pred_eq_circleIntegral` |
| `PhaseFunction.lean` | §3.1, ``–``, ``, ``(1) | `phi`, `isEquivalent_phi_nhdsGT_zero`, `isEquivalent_phi_atTop`, `not_isEquivalent_phi_atTop_unrepaired`, `saddlePointZ0`, `iteratedDeriv_two_phi_saddlePointZ0_pos`, `chi`, `saddlePointT0`, `iteratedDeriv_two_chi_saddlePointT0_pos` |
| `SaddlePoint.lean` | §3.1, ``, ``, ``(3), ``, `` | `existsUnique_temmeZOfT`, `existsUnique_temmeTOfZ`, `temmeZOfT`, `temmeTOfZ`, `tauParam`, `hasDerivAt_temmeZOfT_of_ne`, `hasDerivAt_temmeZOfT_saddlePointT0`, `betaMeanTau`, `betaMeanTau_approx_saddlePointT0`, `not_betaMeanTau_or_chi_deriv_zero_unrepaired` |
| `HolomorphicTemmeMap.lean` | §3, ``, ``, holomorphic Temme map | `remainderR`, `stirlingSumS_succ_and_T_succ_eq_incompleteBeta_add_remainderR`, `complexChi`, `temmeDomain`, `temmeZComplex`, `analyticOnNhd_temmeZComplex`, `temmeZComplex_phase_eq`, `deriv_temmeZComplex_zero_ne_zero` |
| `ContourRemainder.lean` | §3.1, §5, ``, ``–``, ``, `` | `temmeF`, `temmeG`, `temmeGDomain`, `analyticOnNhd_temmeG`, `remainderR_eq_circleIntegral`, `temmeF_and_temmeG_saddlePointT0`, `temmeCoeffG`, `temmeCoeffH`, `analyticOnNhd_temmeCoeffG`, `analyticOnNhd_temmeCoeffH` |
| `AsymptoticExpansion.lean` | §§2, 3, 5, ``, ``, ``, ``, ``, ``–`` | `regularizedIncompleteBeta_eq_complexChi_circleIntegral`, `stirlingSumS_succ_eq_temmeF_circleIntegral`, `stirlingSumS_zero_one`, `stirlingSumT_diag_and_init_values`, `stirlingSumS_antitone_m`, `strictAntiOn_stirlingSumS_m`, `circleIntegral_saddleKernel_mul_temmeCoeffG_step`, `remainderR_eq_asymptoticExpansion`, `remainderR_eq_leading_add_one`, `norm_remainderR_sub_truncation_le`, `norm_circleIntegral_saddleKernel_le` |
| `TaylorCoefficients.lean` | §5, ``–``, ``, `` | `temmeZCoeff`, `temmeFCoeff`, `temmeGCoeff`, `hasSum_temmeZComplex_sub`, `temmeZ_sqrt_series_relation`, `temmeGCoeff_eq_temmeFCoeff_sub`, `temmeZCoeff_one_eq`, `temmeZCoeff_two_eq`, `temmeFCoeff_zero_one_two`, `temmeCoeffG_at_saddlePointT0_zero_one_two`, `temmeGByTau`, `temmeGCoeffByTau`, `analyticAt_temmeGCoeffByTau_of_pos`, `hasSum_temmeGCoeffByTau_saddlePointT0`, `tauG`, `differentiableAt_tauG_zero`, `deriv_tauG_zero_of_ne` |
| `AsymptoticInversion.lean` | §4.2, ``, ``–``, `` | `expNeg1`, `expNeg2`, `expNeg3`, `newtonInitTheta`, `invRho`, `tau1Coeff`, `invXi`, `exp_neg_invXi_eq`, `tau2Coeff`, `exp_neg_invXi_mul_tau2Coeff`, `asympTauApprox1`, `asympTauApprox2`, `asympThetaApprox1`, `asympThetaApprox2`, `hasDerivAt_regularizedIncompleteBeta_tau`, `regularizedIncompleteBeta_tau_sub_eq_integral`, `exact_inversion_equation_tau`, `perturbationPhaseDiff`, `perturbationResidual`, `perturbationResidual_eq_of_tau`, `perturbationResidual_one_term_isBigO`, `perturbationResidual_two_term_isBigO`, `perturbationResidual_one_term_isBigO_tauG`, `perturbationResidual_two_term_isBigO_tauG`, `example_99_49_nonvacuity` |

## Upstream Mathematical Libraries Used

- `Nat.stirlingFirst` (`Mathlib.Combinatorics.Enumerative.Stirling`) and `Nat.signedStirlingFirst` / `ascPochhammer_eq_sum_C_stirlingFirst` (`PaperLib.Combinatorics.Enumerative.Stirling`)
- `ascPochhammer` (`Mathlib.RingTheory.Polynomial.Pochhammer`)
- `circleIntegral` and Cauchy integral theorems (`Mathlib.MeasureTheory.Integral.CircleIntegral`, `Mathlib.Analysis.Complex.CauchyIntegral`)
- `TauCeti.regularizedIncompleteBeta`, `TauCeti.inverseRegularizedIncompleteBeta` (`TauCeti.Analysis.SpecialFunctions.IncompleteBeta`) and binomial tail bridge (`TauCeti.Probability.Distributions.Binomial.Tail`)
- `ProbabilityTheory.regularizedIncompleteBeta_mode_lt_one_half` and `ProbabilityTheory.one_half_lt_regularizedIncompleteBeta_mean` (`PaperLib.Probability.Distributions.BinomialMedian`)
- `Real.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`), `ProbabilityTheory.beta`, `Real.Gamma`, `dslope`, and `Stirling.le_factorial_stirling`

## Formalization Notes

See [Formalization Notes](#formalization-notes) for formal counterexamples, repairs, and notation notes covering ``, ``, line 175 (`S'_{0,1}(\theta)`), ``, and $G_0'(t_0)$ in ``.

This document records mathematical statement discrepancies and notation clarifications identified while formalizing Swaine L. Chen and Nico M. Temme, *"A distribution function from population genetics statistics using Stirling numbers of the first kind: Asymptotics, inversion and numerical evaluation"*, `arXiv:2111.11221v1` (`SumAsy02-Rev.tex`, DOI `10.1090/mcom/3711`).

### 1. Large-Argument Asymptotics of $\phi(z)$ (``, `SumAsy02-Rev.tex:269`)

* **Compiled source statement (`SumAsy02-Rev.tex:267–271`, `arXiv:2111.11221v1`)**: Defining
  $\phi(z) = \ln((z + 1)_n) - m \ln z = \ln\Gamma(z + 1 + n) - \ln\Gamma(z + 1) - m \ln z$
  (``), the source prints the large-argument estimate
  $$\phi(z) \sim n \ln(z + 1), \quad z \to \infty,$$
  citing $\Gamma(z + 1 + n) / \Gamma(z + 1) \sim (z + 1)^n$.
* **Discrepancy**: While $\ln((z + 1)_n) \sim n \ln(z + 1)$ as $z \to \infty$ holds for $n \ge 1$
  (`Papers.arxiv_2111_11221.isEquivalent_log_ascPochhammer_atTop`), subtracting $m \ln z$ changes
  the leading logarithmic coefficient from $n$ to $n - m$. Whenever $0 < m < n$, the literal
  estimate $\phi(z) \sim n \ln(z + 1)$ does not hold because
  $\phi(z) / (n \ln(z + 1)) \to (n - m) / n < 1$.
* **Formalized counterexample & repair (`Papers/arxiv_2111_11221/PhaseFunction.lean`)**:
  * Counterexample: `Papers.arxiv_2111_11221.not_isEquivalent_phi_atTop_unrepaired` proves
    $\neg\,\mathrm{IsEquivalent}\ \mathrm{atTop}\ (\phi\ 2\ 1)\ (z \mapsto 2 \ln(z + 1))$ under
    standard Lean axioms.
  * Repair: `Papers.arxiv_2111_11221.isEquivalent_phi_atTop` proves
    $\phi_{n,m}(z) \sim (n - m) \ln(z + 1)$ as $z \to \infty$ for all $m < n$.

### 2. Incomplete-Beta Mean Coordinate and Saddle Point in Remark 3.6 (``, `SumAsy02-Rev.tex:372`)

* **Compiled source statement (`SumAsy02-Rev.tex:372`, `arXiv:2111.11221v1`)**: Substituting
  $x = p / (p + q)$ with $p = m$ and $q = n - m + 1$ (``) into
  $x = \tau / (1 + \tau)$, the remark writes $\tau = m / (n + m + 1)$ and compares it with
  $t_0 = m / (n + m)$ as the zero of $\chi'(t)$.
* **Discrepancy**: Because $p + q = m + (n - m + 1) = n + 1$, solving $\tau / (1 + \tau) = m / (n + 1)$
  yields $\tau = m / (n - m + 1)$ rather than $m / (n + m + 1)$, and the positive zero of
  $\chi'(t) = n / (t + 1) - m / t$ is $t_0 = m / (n - m)$ (``) rather than
  $m / (n + m)$.
* **Formalized counterexample & repair (`Papers/arxiv_2111_11221/SaddlePoint.lean`)**:
  * Counterexample: `Papers.arxiv_2111_11221.not_betaMeanTau_or_chi_deriv_zero_unrepaired` proves
    on $(n, m) = (2, 1)$ that $\tau_{\mathrm{bad}} = 1 / 4$ fails
    $\tau_{\mathrm{bad}} / (1 + \tau_{\mathrm{bad}}) = 1 / 3$ and $t_{\mathrm{bad}} = 1 / 3$ fails
    $\chi'(t_{\mathrm{bad}}) = 0$.
  * Repair: `Papers.arxiv_2111_11221.betaMeanTau` and
    `Papers.arxiv_2111_11221.betaMeanTau_approx_saddlePointT0` prove for all $1 \le m < n$ that
    $\tau_{\mathrm{mean}} = m / (n - m + 1)$ satisfies
    $\tau_{\mathrm{mean}} / (1 + \tau_{\mathrm{mean}}) = m / (n + 1)$ and
    $t_0 - \tau_{\mathrm{mean}} = m / ((n - m)(n - m + 1)) > 0$.

### 3. Initial-Value Boundary Remark (`SumAsy02-Rev.tex:175`)

* **Compiled source statement (`SumAsy02-Rev.tex:175`, `arXiv:2111.11221v1`)**: The remark states
  that *"in the initial values we see that $S'_{n,0}(\theta) = S'_{n,1}(\theta) = 1$ for
  $n = 0, 1$. More generally this follows from $S_n^{(0)} = 0$ if $n \ge 1$."*
* **Clarification**: For $n = 1$ and any $m \in \{0, 1\}$, $S'_{1,m}(\theta) = 1$, and more
  generally $S'_{n,0}(\theta) = 1$ for all $n \ge 0$ and $S'_{n,1}(\theta) = 1$ for all $n \ge 1$
  (`Papers.arxiv_2111_11221.stirlingSumS_zero_and_one`, following from $S_n^{(0)} = 0$ for
  $n \ge 1$). At $(n, m) = (0, 1)$, however, the sum over $k \in [1, 0]$ is empty, so
  $S'_{0,1}(\theta) = 0 \ne 1$ (`Papers.arxiv_2111_11221.stirlingSumS_zero_one`).

### 4. Notation Notes (No Mathematical Discrepancy)

* **Shifted sum symbol (``, `SumAsy02-Rev.tex:211–213`)**: Display `(3.1)` omits
  the primes on $S_{n+1,m+1}(\theta)$ and $T_{n+1,m+1}(\theta)$, whereas the surrounding text
  (`SumAsy02-Rev.tex:209, 218`) writes $S'_{n+1,m+1}(\theta)$ and $T'_{n+1,m+1}(\theta)$;
  `Papers.arxiv_2111_11221.shiftedStirlingSum_eq` proves the two notations agree for all
  $\theta > 0$.
* **Derivative symbol $G_0'(t_0)$ in Proposition 4.3 (``, ``, `SumAsy02-Rev.tex:485`)**:
  In ``, $G_0'(t_0)$ denotes the total parameter derivative
  $\left.\frac{d}{d\tau} G_0(t_0; \tau)\right|_{\tau = \tau_0}$ (`deriv (tauG n m 0) τ₀`)
  rather than the contour-variable derivative $\partial_t G_0(t)|_{t = t_0} = g_1$, as confirmed by
  the perturbation expansion of $S(\tau_0 + \varepsilon)$ in ``–``
  and the numerical check in Example 4.4 (``).
