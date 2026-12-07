# Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic Geometry (`arXiv:2103.02450v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2103.02450v1` (*Multi-cell NOMA: Coherent
Reconfigurable Intelligent Surfaces Model With Stochastic Geometry* by Chao Zhang, Wenqiang Yi,
Yuanwei Liu, and Qiang Wang) proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All sound definitions, lemmas, theorems, corollaries, and appendix derivations of the
paper are formalized with genuine 2-D homogeneous Poisson point process (HPPP) stochastic geometry,
the canonical `PaperLib.Probability.Distributions.Rayleigh` probability measure, and global Pfaff
analytic continuation of ${}_2F_1$, together with a Case-1 repair and counterexample for the
duplicate-$s$ typo in Lemma 2 (``, Eq. (21)) and a Case-2 divergence/pole
refutation for Corollary 2 (``, Eq. (25)) at $\alpha_t = 2$ (see
`## Formalization Notes` below).

---

## Source & Attribution

- **Title**: *Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic
  Geometry*
- **Authors**: Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang Wang
- **Source**: [https://arxiv.org/abs/2103.02450](https://arxiv.org/abs/2103.02450)
  (formalized version: `arXiv:2103.02450v1`, submitted 3 March 2021)
- **Copyright**: Copyright © 2021 Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang Wang (retained under
  the license below)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided by the licensor "as-is" and
  "as-available" without warranties or representations of any kind, as set forth in Section 5 of
  Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation / Modification Notice**: The Lean 4 source files (`Papers/arxiv_2103_02450.lean` and
  `Papers/arxiv_2103_02450/*.lean`) and companion documentation (`README.md`)
  constitute an AI-generated mathematical formalization adapted from `arXiv:2103.02450v1`,
  translating the paper's definitions, lemmas, theorems, corollaries, and proofs into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original authors or licensor endorse, sponsor, or are affiliated with
  this adapted work.

---

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of
`arXiv:2103.02450v1` (*Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With
Stochastic Geometry* by Chao Zhang, Wenqiang Yi, Yuanwei Liu, and Qiang Wang) during Lean 4
formalization.

### 1. Duplicate Factor of $s$ in Lemma 2 (``, Eq. (21))

- **Source location**: `double.tex:255–263` (Section IV-A,
  Lemma 2, ``, Eq. (21)), in version `arXiv:2103.02450v1`.
- **Printed statement**: Lemma 2 states the Laplace transform of the inter-cell interference at the
  connected user as
  $$\mathcal{L}_{(s)}^c = \exp\left(-\pi \lambda_b r_c^2 \left({}_2F_1\left(-\frac{2}{\alpha_c}, 1;
    1 - \frac{2}{\alpha_c}; -\xi_3 s\right) - 1\right)\right)$$
  with $\xi_3 = \frac{s P_t C_c}{r_c^{\alpha_c}}$ defined in line 256.
- **Note**: Because the inline definition $\xi_3 = \frac{s P_t C_c}{r_c^{\alpha_c}}$ already
  includes the Laplace transform variable $s$, substituting it literally into the fourth argument
  $-\xi_3 s$ of ${}_2F_1$ in Eq. (21) produces $-\frac{s^2 P_t C_c}{r_c^{\alpha_c}}$ (quadratic in
  $s$) rather than the true PGFL hypergeometric argument $-\frac{s P_t C_c}{r_c^{\alpha_c}}$ (linear
  in $s$). By comparison:
  1. In Lemma 1 (`double.tex` line 246), the corresponding coefficient
     $\xi_1 = \frac{(1 - \rho_I) P_t C_t}{d_t^{\alpha_t}}$ does not contain $s$, so $-\xi_1 s$ in
     Eq. (20) is linear in $s$.
  2. The proof of Lemma 2 (`double.tex` line 261, *"See Lemma 1"*) specializes the non-RIS PGFL
     integral of Appendix B Eq. (B.2) at $\rho_I = 0$, which yields fourth argument
     $-\frac{s P_t C_c}{r_c^{\alpha_c}}$.
  3. When Theorem 3 (`double.tex` lines 310–314, Eq. (27)) evaluates $\mathcal{L}_{(s)}^c$ at
     $s = \frac{\eta_c \gamma_c^{th} r_c^{\alpha_c}}{(a_c - \gamma_c^{th} a_t) P_t C_c}$, the paper
     obtains fourth argument $-\frac{\eta_c \gamma_c^{th}}{a_c - \gamma_c^{th} a_t}$ in $\Xi_4$,
     confirming that the fourth argument of ${}_2F_1$ in Lemma 2 is intended to be
     $-\frac{s P_t C_c}{r_c^{\alpha_c}}$.
- **Formalized counterexample to the literal double-$s$ substitution**:
  `Papers.arxiv_2103_02450.lemma2_literal_double_s_ne_pgfl` in
  `Papers/arxiv_2103_02450/InterferenceLaplace.lean` verifies on the admissible parameter set
  $\lambda_b = 1$, $r_c = 1$, $\alpha_c = 4 > 2$, $P_t = 1$, $C_c = 1$, $s = 1/2$ that the literal
  substitution $-\xi_{3,\mathrm{paper}}(s) s = -1/4$ strictly disagrees with the true PGFL Laplace
  transform value at $-\xi_3 s = -1/2$.
- **Amended formalization**:
  `Papers.arxiv_2103_02450.xi3` defines the $s$-free coefficient
  $\xi_3 = \frac{P_t C_c}{r_c^{\alpha_c}}$ (with the literal expression preserved as
  `Papers.arxiv_2103_02450.xi3Paper` and related via
  `Papers.arxiv_2103_02450.xi3Paper_eq_xi3_mul`), and
  `Papers.arxiv_2103_02450.interferenceLaplaceConnected_eq_pgfl` /
  `Papers.arxiv_2103_02450.interferenceLaplaceConnected_eq_hppp_laplace` prove Lemma 2 from the
  2-D HPPP PGFL radial integral and marked 2-D HPPP shot noise.

### 2. Hypergeometric Pole and Planar Shot-Noise Divergence at $\alpha_t = 2$ in Corollary 2 (``, Eq. (25))

- **Source location**: `double.tex:291–297` (Section IV-B, Corollary 2, ``,
  Eq. (25)), in version `arXiv:2103.02450v1`.
- **Printed statement**: Corollary 2 substitutes $\alpha_t = 2$ into Theorem 2's coverage formula to
  obtain
  $$P_{\mathrm{cov}, t} = \sum_{k=1}^a (-1)^{k+1} \binom{a}{k} \frac{\pi \lambda_b}{\Xi_1 + \Xi_2},$$
  citing Prudnikov–Brychkov–Marichev Eq. [2.3.3.1] for the radial integral $I_1$.
- **Note**: Substituting $\alpha_t = 2$ into Theorem 2's coefficient $\Xi_1$ (`double.tex` lines
  276–277, Eq. (23)) sets the third parameter of ${}_2F_1(-2/\alpha_t, N; 1 - 2/\alpha_t; -u)$ to
  $c = 1 - 2/2 = 0$, a pole of the Gauss hypergeometric function whenever $N > 0$ and $u > 0$.
  Geometrically, in a 2-D homogeneous Poisson point process on $\mathbb{R}^2$, the exterior
  power-law shot noise with path-loss exponent $\alpha = 2$ diverges almost surely to $+\infty$
  because $\int_{r_0}^\infty \bigl(1 - (1 + \tilde{s} y^{-2})^{-N}\bigr) y\,dy = +\infty$, causing the
  interference Laplace transform to vanish identically, $\Xi_1(\alpha_t)$ to have no finite real
  limit, and $P_{\mathrm{cov}, t}(\alpha_t) \to 0$ as $\alpha_t \to 2^+$, so the literal statement
  does not converge to any positive finite-coefficient closed form $\pi \lambda_b / (\Xi_1 + \Xi_2)$.
  No subsequent results depend on Corollary 2 (``): Corollary 3 evaluates $\alpha_t = 4$, Theorem 3
  analyzes the connected user, and Section V evaluates $\alpha_c = \alpha_t = 4$, all of which are
  formalized in full.
- **Formalized counterexample, non-vacuity witness, and valid radial integral**:
  - `Papers.arxiv_2103_02450.lintegral_pgfl_alpha_two_eq_top` and
    `Papers.arxiv_2103_02450.tendsto_gaussHypergeometricPfaff_alpha_two` (`PgflHypergeometric.lean`)
    prove divergence of the $\alpha = 2$ PGFL radial integral and pole divergence of
    ${}_2F_1(-2/\alpha, N; 1 - 2/\alpha; -u) \to +\infty$ as $\alpha \to 2^+$.
  - `Papers.arxiv_2103_02450.exteriorShotNoise_laplace_alpha_two_eq_zero`,
    `Papers.arxiv_2103_02450.ae_exteriorPowerLawShotNoise_alpha_two_eq_top`, and
    `Papers.arxiv_2103_02450.not_ae_exteriorPowerLawShotNoise_alpha_two_lt_top`
    (`InterferenceLaplace.lean`) prove that the marked 2-D HPPP exterior shot noise at $\alpha = 2$
    diverges almost surely to $\infty$ (not almost surely finite) with identically zero Laplace
    transform.
  - `Papers.arxiv_2103_02450.tendsto_xiBig1_alpha_two_atTop`,
    `Papers.arxiv_2103_02450.not_exists_tendsto_xiBig1_alpha_two`,
    `Papers.arxiv_2103_02450.tendsto_coverageProbTypical_alpha_two_zero`, and
    `Papers.arxiv_2103_02450.corollary2_alpha_two_not_tendsto_closed_form`
    (`PerformanceEvaluation.lean`) prove $\Xi_1(\alpha_t) \to +\infty$ (no finite real limit) and
    `coverageProbTypical` $\to 0$ as $\alpha_t \to 2^+$ for all valid positive parameter tuples,
    negating convergence to any positive finite-coefficient Corollary 2 closed form, with
    standing-hypothesis non-vacuity witness `Papers.arxiv_2103_02450.exists_hppp_model_witness`
    (`PerformanceEvaluation.lean`).
  - While the radial integral evaluation
    $\int_0^\infty x e^{-\Xi_2 x^2} e^{-\Xi_1 x^2}\,dx = \frac{1}{2(\Xi_1 + \Xi_2)}$ holds for any
    finite coefficients with $\Xi_1 + \Xi_2 > 0$, as proved in
    `Papers.arxiv_2103_02450.typicalCoverageIntegralI1_two` and
    `Papers.arxiv_2103_02450.coverageProbTypicalFromCoeff_alpha_two`, the 2-D HPPP model at
    $\alpha_t = 2$ does not produce finite $\Xi_1$.

### 3. Paper-Stated Approximations and Numerical/Simulation Figures

- In Appendix A Eq. (A.1) (`double.tex` lines 370–374), factoring $A\beta$ out of the direct-link
  amplitude $c_{BU}$ is explicitly presented by the authors as a large-$n$ approximation ($\approx$),
  which holds with exact equality when $A\beta = 1$
  (`Papers.arxiv_2103_02450.coherentChannelPower_eq_channelScaleLambda_mul_sq`).
- Corollary 1's MATLAB curve fit (`double.tex` lines 216–221) and Section V Figs. 2–4 (`double.tex`
  lines 325–358) are numerical/empirical plots; the analytical Gamma model, Alzer upper-bound
  justification of Theorem 2 (`coverageProbTypical_true_le_alzer`,
  `coverageProbTypical_exact_at_one`), CDF monotonicity properties, and Section V parameter
  consistency are formalized rigorously.

---

## Mathematical Overview & Scope

The paper analyzes a multi-cell downlink non-orthogonal multiple access (NOMA) wireless network in
which reconfigurable intelligent surfaces (RISs) assist cell-edge users (modeled as a *typical user*
at the origin) paired with cell-center users (modeled as a *connected user* at fixed distance $r_c$
from the serving base station). Base stations are distributed according to a two-dimensional
homogeneous Poisson point process (HPPP) with intensity $\lambda_b$.

The formalization is organized across five modules re-exported by `Papers/arxiv_2103_02450.lean`:

1. **`Papers.arxiv_2103_02450.SystemModel`** (`Papers/arxiv_2103_02450/SystemModel.lean` —
   Section II, Eqs. (1)–(12)):
   - Euclidean spatial deployment geometry (`annulus`, `nearestBsDist`, and triangle inequality
     bound `abs_norm_sub_norm_le_risDist`).
   - Planar HPPP intensity `hpppIntensity`, $n$-th nearest-BS and nearest-BS distance PDFs
     (`nthNearestBsPdf`, `nearestBsPdf`, Eqs. (2)–(3)), their bridge to
     `ProbabilityTheory.gammaPDFReal`, exact cumulative distribution integrals, and genuine 2-D HPPP
     derivations (`isPoissonRandomMeasure_nearestBs_cdf`, `isPoissonRandomMeasure_nthNearestBs_cdf`).
   - Rayleigh small-scale fading amplitude PDF and CDF (`rayleighPdf`, `rayleighCdf`), canonical
     `PaperLib.Probability.Distributions.Rayleigh` probability measure `rayleighMeasure`
     (`ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2)`, `isProbabilityMeasure_rayleighMeasure`,
     `rayleighMeasure_real_Iic`), and squared fading power law `map_sq_rayleighMeasure`
     (`ProbabilityTheory.expMeasure 1`).
   - Path-loss functions (`pathLossBR`, `pathLossRU`, `pathLossBU`, `pathLossConnected`,
     Eqs. (4)–(7)), diagonal RIS reflection matrix `risPhaseShiftMatrix`, and composite RIS-aided
     channel `compositeRisChannel` (`compositeRisChannel_eq_sum`).
   - Downlink NOMA SIC, post-SIC typical-user SINR, and connected-user SINR (`sinrSIC`,
     `interferenceTypical`, `sinrTypical`, `sinrConnected`, `interferenceConnected`,
     `upsilonThreshold`, Eqs. (8)–(12)) together with exact threshold equivalences
     (`sinrSIC_gt_iff`, `not_sinrSIC_gt_of_sub_nonpos`, `sinrSIC_gt_and_sinrTypical_gt_iff`,
     `sinrConnected_gt_iff`).

2. **`Papers.arxiv_2103_02450.ChannelModel`** (`Papers/arxiv_2103_02450/ChannelModel.lean` —
   Section III, Appendix A, and Section V CDF properties, Eqs. (13)–(17) and (A.1)–(A.4)):
   - Coherent RIS-aided complex channel (`smallScaleFadingBU`, `equivalentChannelBU`,
     `coherentFadingAmplitude`, `coherentChannelPower`, Eqs. (13)–(14)), exact coherent power
     identity `norm_sq_equivalentChannelBU_coherent`, and passive beamforming optimality
     `norm_sq_equivalentChannelBU_le_coherentChannelPower`.
   - Tricomi's confluent hypergeometric special case `tricomiPsiOneHalf` with canonical integral
     representation `tricomiPsiOneHalf_eq_integral`; Whittaker integral definition of
     `parabolicCylinderNegTwo` ($D_{-2}$) with closed-form evaluation
     `parabolicCylinderNegTwo_eq_half_exp_tricomiPsiOneHalf` and
     `parabolicCylinderNegTwo_div_sqrt_two` (Appendix A line 387).
   - Closed-form Laplace transform of the Rayleigh fading PDF and `rayleighMeasure`
     (`laplace_rayleighPdf_eq_half_tricomiPsiOneHalf`, `integral_exp_neg_rayleighMeasure`,
     `laplace_rayleighPdf_eq_gamma_two_mul_parabolicCylinderNegTwo`, Eqs. (A.3)–(A.4)), $K$-fold
     i.i.d. Rayleigh sum Laplace transform `laplace_sum_iid_rayleigh_eq` (Eq. (A.2), using genuine
     `HasLaw (c k) rayleighMeasure μ`), explicit $K$-fold convolution density `rayleighSumPdf`
     built on `ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2)`, law identification
     `map_sum_iid_rayleighMeasure` and `laplace_rayleighSumPdf_eq`, and unified Theorem 1 CDF/law
     results (`theorem1_channelPower_cdf_eq_integral`, `hasLaw_channelPower_density`, Eq. (15)).
   - Gamma distribution model for small-scale RIS fading power (`fadingPowerGammaPdf`,
     `fadingPowerGammaCdf`, Corollary 1, Eqs. (16)–(17)), bridges to
     `ProbabilityTheory.gammaPDFReal a b⁻¹`, `TauCeti.regularizedGamma a (x / b)`, and
     `ProbabilityTheory.gammaMeasure a b⁻¹`, Laplace transform `laplace_fadingPowerGammaPdf`, and
     Section V monotonicity (`strictMonoOn_fadingPowerGammaCdf`,
     `fadingPowerGammaCdf_strictAntiOn_scale`, `fadingPowerGammaCdf_add_one_lt`).

3. **`Papers.arxiv_2103_02450.PgflHypergeometric`**
   (`Papers/arxiv_2103_02450/PgflHypergeometric.lean` — Appendix B PGFL integral and $\alpha = 2$
   hypergeometric pole):
   - Pfaff analytic continuation `gaussHypergeometricPfaff` of ${}_2F_1(a, b; c; x)$ to
     $(-\infty, 1/2)$, Gauss differential equation `gaussHypergeometricPfaff_ode`, and faithfulness
     bridge `gaussHypergeometricPfaff_pgfl_eq_ordinaryHypergeometric` to Mathlib's
     `ordinaryHypergeometric` on $(-1, 1/2)$.
   - Global Appendix B PGFL radial integral `integral_Ioi_pgfl_hypergeometric` and integrability
     `integrableOn_pgfl_radial` valid for all $A > 0$, $\alpha > 2$, $N \ge 0$, and $\tilde{s} \ge 0$
     (no unit-disk restriction $\tilde{s} < A^\alpha$), plus global lower bounds and strict
     monotonicity (`one_le_gaussHypergeometricPfaff_pgfl`,
     `gaussHypergeometricPfaff_pgfl_lt_of_lt`, `one_lt_gaussHypergeometricPfaff_pgfl`).
   - Divergence of the $\alpha = 2$ PGFL radial integral (`lintegral_pgfl_alpha_two_eq_top`) and
     pole divergence as $\alpha \to 2^+$ (`tendsto_gaussHypergeometricPfaff_alpha_two`).

4. **`Papers.arxiv_2103_02450.InterferenceLaplace`**
   (`Papers/arxiv_2103_02450/InterferenceLaplace.lean` — Section IV-A, Appendix B, Lemmas 1–2):
   - Marked 2-D HPPP exterior power-law shot noise `exteriorPowerLawShotNoise`, general PGFL
     `IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise`, almost-sure finiteness
     (`ae_exteriorPowerLawShotNoise_lt_top_expMeasure`,
     `ae_exteriorPowerLawShotNoise_lt_top_gammaMeasure`), and exact Bochner Laplace transforms.
   - Typical-user interference Laplace transform `interferenceLaplaceTypical` (Lemma 1, Eq. (20),
     and Appendix B Eqs. (B.1)–(B.3)), proved both from PGFL radial integrals and directly from
     marked 2-D HPPPs (`interferenceLaplaceI2_eq_hppp_laplace`,
     `interferenceLaplaceI3_eq_hppp_laplace`, `interferenceLaplaceTypical_eq_hppp_laplace`).
   - Connected-user interference Laplace transform `interferenceLaplaceConnected` (Lemma 2,
     Eq. (21)), proved from PGFL radial integrals and marked 2-D HPPPs
     (`interferenceLaplaceConnected_eq_pgfl`, `interferenceLaplaceConnected_eq_hppp_laplace`), with
     counterexample `lemma2_literal_double_s_ne_pgfl` to the literal double-$s$ typo.
   - Almost-sure $\alpha = 2$ exterior shot-noise divergence
     (`exteriorShotNoise_laplace_alpha_two_eq_zero`, `ae_exteriorPowerLawShotNoise_alpha_two_eq_top`).

5. **`Papers.arxiv_2103_02450.PerformanceEvaluation`**
   (`Papers/arxiv_2103_02450/PerformanceEvaluation.lean` — Section IV-B and Section V, Theorems
   2–3, Corollaries 2–3):
   - Alzer Gamma survival upper bound (`etaTypical` via `Real.alzerScale`,
     `one_sub_fadingPowerGammaCdf_le_one_sub_alzerGammaCdfApprox`,
     `one_sub_alzerGammaCdfApprox_eq_sum`, importing
     `PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality`).
   - Typical-user coverage probability `coverageProbTypical` (Theorem 2, Eqs. (18) and (22)–(24))
     and end-to-end probabilistic upper bound and $a = 1$ exactness
     (`typicalConditionalCoverage_eq_integral`, `typicalConditionalCoverage_le_alzer_sum`,
     `typicalConditionalCoverage_eq_sum_of_one`, `coverageProbTypical_true_le_alzer`,
     `coverageProbTypical_exact_at_one`).
   - Corollary 2 ($\alpha_t = 2$, Eq. (25)): valid finite-coefficient radial integral evaluation
     (`typicalCoverageIntegralI1_two`, `coverageProbTypicalFromCoeff_alpha_two`) and pole/vanishing
     limit refutation (`tendsto_xiBig1_alpha_two_atTop`,
     `tendsto_coverageProbTypical_alpha_two_zero`).
   - Corollary 3 ($\alpha_t = 4$, Eq. (26)): `typicalCoverageIntegralI1_four`,
     `coverageProbTypical_alpha_four`.
   - Connected-user coverage probability `coverageProbConnected` (Theorem 3, Eqs. (19) and (27)),
     algebraic derivation `coverageProbConnected_eq_noise_mul_laplace`, and end-to-end probabilistic
     derivation `coverageProbConnected_eq_hppp_prob`.
   - Joint non-vacuity and probabilistic model witnesses (`sectionV_benchmark_joint_hypotheses`,
     `large_threshold_regime_joint_hypotheses`, `exists_hppp_model_witness`).

---

## Source Fidelity Table

| Source Item | Source Location (`double.tex`) | Lean Declaration | Module | Status | Notes | Axiom Profile |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Spatial annulus & nearest-BS distance | Section II-A, lines 113–117 | `annulus`, `nearestBsDist`, `abs_norm_sub_norm_le_risDist` | `SystemModel` | Verified | Euclidean annulus and distance in `EuclideanSpace ℝ (Fin 2)` | Standard Lean axioms |
| Eq. (2): 2-D HPPP $n$-th nearest-BS PDF | Section II-A, lines 119–122 | `nthNearestBsPdf`, `nthNearestBsPdf_eq_mul_gammaPDFReal`, `integral_nthNearestBsPdf_Ioi`, `isPoissonRandomMeasure_nthNearestBs_cdf` | `SystemModel` | Verified | Derived from genuine 2-D HPPP `TauCeti.Probability.IsPoissonRandomMeasure` and bridged to `ProbabilityTheory.gammaPDFReal` | Standard Lean axioms |
| Eq. (3): 2-D HPPP nearest-BS PDF | Section II-A, lines 123–126 | `nearestBsPdf`, `hasDerivAt_nearestBsCdf`, `integral_nearestBsPdf`, `integral_nearestBsPdf_Ioi`, `isPoissonRandomMeasure_nearestBs_cdf` | `SystemModel` | Verified | Derived from 2-D HPPP void probability and $n = 1$ specialization (`nthNearestBsPdf_one`) | Standard Lean axioms |
| Rayleigh fading PDF, CDF & probability law | Section II-B.1, line 135 | `rayleighPdf`, `rayleighCdf`, `rayleighMeasure`, `rayleighPDFReal_eq_rayleighPdf`, `isProbabilityMeasure_rayleighMeasure`, `rayleighMeasure_real_Iic`, `map_sq_rayleighMeasure` | `SystemModel` | Verified | Reuses canonical `ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2)` (`PaperLib.Probability.Distributions.Rayleigh`); squared amplitude equals `ProbabilityTheory.expMeasure 1` | Standard Lean axioms |
| Eqs. (4)–(7): Path loss & RIS reflection matrix | Section II-B/C, lines 145–169 | `pathLossBR`, `pathLossRU`, `pathLossBU`, `pathLossConnected`, `risPhaseShiftMatrix`, `compositeRisChannel`, `compositeRisChannel_eq_sum` | `SystemModel` | Verified | Diagonal complex matrix $\mathbf{\Theta}$ and composite channel $\mathbf{G}_{RU}\mathbf{\Theta}\mathbf{G}_{BR} + G_{BU}$ | Standard Lean axioms |
| Eqs. (8)–(12): NOMA SIC & SINR thresholds | Section II-C, lines 162–183 | `sinrSIC`, `interferenceTypical`, `sinrTypical`, `sinrConnected`, `interferenceConnected`, `upsilonThreshold`, `sinrSIC_gt_and_sinrTypical_gt_iff`, `sinrConnected_gt_iff` | `SystemModel` | Verified | Includes non-decoding regime $a_c - \gamma_{\mathrm{SIC}}^{th} a_t \le 0$ (`not_sinrSIC_gt_of_sub_nonpos`) | Standard Lean axioms |
| Eqs. (13)–(14): Coherent RIS channel & power | Section III, lines 191–200 | `smallScaleFadingBU`, `equivalentChannelBU`, `coherentFadingAmplitude`, `coherentChannelPower`, `norm_sq_equivalentChannelBU_coherent`, `norm_sq_equivalentChannelBU_le_coherentChannelPower` | `ChannelModel` | Verified | Proves both coherent power equality and passive beamforming optimality | Standard Lean axioms |
| Theorem 1 (``, Eq. (15)) & Appendix A (Eqs. (A.1)–(A.4)) | Section III, lines 202–211; Appendix A, lines 366–393 | `channelScaleLambda`, `tricomiPsiOneHalf`, `tricomiPsiOneHalf_eq_integral`, `parabolicCylinderNegTwo`, `parabolicCylinderNegTwo_div_sqrt_two`, `laplace_sum_iid_rayleigh_eq`, `rayleighSumPdf`, `map_sum_iid_rayleighMeasure`, `laplace_rayleighSumPdf_eq`, `theorem1_channelPower_cdf_eq_integral`, `hasLaw_channelPower_density` | `ChannelModel` | Verified | Whittaker integral $D_{-2}$, Tricomi integral $\Psi(1, 1/2; z)$, genuine `HasLaw (c k) rayleighMeasure`, $K$-fold convolution density on `ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2)`, and unified power-domain law | Standard Lean axioms |
| Corollary 1 (``, Eqs. (16)–(17)) & Section V CDF properties | Section III, lines 215–222; Section V, line 353 | `fadingPowerGammaPdf`, `fadingPowerGammaCdf`, `fadingPowerGammaPdf_eq_gammaPDFReal`, `fadingPowerGammaCdf_eq_cdf_gammaMeasure`, `integral_fadingPowerGammaPdf`, `laplace_fadingPowerGammaPdf`, `strictMonoOn_fadingPowerGammaCdf`, `fadingPowerGammaCdf_strictAntiOn_scale`, `fadingPowerGammaCdf_add_one_lt` | `ChannelModel` | Verified | Bridged to `ProbabilityTheory.gammaMeasure a b⁻¹` and `TauCeti.regularizedGamma a (x / b)` | Standard Lean axioms |
| Appendix B PGFL radial integral | Appendix B, line 405 | `gaussHypergeometricPfaff`, `gaussHypergeometricPfaff_ode`, `gaussHypergeometricPfaff_pgfl_eq_ordinaryHypergeometric`, `integral_Ioi_pgfl_hypergeometric`, `integrableOn_pgfl_radial` | `PgflHypergeometric` | Verified | Global Pfaff continuation valid for all $\tilde{s} \ge 0$ (no unit-disk restriction) | Standard Lean axioms |
| Lemma 1 (``, Eq. (20)) & Appendix B (Eqs. (B.1)–(B.3)) | Section IV-A, lines 240–250; Appendix B, lines 399–409 | `exteriorPowerLawShotNoise`, `IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise`, `xi1`, `xi2`, `interferenceLaplaceI2`, `interferenceLaplaceI3`, `interferenceLaplaceTypical`, `interferenceLaplaceTypical_eq_pgfl`, `interferenceLaplaceTypical_eq_hppp_laplace` | `InterferenceLaplace` | Verified | Derived globally from marked 2-D HPPP PGFL without unit-disk restrictions | Standard Lean axioms |
| Lemma 2 (``, Eq. (21)) | Section IV-A, lines 255–263 | `xi3`, `xi3Paper`, `interferenceLaplaceConnected`, `interferenceLaplaceConnected_eq_pgfl`, `interferenceLaplaceConnected_eq_hppp_laplace`, `lemma2_literal_double_s_ne_pgfl` | `InterferenceLaplace` | Verified (repaired) | Case-1 repair of duplicate-$s$ typo in $\xi_3$ with counterexample (`## Formalization Notes`) | Standard Lean axioms |
| Theorem 2 (``, Eqs. (18), (22)–(24)) & Section V upper bound | Section IV, lines 231, 269–289; Section V, line 356 | `etaTypical`, `alzerGammaCdfApprox`, `one_sub_fadingPowerGammaCdf_le_one_sub_alzerGammaCdfApprox`, `xiBig1`, `xiBig2`, `typicalCoverageIntegralI1`, `coverageProbTypical`, `coverageProbTypical_eq_expected_conditional`, `coverageProbTypical_true_le_alzer`, `coverageProbTypical_exact_at_one` | `PerformanceEvaluation` | Verified | End-to-end probabilistic Alzer upper bound via `PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality` | Standard Lean axioms |
| Corollary 2 (``, Eq. (25)) | Section IV-B, lines 291–297 | `typicalCoverageIntegralI1_two`, `coverageProbTypicalFromCoeff_alpha_two`, `lintegral_pgfl_alpha_two_eq_top`, `tendsto_gaussHypergeometricPfaff_alpha_two`, `exteriorShotNoise_laplace_alpha_two_eq_zero`, `ae_exteriorPowerLawShotNoise_alpha_two_eq_top`, `not_ae_exteriorPowerLawShotNoise_alpha_two_lt_top`, `tendsto_xiBig1_alpha_two_atTop`, `not_exists_tendsto_xiBig1_alpha_two`, `tendsto_coverageProbTypical_alpha_two_zero`, `corollary2_alpha_two_not_tendsto_closed_form` | `PgflHypergeometric`, `InterferenceLaplace`, `PerformanceEvaluation` | Refuted (Case 2) | Valid finite-coefficient radial integral proved; $\alpha_t = 2$ hits $c = 0$ pole and almost-sure 2-D shot-noise divergence (`## Formalization Notes`) | Standard Lean axioms |
| Corollary 3 (``, Eq. (26)) | Section IV-B, lines 299–305 | `typicalCoverageIntegralI1_four`, `coverageProbTypical_alpha_four` | `PerformanceEvaluation` | Verified | Closed-form evaluation for $\alpha_t = 4$ in terms of `TauCeti.Real.erfc` | Standard Lean axioms |
| Theorem 3 (``, Eqs. (19), (27)) | Section IV, lines 232, 307–318 | `etaConnected`, `xiBig3`, `xiBig4`, `coverageProbConnected`, `coverageProbConnected_eq_noise_mul_laplace`, `coverageProbConnected_eq_hppp_prob` | `PerformanceEvaluation` | Verified | End-to-end probabilistic derivation from `sinrConnected`, `expMeasure 1`, and marked 2-D HPPP | Standard Lean axioms |
| Section V benchmark & joint model non-vacuity | Section V, line 324 | `sectionV_benchmark_joint_hypotheses`, `large_threshold_regime_joint_hypotheses`, `exists_hppp_model_witness` | `PerformanceEvaluation` | Verified | Joint consistency of benchmark and $u \ge 1$ regimes plus genuine probability-space witness | Standard Lean axioms |
