# Prescribing Oscillation Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its Average Integral

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Prescribing Oscillation Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its Average Integral*
- **Author(s)**: Dong-Ho Tsai
- **Copyright**: Copyright © 2021 Dong-Ho Tsai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.06448 (`arXiv:2103.06448v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2103.06448v1`). Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

This directory formalizes Dong-Ho Tsai's paper `arXiv:2103.06448v1` in Lean 4 inside
`namespace Papers.arxiv_2103_06448`. Every definition, intermediate lemma, theorem, corollary,
and mathematical remark of `arXiv:2103.06448v1` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no
conditional or open-conjecture hypotheses.

All results are formulated on canonical shared carriers over any nontrivial finite-dimensional real
inner product space `E` of spatial dimension $n = \dim_{\mathbb{R}} E \ge 1$ (specializing directly
to `EuclideanSpace ℝ (Fin n)` for $n \ge 1$):

- **Heat equation Cauchy potential**: `TauCeti.heatCauchyPotential φ t x` from
  `TauCeti.Analysis.PDE.HeatKernel.CauchyPotential`, representing the Gauss–Weierstrass convolution
  solution $u(x, t) = (4\pi t)^{-n/2} \int_E \mathrm{e}^{-\|x - y\|^2 / (4t)} \varphi(y)\,\mathrm{d}y$
  for $t > 0$ with $u(x, 0) = \varphi(x)$.
- **Euclidean ball average**: `TauCeti.ballAverage volume τ φ x` from
  `TauCeti.MeasureTheory.Function.Lp.BallAverage`, extended continuously to $\tau \le 0$ at the
  origin by $H(0) = \varphi(0)$ via `originBallAverage`.
- **Function spaces**: continuous bounded initial data $\varphi \in C^0(E) \cap L^\infty(E)$ are
  modeled by `Continuous φ` and `MeasureTheory.MemLp φ ⊤ volume`, and radial profiles
  $\varphi_0 \in C^0[0, \infty) \cap L^\infty[0, \infty)$ by `ContinuousOn φ₀ (Set.Ici 0)` and
  `MeasureTheory.MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0))`.

## Section-to-Module Mapping

| Paper section (`arXiv:2103.06448v1`) | Module | Principal Lean declarations |
| :--- | :--- | :--- |
| Classical heat stabilization & radial Fubini prerequisites | `PaperLib.Analysis.PDE.HeatBallAverage`, `PaperLib.Analysis.PDE.HeatStabilization` | `PDE.heatCauchyPotential_eq_integral_ballAverage`, `PDE.tendsto_heatCauchyPotential_atTop_iff_ballAverage`, `PDE.tendsto_iSup_abs_heatCauchyPotential_sub_atTop_iff_ballAverage`, `PDE.oscillation_six_inequalities` |
| Section 1: Introduction, stabilization (Theorem 1), gradient bounds (Remark 4, Eq. (7)), oscillation inequalities (Eqs. (8) and (12)), and 1D cosine witness | `Papers/arxiv-2103.06448/Defs.lean` | `originBallAverage`, `radialInitialData`, `HasSlowOscillation`, `oscR`, `oscP`, `oscAlpha`, `oscBeta`, `oscQ`, `oscS`, `thm_K`, `rmk0_shift`, `grad_est`, `fubini_originBallAverage_eq`, `oscillation_six_chain`, `originBallAverage_radial_eq_of_ode`, `heatCauchyPotential_radial_cos_oneDim` |
| Section 2.2.1 & 2.2.2: Mellin–Gaussian kernels (Eqs. (26)–(27) and (52)) and Riemann–Lebesgue decay (Lemma 11) | `Papers/arxiv-2103.06448/MellinGaussian.lean` | `mellinA`, `mellinB`, `mellinTildeA`, `mellinTildeB`, `lem_m`, `mellinA_sq_add_mellinB_sq_mem_Ioo`, `exists_pos_mellinA_mellinB_sq_eq`, `tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinA_mellinB` |
| Section 2.2.2: Oscillation extrema, logarithmic-vs-periodic phase decoupling (Remark 19, Eq. (64)), periodic tents (Eq. (56)), and periodic power moments | `Papers/arxiv-2103.06448/OscillationTools.lean` | `liminf_sin_cos_unbounded`, `limsup_sin_cos_unbounded`, `liminf_sin_log_add_periodic`, `limsup_sin_log_add_periodic`, `periodicZeroMeanTent`, `tendsto_intervalIntegral_power_moment_two_pi_periodic` |
| Section 2.1 & 2.2.1: Prescribing $H(\tau)$ and $u(0, t)$ under $p + q = \alpha + \beta$ (Theorem 5, Corollary 15, and Corollary 16) | `Papers/arxiv-2103.06448/PrescribingAverage.lean` | `modelLogRadialProfile`, `prescribedAverageProfile`, `thm_main_1`, `thm_main_1_explicit`, `not_exists_continuous_memLp_of_p_lt_alpha_eq_beta_lt_q`, `cor_2_left`, `cor_2_right`, `cor_3_left`, `cor_3_right` |
| Section 2.2, 2.2.2 & 2.3: Periodic radial averaging (Lemma 17), slow-oscillation profiles (Lemma 18), prescribing $\varphi(\tau)$ and $u(0, t)$ (Theorem 8), and boundary equality cases (Theorem 20) | `Papers/arxiv-2103.06448/PrescribingInitialData.lean` | `lem_ave`, `slowOscLogProfile`, `lem_slow`, `thm_main_2_symmetric`, `thm_main_2_explicit`, `thm_main_2`, `extremelySlowProfile`, `sparseBumpTrain`, `thm_main_3`, `prescribe_initial_and_heat_oscillation_iff` |
| Section 3.1 & 3.2: Breaking $p + q = \alpha + \beta$ (Lemma 22) in all dimensions $n \ge 1$, and spatial asymptotics as $\|x\| \to \infty$ (Lemma 24, Eq. (75), and Remark 25) | `Papers/arxiv-2103.06448/SideIssues.lean` | `asymmetricCosProfile`, `lem_not`, `twoSineSlowProfile`, `oscillation_twoSineSlowProfile`, `spatialOscProfile`, `u_conv_x`, `u_conv_x_cocompact`, `space_oscillation_exceeds_average` |
| Paper umbrella | `Papers/arxiv-2103.06448.lean` | Re-exports all modules of `Papers.arxiv_2103_06448` |

## Formalization Notes

None.
