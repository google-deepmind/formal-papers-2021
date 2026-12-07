# Quantum Chirikov criterion: Two particles in a box as a toy model for a quantum gas

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Yampolsky, N. L. Harshman, Vanja Dunjko, Zaijong Hwang, and Maxim Olshanii, *"Quantum Chirikov criterion: Two particles in a box as a toy model for a quantum gas"* (`arXiv:2104.12193v4`; SciPost Phys. 12, 035 (2022)), inside `namespace Papers.arxiv_2104_12193` (`Papers/arxiv_2104_12193.lean`).

All definitions, intermediate derivations, and main theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Four minor discrepancies identified in the source LaTeX (see [Formalization Notes](#formalization-notes)) are explicitly resolved with verified counterexamples and sharp repairs. Note that the exact-diagonalization plots in Figs. 2–3 (4,950-state inverse participation ratio heatmaps and Wigner–Dyson level statistics) are numerical experiments in the paper rather than mathematical theorems; we formally verify the associated resonance-line pairs (`fig2_colored_pairs`) and quantitative resonance-emergence width inequalities (`fig3_resonance_emergence`).

## Source & Attribution

- **Title**: *Quantum Chirikov criterion: Two particles in a box as a toy model for a quantum gas*
- **Author(s)**: Dmitry Yampolsky, N. L. Harshman, Vanja Dunjko, Zaijong Hwang, Maxim Olshanii
- **Copyright**: Copyright © 2021 Dmitry Yampolsky, N. L. Harshman, Vanja Dunjko, Zaijong Hwang, Maxim Olshanii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12193 (`arXiv:2104.12193v4`); DOI: https://doi.org/10.21468/SciPostPhys.12.1.035; SciPost Phys. 12, 035 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Scope & Key Declarations |
| :--- | :--- |
| [Model.lean](Papers/arxiv_2104_12193/Model.lean) | Physical parameters `TwoParticleSystem`, effective mass `reducedMass`, mass defect `massDefect`, energy scale `energyScale`, classical Hamiltonian split `classicalHamiltonian_eq`, triangular billiard rescaling `billiardRescale`, `billiardTriangle_angles`, antisymmetric Dirichlet eigenbasis `unperturbedEigenstate`, `unperturbedEigenstate_orthonormal`, `iteratedDeriv 2` PDE `unperturbedEigenstate_schrodinger_pde`, `perturbationOperator_iteratedDeriv_eq`, and Section 2 canonical action-angle transformation (`resonantAngle`, `resonantAction`, `resonantTransform_symplectic`, `resonantLinearTerm_eq_zero`, `resonantHamiltonian_quadratic_exact`, `resonantInertia_iteratedDeriv_two`). |
| [MatrixElements.lean](Papers/arxiv_2104_12193/MatrixElements.lean) | Exact 2D configuration-simplex integral `perturbationMatrixElement`, scaled element `energyScaledMatrixElement`, parity selection rule `energyScaledMatrixElement_eq_zero_of_even`, closed 8-factor formula `exactMatrixElementFormula` / `energyScaledMatrixElement_eq_exact`, exchange symmetry `energyScaledMatrixElement_symm`, semiclassical asymptotic `semiclassicalMatrixApprox_asymptotic`, and Appendix B $1\!:\!0$ asymptotics (`energyScaledMatrixElement_one_zero_even`, `energyScaledMatrixElement_one_zero_asymptotic`). |
| [QuantumResonances.lean](Papers/arxiv_2104_12193/QuantumResonances.lean) | Differential Hamiltonian decomposition `quantumHamiltonian_iteratedDeriv_eq`, cyclic-angle conservation `resonantHamiltonian_cyclic_angle_indep`, Fig. 1 distance scaling `resonantLine_euclidean_dist`, Bézout resonance-line bijection `resonanceLineEquiv`, quantum offset bounds `abs_quantumOffset_lt_half_of_odd`, quadratic dispersion `resonanceLinePoint_energy`, $1\!:\!0$ specialization `one_zero_resonanceLine_eq`, selection rules and asymptotics along resonance lines (`perturbationMatrixElement_resonanceLine_asymptotic`), ring and odd-sine Fourier representations (`ringMode_orthonormal`, `ringMode_shiftedKinetic_eigen`, `sawPotential_hasSum_cos`, `ring_sawPotential_matrixElement`, `oddSineMode_orthonormal`, `oddSineMode_eigen`, `oddSine_sawPotential_matrixElement`), quantum resonance half-width `quantumResonanceWidth`, validity bounds `quantumResonanceWidth_validity_iff`, and Appendix B factor-of-2 discrepancy `one_zero_kinetic_discrepancy`. |
| [ClassicalUnfolding.lean](Papers/arxiv_2104_12193/ClassicalUnfolding.lean) | Stage 1 dihedral $D_4$ square unfolding (`dihedralSquareMatrix`, `TwoParticleSystem.exists_dihedral_to_triangle`, `classicalV_dihedral_eq`), Stage 2 offset-modulo plane unfolding (`offsetMod`, `classicalVPlane`, `sign_abs_offsetMod_sub_eq_sign_sin_mul`), $2$-periodic sawtooth wave `sawWave`, trajectory parametrization `trajectoryPoint`, and Cesàro average equivalences (`hasGreyProbability_iff_hasTimeAveragedSign`, `hasGreyProbability_iff_hasTimeAveragedV`). |
| [ClassicalAveraging.lean](Papers/arxiv_2104_12193/ClassicalAveraging.lean) | Rational-slope Cesàro time averages: same-parity probability $1/2$ (`hasGreyProbability_sameParity`, `hasTimeAveragedV_sameParity`), repaired half-period `trueHalfPeriod`, opposite-parity sawtooth formula (`hasGreyProbability_oppositeParity`, `_even_halfPeriod`, `_odd_halfPeriod`, `_linear_interp`, `hasTimeAveragedV_oppositeParity`), and refutation of the source formula `paperHalfPeriod` (`paperHalfPeriod_erratum_counterexample`). |
| [ClassicalResonance.lean](Papers/arxiv_2104_12193/ClassicalResonance.lean) | Irrational-slope Cesàro averaging via Weyl equidistribution (`hasGreyProbability_irrational`, `hasTimeAveragedV_irrational`), rotated resonant coordinates (`rotatedCoord`, `rotatedMomentum`, `rotatedTransform_symplectic`), inertia matching (`resonantKinetic_trueHalfPeriod_eq` vs. `resonantKinetic_paperHalfPeriod_ne`), and separatrix trapping criteria (`separatrix_bound_iff`, `separatrix_unbounded_iff`). |
| [ChirikovThreshold.lean](Papers/arxiv_2104_12193/ChirikovThreshold.lean) | Momentum-space stripe geometry (`momentumRadius`, `angularHalfWidth`, `stripeWidth`, `inResonanceStripe`, `separatrix_bound_circle_iff_inResonanceStripe`), classical-quantum sawtooth bridge `timeAveragedV_eq_sawPotential`, opposite-parity coprime pair densities $4/\pi^2$ (`coprimeDensity_square`, `oddMoebius_hasSum`, `oppositeParityCoprimeDensity_square`, `oppositeParityCoprimeDensity_octant`, `oppositeParity_cond_fraction_eq_two_thirds`, `oppositeParityCoprimeDensity_quarterDisk`), irrational-ray classical overlap (`classical_irrational_ray_infinitely_many_resonances`, `classical_irrational_ray_overlap`) vs. rational-ray nuance (`classical_rational_ray_at_most_one_resonance`, `_zero_resonances_of_even`, `_unique_resonance_of_odd`), quantum post-selection & finiteness (`quantumCutoffRadius`, `quantumResonanceSurvives_iff_radius`, `quantumSurvivingResonances_finite`), first-resonance and Chirikov chaos thresholds (`firstResonanceThreshold`, `quantumChaosThreshold`, `chirikovAreaCriterion_iff_quantumChaosThreshold`), classical limits $\hbar \to 0^+$ (`quantumChaosThreshold_tendsto_zero_hbar`, `quantumCutoffRadius_tendsto_top_hbar`), many-body scaling `manyBodyThermalizationScaling`, discrepancy checks (`line585_threshold_eval_lt`, `fig6_cutoff_exponent_discrepancy`), Fig. 2/3 checks, and `joint_nonvacuity_witness`. |

## Reproducing Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2104_12193'
lake exe axioms --module 'Papers.arxiv_2104_12193'
```

## Formalization Notes

All findings below refer to the compiled LaTeX source `qc_arXiv_v011.tex` (`arXiv:2104.12193v4`) and are established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each item has a sharp repair verified in the formalization so all downstream results remain proved.

### 1. Resonant Half-Period `l(p, q)` (`qc_arXiv_v011.tex:852`)

- **Compiled source claim**: In Appendix A.2 (`qc_arXiv_v011.tex:852`, used at lines 847, 862, 875, 883, 1035, 1038), the half-period of the time-averaged potential along an opposite-parity rational slope $p_2/p_1 = p/q$ is written as
  $$l(p, q) \equiv \frac{p + q}{\sqrt{p^2 + q^2}}\, L.$$
- **Discrepancy**: The factor $p + q$ in the numerator is extraneous; the true half-period is
  $$l_{\mathrm{true}}(p, q) = \frac{L}{\sqrt{p^2 + q^2}}.$$
  This shows up in two independent ways:
  1. **Time-averaged grey-square probability**: At $L = 1$, $(p, q) = (2, 1)$, $(p_1, p_2) = (1, 2)$, and intercept $x_0 = 2/\sqrt{5}$, the source formula `paperHalfPeriod 1 2 1 = 3/\sqrt{5}` yields $\mathrm{Prob}_{\mathrm{grey}} = 4/9$, whereas the true Cesàro occupation probability is $2/3$. Proved in `Papers.arxiv_2104_12193.paperHalfPeriod_erratum_counterexample`.
  2. **Canonical inertia matching**: Under the canonical transformation $\theta = \mathfrak{x}_1' \pi / l$, $\mathcal{I} = \mathfrak{p}_1' l / \pi$ with $1/(2\mathcal{J}) = T_0(p^2 + q^2)/\hbar^2$, matching $\mathcal{I}^2/(2\mathcal{J})$ to $\mathfrak{p}_1'^2 / (2 M_0)$ holds identically for `trueHalfPeriod` (`Papers.arxiv_2104_12193.resonantKinetic_trueHalfPeriod_eq`) and fails by a factor of $(p + q)^2$ for `paperHalfPeriod` whenever $|p + q| \neq 1$ and $\mathfrak{p}_1' \neq 0$ (`Papers.arxiv_2104_12193.resonantKinetic_paperHalfPeriod_ne`).
- **Repair formalized**: All downstream opposite-parity time-averaging and classical-quantum bridge theorems (`hasGreyProbability_oppositeParity`, `_even_halfPeriod`, `_odd_halfPeriod`, `_linear_interp`, `hasTimeAveragedV_oppositeParity`, `timeAveragedV_eq_sawPotential`) are stated and proved using `trueHalfPeriod`.

### 2. Numerical Evaluation of Eq. (14) at $\bar{n} = 44.5$, $(m_{\max})_{\min} = 0.5$ (`qc_arXiv_v011.tex:585`)

- **Compiled source claim**: Section 3 (`qc_arXiv_v011.tex:584-586`) states that evaluating Eq. (14) (`` at line 569, noting the 8-factor display `` at lines 292–309 is unnumbered: $\epsilon_{\mathrm{no\;gaps}} \approx \frac{\pi^{8/3}}{32} \frac{((m_{\max})_{\min})^{2/3}}{\bar{n}^{2/3}}$) at $(m_{\max})_{\min} = 0.5$ and $\bar{n} = 44.5$ gives $\epsilon = 0.7$.
- **Discrepancy**: Substituting $(m_{\max})_{\min} = 0.5$ and $\bar{n} = 44.5$ into Eq. (14) yields
  $$\frac{\pi^{8/3}}{32}\left(\frac{0.5}{44.5}\right)^{2/3} \approx 0.03319 \in (0.03, 0.04) \neq 0.7,$$
  which lies below $\epsilon = 0.06$ (consistent with the numerical observation of Wigner–Dyson statistics by $\epsilon = 0.06$). Proved in `Papers.arxiv_2104_12193.line585_threshold_eval_lt`.

### 3. Kinetic Factor of $1/2$ in the $1\!:\!0$ Resonant Hamiltonian (`qc_arXiv_v011.tex:1141`)

- **Compiled source claim**: Appendix B (`qc_arXiv_v011.tex:1141`, unlabeled display immediately following Eq. `(calH_n1Eq0)` at lines 1129–1135) writes $\hat{\mathcal{T}} = \hat{\mathcal{I}}^2 / \mathcal{J}$ while defining $1/(2\mathcal{J}) = T_0(p^2 + q^2)$ at line 1147.
- **Discrepancy**: Matching both the unperturbed dispersion $E^{(0)}_{(m, \bar{n})} - \bar{E} = T_0 m^2$ and the resonance width formula $m_{\max} = \sqrt{2\epsilon}\,\bar{n}$ requires $\hat{\mathcal{T}} = \hat{\mathcal{I}}^2 / (2\mathcal{J})$ (consistent with Eq. `(calH)`, Eq. (3) at line 210); omitting the factor of $1/2$ doubles the kinetic eigenvalue to $2 T_0 m^2$ and reduces the $1\!:\!0$ width to $\sqrt{\epsilon}\,\bar{n}$. Proved in `Papers.arxiv_2104_12193.one_zero_kinetic_discrepancy`.

### 4. Figure 6 Caption: Cutoff Exponent and Rational-Slope Nuance (`qc_arXiv_v011.tex:946,948`)

- **Compiled source claims**: The caption of Fig. 6 states:
  1. (`qc_arXiv_v011.tex:948`) "Quantum mechanics sets an upper bound on the length of the stripe: $\sqrt{p^2+q^2} \lesssim \epsilon^{1/4} \bar{n}$..."
  2. (`qc_arXiv_v011.tex:946`) "Classically, the stripe is infinitely long, and any point $\theta^\star$ belongs to an infinite number of allowed resonances..."
- **Discrepancies and repairs**:
  1. **Missing square root on $\bar{n}$**: Appendix A.3 (`qc_arXiv_v011.tex:1094`) gives the intended bound $r_{\mathrm{quant}} = 2^{1/4} \epsilon^{1/4} \sqrt{\bar{n}} / \sqrt{(m_{\max})_{\min}}$, whose $\bar{n}^{1/2}$ dependence produces the paper's threshold scaling $\epsilon \gtrsim \bar{n}^{-2/3}$, whereas $\epsilon^{1/4}\bar{n}$ would give $\epsilon \gtrsim \bar{n}^{-4/3}$. Proved in `Papers.arxiv_2104_12193.fig6_cutoff_exponent_discrepancy`.
  2. **Rational-ray vs. irrational-ray resonance containment**: For every irrational slope $\tan\theta^\star \notin \mathbb{Q}$ in $(\pi/4, \pi/2)$, the angle $\theta^\star$ indeed lies in infinitely many opposite-parity coprime resonance stripes for every $\epsilon > 0$ (`Papers.arxiv_2104_12193.classical_irrational_ray_infinitely_many_resonances`, `Papers.arxiv_2104_12193.classical_irrational_ray_overlap`). However, on a rational ray $\tan\theta^\star = a/b$ with coprime $a, b > 0$, whenever $\sqrt{2\epsilon} < 1 / \sqrt{a^2 + b^2}$, the stripe contains at most the single coprime pair $(b, a)$ (`Papers.arxiv_2104_12193.classical_rational_ray_at_most_one_resonance`): zero opposite-parity resonances if $a + b$ is even (`Papers.arxiv_2104_12193.classical_rational_ray_zero_resonances_of_even`), and a unique one if $a + b$ is odd (`Papers.arxiv_2104_12193.classical_rational_ray_unique_resonance_of_odd`).
