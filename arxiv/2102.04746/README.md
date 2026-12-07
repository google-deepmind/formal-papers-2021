# Modeling the Process of Speciation Using a Multi-Scale Framework Including Error Estimates (`arXiv:2102.04746v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical models, time-discrete well-posedness theory, hyperrectangle Poincaré–Friedrichs inequalities, equilibrated-flux a posteriori error bounds, species-component modeling error estimators, speciation detection criterion, and benchmark examples of `arXiv:2102.04746v2`.

## Source & Attribution

- **Title**: *Modeling the process of speciation using a multi-scale framework including error estimates* (TeX manuscript title: *Modeling the process of speciation using a multi-scale framework including a posteriori error estimates*)
- **Author(s)**: Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth
- **Copyright**: Copyright © 2021 Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04746 (`arXiv:2102.04746v2`); arXiv q-bio.PE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2102_04746` (exported via `Papers/arxiv_2102_04746.lean`) and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture hypotheses:

- Every analytical definition, remark, lemma, proposition, and theorem in Sections 2–7 of `arXiv:2102.04746v2` is formalized on Sobolev spaces $H_0^1(\Omega) = W_0^{1,2}(\Omega)$, dual spaces $H^{-1}(\Omega)$, Lebesgue spaces $L^2(\Omega)$ and $[L^2(\Omega)]^d$, and weak-divergence spaces $\mathbf{H}(\mathrm{div}, \Omega)$.
- In Section 7, all analytical model ingredients (Gaussian density reconstructions, the 3D two-attractor Example 1 parameters and verification of Assumption 3.1 together with the admissible rank-one non-vacuity witness `rankOneInteractionOp` for Assumption 3.2 in `Example1Interaction.lean` and formal refutation of Assumption 3.2 for Example 1's exact eq. (2.3) operator `ex1ExactInteractionOp` in `Example1Refutation.lean`, and the 2D asymmetric predator–prey Example 2 parameters in `Example2.lean` together with the proof in `Example2Monotonicity.lean` that its nonlocal competition operator violates non-negativity and monotonicity in Assumption 3.2) are formalized; the empirical MatLab RK4/TPFA numerical simulation trajectories and plots in Figures 2–7 are computational experiments rather than mathematical theorems.
- Five statement discrepancies in the preprint (linear trial/test space vs. positive cone in Section 3, omitted $\tau_k^{-1/2}$ diffusive weights and cell-mean orthogonality in Theorem 4.3, previous-step density matching in Theorem 4.3, global vs. single-species evaluation of $\Phi^k$ in Theorem 6.3, and Example 1's eq. (2.3) interaction operator failing Assumption 3.2 in Section 7) are documented with compiling counterexamples on $\Omega = (0, 1)^3$ and proved repaired bounds or replacement witnesses, together with a note on the injectivity/strict-monotonicity hypothesis for Remark 3.6; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper sections | Principal Lean declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2102_04746/Models.lean` | Section 2.1 | `plmInteractionOp`, `spatialGrad`, `spatialDiv`, `plmDiffusionTerm`, `IsClassicalPLMSolution`, `exists_nonTrivial_isClassicalPLMSolution` |
| `Papers/arxiv_2102_04746/SpeciesModels.lean` | Section 2.2 | `SpeciesState`, `EcosystemState`, `slmAbundanceRHS`, `slmTraitRHS`, `slmCovRHS`, `IsSLMSolution`, `exists_nonTrivial_isSLMSolution` |
| `Papers/arxiv_2102_04746/Moments.lean` | Section 2.3 | `zerothMoment`, `firstMoment`, `secondMoment`, `momentSpeciesState`, `initEcosystemFromMoments`, `posSemidef_secondMoment` |
| `Papers/arxiv_2102_04746/Speciation.lean` | Sections 5.1–5.2 | `traitDensityRegion`, `covTraitDensityRegion`, `principalCovEigenvector`, `heuristicChildSpecies1`, `heuristicChildSpecies2`, `exists_covHeuristicChildSpecies_split_witness` |
| `Papers/arxiv_2102_04746/MultiScaleCoupling.lean` | Section 5.3 | `microCoupling`, `macroCoupling`, `compressionObjective`, `IsCompressionMinimizer`, `IsCoupledMultiScaleSolution`, `recombineEcosystem` |
| `Papers/arxiv_2102_04746/TimeDiscrete.lean` | Sections 3.0–3.2 | `TimeGrid`, `H01`, `HDiv`, `hDiv_integral_inner_grad_add_mul_value_eq_zero`, `StepCoeff`, `energyInner`, `energyNorm`, `energyRieszRep`, `energyDualNorm`, `unitCube3D` |
| `Papers/arxiv_2102_04746/TimeDiscreteWellPosed.lean` | Sections 3.2–3.3 (Theorem 3.4, Lemma 3.5) | `NonlinearAssum`, `IsWeakTimeDiscreteStepSol`, `exists_isWeakTimeDiscreteStepSol`, `errorSemiMetric`, `residual_error_identity`, `existsUnique_isWeakTimeDiscreteStepSol`, `existsUnique_timeDiscreteSequence`, `erratum_cone_not_subspace_and_riesz_maximizer_outside_cone_unitCube3D` |
| `Papers/arxiv_2102_04746/MeshPoincare.lean` | Section 4.1 | `ConvexMesh`, `cellL2Norm`, `cellVecL2Norm`, `localEnergyNorm`, `sum_localEnergyNorm_sq_eq_energyNorm_sq`, `cellL2Norm_sub_setAverage_le_elemDiam_div_pi` |
| `Papers/arxiv_2102_04746/MeshPartitions.lean` | Section 4.1 | `RectMesh`, `RectMesh.toConvexMesh`, `cartesianRectMesh`, `unitCubeRectMesh`, `uniformTriConvexMesh`, `unitSquareSimplexMesh` |
| `Papers/arxiv_2102_04746/Equilibration.lean` | Section 6.1 (Proposition 6.1) | `speciesDensityRec`, `globalDensityRec`, `globalDensityRecH01`, `speciesDiscreteResidual`, `discFluxSpecies`, `remFluxSpecies`, `equilibratedFluxTotal`, `strong_flux_equilibration`, `equilibratedFluxTotalHDiv` |
| `Papers/arxiv_2102_04746/APosterioriEstimators.lean` | Sections 4.1–4.2 | `l2Functional`, `DiscreteStepApprox`, `IsCellMeanOrthogonal`, `IsCellL2Orthogonal`, `IsEquilibratedFlux`, `paperOscWeight`–`paperEtaG`, `oscWeight`, `etaR`, `etaDF`, `etaRData`, `etaRDataOrtho`, `etaPhi`, `etaG`, `etaF` |
| `Papers/arxiv_2102_04746/APosteriori.lean` | Section 4.2 (Theorem 4.3) | `resTerm1`–`resTerm6`, `residualFunctional_eq_sum_six_terms`, `energyDualNorm_residualFunctional_le`, `energy_error_bound_exact_prev`, `energy_error_bound_exact_prev_ortho`, `energy_error_bound`, `energy_error_bound_sq` |
| `Papers/arxiv_2102_04746/APosterioriErrata.lean` | Section 4.2 | `erratum_first_estimate_tau_scaling_unitCube3D`, `erratum_first_estimate_prev_step_mismatch_unitCube3D` |
| `Papers/arxiv_2102_04746/SemiMetric.lean` | Remark 3.6 | `errorSemiMetric_eq_zero_iff_phi_eq`, `errorSemiMetric_eq_zero_iff_of_strictMono`, `sqrt_energyNorm_sq_add_errorSemiMetric_eq_zero_iff`, `exists_errorSemiMetric_triangle_violation_unitCube3D` |
| `Papers/arxiv_2102_04746/Detection.lean` | Sections 6.2–6.3 (Theorem 6.3) | `paperEtaPhiSpecies`, `etaPhiSpecies`, `etaRemSpeciesGlobal`, `IsStronglyEquilibratedSpeciesFlux`, `isStronglyEquilibratedSpeciesFlux_of_smooth`, `error_components_bound_exact_prev`, `error_components_bound`, `IsSpeciationDetected`, `speciation_detected_of_true_error_gt` |
| `Papers/arxiv_2102_04746/DetectionErrata.lean` | Section 6.2 | `erratum_error_components_nonlinear_phi_split_unitCube3D` |
| `Papers/arxiv_2102_04746/Example1.lean` | Sections 7.0, 7.2 | `gaussianDensityRec`, `weightedGaussianDensityRec`, `ex1GrowthRate`, `ex1StepCoeff` |
| `Papers/arxiv_2102_04746/Example1Interaction.lean` | Section 7.2 | `ex1MeanFunctional`, `rankOneInteractionOp`, `rankOneNonlinearAssum`, `rankOne_existsUnique_weakTimeDiscreteStepSol`, `exists_ex1_positive_initial_witness` |
| `Papers/arxiv_2102_04746/Example1Refutation.lean` | Sections 7.0, 7.2 | `ex1LocalCubicOp`, `ex1L2Bilin`, `ex1ExactInteractionOp`, `not_nonneg_ex1ExactInteractionOp`, `not_monotone_on_H01Nonneg_ex1ExactInteractionOp`, `not_exists_nonlinearAssum_ex1ExactInteractionOp` |
| `Papers/arxiv_2102_04746/Example2.lean` | Section 7.3 | `ex2PreyDomain`, `ex2PredDomain`, `ex2YRidge`, `ex2RidgeConvolution`, `ex2GrowthRate`, `ex2InteractionAlpha`, `ex2StepCoeff` |
| `Papers/arxiv_2102_04746/Example2Monotonicity.lean` | Section 7.3 | `ex2InteractionOp`, `exists_ex2_nonneg_witness_violating_monotonicity`, `not_nonneg_on_H01Nonneg_ex2InteractionOp`, `not_monotone_on_H01Nonneg_ex2InteractionOp`, `not_exists_nonlinearAssum_ex2InteractionOp` |

## Formalization Notes

This section records mathematical statement discrepancies and formalization clarifications encountered while formalizing Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *"Modeling the process of speciation using a multi-scale framework including error estimates"* (`arXiv:2102.04746v2`, TeX root `M140522R.tex`). Each discrepancy below is accompanied by a compiling counterexample on the benchmark trait domain $\Omega = (0, 1)^3 \subset \mathbb{R}^3$ (`unitCube3D`) satisfying all standing hypotheses of the paper, together with the proved repaired statement or replacement witness.

---

### 1. Positive Cone $H_0^1(\Omega) \cap L_+^2(\Omega)$ vs. Full Sobolev Space $H_0^1(\Omega)$ in Section 3

- **Compiled location**: Section 3.2 (eq. (3.3), $X_k$, and problem (3.9)) and Section 3.3, Theorem 3.4 & Lemma 3.5 (eqs. (3.23)–(3.24)).
- **Discrepancy**: Problem (3.9) defines both the trial space and test space as $X_k := H_0^1(\Omega) \cap L_+^2(\Omega)$. Because $H_0^1(\Omega) \cap L_+^2(\Omega)$ is a pointed convex cone rather than a vector subspace of $H_0^1(\Omega)$, three steps in Section 3.3 do not hold when $X_k$ is restricted to non-negative functions:
  1. Lax–Milgram solvability of the linearized subproblem (3.12) (and (3.15)) requires a Hilbert space, and for an admissible source $f^k \in H^{-1}(\Omega)$ (which Assumption 3.1 permits to take negative values) the solution can leave $L_+^2(\Omega)$.
  2. In Lemma 3.5, the Riesz representation identity $\vertiii{\mathcal{R}^k(\psi)}_{k^\ast} = \vertiii{\phi + n^k - \psi}_k$ takes the dual-norm supremum over unit vectors $v \in X_k$; when $\phi + n^k - \psi$ is strictly negative on $\Omega$, its supremum over the non-negative cone vanishes while $\vertiii{\phi + n^k - \psi}_k > 0$.
  3. In Section 3.3.4, uniqueness tests the residual against $n^k - \psi$, which need not lie in $L_+^2(\Omega)$ for arbitrary $n^k, \psi \in H_0^1(\Omega) \cap L_+^2(\Omega)$.
- **Counterexample**: `Papers.arxiv_2102_04746.erratum_cone_not_subspace_and_riesz_maximizer_outside_cone_unitCube3D` (`Papers/arxiv_2102_04746/TimeDiscreteWellPosed.lean`).
- **Repaired formalization**: `H01 d Ω` ($W_0^{1,2}(\Omega)$) serves as the Hilbert space $X_k$ for `IsWeakTimeDiscreteStepSol`, `energyDualNorm`, `residual_error_identity`, `existsUnique_isWeakTimeDiscreteStepSol`, and `existsUnique_timeDiscreteSequence` (`Papers/arxiv_2102_04746/TimeDiscrete.lean` and `Papers/arxiv_2102_04746/TimeDiscreteWellPosed.lean`), while the non-negative cone `H01Nonneg d Ω` ($H_0^1(\Omega) \cap L_+^2(\Omega)$) is defined explicitly and used for non-negative population density states.

---

### 2. Omitted $\tau_k^{-1/2}$ Diffusive Scaling and Cell-Mean Orthogonality in Theorem 4.3

- **Compiled location**: Section 4.1 (eq. (4.1)) and Section 4.2, Theorem 4.3 (eqs. (4.4a)–(4.6) and (4.8)–(4.10)).
- **Discrepancy**:
  1. For a mesh element $K \in \mathcal{Z}_h$, the local step-$k$ energy norm satisfies $\tau_k G_k \|\nabla v\|_K^2 \le \vertiii{v}_{K, k}^2$, i.e. $\|\nabla v\|_K \le (\tau_k G_k)^{-1/2} \vertiii{v}_{K, k}$. In eqs. (4.4a)–(4.5), the weight $\tilde{\omega}_K^k := \min\{\gamma_k^{-1/2}, G_k^{-1/2} h_K / \pi\}$ and the estimators $\eta_{\mathrm{DF}, K}^k := \tau_k G_k^{-1/2} \|g_h^k \nabla s_h^k + \boldsymbol{\sigma}_h^k\|_K$ and $\eta_{g, K}^k := \tau_k G_k^{-1/2} \|(g^k - g_h^k) \nabla s_h^k\|_K$ omit the factor $\tau_k^{-1/2}$ (having $\tau_k$ instead of $\tau_k^{1/2}$ in $\eta_{\mathrm{DF}, K}^k$ and $\eta_{g, K}^k$). For $\tau_k < 1$ (such as $\tau_k = 1/20$ in Example 1), the literal expression in eq. (4.6) can strictly underestimate $\vertiii{n^k - s_h^k}_k^2 + \mathcal{J}^k(n^k, s_h^k)$.
  2. In eq. (4.1), requiring $(\varphi_h^k - \varphi^k, v)_K = 0$ for all $v \in L^2(\Omega)$ forces $\varphi_h^k = \varphi^k$ a.e. on $K$ (`IsCellL2Orthogonal.ae_eq_on_cell`), whereas piecewise-constant $\mathbb{P}_0(K)$ projection $\int_K (r_h^k - r^k) = 0$ (`IsCellMeanOrthogonal`) alone does not imply $\int_K (r^k - r_h^k) s_h^k = 0$ when $s_h^k$ is non-constant on $K$.
- **Counterexample**: `Papers.arxiv_2102_04746.erratum_first_estimate_tau_scaling_unitCube3D` (`Papers/arxiv_2102_04746/APosterioriErrata.lean`).
- **Repaired formalization**: `Papers/arxiv_2102_04746/APosterioriEstimators.lean` and `Papers/arxiv_2102_04746/APosteriori.lean` define both the literal quantities (`paperOscWeight`, `paperEtaR`, `paperEtaDF`, `paperEtaRData`, `paperEtaG`) and the $\tau_k$-consistent estimators (`oscWeight` with $(\tau_k G_k)^{-1/2} h_K / \pi$, `etaR`, `etaDF` and `etaG` with prefactor $\tau_k^{1/2} G_k^{-1/2}$, unconditional `etaRData` with $\tau_k \gamma_k^{-1/2}$, and `etaRDataOrtho` under $\int_K (r^k - r_h^k) s_h^k = 0$), proving `energy_error_bound_exact_prev` and `energy_error_bound_exact_prev_ortho` (and showing agreement with the literal formulas at $\tau_k = 1$).

---

### 3. Previous-Step Density Matching ($s_h^{k-1}$ vs. $n^{k-1}$) in Definition 4.2 and Theorem 4.3

- **Compiled location**: Section 4.2, Definition 4.2 & Theorem 4.3 (eqs. (4.3b), (4.4a), and (4.6)).
- **Discrepancy**: Definition 4.2 equilibrates $\boldsymbol{\sigma}_h^k$ on each element $K \in \mathcal{Z}_h$ against the reconstructed previous-step density $s_h^{k-1}$ (eq. (4.3b)), whereas eq. (4.4a) defines the interior residual $R_h^k$ using the exact previous-step solution $n^{k-1}$, and the proof of Theorem 4.3 invokes zero cell mean of $R_h^k$ to apply the Poincaré weight $\omega_K^k = O(h_K)$. When $s_h^{k-1} \ne n^{k-1}$, $\int_K R_h^k = \int_K (n^{k-1} - s_h^{k-1})$ need not vanish; as the mesh size $h \to 0$, $\sum_K \omega_K^k{}^2 \|R_h^k\|_K^2 = O(h^2) \to 0$ even when the true step-$k$ error $\vertiii{n^k - s_h^k}_k^2 + \mathcal{J}^k(n^k, s_h^k)$ is strictly positive.
- **Counterexample**: `Papers.arxiv_2102_04746.erratum_first_estimate_prev_step_mismatch_unitCube3D` (`Papers/arxiv_2102_04746/APosterioriErrata.lean`).
- **Repaired formalization**: `Papers/arxiv_2102_04746/APosteriori.lean` proves `energy_error_bound_exact_prev` when flux equilibration holds against $n^{k-1}$ (`IsExactPrevEquilibratedFlux`, i.e. $s_h^{k-1} = n^{k-1}$), together with the general single-step bounds `energy_error_bound` and `energy_error_bound_sq` (and `error_components_bound` in `Papers/arxiv_2102_04746/Detection.lean`) for arbitrary $s_h^{k-1} \in H_0^1(\Omega)$ by incorporating the previous-step discrepancy $\vertiii{n^{k-1} - s_h^{k-1}}_{k^\ast}$.

---

### 4. Single-Species vs. Global Density Evaluation in $\eta_{\Phi, i}^k$ (Theorem 6.3)

- **Compiled location**: Section 6.2, Theorem 6.3 (eqs. (6.10) and (6.12c)).
- **Discrepancy**: Theorem 6.3 defines the species-dependent nonlinear oscillation estimator in eq. (6.12c) as $\eta_{\Phi, i}^k := \tau_k \vertiii{(\Phi^k(s_{h,i}^k) - \Phi_h^k(s_{h,i}^k)) s_{h,i}^k}_{k^\ast}$, evaluating the nonlinear first argument at the single-species density $s_{h,i}^k$ rather than at the global reconstructed density $s_h^k = \sum_{j=1}^s s_{h,j}^k$. Whereas $(\Phi^k(s_h^k) - \Phi_h^k(s_h^k)) s_h^k = \sum_{i=1}^s (\Phi^k(s_h^k) - \Phi_h^k(s_h^k)) s_{h,i}^k$ splits additively across species by linearity in the second argument (matching eq. (6.3) in Section 6.1), for $s \ge 2$ and nonlinear $\Phi^k$ (such as the homogeneous quadratic rank-one competition operator $\Phi_{\mathrm{rk1}}$) one has $\sum_{i=1}^s \Phi^k(s_{h,i}^k) s_{h,i}^k \ne \Phi^k(s_h^k) s_h^k$. Even at $\tau_k = 1$ with exact linear data, $s_h^{k-1} = n^{k-1}$, and identically zero remainder fluxes, the literal species sum in eq. (6.10) equals $\frac{1}{s}$ of the true error for $s$ equal species.
- **Counterexample**: `Papers.arxiv_2102_04746.erratum_error_components_nonlinear_phi_split_unitCube3D` (`Papers/arxiv_2102_04746/DetectionErrata.lean`).
- **Repaired formalization**: `Papers/arxiv_2102_04746/Detection.lean` defines both `paperEtaPhiSpecies` and the global-state estimator `etaPhiSpecies` ($\tau_k \vertiii{(\Phi^k(s_h^k) - \Phi_h^k(s_h^k)) s_{h,i}^k}_{k^\ast}$, which coincides with `paperEtaPhiSpecies` when $s = 1$ via `etaPhiSpecies_eq_paperEtaPhiSpecies_of_fin_one`), and proves `error_components_bound_exact_prev`, `error_components_bound_exact_prev_ortho`, `error_components_bound`, and `error_components_bound_of_smooth_exact_prev`.

---

### 5. Failure of Assumption 3.2 for Example 1's Eq. (2.3) Interaction Operator (Section 7)

- **Compiled location**: Section 7 and Section 7.2 (eqs. (7.6)–(7.7)), referencing eq. (2.3) and Assumption 3.2 (monotonicity condition, eq. (3.8c)).
- **Discrepancy**: Section 7 and Section 7.2 assert that Example 1 conforms to Assumption 3.2 (`NonlinearAssum`) on $\Omega = (0, 1)^3$. Substituting Example 1's coefficients $b(x, t) = 10^{-3}$ and $\alpha(x, y, t) = -1$ into the weak bilinearized PLM interaction operator of eq. (2.3) gives
  $$\langle \Phi_{\mathrm{ex1}}(u)v, w \rangle = 10^{-3}\int_\Omega u v w\,\mathrm{d}x + \left(\int_\Omega u\,\mathrm{d}y\right)\int_\Omega v w\,\mathrm{d}x.$$
  While `ex1ExactInteractionOp` is well-defined on $H_0^1((0,1)^3)$ via the 3D Sobolev embeddings $H_0^1 \hookrightarrow L^6$ and $H_0^1 \hookrightarrow L^3$ and satisfies $\langle \Phi_{\mathrm{ex1}}(u)v, v \rangle \ge 0$ on the positive cone $u \in H_{0,+}^1(\Omega)$ (`ex1ExactInteractionOp_nonneg_of_mem_H01Nonneg`), it fails Assumption 3.2 in two respects:
  1. On the full Hilbert space $H_0^1(\Omega)$, choosing $u = -u_0$ for a smooth non-negative bump $u_0 \in H_{0,+}^1(\Omega)$ yields $\langle \Phi_{\mathrm{ex1}}(-u_0)u_0, u_0 \rangle < 0$.
  2. Even restricted to the positive cone $H_{0,+}^1(\Omega)$, taking two disjoint smooth bump functions $f, g \in C_c^\infty(\Omega) \cap H_{0,+}^1(\Omega)$ with $u = f$ and $v = (1 - s)f + c s g$ ($c := M(g)\|f\|_{L^2}^2 / (2 M(f)\|g\|_{L^2}^2)$ and small $s > 0$) yields $\langle \Phi_{\mathrm{ex1}}(u)u - \Phi_{\mathrm{ex1}}(v)v, u - v \rangle < 0$.
- **Counterexamples**: `Papers.arxiv_2102_04746.not_nonneg_ex1ExactInteractionOp`, `Papers.arxiv_2102_04746.not_monotone_on_H01Nonneg_ex1ExactInteractionOp`, and `Papers.arxiv_2102_04746.not_exists_nonlinearAssum_ex1ExactInteractionOp` (`Papers/arxiv_2102_04746/Example1Refutation.lean`).
- **Repaired formalization / witness**: `Papers/arxiv_2102_04746/Example1.lean` proves `ex1StepCoeff` satisfies all linear coefficient hypotheses of Assumption 3.1, `Papers/arxiv_2102_04746/Example1Refutation.lean` formalizes `ex1ExactInteractionOp` (`ex1ExactInteractionOp_apply_eq_kernel_integral`) together with its cone non-negativity and the disproofs of Assumption 3.2 above, and `Papers/arxiv_2102_04746/Example1Interaction.lean` supplies the admissible rank-one operator `rankOneInteractionOp` ($\langle \Phi_{\mathrm{rk1}}(u)v, w \rangle = |M(u)| M(v) M(w)$, `rankOneNonlinearAssum`) satisfying `NonlinearAssum` on $\Omega = (0,1)^3$ (`rankOne_existsUnique_weakTimeDiscreteStepSol`, `rankOne_residual_error_identity`).

---

### 6. Identity of Indiscernibles for the Semi-Metric $\mathcal{J}^k$ Alone (Remark 3.6)

- **Compiled location**: Section 3.3.3, Remark 3.6 (Semi-metric), following Lemma 3.5.
- **Clarification**: Remark 3.6 observes that $\mathcal{J}^k(u, \psi) := \tau_k^2 \vertiii{\Phi^k(u)u - \Phi^k(\psi)\psi}_{k^\ast}^2 + 2\tau_k \langle \Phi^k(u)u - \Phi^k(\psi)\psi, u - \psi \rangle_k$ satisfies non-negativity, symmetry, and identity of indiscernibles, but not the triangle inequality. Under Assumption 3.2 (`NonlinearAssum`) alone, $\mathcal{J}^k(u, \psi) = 0$ is equivalent to $\Phi^k(u)u = \Phi^k(\psi)\psi$ (`Papers.arxiv_2102_04746.errorSemiMetric_eq_zero_iff_phi_eq`); for instance, if $\Phi^k = 0$ then $\mathcal{J}^k$ vanishes identically. Obtaining identity of indiscernibles ($\mathcal{J}^k(u, \psi) = 0 \iff u = \psi$) for $\mathcal{J}^k$ alone therefore requires an additional injectivity or strict-monotonicity hypothesis on $u \mapsto \Phi^k(u)u$. By contrast, the combined error $(\vertiii{u - \psi}_k^2 + \mathcal{J}^k(u, \psi))^{1/2}$ appearing in Lemma 3.5 satisfies identity of indiscernibles unconditionally under Assumption 3.2.
- **Formalization**: `Papers/arxiv_2102_04746/SemiMetric.lean` proves non-negativity (`errorSemiMetric_nonneg`), symmetry (`errorSemiMetric_comm`), triangle-inequality violation on $\Omega = (0, 1)^3$ (`exists_errorSemiMetric_triangle_violation_unitCube3D`), the zero-locus characterization (`errorSemiMetric_eq_zero_iff_phi_eq`), identity of indiscernibles for $\mathcal{J}^k$ under injectivity or strict monotonicity (`errorSemiMetric_eq_zero_iff_of_injective`, `errorSemiMetric_eq_zero_iff_of_strictMono`), and unconditional identity of indiscernibles for the combined error (`sqrt_energyNorm_sq_add_errorSemiMetric_eq_zero_iff`).
