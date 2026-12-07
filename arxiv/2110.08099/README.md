# Mean-field limit for particle systems with topological interactions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dario Benedetto, Emanuele Caglioti, and Stefano Rossi**, *"Mean-field limit for particle systems with topological interactions"*, `arXiv:2110.08099v2` (2021-11-30), in namespace `Papers.arxiv_2110_08099` (umbrella module `Papers/arxiv_2110_08099.lean`).

## Formalization Notes

This document records a statement discrepancy identified while formalizing **Dario Benedetto, Emanuele Caglioti, and Stefano Rossi**, *"Mean-field limit for particle systems with topological interactions"*, `arXiv:2110.08099v2` (2021-11-30), https://arxiv.org/abs/2110.08099, together with its counterexample and sharp resolution proved under standard Lean axioms in `Papers/arxiv_2110_08099/`.

### 1. Dimension $d = 1$ Codimension Discrepancy in Lemma 3.2 (``, `main.tex:868-874`)

### Compiled Source Statement

In Definition 3.1 (`main.tex:806-828`), the iso-rank locus $\mathcal{S} \subset \mathbb{R}^{Nd} \times \mathbb{R}^{Nd}$ consists of configurations $(X, V)$ for which $|x_i - x_k| = |x_j - x_k|$ for some pairwise distinct indices $i, j, k$, and its regular subset $\mathcal{S}_r$ requires that whenever $|x_i - x_k| = |x_j - x_k|$, the three positions $x_i, x_j, x_k$ are pairwise distinct ($x_i \ne x_j$, $x_i \ne x_k$, $x_j \ne x_k$) and $(v_i - v_k) \cdot \hat{n}_{ik} \ne (v_j - v_k) \cdot \hat{n}_{jk}$.

Lemma 3.2 (``, `main.tex:868-874`) then states for general $d \ge 1$:

> *"The subset of initial data $(X, V) \in \mathcal{R}$ such that the trajectory, at a first time in the future or in the past, intersects $\mathcal{S} \setminus \mathcal{S}_r$, has Lebesgue measure zero. Namely, $\mathcal{S} \setminus \mathcal{S}_r$ has dimension $2Nd - 2$."*

### One-Dimensional Counterexample

In spatial dimension $d \ge 2$, a pairwise coincidence $x_i = x_j$ imposes $d \ge 2$ scalar equations, so $\{x_i = x_j\}$ has dimension $2Nd - d \le 2Nd - 2$. In spatial dimension $d = 1$ (with $N \ge 3$), however, $\{x_i = x_j\}$ is a hyperplane of dimension $2N - 1 = 2Nd - 1$ (codimension $1$). Whenever agents $i$ and $j$ pass through the same point on $\mathbb{R}$ ($x_i(t_*) = x_j(t_*) \ne x_k(t_*)$) with distinct velocities $v_i(t_*) \ne v_j(t_*)$, we automatically have $|x_i(t_*) - x_k(t_*)| = |x_j(t_*) - x_k(t_*)|$ while $x_i(t_*) = x_j(t_*)$ violates the requirement that $x_i, x_j, x_k$ be pairwise distinct, placing $(X(t_*), V(t_*))$ in $\mathcal{S} \setminus \mathcal{S}_r$. Because $v_i(t_*) \ne v_j(t_*)$, the particle flow crosses this hyperplane transversely, so a nonempty open subset of initial data in $\mathcal{R}$ of strictly positive $6$-dimensional Lebesgue measure hits $\mathcal{S} \setminus \mathcal{S}_r$ at a first time $t_* > 0$.

This counterexample is proved under standard Lean axioms in `Papers/arxiv_2110_08099/AgentCounterexample.lean`:

- `Papers.arxiv_2110_08099.standingKernelAssumptions_erratumKernel` (`MeanFieldWellPosedness.lean`): verifies that $K(z) = 2 - z / 10$ (`erratumKernel`) satisfies all standing kernel assumptions (`StandingKernelAssumptions`).
- `Papers.arxiv_2110_08099.exists_open_box_pos_volume_hitting_isoRank_singular_dim_one` (`AgentCounterexample.lean`): exhibits an explicit nonempty open $6$-dimensional box `erratumInitialBox` $\subset \mathcal{R}$ of strictly positive Lebesgue measure (`volume_erratumInitialBox_pos`) for $d = 1, N = 3$ such that every initial state $(X_0, V_0) \in \text{erratumInitialBox}$ evolves smoothly inside $\mathcal{R}$ on $[0, t_*)$ and hits $X_0(t_*) = X_1(t_*) \ne X_2(t_*)$ (hence $\mathcal{S} \setminus \mathcal{S}_r$) at a first positive time $t_* > 0$.

### Resolution in Lean

Note that at a two-particle crossing $x_i = x_j \ne x_k$ with $v_i \ne v_j$, the unit direction vectors $\hat{n}_{ik} = (x_i - x_k)/|x_i - x_k|$ and $\hat{n}_{jk} = (x_j - x_k)/|x_j - x_k|$ remain well-defined and equal, and $(v_i - v_k) \cdot \hat{n}_{ik} \ne (v_j - v_k) \cdot \hat{n}_{jk}$ holds generically (failing only on the codimension-$2$ subspace $\{x_i = x_j,\; v_i = v_j\}$ in $d = 1$). Both the literal $d \ge 2$ statements and the sharp all-dimension extension are formalized:

1. **All dimensions $d \ge 1$ via $\mathcal{S}_r^*$ (`isIsoRankRegularStateExt`)**:
   `Papers.arxiv_2110_08099.isIsoRankRegularStateExt` (`ThreeAgentDiscontinuity.lean`) requires $x_i \ne x_k$, $x_j \ne x_k$, and $(v_i - v_k) \cdot \hat{n}_{ik} \ne (v_j - v_k) \cdot \hat{n}_{jk}$ whenever $|x_i - x_k| = |x_j - x_k|$. Under this definition, $\dim_{\mathcal{H}}(\mathcal{S} \setminus \mathcal{S}_r^*) \le 2Nd - 2$ for every $d \ge 1$ (`dimH_isoRankSingularExt_le`), both the first-hitting and multi-crossing reaching sets of $\mathcal{S} \setminus \mathcal{S}_r^*$ have Lebesgue measure zero for every $d \ge 1$ (`volume_firstHitting_isoRankSingularExt_eq_zero`, `volume_reachesIsoRankSingularExt_eq_zero`), Lemma 3.3 holds (`volume_infiniteCrossings_eq_zero`, `volume_infiniteLiteralCrossings_eq_zero`), and Theorem 3.1 holds in every dimension $d \ge 1$ (`exists_ae_global_agentTrajectory`), powering Theorem 5.1 (`meanFieldLimit_wasserstein_le`) for all $d \ge 1$.
2. **Dimensions $d \ge 2$ with literal $\mathcal{S}_r$ (`isIsoRankRegularState`)**:
   When $2 \le d$, $\dim_{\mathcal{H}}(\mathcal{S} \setminus \mathcal{S}_r) \le 2Nd - 2$ (`dimH_isoRankSingular_le_of_two_le_dim`), the literal first-hitting and multi-crossing reaching sets of $\mathcal{S} \setminus \mathcal{S}_r$ have Lebesgue measure zero (`volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim`, `volume_reachesIsoRankSingular_eq_zero_of_two_le_dim`), and the almost-everywhere global solution of Theorem 3.1 stays in literal $\mathcal{R} \cup \mathcal{S}_r$ without pairwise collisions (`exists_ae_global_agentTrajectory_of_two_le_dim`).

## Source & Attribution

- **Title**: *Mean-field limit for particle systems with topological interactions*
- **Author(s)**: Dario Benedetto, Emanuele Caglioti, Stefano Rossi
- **Copyright**: Copyright © 2021 Dario Benedetto, Emanuele Caglioti, Stefano Rossi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08099 (`arXiv:2110.08099v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, remarks, and appendix results compiled from `main.tex` (`arXiv:2110.08099v2`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across 26 modules in `Papers/arxiv_2110_08099/`.

In Section 3 (`main.tex:868-874`, Lemma 3.2), the literal iso-rank regular set $\mathcal{S}_r$ requires $x_i \ne x_j$ in addition to $x_i \ne x_k$ and $x_j \ne x_k$; in dimension $d = 1$, two-agent spatial crossings $x_i = x_j \ne x_k$ have codimension $1$ inside phase space and are reached by open sets of positive Lebesgue measure (`exists_open_box_pos_volume_hitting_isoRank_singular_dim_one`). Both the literal $d \ge 2$ statements on $\mathcal{S}_r$ (`volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim`, `volume_reachesIsoRankSingular_eq_zero_of_two_le_dim`, `exists_ae_global_agentTrajectory_of_two_le_dim`) and the sharp all-dimension formulation on $\mathcal{S}_r^*$ (`isIsoRankRegularStateExt`, `volume_firstHitting_isoRankSingularExt_eq_zero`, `volume_reachesIsoRankSingularExt_eq_zero`, `exists_ae_global_agentTrajectory`) are proved; see `## Formalization Notes` above for details.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Model.lean` | Section 1 topological Cucker–Smale model, `rankMass`, `topCommWeight`, `topCuckerSmaleField`, `IsWeakTopCuckerSmaleSol`, `HasBoundedDensity`, `StandingKernelAssumptions` |
| `Discrepancy.lean` | Section 2 spherical discrepancy `discrepancyDist` ($\mathscr{D}$), Proposition 2.1 (`abs_rankMass_sub_rankMass_le_discrepancyDist`), semimetric properties (`discrepancyDist_triangle`), Lemma 2.1 (`discrepancyDist_eq_iSup_radial`) |
| `WassersteinDiscrepancyAppendix.lean` | Appendix Besicovitch covering proof of $\mathscr{W}_1$-continuity with respect to $\mathscr{D}$ (`wassersteinEDist_toReal_le_of_discrepancyDist_lt`, `tendsto_wassersteinSpace_of_tendsto_discrepancyDist`) |
| `DiscrepancyRegularization.lean` | Section 2 Dirac separation remarks (`discrepancyDist_dirac_ne`, `inv_natCast_le_discrepancyDist_empirical_of_null`) and Lemma 2.2 (`lemma_phipm_part1`, `lemma_phipm_part2`, `lemma_phipm_part3`) |
| `DiscrepancyWasserstein.lean` | Section 2 Proposition 2.2 (`discrepancyDist_le_const_mul_sqrt_wasserstein`) and Proposition 2.3 (`discrepancyDist_empirical_le`) |
| `ThreeAgentDiscontinuity.lean` | Section 3 three-agent weak-continuity counterexample (`not_exists_tendsto_threeAgentEmpirical_nhdsNE_zero`) and Definition 3.1 (`isRegularAgentState`, `isIsoRankState`, `isIsoRankRegularState`, `isIsoRankRegularStateExt`) |
| `AgentCounterexample.lean` | Section 3 $d = 1$, $N = 3$ positive-measure open-box counterexample to literal Lemma 3.2 (`exists_open_box_pos_volume_hitting_isoRank_singular_dim_one`) |
| `FlowJacobianTools.lean` | Matrix exponential trace-determinant formula, saltation Jacobian across switching hypersurfaces (`abs_det_fderiv_switchedExp_eq`), and codimension-two Haar nullity tools |
| `AgentDynamics.lean` | Section 3 resolved rank-based ODE trajectories (`IsAgentTrajectory`) and a priori position/velocity/Lipschitz bounds |
| `AgentLocalFlow.lean` | Openness of $\mathcal{R}$ and $\mathcal{R} \cup \mathcal{S}_r^*$, local existence and uniqueness (`exists_unique_local_agentTrajectory`), and smooth flow on $\mathcal{R}$ |
| `AgentJacobianAndLipschitz.lean` | Section 3 Jacobian ODE (`gammaN`, `exists_localFlow_jacobian_ode_of_isRegularAgentState`), global interval uniqueness (`agentTrajectory_unique_on_Ioo`), gluing, and endpoint continuation |
| `AgentLocalLipschitz.lean` | Section 3 Lemma 3.1 joint $(t, (X, V))$ local Lipschitz flow (`exists_localFlow_lipschitzOnWith`) |
| `AgentSingularNullity.lean` | Hausdorff dimension bounds (`dimH_isoRankSingularExt_le`, `dimH_isoRankSingular_le_of_two_le_dim`) and first-hitting Lemma 3.2 (`volume_firstHitting_isoRankSingularExt_eq_zero`, `volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim`) |
| `AgentDoubleIsoRank.lean` | Double iso-rank locus `isDoubleIsoRankState`, locally Lipschitz space-time pullback nullity, and single-hypersurface local representation |
| `AgentBadSetVolume.lean` | Quantitative metric-neighborhood volume bounds around $(\mathcal{S} \setminus \mathcal{S}_r^*) \cap \overline{B}(0, R_{\max})$ and pairwise collisions for $d \ge 2$ |
| `AgentFlowSemigroup.lean` | Fixed-time multi-crossing flow `agentFlowMap`, open domain `agentFlowDomain`, semigroup law, time-reversal injectivity, and crossing finiteness on compact intervals |
| `AgentMultiCrossingFlow.lean` | Multi-crossing Fréchet Jacobian determinant $|\det D\Phi_\tau| = \exp(-d N \gamma_N \tau)$ and Haar pullback inequality (`volume_agentFlowDomain_inter_preimage_le`) |
| `AgentGlobalWellPosedness.lean` | Multi-crossing Lemma 3.2, Lemma 3.3 (`volume_infiniteCrossings_eq_zero`, `volume_infiniteLiteralCrossings_eq_zero`), and Theorem 3.1 (`exists_ae_global_agentTrajectory`, `exists_ae_global_agentTrajectory_of_two_le_dim`, `exists_global_agentTrajectory_witness`) |
| `DensityPreservation.lean` | Lie–Trotter shear-damping splitting and phase-space $L^\infty$ density bound $M_0 e^{d \gamma t}$ (`hasBoundedDensity_map_shearDampedFlow`) |
| `MeanFieldPDE.lean` | Section 4 Lemma 4.1 (`abs_rankMass_radius_sub_le`, `abs_rankMass_center_sub_le`), Lemma 4.2 (`lipschitzOnWith_topCuckerSmaleField_closedBall`, `continuousOn_topCuckerSmaleField`), and characteristic flow (`exists_unique_topFlowSolution`) |
| `MeanFieldSupport.lean` | Section 4 a priori support and $L^\infty$ density bounds for weak solutions (`support_and_density_of_isWeakTopCuckerSmaleSol`) |
| `MeanFieldExistence.lean` | Section 4 Picard iteration and existence of bounded compactly supported weak solutions (`exists_weakTopCuckerSmaleSol`) |
| `MeanFieldWellPosedness.lean` | Section 4 Theorem 4.1 (`exists_unique_weakTopCuckerSmaleSol`) and non-vacuity witnesses (`standingKernelAssumptions_erratumKernel`, `exists_weakTopCuckerSmaleSol_witness`) |
| `IntermediateSystem.lean` | Section 5 intermediate particle system driven by the PDE spatial marginal (`IsIntermediateAgentSol`, `exists_unique_intermediateAgentSol`) |
| `IntermediateWasserstein.lean` | Section 5 Proposition 5.1(i) quantitative $\mathscr{W}_1$ stability between intermediate empirical measure and PDE solution (`wasserstein_intermediate_le`) |
| `MeanFieldLimit.lean` | Section 5 Proposition 5.1(ii) (`intermediateAgentDist_le`), Theorem 5.1 (`meanFieldLimit_wasserstein_le`), and weak convergence (`tendsto_empirical_weakTopCuckerSmaleSol`) |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1, eqs. ``–``: `M[\rho]`, $K$, topological Cucker–Smale PDE & standing kernel assumptions (`main.tex:281-384`) | `spatialMarginal`, `rankMass`, `topCommWeight`, `topCuckerSmaleField`, `IsWeakTopCuckerSmaleSol`, `HasBoundedDensity`, `StandingKernelAssumptions` | `Model.lean` |
| Section 2, spherical discrepancy $\mathscr{D}(\rho_1, \rho_2)$ & semimetric properties (`main.tex:456-458`) | `discrepancyDist`, `discrepancyDist_self`, `discrepancyDist_comm`, `discrepancyDist_triangle` | `Discrepancy.lean` |
| Proposition 2.1 (``, `main.tex:477-482`): Lipschitzianity of $M$ w.r.t. $\mathscr{D}$ | `abs_rankMass_sub_rankMass_le_discrepancyDist` | `Discrepancy.lean` |
| Section 2 remarks: Dirac separation $\mathscr{D}(\delta_{x_1}, \delta_{x_2}) = 1$ and $\mathscr{D}(\mu^N, \rho) \ge 1/N$ (`main.tex:535-545`, `695-697`) | `discrepancyDist_dirac_ne`, `wassersteinEDist_toReal_dirac`, `inv_natCast_le_discrepancyDist_empirical_of_null` | `DiscrepancyRegularization.lean` |
| Lemma 2.1 (``, ``, `main.tex:486-505`) | `IsRadialTestFun`, `radialTV`, `radialDiscrepancy_eq_iSup`, `discrepancyDist_eq_iSup_radial` | `Discrepancy.lean` |
| Lemma 2.2 (``, ``, ``, `main.tex:564-629`) | `phiTilde`, `phiPos`, `phiNeg`, `phiEps`, `psiEps`, `lemma_phipm_part1`, `lemma_phipm_part2`, `lemma_phipm_part3` | `DiscrepancyRegularization.lean` |
| Proposition 2.2 (``, `main.tex:657-664`) | `discrepancyDist_le_const_mul_sqrt_wasserstein` | `DiscrepancyWasserstein.lean` |
| Proposition 2.3 (``, `main.tex:703-712`) | `discrepancyDist_empirical_le` | `DiscrepancyWasserstein.lean` |
| Section 3 example (``, `main.tex:735-797`): 3-agent discontinuity of the empirical PDE map | `threeAgentPos`, `threeAgentVel`, `threeAgentEmpirical`, `isWeakTopCuckerSmaleSol_threeAgentEmpirical`, `threeAgentEmpirical_integral_limits_ne`, `not_exists_tendsto_threeAgentEmpirical_nhdsNE_zero` | `ThreeAgentDiscontinuity.lean` |
| Definition 3.1 (`main.tex:806-828`): $\mathcal{R}$, $\mathcal{S}$, $\mathcal{S}_r$, and $d = 1$ extension $\mathcal{S}_r^*$ | `isRegularAgentState`, `isIsoRankState`, `isIsoRankRegularState`, `isIsoRankRegularStateExt` | `ThreeAgentDiscontinuity.lean` |
| Lemma 3.1 (``, `main.tex:844-851`) | `exists_unique_local_agentTrajectory`, `exists_localFlow_lipschitzOnWith` | `AgentLocalFlow.lean`, `AgentLocalLipschitz.lean` |
| Section 3, eq. `` (`main.tex:859-866`): Jacobian ODE $\dot{J} = -d N \gamma_N J$ | `gammaN`, `exists_localFlow_jacobian_ode_of_isRegularAgentState`, `volume_agentFlowDomain_inter_preimage_le` | `AgentJacobianAndLipschitz.lean`, `AgentMultiCrossingFlow.lean` |
| Lemma 3.2 (``, `main.tex:868-874`) | `exists_open_box_pos_volume_hitting_isoRank_singular_dim_one` ($d = 1$ counterexample to literal $\mathcal{S}_r$); `dimH_isoRankSingularExt_le`, `volume_firstHitting_isoRankSingularExt_eq_zero`, `volume_reachesIsoRankSingularExt_eq_zero` (all $d \ge 1$); `dimH_isoRankSingular_le_of_two_le_dim`, `volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim`, `volume_reachesIsoRankSingular_eq_zero_of_two_le_dim` ($d \ge 2$) | `AgentCounterexample.lean`, `AgentSingularNullity.lean`, `AgentGlobalWellPosedness.lean` |
| Lemma 3.3 (``, `main.tex:883-888`) | `hasInfiniteCrossingsInFiniteTime`, `volume_infiniteCrossings_eq_zero`, `volume_infiniteLiteralCrossings_eq_zero` | `AgentGlobalWellPosedness.lean` |
| Theorem 3.1 (``, `main.tex:913-928`) | `exists_ae_global_agentTrajectory`, `exists_ae_global_agentTrajectory_of_two_le_dim`, `exists_global_agentTrajectory_witness` | `AgentGlobalWellPosedness.lean` |
| Lemma 4.1 (``, `main.tex:949-966`) | `abs_rankMass_radius_sub_le`, `abs_rankMass_center_sub_le` | `MeanFieldPDE.lean` |
| Lemma 4.2 (``, ``, `main.tex:994-1007`) | `lipschitzOnWith_topAvgVelocityField_closedBall`, `lipschitzOnWith_topCuckerSmaleField_closedBall`, `continuousOn_topCuckerSmaleField`, `exists_unique_topFlowSolution` | `MeanFieldPDE.lean` |
| Section 4, eq. `` (`main.tex:1049-1051`): support & $L^\infty$ density bounds | `hasBoundedDensity_map_shearDampedFlow`, `support_and_density_of_isWeakTopCuckerSmaleSol` | `DensityPreservation.lean`, `MeanFieldSupport.lean` |
| Theorem 4.1 (``, `main.tex:1039-1052`) | `exists_weakTopCuckerSmaleSol`, `exists_unique_weakTopCuckerSmaleSol`, `exists_weakTopCuckerSmaleSol_witness` | `MeanFieldExistence.lean`, `MeanFieldWellPosedness.lean` |
| Section 5, eq. `` (`main.tex:1117-1130`): intermediate ODE | `IsIntermediateAgentSol`, `norm_intermediateAgentSol_le`, `exists_unique_intermediateAgentSol` | `IntermediateSystem.lean` |
| Proposition 5.1 (``, ``, ``, `main.tex:1132-1154`) | `wasserstein_intermediate_le` (part i), `intermediateAgentDist_le` (part ii) | `IntermediateWasserstein.lean`, `MeanFieldLimit.lean` |
| Theorem 5.1 (``, `main.tex:1219-1234`) | `meanFieldLimit_wasserstein_le`, `tendsto_empirical_weakTopCuckerSmaleSol` | `MeanFieldLimit.lean` |
| Appendix: Continuity of $\mathscr{W}_1$ w.r.t. $\mathscr{D}$ (`main.tex:546-552`, `1243-1285`) | `wassersteinEDist_toReal_le_of_discrepancyDist_lt`, `tendsto_wassersteinEDist_toReal_of_tendsto_discrepancyDist`, `tendsto_wassersteinSpace_of_tendsto_discrepancyDist`, `tendsto_probabilityMeasure_of_tendsto_discrepancyDist` | `WassersteinDiscrepancyAppendix.lean` |
