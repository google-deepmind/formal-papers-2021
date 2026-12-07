# Error Estimation for the Time to a Threshold Value in Evolutionary PDEs (`arXiv:2111.09834v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jehanzeb H. Chaudhry, Donald Estep, Trevor Giannini, Zachary Stevens, and Simon J. Tavener, *"Error estimation for the time to a threshold value in evolutionary partial differential equations"*, `arXiv:2111.09834v3` (2021; published in BIT Numerical Mathematics, 2023).

## Formalization Notes

Source: `PDE_NSQOI_BIT.tex` (`arXiv:2111.09834v3`; published as J. H. Chaudhry, D. Estep, T. Giannini, Z. Stevens, and S. J. Tavener, *Error estimation for the time to a threshold value in evolutionary partial differential equations*, BIT Numerical Mathematics, 2023, DOI `10.1007/s10543-023-00947-1`).

All formal counterexamples below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2111_09834/Errata.lean`](Papers/arxiv_2111_09834/Errata.lean).

---

### 1. Missing Transversality Hypothesis in the QoI Error Representations (Section 3.1, Theorem 3.1 and Corollary 1)

- **Location**: `PDE_NSQOI_BIT.tex`, lines 206–273 (Theorem 3.1, Eq. (15), Corollary 1, Eq. (21)).
- **Note**: Equations (15) and (21) divide by
  $$\mathcal{D}(U, t_c) - \bigl(w(\cdot), \mathcal{R}_2(u, U, \cdot, t_c)\bigr) = -\bigl(w(\cdot), u_t(\cdot, t_c)\bigr)$$
  without assuming the transversality condition $(w(\cdot), u_t(\cdot, t_c)) \neq 0$ (equivalently, $\mathcal{D}(U, t_c) - (w(\cdot), \mathcal{R}_2(u, U, \cdot, t_c)) \neq 0$). If the functional $G(u; t)$ has a stationary point at $t = t_c$, the denominator vanishes while the QoI error $e_Q = t_t - t_c$ can remain well-defined and nonzero.
- **Formal Counterexample**: `Papers.arxiv_2111_09834.exists_missing_transversality_counterexample` in [`Errata.lean`](Papers/arxiv_2111_09834/Errata.lean) constructs smooth trajectories $u(x,t) = (t-1)^2$ and $U(x,t) = t$ on $\Omega = (0, 1)$ with $L_1 = L_2 = 0$, $w \equiv 1$, and threshold $R = 1$ on $(0, 3]$, giving $t_t = 2$, $t_c = 1$, $e_Q = 1 \neq 0$, and $(w, u_t(\cdot, t_c)) = \mathcal{D}(U, t_c) = 0$.
- **Resolution in Formalization**: [`ErrorRepresentation.lean`](Papers/arxiv_2111_09834/ErrorRepresentation.lean) provides both the unconditional product identity `qoiError_mul_denom_eq` (requiring no transversality assumption) and the non-vanishing-denominator guarded division identities `qoiError_eq_err_rep` and `qoiError_eq_err_rep_linear`.

---

### 2. Omitted Time Derivative and Narrowed Test Space in the Weak Adjoint Form (Section 3.2, Remark 1, Eq. (29))

- **Location**: `PDE_NSQOI_BIT.tex`, lines 369–374 (Section 3.2, Remark 1, Eq. (29)).
- **Discrepancies**:
  1. **Omitted time derivative**: Eq. (29) (Remark 1 in Section 3.2) is written as
     $$-\bigl(\phi(\cdot, t), v(\cdot)\bigr) + \bigl(L_2 \phi(\cdot, t), L_1 v(\cdot)\bigr) = \bigl(\phi(\cdot, t), A_{u,U} v(\cdot)\bigr)$$
     with $\phi(\cdot, t)$ in place of $\phi_t(\cdot, t)$ on the left-hand side (compare Eq. (23), line 290, which has $-\phi_t + L^* \phi = A_{u,U}^* \phi$). Without $-\phi_t$, the weak equation has no continuous solution satisfying $\phi(\cdot, \hat{t}) = \psi \neq 0$ even when $L_1 = L_2 = 0$ and $A_{u,U} = 0$.
  2. **Test function space**: Eq. (29) restricts the test function $v$ to $H_0^1(\Omega)$ rather than the trial/test space $W$ of Eq. (4). In Eq. (22), the weak adjoint equation is tested against $v = e(\cdot, t) = u(\cdot, t) - U(\cdot, t) \in W$. For the 1D linearized shallow water equations in Section 4.2 (weak form display, line 537), $W = H^1(0, D) \times H_0^1(0, D)$ imposes reflective/free boundary conditions on the surface elevation $\eta$, so $e_1(\cdot, t) \in H^1(0, D)$ need not vanish at $\partial\Omega$; integration by parts holds for all $v \in W$ because the adjoint $\phi$ satisfies $\phi|_{\partial\Omega} = 0$.
- **Formal Counterexamples**:
  - `Papers.arxiv_2111_09834.exists_missing_adjoint_time_deriv_counterexample` in [`Errata.lean`](Papers/arxiv_2111_09834/Errata.lean) proves that for $L_1 = L_2 = 0$, $f = 0$, and $\psi = \mathbf{1}_{(0,1)} \neq 0$, any continuous $\phi : [0, 1] \to L^2(0, 1)$ satisfying the literal equation without $\phi_t$ vanishes identically, contradicting $\phi(1) = \psi$.
  - `Papers.arxiv_2111_09834.exists_swe_error_outside_h01_witness` in [`Errata.lean`](Papers/arxiv_2111_09834/Errata.lean) exhibits an element $e = (e_1, e_2) \in H^1(0, 1) \times H_0^1(0, 1)$ with $e_1 \notin H_0^1(0, 1)$.
- **Resolution in Formalization**: `HasWeakAdjointForm` in [`AdjointErrorEstimate.lean`](Papers/arxiv_2111_09834/AdjointErrorEstimate.lean) restores $-(\iota(\phi_t(t)), \iota(v))$ and quantifies over all $v \in W$, enabling `hasWeakAdjointForm_of_hasStrongAdjointForm` and `standard_error_rep_of_weak_adjoint`.

---

### 3. Minor Typographical Notes (Section 3.3 and Section 5.6)

- **Evaluation time in Section 3.3 (line 400)**: The right-hand side of the second adjoint display writes `(L_2 w(\cdot), L_1 e(\cdot, t))` instead of `(L_2 w(\cdot), L_1 e(\cdot, t_c))`. `adjointEstimate_second` in [`AdjointErrorEstimate.lean`](Papers/arxiv_2111_09834/AdjointErrorEstimate.lean) uses `t_c`.
- **Piecewise intervals in Section 5.6 (`SWE_Reef`, lines 1044–1077)**:
  - In the bathymetry definition $B(x)$ (lines 1048–1050), the piecewise intervals are printed as `x \leq 25000`, `200000 < x < 250000`, and `x \geq 50000` (and the baseline `-4000` is omitted in the middle branch), whereas Figure 8(a) (`SWE_Reef_Bathymetry.png`) depicts $B(x) = -4000$ outside $(200000, 250000)$ and $B(x) = -4000 - \frac{50}{25000^2}(x - 200000)(x - 250000)$ on $(200000, 250000)$ (peaking at $-3950$ at $x = 225000$).
  - In $w_1(x)$ (line 1073), the support interval is printed as `10000 < x < 15000` alongside the factor `(x - 25000)^2`, whereas Figure 8(c) (`SWE_Reef_WeightFunction.png`) shows support $(10000, 25000)$, matching Section 5.5 (`SWE_Shelf`, line 963).
  - Both formulas in [`ManufacturedSolutions.lean`](Papers/arxiv_2111_09834/ManufacturedSolutions.lean) follow the continuous profiles depicted in Figures 8(a) and 8(c).

## Source & Attribution

- **Title**: *Error estimation for the time to a threshold value in evolutionary partial differential equations*
- **Author(s)**: Jehanzeb H. Chaudhry, Donald Estep, Trevor Giannini, Zachary Stevens, Simon J. Tavener
- **Copyright**: Copyright © 2021, 2023 Jehanzeb H. Chaudhry, Donald Estep, Trevor Giannini, Zachary Stevens, Simon J. Tavener (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09834 (`arXiv:2111.09834v3`); DOI: https://doi.org/10.1007/s10543-023-00947-1; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, error representations, adjoint representations, PDE model problems, manufactured solutions, benchmark configurations, and formalization notes counterexamples in `Papers/arxiv_2111_09834/` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Numerical floating-point tables (`Tables 1–5` in Section 5, reporting mesh-refinement convergence numbers produced by numerical finite element runs) are empirical simulation outputs and are outside the scope of formal proof.

## Formalized Content & Module Guide

- [`ThresholdQoI.lean`](Papers/arxiv_2111_09834/ThresholdQoI.lean) (Sections 1, 3):
  - Time-dependent linear spatial functional $G(u; t) = \int_\Omega w(x) \cdot u(x, t)\,dx$ (`linearQoI`), crossing set (`crossingSet`), first/multi-event threshold crossing time $H(u, \tau)$ (`thresholdTime`), QoI error $e_Q = t_t - t_c$ (`qoiError`), effectivity ratio $\rho_{\mathrm{eff}} = \nu / e_Q$ (`effectivityRatio`), intermediate-value existence, and multi-event crossing witness (`thresholdTime_multi_event_lp_witness`).
- [`VariationalFormulation.lean`](Papers/arxiv_2111_09834/VariationalFormulation.lean) (Sections 1, 2.1):
  - Spatial $L^2(\Omega)$ inner product (`spatialInner`), formal adjoints (`HasFormalAdjoint`, `operatorPMap`), operator splitting $L_2^* L_1 = L$ (`HasOperatorSplit`), weak semilinear evolutionary form (`HasWeakTimeEvoForm`), strong evolutionary PDE form (`HasStrongTimeEvoForm`), and weak-to-strong / strong-to-weak recovery (`eq_of_hasWeakTimeEvoForm_of_denseRange`, `hasStrongTimeEvoForm_of_hasWeakTimeEvoForm`, `hasWeakTimeEvoForm_of_hasStrongTimeEvoForm`).
- [`SpaceTimeGalerkin.lean`](Papers/arxiv_2111_09834/SpaceTimeGalerkin.lean) (Section 2.2):
  - Temporal slab Lagrange bases and spaces $W_n^{q_t, q_s}$ (`uniformSlabNodes`, `slabExpansion`, `slabSpace`, `spaceTimeTrialSpace`), polynomial degree monotonicity, right-derivative calculus on space-time slabs, and the continuous Galerkin method $\mathrm{cG}(q_t, q_s)$ (`HasCGForward`, `hasCGForward_iff_lagrange_basis`, `hasCGForward_of_hasWeakTimeEvoForm`).
- [`SpatialFESpace.lean`](Papers/arxiv_2111_09834/SpatialFESpace.lean) (Section 2.2):
  - Conforming 1D piecewise-polynomial finite element spaces $V^{q_s} \subset H^1(0, D)$ (`spatialFESpace`) and $V_0^{q_s} \subset H_0^1(0, D)$ (`spatialFEZeroSpace`), degree monotonicity, unique Sobolev lifting theorems (`existsUnique_mem_spatialFESpace_of_mem_spatialPiecewisePoly`, `existsUnique_mem_spatialFEZeroSpace_iff`), and strict degree-monotonicity witnesses.
- [`ErrorRepresentation.lean`](Papers/arxiv_2111_09834/ErrorRepresentation.lean) (Section 3.1):
  - Pointwise Fréchet reaction Jacobian $\nabla_u f$ (`reactionJacobian`), temporal Taylor remainder $\mathcal{R}_1$ (`temporalTaylorRem`, $\mathcal{O}((t_t - t_c)^2)$ in `isBigO_temporalTaylorRem`), reaction Taylor remainder $\mathcal{R}_2$ (`reactionTaylorRem`, $\mathcal{O}(\|u - U\|^2)$ in `isBigO_reactionTaylorRem_pointwise`), denominator $\mathcal{D}(U, t_c)$ (`errorRepDenom`), unconditional product identity (`qoiError_mul_denom_eq`), nonlinear QoI error representation (`qoiError_eq_err_rep`, Theorem 3.1), and linear specialization (`qoiError_eq_err_rep_linear`, Corollary 1).
- [`AdjointErrorEstimate.lean`](Papers/arxiv_2111_09834/AdjointErrorEstimate.lean) (Sections 3.2–3.3):
  - Secant linearization operator $A_{u,U}$ and its adjoint (`secantPointwiseOp`, `secantAdjointLp`, Eq. (27)), strong and weak adjoint PDE formulations (`HasStrongAdjointForm`, `HasWeakAdjointForm`, `hasWeakAdjointForm_of_hasStrongAdjointForm`), standard adjoint linear-functional error representation (`standard_error_rep_of_weak_adjoint`, `standard_error_rep`, `standard_error_rep_spaceTimeTrialSpace`, Theorem 3.2), the three adjoint initial conditions $\psi^{(1)}, \psi^{(2)}, \psi^{(3)}$ (`firstAdjointInit`, `secondAdjointInit`, `thirdAdjointInit`), computable QoI error estimator $\nu = \mathcal{E}_1 / \widehat{\mathcal{D}}$ (`computableQoIEstimate`, `computableQoIEstimate_eq_qoiError`, `qoiError_sub_computableQoIEstimate`), event-index mismatch witness for Remark 2 in Section 3.3 (`exists_event_index_mismatch_witness`), and joint nonlinear non-vacuity witness (`qoiError_and_standard_error_rep_nonlinear_witness`).
- [`GeneralHeat.lean`](Papers/arxiv_2111_09834/GeneralHeat.lean) (Section 4.1):
  - **General-Domain Heat Equation (Section 4.1)**: Dirichlet Sobolev space $H_0^1(\Omega)$ (`HeatSpaceOn`) on an arbitrary open domain $\Omega \subset \mathbb{R}^n$, weak gradient operators $L_1 = L_2 = \nabla$ (`heatGradLOn`), negative divergence `-div` (`heatNegDerivAdjointOn`), strong Dirichlet negative Laplacian $-\nabla^2 = -\operatorname{div}\circ\nabla$ (`heatLaplacianOn`), integration by parts (`heat_ibp_on`), symmetry and operator splitting (`hasFormalAdjoint_heatLaplacian_on`, `hasOperatorSplit_heat_on`), weak/strong equivalence, QoI error estimate (`heat_error_rep_on`, `heat_computable_estimate_on`), and adjoint initial conditions (`secondAdjointInit_heat_on`, `adjointEstimate_second_heat_on`).
- [`ModelProblems.lean`](Papers/arxiv_2111_09834/ModelProblems.lean) (Sections 4.1–4.2):
  - **1D Heat Equation Specialization (Section 4.1)**: Dirichlet Sobolev space $H_0^1(0, D)$ (`HeatSpace`), gradient operators $L_1 = L_2 = \nabla$ (`heatGradL`), strong negative Laplacian $-\nabla^2$ (`heatLaplacian`), integration by parts (`heat_ibp`), self-adjointness and operator splitting (`hasFormalAdjoint_heatLaplacian`, `hasOperatorSplit_heat`), weak/strong equivalence, heat QoI error estimate (`heat_error_rep`, `heat_computable_estimate`), and adjoint initial conditions (`secondAdjointInit_heat`).
  - **1D Linearized Shallow Water Equations (Section 4.2)**: Mixed Sobolev space $H^1(0, D) \times H_0^1(0, D)$ (`SWESpace`), flux matrix $A(x)$ (`sweFluxMatrix`), weak SWE formulation (`HasSWEWeakForm`), linearized SWE error representation (`swe_error_rep_linear`), formal adjoint integration by parts $( \phi, L v ) = ( -(A^\top \phi)_x, v )$ (`swe_adjoint_ibp`), and adjoint initial conditions (`sweAdjointInit1`, `sweAdjointInit2`).
- [`ManufacturedSolutions.lean`](Papers/arxiv_2111_09834/ManufacturedSolutions.lean) (Sections 5.1–5.6):
  - **1D Linear & Nonlinear Heat Equations (Sections 5.1–5.2)**: Verification of exact solution $u(x,t) = \cos(t)\sin(\pi x)$, forcing terms, exact crossing time $t_t = \arccos(0.94)$, adjoint initial conditions, reaction Jacobian $-2U$, and a full PDE-level Sobolev error-representation witness on $H_0^1(0, 1)$ (`linearHeat_sob_qoi_error_rep_witness`).
  - **1D Linearized SWE Manufactured Solution & Physical Benchmarks (Sections 5.3–5.6)**: Verification of the manufactured SWE solution $u(x,t) = (2 + \cos(t)\sin(\pi x), \cos(t)\sin(\pi x))^\top$, compactly supported $C^1$ weight function $w_2$, explicit pointwise and Sobolev-space adjoint initial condition derivations (`sweManuf_adj_inits`, `sweConstant_adj_inits`, `sweShelf_adj_inits`, `sweReef_adj_inits`), and the three physical bathymetry benchmarks (`SWE_Constant`, `SWE_Shelf`, and `SWE_Reef`) with positivity of mean depth $\bar{h}(x) > 0$, $C^1$ smoothness, and boundary vanishing.
- [`Errata.lean`](Papers/arxiv_2111_09834/Errata.lean):
  - Compiling counterexamples on canonical `Lp` and `W1p` carriers for the statement discrepancies documented in `## Formalization Notes`.
