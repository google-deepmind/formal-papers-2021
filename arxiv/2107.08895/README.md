# Optimal Design of Responsive Structures (`arXiv:2107.08895v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuous variational framework, sensitivity analysis, actuator
objective equivalences, and void-inclusive topology optimization results from *Optimal Design of
Responsive Structures* (`arXiv:2107.08895v1`).

## Formalization Notes

All entries below apply to the compiled source `responsive.tex`
(`arXiv:2107.08895v1`). Each discrepancy is verified by an explicit counterexample on genuine
canonical carriers satisfying the paper's standing assumptions in [`Errata.lean`](Papers/arxiv_2107_08895/Errata.lean), paired
with an amended formulation proved under standard Lean axioms.

---

### 1. Ellipticity Remark Stated on the Affine Space $\mathcal{U}$ (`Remark ellipticity_remark`)

- **Source location (`arXiv:2107.08895v1`)**: `responsive.tex:254–259` (Section 3.3, Remark
  `ellipticity_remark`).
- **Note**: The remark asserts that for every $\phi$ and every displacement $u \in \mathcal{U}
  = u_0 + \mathcal{U}_0$ (with $u = u_0$ on $\partial_u\Omega$),
  $$\int_\Omega \frac{1}{2}\Big[(1 - (F*\phi)^p)\,\mathbb{C}_s\varepsilon(u)\cdot\varepsilon(u) +
  (F*\phi)^p\,\mathbb{C}_r(S)\varepsilon(u)\cdot\varepsilon(u)\Big]\,dx \ge m\,\|u\|_{W^{1,2}(\Omega)}^2$$
  for a constant $m > 0$ depending only on $\Omega$ and $S$. Whenever the prescribed Dirichlet data
  $u_0$ is a nonzero rigid-body displacement (e.g., a nonzero constant translation), taking
  $u = u_0 \in \mathcal{U}$ makes $\varepsilon(u) = 0$ identically, so the elastic energy integral is
  $0$ while $\|u\|_{W^{1,2}(\Omega)} > 0$.
- **Lean counterexample ([`Errata.lean`](Papers/arxiv_2107_08895/Errata.lean))**:
  - `erratum1RigidTranslation`: nonzero constant translation $(1, 0)$ in $H^1(B(0, 1); \mathbb{R}^2)$
    with `erratum1RigidTranslation_ne_zero`.
  - `ellipticity_remark_counterexample` and `not_ellipticity_remark_on_affine_U`: taking $u = u_0 =
    \mathrm{erratum1RigidTranslation} \in \mathcal{U}$ and $\phi = 0$ yields zero elastic quadratic
    form and refutes any positive coercivity constant $m > 0$ on $\mathcal{U}$.
- **Repair ([`Equilibrium.lean`](Papers/arxiv_2107_08895/Equilibrium.lean), [`Existence.lean`](Papers/arxiv_2107_08895/Existence.lean))**: Coercivity
  holds on the homogeneous clamped subspace $\mathcal{U}_0 = \{v \in W^{1,2}(\Omega): v = 0 \text{ on }
  \partial_u\Omega\}$ (`regEllipticity_testSpace`), which suffices for `Lemma lem:00` and
  `norm_weightedEquilibrium_le` by applying coercivity to the shifted field $u - u_0 \in
  \mathcal{U}_0$.

---

### 2. Trailing `- 1` Sign Typo in Appendix A Spring-Force Identities

- **Source location (`arXiv:2107.08895v1`)**: `responsive.tex:847–853` (Appendix A, eqs. `(91)`
  and `(92)`).
- **Note**: Starting from $-\frac{f_0}{\kappa} = v(x_0)\cdot \hat{n} + f_0\,
  u_{S=0,\hat{n}}(x_0)\cdot\hat{n}$, the printed algebraic rearrangement writes
  $$f_0 = \frac{-\kappa v(x_0)\cdot\hat{n}}{\kappa u_{S=0,\hat{n}}(x_0)\cdot\hat{n} + 1}
  = \frac{-\kappa v(x_0)\cdot\hat{n} - \kappa u_{S=0,\hat{n}}(x_0)\cdot\hat{n} - 1}{\kappa
  u_{S=0,\hat{n}}(x_0)\cdot\hat{n} + 1} - 1$$
  and similarly $\frac{-\kappa u_{S=1,\hat{n}}(x_0)\cdot\hat{n} - 1}{\kappa u_{S=0,\hat{n}}(x_0)\cdot
  \hat{n} + 1} - 1$ in the next equation. Completing the quotient adds `+ 1` rather than `- 1`, since
  $\frac{-\kappa u_{S=1,\hat{n}}(x_0)\cdot\hat{n} - 1}{\kappa u_{S=0,\hat{n}}(x_0)\cdot\hat{n} + 1}
  + 1 = 1 - \frac{\kappa\mathcal{C}_{\hat{n}}(\Phi,1)+1}{\kappa\mathcal{C}_{\hat{n}}(\Phi,0)+1}$.
  The printed `- 1` expression differs from the true spring force $f_0$ by $2$.
- **Lean counterexample ([`Errata.lean`](Papers/arxiv_2107_08895/Errata.lean))**:
  - `appendixA_printed_formula_false`: for $\varepsilon^* = 0$, $\phi = 0$, $\kappa = 1$, and
    `sampleTraction`, the unique equilibrium spring force is $f_0 = 0 = 1 -
    \mathrm{workpieceObjective}\,1\,C_0\,C_0$, whereas the printed `- 1` expression evaluates to
    $-2$.
  - `appendixA_printed_formula_false_active`: verifies the same discrepancy with nonzero
    spontaneous strain `sampleEpsStar` and $\phi = 1$.
- **Repair ([`Objectives.lean`](Papers/arxiv_2107_08895/Objectives.lean))**:
  `springForce_eq_repaired_workpiece`, `isSpringEquilibrium_iff`, and
  `isMaxOn_regSpringForce_iff_isMinOn_regWorkpieceObjective` establish the exact `+ 1` duality
  between maximizing spring force and minimizing the workpiece objective `eq:workpiece_gen`.

---

### 3. Coercivity & Equilibrium Well-Posedness of $\mathcal{E}_v$ Without a Filter Lower Bound

- **Source location (`arXiv:2107.08895v1`)**: `responsive.tex:697–713` (Section 6, eqs.
  `eq:voidenergy` `(78)` and `(80)` with accompanying text).
- **Note**: Section 6 imposes $\rho \in [\rho_{\min}, 1]$ with $\rho_{\min} > 0$ and keeps
  the unrenormalized domain-restricted convolution $(F*\rho)(x) = \int_\Omega F(x-y)\rho(y)\,dy$
  under the Section 3.3 hypotheses in eq. `(12)` (`responsive.tex:212–219`, namely
  $F \in W^{1,2}(\mathbb{R}^n)$, $\mathrm{Supp}(F)\subset B_{R_f}$, $F \ge 0$,
  $\int_{B_{R_f}} F\,dx = 1$), noting that $\rho_{\min} > 0$ maintains coercivity of
  $\mathcal{E}_v$ and uniqueness of the minimizer $u$ in eq. `(80)`.
  However, eq. `(12)` does not require $\mathrm{Supp}(F)$ to overlap $\Omega - \Omega$ or bound
  $(F * 1)(x)$ away from zero on $\Omega$. Whenever $\mathrm{Supp}(F) \cap (\Omega - \Omega) =
  \emptyset$, $(F * \rho)(x) = 0$ identically on $\Omega$ even for $\rho = \rho_{\min} > 0$, so
  the quadratic elastic energy vanishes on all of $\mathcal{U}_0$, failing coercivity, minimizer
  uniqueness (when $f = 0$), and minimizer existence (when $f|_{\mathcal{U}_0} \neq 0$).
- **Lean counterexample ([`Errata.lean`](Papers/arxiv_2107_08895/Errata.lean))**:
  - `shiftedFilterKernel`: a smooth $W^{1,2}(\mathbb{R}^2)$ filter kernel supported in
    $B(3e_1, 1) \subset B(0, 5)$ with $F \ge 0$ and $\int F = 1$, together with
    `filterConv_shiftedFilterKernel_eq_zero` and `voidWeight_shiftedFilterKernel_eq_zero` on
    $\Omega = B(0, 1)$.
  - `voidEnergy_not_coercive_without_filter_lowerBound`, `voidEnergy_minimizer_not_unique`, and
    `not_exists_isMinOn_voidEnergy_shiftedFilter` exhibit zero coercivity, multiple equilibrium
    minimizers at $f = 0$, and non-existence of minimizers for eq. `(80)` at `f = sampleTraction`.
- **Repair ([`Voids.lean`](Papers/arxiv_2107_08895/Voids.lean), [`Witnesses.lean`](Papers/arxiv_2107_08895/Witnesses.lean))**: Adding a uniform
  positive lower bound hypothesis `0 < cF` with `∀ x ∈ Ω, cF ≤ (F * 1)(x)` (verified for centered
  cutoff kernels in `sampleFilterKernel_conv_one_ge`) restores coercivity `(cF * ρ_min)^p`, unique
  `voidEquilibrium`, and the quantitative $O((c_F \rho_{\min})^{-p})$ stability bound
  `norm_voidEquilibrium_le`. Equivalently, boundary renormalization (`renormVoidWeight_bounds`)
  provides the filter-independent lower bound `ρ_min^p` wherever `0 < (F * 1)(x)`.

---

### 4. Weak Sequential Closedness for the Joint Set `eq:RfDf`

- **Source location (`arXiv:2107.08895v1`)**: `responsive.tex:718–738` (Section 6, `eq:RfDf` and
  proof of `Theorem thm:ext_void`).
- **Note**: Equation `eq:RfDf` constrains the joint design pair $(\phi, \rho)$ by
  $$\mathcal{D}_f = \left\{\phi : \phi \in [0, 1] \text{ a.e. in } \Omega,\; \int_\Omega \rho\phi\,dx
  \le \bar{V}_r\right\}, \qquad \mathcal{R}_f = \left\{\rho : \rho \in [\rho_{\min}, 1] \text{ a.e.
  in } \Omega,\; \int_\Omega \rho\,dx \le \bar{V}_0\right\},$$
  and the proof of `Theorem thm:ext_void` invokes the weak-compactness step from `Theorem thm:ext`
  directly. Because the pointwise product $\rho_k \phi_k$ is not weakly continuous under
  $(\phi_k, \rho_k) \rightharpoonup (\bar{\phi}, \bar{\rho})$ in $L^2(\Omega)^2$, the joint
  admissible set $\{(\phi, \rho): \rho \in \mathcal{R}_f,\, \phi \in [0, 1] \text{ a.e.},\,
  \int_\Omega \rho\phi\,dx \le \bar{V}_r\}$ is not weakly sequentially closed in $L^2(\Omega)^2$.
- **Lean counterexample ([`Errata.lean`](Papers/arxiv_2107_08895/Errata.lean))**:
  `not_isWeakSeqClosed_admissibleVoidPairSet` constructs an explicit Rademacher-oscillating sequence
  $(\phi_k, \rho_k)$ supported on $[0, 1/2)^2 \subset B(0, 1)$ with $\rho_{\min} = 1/2$,
  $\bar{V}_r = 1/16$, and $\bar{V}_0 = |\Omega|$ satisfying $\int_\Omega \rho_k \phi_k\,dx = 1/16$
  for every $k$, while its weak limit $(\bar{\phi}, \bar{\rho})$ in $L^2(\Omega)^2$ has
  $\int_\Omega \bar{\rho}\bar{\phi}\,dx = 3/32 > 1/16$.
- **Repair ([`Filter.lean`](Papers/arxiv_2107_08895/Filter.lean), [`Voids.lean`](Papers/arxiv_2107_08895/Voids.lean))**: `Theorem thm:ext_void` and
  existence of blocking-load minimizers are proved over three weakly sequentially closed
  formulations:
  1. **McCormick convex relaxation (`admissibleVoidRelaxedSet`)**: replacing $\rho\phi$ by its
     pointwise convex envelope $\max(\rho_{\min}\phi, \rho + \phi - 1)$, with existence
     `exists_isMinOn_voidObjective_relaxed`, `exists_isMinOn_voidBlockingRatio_relaxed`, and the
     infimum bound `sInf_voidObjective_relaxed_le_pair`;
  2. **Filtered volume constraint (`admissibleVoidFilteredSet`)**: replacing $\int_\Omega \rho\phi\,dx$
     by $\int_\Omega (F * \rho)\phi\,dx$, exploiting weak-to-uniform convergence of $F * \rho_k$
     (`exists_isMinOn_voidObjective_filtered`, `exists_isMinOn_voidBlockingRatio_filtered`);
  3. **Linear decoupled volume constraint (`admissibleVoidLinearSet`)**: $\int_\Omega \phi\,dx \le
     \bar{V}_r$ and $\int_\Omega \rho\,dx \le \bar{V}_0$ as used in Section 6.1 (`responsive.tex:760`)
     (`exists_isMinOn_voidObjective_linear`, `exists_isMinOn_voidBlockingRatio_linear`).

## Source & Attribution

- **Title**: *Optimal Design of Responsive Structures*
- **Author(s)**: Andrew Akerson, Blaise Bourdin, Kaushik Bhattacharya
- **Copyright**: Copyright © 2021 Andrew Akerson, Blaise Bourdin, Kaushik Bhattacharya (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08895 (`arXiv:2107.08895v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content (`arXiv:2107.08895v1`)**:
  - **Sections 3.1–3.3**: Non-degenerate fourth-order Hooke tensors, two-phase unregularized and
    SIMP+filter elastic energies, mixed Dirichlet/traction Sobolev well-posedness via Korn's
    inequality and Lax–Milgram, compliance bounds, and continuous/discrete renormalized density
    filters (including Section 5's elementwise `discreteRenormFilter`).
  - **Section 3.4 (`lem:00`, `lem:01`, `thm:ext`)**: Weak continuity of equilibrium displacements
    and compliances under weak `L²(Ω)` convergence of design densities, and existence of optimal
    filtered designs for arbitrary continuous two-compliance objectives.
  - **Section 3.5**: Augmented adjoint Lagrangian (`eq:lagangianResponsiveSensitivity`), uncoupled
    adjoint equations (`eq:adjointresponsiveSensitivity`), uniform differentiability of SIMP weights,
    displacement sensitivity, and the adjoint directional sensitivity formula
    (`eq:derivativeResponsiveSensitivity`).
  - **Section 4 & Appendix A**: General workpiece objective (`eq:workpiece_gen`) with small-`κ`
    Taylor derivative and `κ → +∞` blocking-load limit; work of actuation (`eq:workobj`, `eq:v`)
    via spontaneous-strain superposition; blocking load ratio (`eq:c10f`), uniform positivity of
    unstimulated compliance under nonzero traction on `U₀`, and equivalence between work and
    blocking load when `ℂ_s = ℂ_r`; existence of optimal designs for all three objectives; and the
    Appendix A boundary-spring equilibrium duality (`ap:workpiece`).
  - **Section 6 (`thm:ext_void`)**: Three-phase void energy (`eq:voidenergy`), stability estimate
    `O((c_F ρ_min)^{-p})` (footnote 1), boundary-renormalized void weights, weak continuity, and
    existence of optimal void designs (including blocking-load minimizers) over weakly
    sequentially closed formulations.
  - **Intended-domain witnesses & source discrepancy notes**: Non-degenerate 2D instantiations on
    `B(0, 1) ⊆ ℝ²` (`Witnesses.lean`) and formal counterexamples plus amended theorems for four
    compiled-source statement discrepancies documented in `## Formalization Notes`.
- **Outside formalization scope**: Finite-element implementations (`deal.II` meshes), Method of
  Moving Asymptotes (MMA) iterations, MATLAB contour extraction, and numerical figures/designs in
  Sections 5.1–5.2 and Sections 6.1–6.2 (`rectangle_geometry.pdf`, `bimorph_*`, `3field_blocking`,
  `torqueCylinder.pdf`, `cylinders_*`).

## Module Map

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2107_08895/Defs.lean) | Sec. 3.1–3.2 (`eq:NonDegenerateHookesLaws`) | `ElasticDomain`, `HookeModulus`, `L2TensorField`, `IsSymmStrain`, `weightedHookePairing` |
| [`Filter.lean`](Papers/arxiv_2107_08895/Filter.lean) | Sec. 3.3–3.4, Sec. 5 (`eq:conv`), Sec. 6 (`eq:RfDf`) | `FilterKernel`, `filterConv`, `tendstoUniformlyOn_filterConv_rpow_of_tendsto_toWeakSpace`, `renormFilterConv`, `discreteRenormFilter`, `admissibleDesignSet`, `admissibleDensitySet`, `admissibleVoidRelaxedSet`, `admissibleVoidFilteredSet`, `admissibleVoidLinearSet` |
| [`Equilibrium.lean`](Papers/arxiv_2107_08895/Equilibrium.lean) | Sec. 3.2–3.3 (`eq:ElastEnergy`, `eq:u_min_f`, `Remark ellipticity_remark`) | `weightedElasticEnergy`, `existsUnique_weightedEquilibrium`, `weightedCompliance`, `regEquilibrium`, `regCompliance`, `regEllipticity_testSpace`, `unregEquilibrium` |
| [`Existence.lean`](Papers/arxiv_2107_08895/Existence.lean) | Sec. 3.4 (`lem:00`, `lem:01`, `thm:ext`) | `tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn`, `tendsto_regCompliance_of_tendsto_toWeakSpace`, `exists_isMinOn_regObjective_of_continuousOn`, `exists_isMinOn_regObjective` |
| [`AdjointEq.lean`](Papers/arxiv_2107_08895/AdjointEq.lean) | Sec. 3.5 (`eq:lagangianResponsiveSensitivity`, `eq:adjointresponsiveSensitivity`) | `responsiveLagrangian`, `simpElasticBilin`, `regWeakForm_u_fderiv`, `adjointState`, `adjointState_compliance_eq` |
| [`AdjointWeak.lean`](Papers/arxiv_2107_08895/AdjointWeak.lean) | Sec. 3.5 (`Q_{f,φ}` differentiability) | `simpRespWeightDeriv`, `simpRespWeight_uniform_taylor_bound`, `regWeakFormDerivPhi`, `hasDerivWithinAt_regWeakForm_phi` |
| [`Adjoint.lean`](Papers/arxiv_2107_08895/Adjoint.lean) | Sec. 3.5 (`eq:derivativeResponsiveSensitivity`) | `regEquilibriumDeriv`, `hasDerivWithinAt_regEquilibrium`, `adjointSensitivityDeriv`, `hasDerivWithinAt_adjointSensitivity`, `hasDerivAt_adjointSensitivity_of_interior`, `hasDerivWithinAt_regCompliance` |
| [`Objectives.lean`](Papers/arxiv_2107_08895/Objectives.lean) | Sec. 4 & Appendix A (`eq:workpiece_gen`, `eq:workobj`, `eq:v`, `eq:c10f`, `ap:workpiece`) | `workpieceObjective`, `hasDerivAt_workpieceObjective_zero`, `tendsto_workpieceObjective_atTop`, `exists_isMinOn_regWorkpieceObjective`, `workOfActuation`, `regSpontDisp`, `regWorkOfActuation_eq_neg_traction`, `exists_isMinOn_regWorkOfActuation`, `blockingObar`, `exists_isMinOn_regBlockingRatio`, `isMinOn_regBlockingRatio_iff_isMinOn_regNegWork`, `IsSpringEquilibrium`, `springForce_eq_repaired_workpiece`, `isMaxOn_regSpringForce_iff_isMinOn_regWorkpieceObjective` |
| [`Voids.lean`](Papers/arxiv_2107_08895/Voids.lean) | Sec. 6 (`eq:voidenergy`, `eq:compliancevoid`, `thm:ext_void`, footnote 1) | `voidStructWeight`, `voidRespWeight`, `voidEquilibrium`, `norm_voidEquilibrium_le`, `renormVoidWeight_bounds`, `voidCompliance`, `tendsto_voidCompliance_of_tendsto_toWeakSpace`, `exists_isMinOn_voidObjective_relaxed`, `exists_isMinOn_voidObjective_filtered`, `exists_isMinOn_voidObjective_linear`, `exists_isMinOn_voidBlockingRatio_relaxed`, `exists_isMinOn_voidBlockingRatio_filtered`, `exists_isMinOn_voidBlockingRatio_linear` |
| [`Witnesses.lean`](Papers/arxiv_2107_08895/Witnesses.lean) | Domain witnesses & joint instantiations | `sampleElasticDomain`, `isotropicHookeModulus`, `sampleFilterKernel`, `sampleTraction_ne_zero_on_testSpace`, `sample_regWorkpiece_min`, `sample_regBlockingRatio_min`, `sample_regSpringForce_max`, `sample_adjointSensitivity`, `sample_voidBlockingRatio_relaxed_min` |
| [`Errata.lean`](Papers/arxiv_2107_08895/Errata.lean) | Formal counterexamples (`## Formalization Notes`) | `ellipticity_remark_counterexample`, `not_ellipticity_remark_on_affine_U`, `appendixA_printed_formula_false`, `appendixA_printed_formula_false_active`, `voidEnergy_not_coercive_without_filter_lowerBound`, `voidEnergy_minimizer_not_unique`, `not_exists_isMinOn_voidEnergy_shiftedFilter`, `not_isWeakSeqClosed_admissibleVoidPairSet` |

## Upstream Carriers Reused

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
including:

- `Elasticity.FourthOrderTensor` and `Elasticity.IsHookeTensor` for linear elasticity tensors;
- `TauCeti.PDE.SobolevH1Vec`, `TauCeti.PDE.MixedDirichletH1Vec`, `TauCeti.PDE.sobolevSymmStrainL`,
  `TauCeti.PDE.vecPartialBoundaryTraceL`, and `TauCeti.PDE.korn_first_clamped_inequality` for mixed
  Dirichlet–traction elasticity on bounded Lipschitz domains;
- `TauCeti.W1p` and `MeasureTheory.Measure.translateLp` for Sobolev filter kernels and uniform
  translation continuity;
- `TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded`,
  `IsClosed.isWeakSeqClosed_of_convex`, `ConvexOn.le_liminf_of_tendsto_toWeakSpace`, and Lax–Milgram
  well-posedness (`IsCoercive.existsUnique_forall_eq`).
