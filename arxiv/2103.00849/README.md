# Numerical Approximation of the Spectrum of Self-Adjoint Continuously Invertible Operators (`arXiv:2103.00849v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical results in Tomáš Gergelits,
Bjørn Fredrik Nielsen, and Zdeněk Strakoš, *"Numerical approximation of the spectrum of
self-adjoint continuously invertible operators"* (`arXiv:2103.00849v1`), in
`namespace Papers.arxiv_2103_00849` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Numerical approximation of the spectrum of self-adjoint continuously invertible operators*
- **Author(s)**: Tomáš Gergelits, Bjørn Fredrik Nielsen, Zdeněk Strakoš
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.00849 (`arXiv:2103.00849v1`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, intermediate lemmas, theorems, and corollaries across Section 1
(*Introduction*, `GNS_2021.tex:103-196`), Section 2 (*Preconditioning by Laplacian ($g(x) = 1$)*,
`GNS_2021.tex:197-394`), Section 3 (*Generalization to (piecewise) continuous and uniformly
positive $g(x)$*, `GNS_2021.tex:395-742`), Section 4 (*Abstract setting*, `GNS_2021.tex:743-1064`),
and Appendix A (*Approximations of the spectrum of self-adjoint operators*,
`GNS_2021.tex:1144-1289`) of `arXiv:2103.00849v1` are formalized in
`namespace Papers.arxiv_2103_00849` under standard Lean axioms. Section 5 (*Numerical
experiments*, `GNS_2021.tex:1065-1129`) presents numerical experiments and MATLAB PDE-Toolbox
computations on $\Omega = (-1, 1)^2$ and does not state any additional mathematical theorems,
propositions, lemmas, or corollaries. Section 6 (*Conclusions and further work*,
`GNS_2021.tex:1130-1138`) is concluding discussion.

## Module Structure

- [`Papers/arxiv-2103.00849/AbstractSetting.lean`](Papers/arxiv_2103_00849/AbstractSetting.lean):
  - Duality self-adjointness (`IsDualitySelfAdjoint`) and Lax--Milgram preconditioned operators
    (`preconditionedOperator` $\mathcal{B}^{-1}\mathcal{A} : V \to V$, `apply_preconditionedOperator`,
    `eq_preconditionedOperator`, `isUnit_preconditionedOperator`).
  - The $\mathcal{B}$-energy Hilbert space (`EnergySpace`, `toEnergySpace`, `toEnergyOperator`,
    Eqs. (31) and (32)), norm equivalence between $\|\cdot\|_V$ and
    $\|\cdot\|_{\mathcal{B}}$, spectral invariance (`spectrum_toEnergyOperator`), and equivalence
    of $\mathcal{B}$-duality symmetry with Hilbert-space self-adjointness
    (`isSelfAdjoint_toEnergyOperator_iff`, `isSelfAdjoint_toEnergyOperator_preconditionedOperator`).
  - Rayleigh quotient spectral inclusion $\sigma(T) \subseteq [\inf_{\|x\|=1}\langle Tx,x\rangle,
    \sup_{\|x\|=1}\langle Tx,x\rangle]$ (`spectrum_subset_Icc_rayleighQuotient`,
    `iSup_rayleighQuotient_mem_spectrum`, `iInf_rayleighQuotient_mem_spectrum`, and
    `spectrum_preconditionedOperator_subset_Icc`, Eq. (17)).
  - Pointwise, uniform, and stable operator convergence (`ConvergesPointwise`, `ConvergesUniformly`,
    `ConvergesStably`), resolvent difference identity (`resolvent_sub_resolvent_identity`),
    equivalence of stable convergence for shifted operators with pointwise resolvent convergence
    (`convergesStably_shift_iff`, Eq. (43)), resolvent norm and
    spectral distance (`exists_mem_spectrum_abs_sub_lt_of_apply_lt`, Eqs. (44)–(45)),
    and **Theorem 4.1 / Theorem A.1** (`kato_chatelin_spectrum_approximation_ball`,
    `kato_chatelin_spectrum_approximation`,
    `kato_chatelin_spectrum_approximation_of_dualitySelfAdjoint`).
- [`Papers/arxiv-2103.00849/EllipticOperatorSpectrum.lean`](Papers/arxiv_2103_00849/EllipticOperatorSpectrum.lean):
  - Homogeneous Dirichlet Sobolev space $H_0^1(\Omega)$ (`H01 Ω = TauCeti.W1p0 volume Ω 2`) on
    open subsets $\Omega \subset \mathbb{R}^2$, uniform positivity (`IsUniformlyPositiveOn`),
    weak elliptic bilinear pairing (`scalarEllipticPairing`, Eqs. (1)–(2)),
    bounded elliptic operator (`scalarEllipticOperator`, `laplacianOperator`, Eqs. (3)–(4)),
    and Lax--Milgram coercivity via the Poincaré inequality on bounded
    domains (`isCoercive_scalarEllipticOperator`, `isCoercive_laplacianOperator`,
    `preconditionedEllipticOperator`).
  - Rayleigh quotient bounds (`sInf_ratio_le_rayleighQuotient`, `rayleighQuotient_le_sSup_ratio`,
    `spectrum_preconditionedEllipticOperator_subset_Icc`, Eqs. (17), (19), (20)).
  - Smooth compactly supported localized test functions constructed via
    `exists_contDiff_tsupport_subset` and normalized in $\mathcal{B}$-energy
    `scalarEllipticPairing Ω g v v = 1` (`exists_localized_unit_energy_testFunction`, Eqs. (21)–(22)),
    residual norm estimate (`sqrt_scalarEllipticPairing_residual_le`, Eqs. (23)–(25)),
    point and boundary spectral membership (`ratio_mem_spectrum_of_mem`,
    `ratio_mem_spectrum_of_mem_closure`), **Theorem 3.1**
    (`preconditioned_elliptic_operator_spectrum`, Eq. (13)),
    positivity of the lower spectral endpoint (`sInf_ratio_pos_of_isUniformlyPositiveOn`), and
    **Theorem 2.1** (`laplacian_preconditioning_operator_spectrum`, Eq. (9)).
- [`Papers/arxiv-2103.00849/MatrixEigenvalueLocalization.lean`](Papers/arxiv_2103_00849/MatrixEigenvalueLocalization.lean):
  - Galerkin finite element stiffness matrices (`ellipticStiffnessMatrix`,
    `laplacianStiffnessMatrix`, Eqs. (5)–(7)),
    quadratic form representation (`dotProduct_ellipticStiffnessMatrix_mulVec`), positive
    definiteness (`posDef_ellipticStiffnessMatrix`, `posDef_laplacianStiffnessMatrix`), and
    ascending eigenvalues $0 < \lambda_1 \le \dots \le \lambda_n$ of $\mathbf{B}_n^{-1}\mathbf{A}_n$
    (`preconditionedMatrixEigenvalues`, `preconditionedSymmetrizedMatrix`,
    `exists_eigenvector_preconditionedMatrixEigenvalues`, `preconditionedMatrixEigenvalues_pos`).
  - Support union (`supportUnion` $\mathcal{T}_{\mathcal{J}}$), locally perturbed coefficient
    (`perturbedCoeff` $\tilde{k}_{\mathcal{J}}$, Eq. (27)), column invariance
    (`ellipticStiffnessMatrix_perturbedCoeff_mulVec_single`), Rayleigh quotient
    perturbation bound (`abs_rayleighQuotient_perturbation_le`, Eq. (29)), Weyl perturbation
    eigenvalue counting (`eigenvalue_count_in_perturbation_interval`, Eqs. (28) and (30)), and
    **Lemma 3.4** (`eigenvalue_count_in_support_union_interval`, Eq. (26)).
  - Interval-hull strong induction for Hall's marriage condition
    (`hall_condition_of_interval_hull_count`, `exists_perm_mem_Icc_of_interval_hull_count`),
    **Theorem 3.2** (`preconditioned_matrix_eigenvalue_localization`, Eq. (14)),
    **Theorem 2.2** (`laplacian_preconditioned_matrix_eigenvalue_localization`, Eq. (10)), and
    **Corollary 3.3** (`eigenvalue_nodal_value_pairing_loose`, `second_order_taylor_bound_on_convex`,
    `eigenvalue_nodal_value_pairing_taylor`, Eqs. (15)–(16)).
- [`Papers/arxiv-2103.00849/SpectralApproximation.lean`](Papers/arxiv_2103_00849/SpectralApproximation.lean):
  - Galerkin subspace approximation property (`SubspaceApproximationProperty`,
    `subspaceApproximationProperty_iff_forall_eps`, `subspaceApproximationProperty_iff_energySpace`,
    Eqs. (8) and (33)).
  - Restricted Galerkin operators (`galerkinOperator`, `discretizedPreconditionedOperator`,
    Eq. (34)), abstract Galerkin matrix representation (`galerkinMatrix`, Eqs. (35)–(36)),
    algebraic $\mathbf{B}_n$-self-adjointness
    (`transpose_preconditioned_galerkinMatrix_mul`, `dotProduct_preconditioned_galerkinMatrix_symm`),
    and equivalence of the spectrum of $\mathcal{B}_n^{-1}\mathcal{A}_n$ with eigenvalues of
    $\mathbf{B}_n^{-1}\mathbf{A}_n$
    (`mem_spectrum_discretizedPreconditionedOperator_iff_matrix_eigenvalue`).
  - $\mathcal{B}$-orthogonal Galerkin projection (`energyProjection` $\Pi_{\mathcal{B}}^n$) and
    extended Galerkin operator (`extendedGalerkinOperator`
    $\mathcal{Z}_n = \mathcal{B}_n^{-1}\mathcal{A}_n\Pi_{\mathcal{B}}^n$, Eq. (37)),
    $\mathcal{B}$-self-adjointness (`extendedGalerkinOperator_symm`), and nonzero spectrum
    equivalence (`mem_spectrum_extendedGalerkinOperator_iff`).
  - Céa's lemma (`cea_lemma_bound`, `cea_lemma_infDist_bound`), uniform operator norm bound
    (`exists_norm_extendedGalerkinOperator_le`), Galerkin factorization
    (`extendedGalerkinOperator_energyProjection_eq`, Eq. (38)), **Theorem 4.2**
    (`tendsto_norm_preconditionedOperator_sub_extendedGalerkinOperator`,
    `pointwise_convergence_extendedGalerkinOperator`, Eqs. (39)–(40)), and
    **Corollary 4.3** (`spectral_approximation_galerkin_subspaces`,
    `spectral_approximation_by_preconditioned_matrices`).
  - Quantitative Taylor spectral point bound (`laplacian_preconditioned_spectrum_point_taylor_bound`,
    Eqs. (11)–(12)) and **Theorem 2.3**
    (`spectrum_approximation_laplacian_preconditioning`,
    `spectrum_approximation_laplacian_preconditioning_c2`).

## Formalization Notes

- **Mesh support coverage in Theorem 2.3 (`hT_cover`)**: In the source paper (`GNS_2021.tex:274`), the mesh coverage condition $\overline{\Omega} = \bigcup_{i=1}^n \mathcal{T}_i$ appears in a commented-out line and is omitted from the formal statement of Theorem 2.3. Since the proof selects a support $\mathcal{T}_j^{(n)}$ containing $y \in \overline{\Omega}$ where $\mu = k(y)$, the formalization makes this hypothesis explicit via `hT_cover : ∀ n, closure (Ω : Set EuclideanPlane) ⊆ ⋃ j, T n j` in `spectrum_approximation_laplacian_preconditioning`, `spectrum_approximation_laplacian_preconditioning_c2`, and `laplacian_preconditioned_spectrum_point_taylor_bound`.
- **Convexity and $C^2$ regularity guards in Corollary 3.3 (`hT_conv`, `hT_bdd`, `hr_d2_bdd`)**: The second-order Taylor bound in Corollary 3.3 (`eigenvalue_nodal_value_pairing_taylor` and `second_order_taylor_bound_on_convex`, as well as `laplacian_preconditioned_spectrum_point_taylor_bound`) quantifies over arbitrary points $\hat{x}_j \in \mathcal{T}_j$. Because the mean-value theorem along the line segment from $\hat{x}_j$ to $x \in \mathcal{T}_j$ requires the segment to remain in $\mathcal{T}_j$, the formalization adds `hT_conv : ∀ j, Convex ℝ (T j)` together with boundedness (`hT_bdd`) and uniform second-derivative bounds (`hr_d2_bdd` for $r = k/g$, and `hk_d2_bdd` in Theorem 2.3).
- **Connected domain convention (`hΩ_conn`)**: Following standard PDE conventions, Theorems 2.1, 2.3, and 3.1 take `hΩ_conn : IsConnected (Ω : Set Euclid2)` (or `EuclideanPlane`), which is mathematically necessary for the spectrum to equal the full closed interval $[\inf, \sup]$ rather than a union of intervals over connected components.

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 1 elliptic operators $\mathcal{A}, \mathcal{B}, \mathcal{L}$ (`GNS_2021.tex:106-138`, Eqs. (1)–(4)) | `Papers.arxiv_2103_00849.scalarEllipticPairing`, `Papers.arxiv_2103_00849.scalarEllipticOperator`, `Papers.arxiv_2103_00849.laplacianOperator`, `Papers.arxiv_2103_00849.isCoercive_scalarEllipticOperator`, `Papers.arxiv_2103_00849.preconditionedEllipticOperator` | Source assumes a bounded open domain $\Omega \subset \mathbb{R}^2$ and bounded measurable uniformly positive coefficients $k, g$ on $\Omega$; Lean takes `hΩ : Bornology.IsBounded (Ω : Set Euclid2)`, `AEStronglyMeasurable`, `IsUniformlyPositiveOn`, and upper bound $M$. | Source defines bounded coercive self-adjoint operators $\mathcal{A}, \mathcal{B} : H_0^1(\Omega) \to (H_0^1(\Omega))^\#$ and $\mathcal{B}^{-1}\mathcal{A}$; Lean constructs `H01 Ω →L[ℝ] StrongDual ℝ (H01 Ω)` and proves `IsCoercive` via the Poincaré inequality on `TauCeti.W1p0 volume Ω 2`. | Canonical Sobolev space `TauCeti.W1p0 volume Ω 2` (`H01 Ω`), weak gradient `TauCeti.W1p.gradient`, and `IsCoercive` from `Mathlib.Analysis.InnerProductSpace.LaxMilgram`. | Genuine Sobolev carrier `TauCeti.W1p0 volume Ω 2`; non-vacuity and coercivity verified on open domains $\Omega \subset \mathbb{R}^2$ with positive constant $c / (4 R^2 + 1)$. | `FAITHFUL` |
| Section 1 & Section 4 energy inner product and Rayleigh quotient bounds (`GNS_2021.tex:165-179, 474-505, 743-791`, Eqs. (17), (31), (32)) | `Papers.arxiv_2103_00849.IsDualitySelfAdjoint`, `Papers.arxiv_2103_00849.preconditionedOperator`, `Papers.arxiv_2103_00849.EnergySpace`, `Papers.arxiv_2103_00849.toEnergySpace`, `Papers.arxiv_2103_00849.toEnergyOperator`, `Papers.arxiv_2103_00849.spectrum_preconditionedOperator_subset_Icc` | Source assumes a real Hilbert space $V$ and bounded coercive duality self-adjoint operators $\mathcal{A}, \mathcal{B} : V \to V^\#$; Lean takes `[NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]`, `hB : IsCoercive B`, `hBsym : IsDualitySelfAdjoint B`, `hAsym : IsDualitySelfAdjoint A`. | Source proves $\mathcal{B}^{-1}\mathcal{A}$ is self-adjoint in $(\cdot,\cdot)_{\mathcal{B}}$ and $\sigma(\mathcal{B}^{-1}\mathcal{A}) \subseteq [\inf_{u \ne 0} \langle \mathcal{A}u,u\rangle/\langle \mathcal{B}u,u\rangle, \sup_{u \ne 0} \langle \mathcal{A}u,u\rangle/\langle \mathcal{B}u,u\rangle]$; Lean proves `IsSelfAdjoint (toEnergyOperator hB hBsym (preconditionedOperator hB A))` and `spectrum ℝ (preconditionedOperator hB A) ⊆ Set.Icc ...`. | Canonical `StrongDual ℝ V`, `IsCoercive.solutionOfFunctional`, `IsSelfAdjoint`, and `spectrum ℝ` on continuous linear maps. | All division by $\langle \mathcal{B}u, u\rangle$ guarded by $u \ne 0$ and coercivity of $\mathcal{B}$; spectral invariance across `toEnergySpace` proved via `LinearEquiv.spectrum_eq`. | `FAITHFUL` |
| Theorem 2.1 (`GNS_2021.tex:206-219`, Eq. (9)) | `Papers.arxiv_2103_00849.laplacian_preconditioning_operator_spectrum` | Source assumes a bounded connected open Lipschitz domain $\Omega \subset \mathbb{R}^2$ and uniformly positive continuous $k$ on $\overline{\Omega}$; Lean takes `hΩ : Bornology.IsBounded (Ω : Set Euclid2)`, `hΩ_conn : IsConnected (Ω : Set Euclid2)`, `hk_cont : ContinuousOn k (closure (Ω : Set Euclid2))`, and `hL : IsCoercive (scalarEllipticOperator Ω (fun _ ↦ 1))`. | Source concludes $\sigma(\mathcal{L}^{-1}\mathcal{A}) = [\inf_{x \in \overline{\Omega}} k(x), \sup_{x \in \overline{\Omega}} k(x)]$; Lean proves `spectrum ℝ (preconditionedEllipticOperator Ω k (fun _ ↦ 1) hL) = Set.Icc (sInf (k '' closure (Ω : Set Euclid2))) (sSup (k '' closure (Ω : Set Euclid2)))`. | `preconditionedEllipticOperator`, `scalarEllipticOperator`, `spectrum ℝ`, `Set.Icc`, `sInf`, `sSup`. | Direct specialization of Theorem 3.1 to $g \equiv 1$ (drops Lipschitz and positivity of $k$); compactness and connectedness of $\overline{\Omega}$ ensure `sInf` and `sSup` are attained. | `GENERALIZES` |
| Theorem 2.2 (`GNS_2021.tex:230-246`, Eq. (10)) | `Papers.arxiv_2103_00849.laplacian_preconditioned_matrix_eigenvalue_localization` | Source assumes measurable nonempty basis supports $\mathcal{T}_j$, uniformly positive continuous $k$, gradient support localization $\operatorname{supp}(\nabla\phi_j) \subseteq \mathcal{T}_j$, and positive-definite $\mathbf{L}_n$; Lean takes `hT_meas`, `hT_ne`, `hk_meas` (`AEStronglyMeasurable`), `hk_bound`, `hT_supp`, and `hL : (laplacianStiffnessMatrix Ω ϕ).PosDef`. | Source concludes existence of a permutation $\pi$ of $\{1,\dots,n\}$ such that $\lambda_{\pi(j)} \in [\inf_{x \in \mathcal{T}_j} k(x), \sup_{x \in \mathcal{T}_j} k(x)]$; Lean proves `∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, preconditionedMatrixEigenvalues Ω (fun _ ↦ 1) k ϕ hL (π j) ∈ Set.Icc (sInf (k '' T j)) (sSup (k '' T j))`. | `laplacianStiffnessMatrix`, `ellipticStiffnessMatrix`, `preconditionedMatrixEigenvalues`, `Equiv.Perm (Fin n)`. | Specialization of Theorem 3.2 to $g \equiv 1$ (relaxes continuity/positivity of $k$ to bounded measurable $k$); nonempty bounded images $k '' \mathcal{T}_j$ guard `sInf`/`sSup`. | `GENERALIZES` |
| Theorem 2.3 (`GNS_2021.tex:258-328`, Eqs. (11)–(12)) | `Papers.arxiv_2103_00849.laplacian_preconditioned_spectrum_point_taylor_bound`, `Papers.arxiv_2103_00849.spectrum_approximation_laplacian_preconditioning`, `Papers.arxiv_2103_00849.spectrum_approximation_laplacian_preconditioning_c2` | Source assumes bounded open $\Omega \subset \mathbb{R}^2$, $k \in C^2(\overline{\Omega})$ uniformly positive on $\overline{\Omega}$, and maximal support diameter $h_{\max}^{(n)} \to 0$ (implicitly assuming supports $\mathcal{T}_j^{(n)} \subseteq \overline{\Omega}$ cover $\overline{\Omega}$); Lean explicitly adds `hΩ_conn` and `hT_cover : ∀ n, closure (Ω : Set EuclideanPlane) ⊆ ⋃ j, T n j`, and provides both the quantitative $C^2$ Taylor bound and the asymptotic convergence theorems under `ContinuousOn` and `ContDiffOn ℝ 2`. | Source concludes any $\mu \in \sigma(\mathcal{L}^{-1}\mathcal{A})$ is approximated to arbitrary accuracy $\varepsilon > 0$ by eigenvalues of $\mathbf{L}_n^{-1}\mathbf{A}_n$ as $n \to \infty$; Lean proves `0 < μ ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ i : Fin (d n), \lvert preconditionedMatrixEigenvalues ... i - μ \rvert < ε`. | `preconditionedEllipticOperator`, `preconditionedMatrixEigenvalues`, `Metric.diam`, `fderiv ℝ`. | Both the second-order Taylor intermediate inequality Eq. (11) and the $\varepsilon$-$N$ spectral convergence Eq. (12) are proved. | `FAITHFUL` |
| Theorem 3.1 (`GNS_2021.tex:402-415, 472-618`, Eqs. (13), (17)–(25)) | `Papers.arxiv_2103_00849.exists_localized_unit_energy_testFunction`, `Papers.arxiv_2103_00849.sqrt_scalarEllipticPairing_residual_le`, `Papers.arxiv_2103_00849.ratio_mem_spectrum_of_mem`, `Papers.arxiv_2103_00849.ratio_mem_spectrum_of_mem_closure`, `Papers.arxiv_2103_00849.preconditioned_elliptic_operator_spectrum`, `Papers.arxiv_2103_00849.sInf_ratio_pos_of_isUniformlyPositiveOn` | Source assumes bounded connected open Lipschitz $\Omega \subset \mathbb{R}^2$, uniformly positive continuous $k, g$ on $\overline{\Omega}$; Lean takes `hΩ : Bornology.IsBounded (Ω : Set Euclid2)`, `hΩ_conn : IsConnected (Ω : Set Euclid2)`, `hk_cont`, `hg_cont`, `hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2))`, and `hg : IsCoercive (scalarEllipticOperator Ω g)`. | Source concludes $\sigma(\mathcal{B}^{-1}\mathcal{A}) = [\inf_{x \in \overline{\Omega}} k(x)/g(x), \sup_{x \in \overline{\Omega}} k(x)/g(x)]$; Lean proves `spectrum ℝ (preconditionedEllipticOperator Ω k g hg) = Set.Icc (sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))) (sSup ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)))`. | `TauCeti.W1p0 volume Ω 2`, `exists_contDiff_tsupport_subset`, `TauCeti.W1p.ofTestFunctionₗ`, `preconditionedEllipticOperator`, `spectrum ℝ`. | Smooth localized test functions $v_\delta \in C_c^\infty(B_\delta(x_0)) \subset H_0^1(\Omega)$ normalized in $\mathcal{B}$-energy (`scalarEllipticPairing Ω g v v = 1`, Eq. (22)) constructed via `exists_contDiff_tsupport_subset`; boundary points handled by closure continuity. | `GENERALIZES` |
| Theorem 3.2 (`GNS_2021.tex:421-437, 622-627`, Eq. (14)) | `Papers.arxiv_2103_00849.hall_condition_of_interval_hull_count`, `Papers.arxiv_2103_00849.exists_perm_mem_Icc_of_interval_hull_count`, `Papers.arxiv_2103_00849.preconditioned_matrix_eigenvalue_localization` | Source assumes measurable nonempty supports $\mathcal{T}_j$ of $\phi_j \in H_0^1(\Omega)$, bounded uniformly positive piecewise continuous $k, g$, and positive-definite $\mathbf{B}_n$; Lean takes `hT_meas`, `hT_ne`, `hg_meas`, `hk_meas`, `hc₀`, `hg_low`, `hg_high`, `hk_bound`, `hT_supp`, and `hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef`. | Source concludes existence of a permutation $\pi$ such that $\lambda_{\pi(j)} \in [\inf_{x \in \mathcal{T}_j} k(x)/g(x), \sup_{x \in \mathcal{T}_j} k(x)/g(x)]$; Lean proves `∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, preconditionedMatrixEigenvalues Ω g k ϕ hB (π j) ∈ Set.Icc (sInf ((fun x ↦ k x / g x) '' T j)) (sSup ((fun x ↦ k x / g x) '' T j))`. | `ellipticStiffnessMatrix`, `preconditionedMatrixEigenvalues`, `Finset.all_card_le_biUnion_card_iff_existsInjective'`. | Connects Lemma 3.4 to Hall's Marriage Theorem via strong induction on the cardinality of connected components of the interval hull (`hall_condition_of_interval_hull_count`), generalizing piecewise continuity to bounded measurable $g, k$. | `GENERALIZES` |
| Corollary 3.3 (`GNS_2021.tex:439-466`, Eqs. (15)–(16)) | `Papers.arxiv_2103_00849.eigenvalue_nodal_value_pairing_loose`, `Papers.arxiv_2103_00849.second_order_taylor_bound_on_convex`, `Papers.arxiv_2103_00849.eigenvalue_nodal_value_pairing_taylor` | Source assumes Theorem 3.2 hypotheses for general $\mathbf{B}_n^{-1}\mathbf{A}_n$, points $\hat{x}_j \in \mathcal{T}_j$, and (for the Taylor bound) $k, g \in C^2(\mathcal{T}_j)$; Lean takes `hx_hat : ∀ j, x_hat j ∈ T j`, `hT_conv`, `hT_bdd`, `hr_c2 : ∀ j, ∀ x ∈ T j, ContDiffAt ℝ 2 (fun y ↦ k y / g y) x`, and `hr_d2_bdd` for $r = k/g$. | Source concludes $\lvert \lambda_{\pi(j)} - r(\hat{x}_j)\rvert \le \sup_{x \in \mathcal{T}_j} \lvert r(x) - r(\hat{x}_j)\rvert \le \hat{h} \|\nabla r(\hat{x}_j)\| + \frac{1}{2} \hat{h}^2 \sup_{x \in \mathcal{T}_j} \|D^2 r(x)\|$ where $r = k/g$; Lean proves both inequalities for every $j \in \mathrm{Fin}\,n$. | `preconditionedMatrixEigenvalues`, `Metric.diam`, `fderiv ℝ`, `Convex ℝ`, `ContDiffAt`. | Second-order Taylor remainder proved for general $r = k/g$ on convex $\mathcal{T}_j$ via 1D auxiliary segment pullback $f(t) = r(\hat{x}_j + t(x - \hat{x}_j))$ and mean value theorem. | `FAITHFUL` |
| Lemma 3.4 (`GNS_2021.tex:628-739`, Eqs. (26)–(30)) | `Papers.arxiv_2103_00849.supportUnion`, `Papers.arxiv_2103_00849.perturbedCoeff`, `Papers.arxiv_2103_00849.ellipticStiffnessMatrix_perturbedCoeff_mulVec_single`, `Papers.arxiv_2103_00849.abs_rayleighQuotient_perturbation_le`, `Papers.arxiv_2103_00849.eigenvalue_count_in_perturbation_interval`, `Papers.arxiv_2103_00849.eigenvalue_count_in_support_union_interval` | Source assumes a nonempty index subset $\mathcal{J} \subseteq \{1,\dots,n\}$ and the standing matrix assumptions of Theorem 3.2; Lean takes `hJ : J.Nonempty` together with the measurability, positivity, boundedness, and support hypotheses. | Source concludes that at least $\lvert \mathcal{J}\rvert$ eigenvalues of $\mathbf{B}_n^{-1}\mathbf{A}_n$ lie in $[\inf_{x \in \mathcal{T}_{\mathcal{J}}} k(x)/g(x), \sup_{x \in \mathcal{T}_{\mathcal{J}}} k(x)/g(x)]$; Lean proves `J.card ≤ (Finset.univ.filter (fun i ↦ preconditionedMatrixEigenvalues Ω g k ϕ hB i ∈ Set.Icc ...)).card`. | `supportUnion`, `perturbedCoeff`, `Matrix.IsHermitian.eigenvaluesInc_add_le`, `Matrix.IsHermitian.le_eigenvaluesInc_add`. | Formalizes the paper's full proof: midpoint $K = (I_{\min} + I_{\max})/2$, locally modified coefficient $\tilde{k}_{\mathcal{J}}$, column identities $\tilde{\mathbf{A}}_{\mathcal{J},n}\mathbf{e}_j = K\mathbf{B}_n\mathbf{e}_j$, Rayleigh quotient bound, and Weyl perturbation inequalities. | `GENERALIZES` |
| Theorem 4.1 & Appendix A (`GNS_2021.tex:809-818, 1144-1289`, Eqs. (43)–(45)) | `Papers.arxiv_2103_00849.ConvergesPointwise`, `Papers.arxiv_2103_00849.ConvergesUniformly`, `Papers.arxiv_2103_00849.ConvergesStably`, `Papers.arxiv_2103_00849.resolvent_sub_resolvent_identity`, `Papers.arxiv_2103_00849.convergesStably_shift_iff`, `Papers.arxiv_2103_00849.exists_mem_spectrum_abs_sub_lt_of_apply_lt`, `Papers.arxiv_2103_00849.kato_chatelin_spectrum_approximation_ball`, `Papers.arxiv_2103_00849.kato_chatelin_spectrum_approximation`, `Papers.arxiv_2103_00849.kato_chatelin_spectrum_approximation_of_dualitySelfAdjoint` | Source assumes self-adjoint operators $\mathcal{Z}, \mathcal{Z}_n : V \to V$ on a Hilbert space $V$ with $\mathcal{Z}_n \to \mathcal{Z}$ pointwise, $\lambda \in \sigma(\mathcal{Z})$, and a neighborhood $U \in \mathcal{N}(\lambda)$; Lean takes `hZ : IsSelfAdjoint Z`, `hZn : ∀ n, IsSelfAdjoint (Z_n n)`, `hconv : ConvergesPointwise Z_n Z`, `hμ : μ ∈ spectrum ℝ Z`, and `hU : U ∈ 𝓝 μ` (or `hε : 0 < ε`). | Source concludes existence of $j$ such that $\sigma(\mathcal{Z}_j) \cap U \ne \emptyset$ (and in Appendix A proves Eq. (43) and the resolvent spectral-distance bound); Lean proves `∃ j : ℕ, (spectrum ℝ (Z_n j) ∩ U).Nonempty` as well as `convergesStably_shift_iff`. | `IsSelfAdjoint`, `ContinuousLinearMap.spectralRadius_eq_nnnorm`, `spectrum ℝ`, `resolventSet ℝ`. | Proves both the Appendix A resolvent-norm / spectral-radius argument (`spectralRadius_eq_nnnorm`) and stable convergence equivalence Eq. (43), plus transfer to $\mathcal{B}$-self-adjoint operators. | `FAITHFUL` |
| Theorem 4.2 (`GNS_2021.tex:826-1039`, Eqs. (33), (37)–(40)) | `Papers.arxiv_2103_00849.SubspaceApproximationProperty`, `Papers.arxiv_2103_00849.galerkinOperator`, `Papers.arxiv_2103_00849.discretizedPreconditionedOperator`, `Papers.arxiv_2103_00849.energyProjection`, `Papers.arxiv_2103_00849.extendedGalerkinOperator`, `Papers.arxiv_2103_00849.cea_lemma_bound`, `Papers.arxiv_2103_00849.cea_lemma_infDist_bound`, `Papers.arxiv_2103_00849.tendsto_norm_preconditionedOperator_sub_extendedGalerkinOperator`, `Papers.arxiv_2103_00849.pointwise_convergence_extendedGalerkinOperator` | Source assumes bounded coercive duality self-adjoint $\mathcal{A}, \mathcal{B} : V \to V^\#$ and finite-dimensional subspaces $V_n \subset V$ satisfying Eq. (33); Lean takes `hB : IsCoercive B`, `hA : IsCoercive A`, `hBsym : IsDualitySelfAdjoint B`, `hAsym : IsDualitySelfAdjoint A`, `[∀ n, CompleteSpace (V_n n)]`, and `happrox : SubspaceApproximationProperty V_n`. | Source concludes $\mathcal{Z}_n = \mathcal{B}_n^{-1}\mathcal{A}_n\Pi_{\mathcal{B}}^n$ are $\mathcal{B}$-self-adjoint and converge pointwise to $\mathcal{Z} = \mathcal{B}^{-1}\mathcal{A}$; Lean proves `IsSelfAdjoint (toEnergyOperator hB hBsym Z) ∧ (∀ n, IsSelfAdjoint (toEnergyOperator hB hBsym (Z_n n))) ∧ ConvergesPointwise Z_n Z`. | `SubspaceApproximationProperty`, `energyProjection`, `extendedGalerkinOperator`, `ConvergesPointwise`, `Metric.infDist`. | Formalizes the full decomposition $\mathcal{Z}w - \mathcal{Z}_n w = (f - f_n) + \mathcal{Z}_n(w_n - w)$, Galerkin factorization $\mathcal{Z}_n w_n = f_n$, uniform norm bound on $\mathcal{Z}_n$, and Céa's lemma Eq. (39), generalizing finite-dimensional subspaces to closed subspaces. | `GENERALIZES` |
| Corollary 4.3 (`GNS_2021.tex:852-895, 1045-1063`, Eqs. (35)–(36)) | `Papers.arxiv_2103_00849.galerkinMatrix`, `Papers.arxiv_2103_00849.mem_spectrum_discretizedPreconditionedOperator_iff_matrix_eigenvalue`, `Papers.arxiv_2103_00849.mem_spectrum_extendedGalerkinOperator_iff`, `Papers.arxiv_2103_00849.spectral_approximation_galerkin_subspaces`, `Papers.arxiv_2103_00849.spectral_approximation_by_preconditioned_matrices` | Source assumes Theorem 4.2 hypotheses and bases $\Phi_n$ of finite-dimensional subspaces $V_n$ defining matrices $\mathbf{A}_n, \mathbf{B}_n$; Lean takes `hB`, `hA`, `hBsym`, `hAsym`, `Φ : ∀ n, Module.Basis (Fin (d n)) ℝ (V_n n)`, `happrox : SubspaceApproximationProperty V_n`, `hμ : μ ∈ spectrum ℝ (preconditionedOperator hB A)`, and `hε : 0 < ε`. | Source concludes existence of $n$ and an eigenvalue $\lambda^*$ of $\mathbf{B}_n^{-1}\mathbf{A}_n$ with $\lvert \lambda - \lambda^*\rvert < \varepsilon$; Lean proves `∃ n : ℕ, ∃ μ_star : ℝ, ∃ c : Fin (d n) → ℝ, c ≠ 0 ∧ ((galerkinMatrix B ...)⁻¹ * galerkinMatrix A ...) *ᵥ c = μ_star • c ∧ \lvert μ - μ_star \rvert < ε`. | `galerkinMatrix`, `Module.Basis`, `discretizedPreconditionedOperator`, `extendedGalerkinOperator`. | Proves $\sigma(\mathcal{Z}_n) \setminus \{0\} = \sigma(\mathcal{B}_n^{-1}\mathcal{A}_n) \setminus \{0\}$, coordinate representation of $\mathcal{B}_n^{-1}\mathcal{A}_n$ as $\mathbf{B}_n^{-1}\mathbf{A}_n$, and $\mu \ne 0$ for coercive $\mathcal{A}, \mathcal{B}$ to rule out the zero kernel of $\Pi_{\mathcal{B}}^n$. | `FAITHFUL` |
