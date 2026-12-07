module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Albeverio, Alexander K. Motovilov,
   "Optimal bounds on the speed of subspace evolution", arXiv:2111.05677v2,
   https://arxiv.org/abs/2111.05677, DOI: https://doi.org/10.1088/1751-8121/ac6bcf.
   Copyright © 2021 Sergio Albeverio, Alexander K. Motovilov (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05677.MaximalAngle
public import Papers.arxiv_2111_05677.ProjectionPath

/-!
# Two-Level Quantum System Evolution and Sharpness of Subspace Speed Limits

This module formalizes Example 3.10 (`\label{exmpl}`, eqs. (3.25)–(3.31)) of Sergio Albeverio and
Alexander K. Motovilov, *Optimal bounds on the speed of subspace evolution* (`arXiv:2111.05677v2`):

1. **Two-level quantum system Hamiltonian and initial state (`\label{exmpl}`, lines 1121–1134)**:
   given orthonormal vectors `e₁, e₂` in a complex Hilbert space `H` and real binding energies
   `E₁, E₂ : ℝ`, using Mathlib's canonical rank-one operator `InnerProductSpace.rankOne ℂ v u`
   (`x ↦ ⟪u, x⟫_ℂ • v`), we define the two-level Hamiltonian
   `twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ = E₁ • rankOne ℂ e₁ e₁ + E₂ • rankOne ℂ e₂ e₂`
   and its unbounded partial linear map counterpart `twoLevelHamiltonianPMap e₁ e₂ E₁ E₂` with
   domain `⊤`, prove their self-adjointness, and define the normalized superposition state
   `twoLevelInitialState e₁ e₂ = (√2)⁻¹ • (e₁ + e₂)` and the one-dimensional initial subspace
   `twoLevelSubspace e₁ e₂ = ℂ ∙ twoLevelInitialState e₁ e₂` (`P₀`), expanding `P₀.starProjection`
   into the four rank-one `InnerProductSpace.rankOne ℂ` terms.
2. **Commutator formula, operator norm, and energy dispersion (`\label{HPex}`, `\label{HPexnorm}`,
   `\label{HPnormEE}`, eqs. (3.25)–(3.27), lines 1135–1148)**:
   - `[H, P₀] = ((E₂ - E₁) / 2) (rankOne ℂ e₂ e₁ - rankOne ℂ e₁ e₂)`, both as a continuous
     linear map commutator and via `pathCommutatorPMap` at `t = 0`;
   - `V_{H, P₀} = ‖[H, P₀]‖ = |E₂ - E₁| / 2`, both for the operator norm and for the unit-sphere
     supremum of `‖pathCommutatorPMap ... 0 f‖`;
   - `‖H e‖ ^ 2 = (E₁ ^ 2 + E₂ ^ 2) / 2`, `⟪H e, e⟫_ℂ = (E₁ + E₂) / 2`, and
     `√(‖H e‖ ^ 2 - (Re ⟪H e, e⟫_ℂ) ^ 2) = |E₂ - E₁| / 2 = ‖[H, P₀]‖`.
3. **Evolving projection path, difference operator, eigenvalues, and maximal angle (`\label{Ptau}`,
   `\label{Pst}`, `\label{lampm}`, `\label{ThetEx}`, eqs. (3.28)–(3.31), lines 1149–1180)**:
   - stationary-state phase evolution `schrodingerUnitary A hA τ e_k = exp(-i E_k τ) • e_k`;
   - explicit four-term expansion of `P_τ = projectionPath A hA (twoLevelSubspace e₁ e₂) τ`;
   - explicit off-diagonal rank-two expansion of `P_t - P_s`;
   - explicit orthonormal eigenvectors `v_+` and `v_-` in `span ℂ {e₁, e₂}` of `P_t - P_s` with
     eigenvalues `±sin(|E₂ - E₁| / 2 * |t - s|)` and operator norm
     `‖P_t - P_s‖ = |sin(|E₂ - E₁| / 2 * |t - s|)|`;
   - exact maximal angle identity
     `ϑ(P_s, P_t) = |E₂ - E₁| / 2 * |t - s|` whenever `|E₂ - E₁| / 2 * |t - s| ≤ π / 2`;
   - canonical two-dimensional Hilbert space realization on `EuclideanSpace ℂ (Fin 2)` with
     `e₁ = EuclideanSpace.single 0 1`, `e₂ = EuclideanSpace.single 1 1`, and
     `Submodule.span ℂ {e₁, e₂} = ⊤`.

All declarations live in `namespace Papers.arxiv_2111_05677`.

## Main declarations

* `norm_add_smul_sq_of_orthonormal`, `norm_inner_sq_add_norm_inner_sq_le`,
  `opNorm_smul_rankOne_add_smul_rankOne_swap`, `opNorm_rankOne_sub_rankOne_swap`.
* `twoLevelHamiltonianCLM`, `twoLevelHamiltonianCLM_def`,
  `twoLevelHamiltonianCLM_apply`, `twoLevelHamiltonianCLM_apply_left`,
  `twoLevelHamiltonianCLM_apply_right`,
  `isSelfAdjoint_twoLevelHamiltonianCLM`.
* `twoLevelHamiltonianPMap`, `twoLevelHamiltonianPMap_def`,
  `twoLevelHamiltonianPMap_domain`, `twoLevelHamiltonianPMap_apply`,
  `isSelfAdjoint_twoLevelHamiltonianPMap`.
* `twoLevelInitialState`, `twoLevelInitialState_def`,
  `norm_twoLevelInitialState`, `twoLevelSubspace`,
  `twoLevelSubspace_def`, `instHasOrthogonalProjectionTwoLevelSubspace`,
  `starProjection_twoLevelSubspace_eq_rankOne`,
  `starProjection_twoLevelSubspace`.
* `twoLevelHamiltonianCLM_commutator_starProjection`,
  `twoLevelHamiltonianCLM_commutator_starProjection_apply`,
  `pathCommutatorPMap_twoLevelHamiltonianPMap_zero_apply`,
  `opNorm_twoLevelHamiltonianCLM_commutator_starProjection`,
  `sSup_norm_pathCommutatorPMap_twoLevelHamiltonianPMap_zero`.
* `norm_twoLevelHamiltonianCLM_initialState_sq`,
  `inner_twoLevelHamiltonianCLM_initialState`,
  `sqrt_norm_twoLevelHamiltonianCLM_initialState_sq_sub_inner_sq`,
  `opNorm_twoLevelHamiltonianCLM_commutator_eq_sqrt_variance`.
* `schrodingerUnitary_apply_of_eigenvalue`,
  `schrodingerUnitary_twoLevelHamiltonianPMap_left`,
  `schrodingerUnitary_twoLevelHamiltonianPMap_right`,
  `projectionPath_twoLevelSubspace`,
  `projectionPath_twoLevelSubspace_sub`.
* `twoLevelDiffPhase`, `twoLevelDiffEigenvecPos`,
  `twoLevelDiffEigenvecNeg`,
  `projectionPath_twoLevelSubspace_sub_apply_eigenvecPos`,
  `projectionPath_twoLevelSubspace_sub_apply_eigenvecNeg`,
  `opNorm_projectionPath_twoLevelSubspace_sub`,
  `projectionGap_subspacePath_twoLevelSubspace`,
  `maxPrincipalAngle_subspacePath_twoLevelSubspace`.
* `twoLevelBasisLeft`, `twoLevelBasisRight`,
  `span_twoLevelBasis_eq_top`,
  `maxPrincipalAngle_subspacePath_twoLevelBasis`.

## Source correspondence

Cites `main.tex` (Example 3.10, `\label{exmpl}`,
`arXiv:2111.05677v2`, lines 1121–1180):
* `\label{exmpl}` (lines 1121–1134): `twoLevelHamiltonianCLM`,
  `twoLevelHamiltonianPMap`, `isSelfAdjoint_twoLevelHamiltonianCLM`,
  `isSelfAdjoint_twoLevelHamiltonianPMap`, `twoLevelInitialState`,
  `norm_twoLevelInitialState`, `twoLevelSubspace`,
  `starProjection_twoLevelSubspace_eq_rankOne`,
  `starProjection_twoLevelSubspace`, `span_twoLevelBasis_eq_top`.
* `\label{HPex}` (eq. (3.25), lines 1135–1138):
  `twoLevelHamiltonianCLM_commutator_starProjection`,
  `twoLevelHamiltonianCLM_commutator_starProjection_apply`,
  `pathCommutatorPMap_twoLevelHamiltonianPMap_zero_apply`.
* `\label{HPexnorm}` (eq. (3.26), lines 1139–1143):
  `opNorm_twoLevelHamiltonianCLM_commutator_starProjection`,
  `sSup_norm_pathCommutatorPMap_twoLevelHamiltonianPMap_zero`.
* `\label{HPnormEE}` (eq. (3.27), lines 1144–1148):
  `norm_twoLevelHamiltonianCLM_initialState_sq`,
  `inner_twoLevelHamiltonianCLM_initialState`,
  `sqrt_norm_twoLevelHamiltonianCLM_initialState_sq_sub_inner_sq`,
  `opNorm_twoLevelHamiltonianCLM_commutator_eq_sqrt_variance`.
* `\label{Ptau}` (eq. (3.28), lines 1149–1160):
  `schrodingerUnitary_apply_of_eigenvalue`,
  `schrodingerUnitary_twoLevelHamiltonianPMap_left`,
  `schrodingerUnitary_twoLevelHamiltonianPMap_right`,
  `projectionPath_twoLevelSubspace`.
* `\label{Pst}` (eq. (3.29), lines 1161–1167):
  `projectionPath_twoLevelSubspace_sub`.
* `\label{lampm}` (eq. (3.30), lines 1168–1173):
  `twoLevelDiffEigenvecPos`, `twoLevelDiffEigenvecNeg`,
  `projectionPath_twoLevelSubspace_sub_apply_eigenvecPos`,
  `projectionPath_twoLevelSubspace_sub_apply_eigenvecNeg`,
  `opNorm_projectionPath_twoLevelSubspace_sub`.
* `\label{ThetEx}` (eq. (3.31), lines 1174–1180):
  `maxPrincipalAngle_subspacePath_twoLevelSubspace`,
  `maxPrincipalAngle_subspacePath_twoLevelBasis`.

-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2111_05677

open LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Rank-one operators and two-dimensional orthonormal plane norms -/

section RankOneNorms

private lemma twoLevel_inner_self_eq_one {u : H} (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  simp [hu]

private lemma twoLevel_inner_eq_zero_symm {u v : H} (h : ⟪u, v⟫_ℂ = 0) : ⟪v, u⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h, _root_.map_zero]

private lemma starProjection_span_singleton_of_norm_eq_one {u : H} (hu : ‖u‖ = 1) :
    (Submodule.span ℂ {u}).starProjection = InnerProductSpace.rankOne ℂ u u := by
  ext x
  simp [Submodule.starProjection_unit_singleton ℂ hu, InnerProductSpace.rankOne_apply]

/-- Pythagorean norm identity for linear combinations of two orthonormal vectors `e₁, e₂`. -/
theorem norm_add_smul_sq_of_orthonormal {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (c₁ c₂ : ℂ) :
    ‖c₁ • e₁ + c₂ • e₂‖ ^ 2 = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
  have h12 : ⟪c₁ • e₁, c₂ • e₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, he₁₂, mul_zero, mul_zero]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c₁ • e₁) (c₂ • e₂) h12,
    norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, sq, sq]

/-- Pythagorean norm identity for differences of scalar multiples of two orthonormal vectors. -/
private lemma norm_sub_smul_sq_of_orthonormal {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (c₁ c₂ : ℂ) :
    ‖c₁ • e₁ - c₂ • e₂‖ ^ 2 = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
  rw [sub_eq_add_neg, ← neg_smul, norm_add_smul_sq_of_orthonormal he₁ he₂ he₁₂, norm_neg]

/-- Bessel's inequality for two orthonormal vectors `e₁, e₂ : H`. -/
theorem norm_inner_sq_add_norm_inner_sq_le {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (x : H) :
    ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set p : H := ⟪e₁, x⟫_ℂ • e₁ + ⟪e₂, x⟫_ℂ • e₂
  set r : H := x - p
  have hp_sq : ‖p‖ ^ 2 = ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 :=
    norm_add_smul_sq_of_orthonormal he₁ he₂ he₁₂ _ _
  have h1 : ⟪e₁, r⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      twoLevel_inner_self_eq_one he₁, he₁₂, mul_one, mul_zero, add_zero, sub_self]
  have h2 : ⟪e₂, r⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      twoLevel_inner_eq_zero_symm he₁₂, twoLevel_inner_self_eq_one he₂, mul_zero, mul_one,
      zero_add, sub_self]
  have hpr : ⟪p, r⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2, mul_zero, mul_zero, add_zero]
  have hx_eq : x = p + r := by simp [r]
  have hx_sq : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
    rw [hx_eq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p r hpr, ← sq, ← sq]
  linarith [sq_nonneg ‖r‖]

/-- For orthonormal vectors `e₁, e₂ : H` and scalars `c₁, c₂ : ℂ` with `‖c₁‖ = r` and `‖c₂‖ = r`,
the rank-two off-diagonal operator `c₁ • rankOne ℂ e₂ e₁ + c₂ • rankOne ℂ e₁ e₂` has operator
norm `r`. -/
theorem opNorm_smul_rankOne_add_smul_rankOne_swap {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    {c₁ c₂ : ℂ} {r : ℝ} (hc₁ : ‖c₁‖ = r) (hc₂ : ‖c₂‖ = r) :
    ‖c₁ • InnerProductSpace.rankOne ℂ e₂ e₁ + c₂ • InnerProductSpace.rankOne ℂ e₁ e₂‖ = r := by
  have hr : 0 ≤ r := hc₁ ▸ norm_nonneg c₁
  set T : H →L[ℂ] H :=
    c₁ • InnerProductSpace.rankOne ℂ e₂ e₁ + c₂ • InnerProductSpace.rankOne ℂ e₁ e₂
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound hr fun x ↦ ?_
    have hTx : T x = (c₂ * ⟪e₂, x⟫_ℂ) • e₁ + (c₁ * ⟪e₁, x⟫_ℂ) • e₂ := by
      simp [T, InnerProductSpace.rankOne_apply, smul_smul, add_comm]
    have hsq : ‖T x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
      rw [hTx, norm_add_smul_sq_of_orthonormal he₁ he₂ he₁₂, norm_mul, norm_mul, hc₁, hc₂,
        mul_pow, mul_pow, mul_pow, ← mul_add, add_comm (‖⟪e₂, x⟫_ℂ‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (norm_inner_sq_add_norm_inner_sq_le he₁ he₂ he₁₂ x)
        (sq_nonneg r)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)) two_ne_zero).1 hsq
  · have hTe₁ : T e₁ = c₁ • e₂ := by
      simp [T, InnerProductSpace.rankOne_apply, he₁, twoLevel_inner_eq_zero_symm he₁₂]
    have hle := T.le_opNorm e₁
    rwa [hTe₁, norm_smul, he₂, mul_one, hc₁, he₁, mul_one] at hle

/-- For orthonormal vectors `e₁, e₂ : H`,
`‖InnerProductSpace.rankOne ℂ e₂ e₁ - InnerProductSpace.rankOne ℂ e₁ e₂‖ = 1`. -/
theorem opNorm_rankOne_sub_rankOne_swap {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) :
    ‖InnerProductSpace.rankOne ℂ e₂ e₁ - InnerProductSpace.rankOne ℂ e₁ e₂‖ = 1 := by
  have h : InnerProductSpace.rankOne ℂ e₂ e₁ - InnerProductSpace.rankOne ℂ e₁ e₂ =
      (1 : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₁ +
        (-1 : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₂ := by
    simp [sub_eq_add_neg]
  rw [h]
  exact opNorm_smul_rankOne_add_smul_rankOne_swap he₁ he₂ he₁₂ norm_one
    (by rw [norm_neg, norm_one])

end RankOneNorms

/-! ### Part 1: Two-level quantum system Hamiltonian and initial state (`\label{exmpl}`) -/

section TwoLevelHamiltonian

/-- The two-level quantum system Hamiltonian
`H = E₁ ⟨·, e₁⟩ e₁ + E₂ ⟨·, e₂⟩ e₂` as a continuous linear operator on `H`
(Example 3.10, `\label{exmpl}`, lines 1126–1129). -/
def twoLevelHamiltonianCLM (e₁ e₂ : H) (E₁ E₂ : ℝ) : H →L[ℂ] H :=
  (E₁ : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁ +
    (E₂ : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂

/-- Definitional expansion of `twoLevelHamiltonianCLM`. -/
theorem twoLevelHamiltonianCLM_def (e₁ e₂ : H) (E₁ E₂ : ℝ) :
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ =
      (E₁ : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁ +
        (E₂ : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂ := rfl

@[simp, grind =]
theorem twoLevelHamiltonianCLM_apply (e₁ e₂ : H) (E₁ E₂ : ℝ) (x : H) :
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ x =
      ((E₁ : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ + ((E₂ : ℂ) * ⟪e₂, x⟫_ℂ) • e₂ := by
  rw [twoLevelHamiltonianCLM_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, smul_smul, smul_smul]

/-- The bound state `e₁` is an eigenvector of `twoLevelHamiltonianCLM e₁ e₂ E₁ E₂` with
eigenvalue `E₁`. -/
theorem twoLevelHamiltonianCLM_apply_left {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (E₁ E₂ : ℝ) :
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ e₁ = (E₁ : ℂ) • e₁ := by
  rw [twoLevelHamiltonianCLM_apply, twoLevel_inner_self_eq_one he₁,
    twoLevel_inner_eq_zero_symm he₁₂, mul_one, mul_zero, zero_smul, add_zero]

/-- The bound state `e₂` is an eigenvector of `twoLevelHamiltonianCLM e₁ e₂ E₁ E₂` with
eigenvalue `E₂`. -/
theorem twoLevelHamiltonianCLM_apply_right {e₁ e₂ : H} (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (E₁ E₂ : ℝ) :
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ e₂ = (E₂ : ℂ) • e₂ := by
  rw [twoLevelHamiltonianCLM_apply, he₁₂, twoLevel_inner_self_eq_one he₂,
    mul_zero, mul_one, zero_smul, zero_add]

@[simp]
theorem adjoint_twoLevelHamiltonianCLM [CompleteSpace H] (e₁ e₂ : H) (E₁ E₂ : ℝ) :
    ContinuousLinearMap.adjoint (twoLevelHamiltonianCLM e₁ e₂ E₁ E₂) =
      twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ := by
  rw [twoLevelHamiltonianCLM_def, _root_.map_add, ContinuousLinearMap.adjoint.map_smulₛₗ,
    ContinuousLinearMap.adjoint.map_smulₛₗ, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.adjoint_rankOne, Complex.conj_ofReal, Complex.conj_ofReal]

/-- The two-level Hamiltonian `twoLevelHamiltonianCLM e₁ e₂ E₁ E₂` is self-adjoint as a bounded
operator on `H`. -/
theorem isSelfAdjoint_twoLevelHamiltonianCLM [CompleteSpace H] (e₁ e₂ : H) (E₁ E₂ : ℝ) :
    _root_.IsSelfAdjoint (twoLevelHamiltonianCLM e₁ e₂ E₁ E₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact adjoint_twoLevelHamiltonianCLM e₁ e₂ E₁ E₂

/-- The two-level quantum system Hamiltonian bundled as a partial linear map on `H` with domain `⊤`
(Example 3.10, `\label{exmpl}`). -/
def twoLevelHamiltonianPMap (e₁ e₂ : H) (E₁ E₂ : ℝ) : H →ₗ.[ℂ] H :=
  (twoLevelHamiltonianCLM e₁ e₂ E₁ E₂).toLinearMap.toPMap ⊤

/-- Definitional expansion of `twoLevelHamiltonianPMap`. -/
theorem twoLevelHamiltonianPMap_def (e₁ e₂ : H) (E₁ E₂ : ℝ) :
    twoLevelHamiltonianPMap e₁ e₂ E₁ E₂ =
      (twoLevelHamiltonianCLM e₁ e₂ E₁ E₂).toLinearMap.toPMap ⊤ := rfl

@[simp, grind =]
theorem twoLevelHamiltonianPMap_domain (e₁ e₂ : H) (E₁ E₂ : ℝ) :
    (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain = ⊤ := rfl

@[simp, grind =]
theorem twoLevelHamiltonianPMap_apply (e₁ e₂ : H) (E₁ E₂ : ℝ)
    (x : (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain) :
    twoLevelHamiltonianPMap e₁ e₂ E₁ E₂ x = twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (x : H) := rfl

theorem twoLevelHamiltonianPMap_apply_left {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (E₁ E₂ : ℝ) :
    twoLevelHamiltonianPMap e₁ e₂ E₁ E₂ ⟨e₁, trivial⟩ = (E₁ : ℂ) • e₁ :=
  twoLevelHamiltonianCLM_apply_left he₁ he₁₂ E₁ E₂

theorem twoLevelHamiltonianPMap_apply_right {e₁ e₂ : H} (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (E₁ E₂ : ℝ) :
    twoLevelHamiltonianPMap e₁ e₂ E₁ E₂ ⟨e₂, trivial⟩ = (E₂ : ℂ) • e₂ :=
  twoLevelHamiltonianCLM_apply_right he₂ he₁₂ E₁ E₂

/-- The two-level Hamiltonian `twoLevelHamiltonianPMap e₁ e₂ E₁ E₂` is self-adjoint as a partial
linear operator on `H`. -/
theorem isSelfAdjoint_twoLevelHamiltonianPMap [CompleteSpace H] (e₁ e₂ : H) (E₁ E₂ : ℝ) :
    _root_.IsSelfAdjoint (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) :=
  isSelfAdjoint_toPMap_top (isSelfAdjoint_twoLevelHamiltonianCLM e₁ e₂ E₁ E₂)

/-- The initial pure-state vector `e = (1 / √2) (e₁ + e₂)` of the two-level quantum system
(Example 3.10, `\label{exmpl}`, lines 1131–1133). -/
def twoLevelInitialState (e₁ e₂ : H) : H :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₁ + e₂)

/-- Definitional expansion of `twoLevelInitialState`. -/
theorem twoLevelInitialState_def (e₁ e₂ : H) :
    twoLevelInitialState e₁ e₂ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₁ + e₂) := rfl

/-- The initial state `twoLevelInitialState e₁ e₂ = (1 / √2)(e₁ + e₂)` is a unit vector when
`e₁, e₂` are orthonormal. -/
theorem norm_twoLevelInitialState {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) :
    ‖twoLevelInitialState e₁ e₂‖ = 1 := by
  have h12 : ‖e₁ + e₂‖ ^ 2 = 2 := by
    have h := norm_add_smul_sq_of_orthonormal he₁ he₂ he₁₂ 1 1
    norm_num at h
    exact h
  have hnorm_add : ‖e₁ + e₂‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (e₁ + e₂)), h12]
  rw [twoLevelInitialState_def, norm_smul, hnorm_add, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

theorem inner_left_twoLevelInitialState {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) :
    ⟪e₁, twoLevelInitialState e₁ e₂⟫_ℂ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  rw [twoLevelInitialState_def, inner_smul_right, inner_add_right,
    twoLevel_inner_self_eq_one he₁, he₁₂, add_zero, mul_one]

theorem inner_right_twoLevelInitialState {e₁ e₂ : H} (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) :
    ⟪e₂, twoLevelInitialState e₁ e₂⟫_ℂ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  rw [twoLevelInitialState_def, inner_smul_right, inner_add_right,
    twoLevel_inner_eq_zero_symm he₁₂, twoLevel_inner_self_eq_one he₂, zero_add, mul_one]

/-- The one-dimensional initial subspace `P₀ = ℂ ∙ e` spanned by `twoLevelInitialState e₁ e₂`
(Example 3.10, `\label{exmpl}`, lines 1131–1133). -/
def twoLevelSubspace (e₁ e₂ : H) : Submodule ℂ H :=
  Submodule.span ℂ {twoLevelInitialState e₁ e₂}

/-- Definitional expansion of `twoLevelSubspace`. -/
theorem twoLevelSubspace_def (e₁ e₂ : H) :
    twoLevelSubspace e₁ e₂ = Submodule.span ℂ {twoLevelInitialState e₁ e₂} := rfl

scoped instance instHasOrthogonalProjectionTwoLevelSubspace (e₁ e₂ : H) :
    (twoLevelSubspace e₁ e₂).HasOrthogonalProjection := by
  rw [twoLevelSubspace_def]
  infer_instance

/-- The orthogonal projection `(twoLevelSubspace e₁ e₂).starProjection` onto `P₀` equals the
rank-one projection `InnerProductSpace.rankOne ℂ (twoLevelInitialState e₁ e₂)
(twoLevelInitialState e₁ e₂)`. -/
theorem starProjection_twoLevelSubspace_eq_rankOne {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) :
    (twoLevelSubspace e₁ e₂).starProjection =
      InnerProductSpace.rankOne ℂ (twoLevelInitialState e₁ e₂) (twoLevelInitialState e₁ e₂) :=
  starProjection_span_singleton_of_norm_eq_one (norm_twoLevelInitialState he₁ he₂ he₁₂)

/-- Four-term rank-one expansion of the initial orthogonal projection `P₀.starProjection`:
`P₀ = (1 / 2) (|e₁⟩⟨e₁| + |e₂⟩⟨e₁| + |e₁⟩⟨e₂| + |e₂⟩⟨e₂|)`. -/
theorem starProjection_twoLevelSubspace {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) :
    (twoLevelSubspace e₁ e₂).starProjection =
      (2⁻¹ : ℂ) •
        (InnerProductSpace.rankOne ℂ e₁ e₁ + InnerProductSpace.rankOne ℂ e₂ e₁ +
          InnerProductSpace.rankOne ℂ e₁ e₂ + InnerProductSpace.rankOne ℂ e₂ e₂) := by
  rw [starProjection_twoLevelSubspace_eq_rankOne he₁ he₂ he₁₂, twoLevelInitialState_def]
  have hsqrt : starRingEnd ℂ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext x
  simp only [_root_.smul_apply, _root_.add_apply, InnerProductSpace.rankOne_apply,
    inner_add_left, inner_smul_left, smul_add, add_mul, smul_smul]
  have h1 : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ⟪e₁, x⟫_ℂ * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
      (2⁻¹ : ℂ) * ⟪e₁, x⟫_ℂ := by
    rw [mul_right_comm, hsqrt]
  have h2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ⟪e₂, x⟫_ℂ * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
      (2⁻¹ : ℂ) * ⟪e₂, x⟫_ℂ := by
    rw [mul_right_comm, hsqrt]
  rw [h1, h2]
  module

end TwoLevelHamiltonian

/-! ### Part 2: Commutator formula, operator norm, and energy dispersion
(`\label{HPex}`, `\label{HPexnorm}`, `\label{HPnormEE}`, eqs. (3.25)–(3.27)) -/

section CommutatorAndDispersion

/-- **Equation `\eqref{HPex}` (operator form, eq. (3.25))**:
`[H, P₀] = ((E₂ - E₁) / 2) (|e₂⟩⟨e₁| - |e₁⟩⟨e₂|)`. -/
theorem twoLevelHamiltonianCLM_commutator_starProjection {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
        (twoLevelSubspace e₁ e₂).starProjection ∘L twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ =
      (((E₂ - E₁) / 2 : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ e₂ e₁ - InnerProductSpace.rankOne ℂ e₁ e₂) := by
  have he₁_inner : ⟪e₁, e₁⟫_ℂ = 1 := twoLevel_inner_self_eq_one he₁
  have he₂_inner : ⟪e₂, e₂⟫_ℂ = 1 := twoLevel_inner_self_eq_one he₂
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := twoLevel_inner_eq_zero_symm he₁₂
  ext x
  rw [starProjection_twoLevelSubspace he₁ he₂ he₁₂]
  simp only [twoLevelHamiltonianCLM_def, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.add_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
    he₁_inner, he₂_inner, he₁₂, he₂₁, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  module

/-- **Equation `\eqref{HPex}` (pointwise form, eq. (3.25))**:
for every `x : H`, `[H, P₀] x = ((E₂ - E₁) / 2) (⟪e₁, x⟫_ℂ • e₂ - ⟪e₂, x⟫_ℂ • e₁)`. -/
theorem twoLevelHamiltonianCLM_commutator_starProjection_apply {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) (x : H) :
    (twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
        (twoLevelSubspace e₁ e₂).starProjection ∘L twoLevelHamiltonianCLM e₁ e₂ E₁ E₂) x =
      (((E₂ - E₁) / 2 : ℝ) : ℂ) • (⟪e₁, x⟫_ℂ • e₂ - ⟪e₂, x⟫_ℂ • e₁) := by
  rw [twoLevelHamiltonianCLM_commutator_starProjection he₁ he₂ he₁₂ E₁ E₂]
  simp [InnerProductSpace.rankOne_apply]

/-- **Equation `\eqref{HPex}` (`pathCommutatorPMap` form, eq. (3.25))**:
at time `t = 0`, `pathCommutatorPMap` of `twoLevelHamiltonianPMap e₁ e₂ E₁ E₂` and
`twoLevelSubspace e₁ e₂` evaluates on any `x : H` to
`(((E₂ - E₁) / 2 : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ e₂ e₁ -
  InnerProductSpace.rankOne ℂ e₁ e₂) x`. -/
theorem pathCommutatorPMap_twoLevelHamiltonianPMap_zero_apply [CompleteSpace H] {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ)
    (hdom : ∀ f ∈ (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain,
      (twoLevelSubspace e₁ e₂).starProjection f ∈ (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain)
    (x : H) :
    pathCommutatorPMap (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) hdom 0 ⟨x, trivial⟩ =
      (((E₂ - E₁) / 2 : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ e₂ e₁ - InnerProductSpace.rankOne ℂ e₁ e₂) x := by
  refine (pathCommutatorPMap_zero_apply (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (twoLevelSubspace e₁ e₂) hdom ⟨x, trivial⟩).trans ?_
  change (twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
      (twoLevelSubspace e₁ e₂).starProjection ∘L twoLevelHamiltonianCLM e₁ e₂ E₁ E₂) x = _
  rw [twoLevelHamiltonianCLM_commutator_starProjection he₁ he₂ he₁₂ E₁ E₂, _root_.smul_apply]

/-- Pointwise inner-product expansion of `pathCommutatorPMap` at `t = 0` for the two-level
Hamiltonian (`\label{HPex}`, eq. (3.25)). -/
theorem pathCommutatorPMap_twoLevelHamiltonianPMap_zero_apply' [CompleteSpace H] {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ)
    (hdom : ∀ f ∈ (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain,
      (twoLevelSubspace e₁ e₂).starProjection f ∈ (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain)
    (x : H) :
    pathCommutatorPMap (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) hdom 0 ⟨x, trivial⟩ =
      (((E₂ - E₁) / 2 : ℝ) : ℂ) • (⟪e₁, x⟫_ℂ • e₂ - ⟪e₂, x⟫_ℂ • e₁) := by
  rw [pathCommutatorPMap_twoLevelHamiltonianPMap_zero_apply he₁ he₂ he₁₂ E₁ E₂ hdom x]
  simp [InnerProductSpace.rankOne_apply]

/-- **Equation `\eqref{HPexnorm}` (operator-norm form, eq. (3.26))**:
`‖[H, P₀]‖ = |E₂ - E₁| / 2`. -/
theorem opNorm_twoLevelHamiltonianCLM_commutator_starProjection {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    ‖twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
        (twoLevelSubspace e₁ e₂).starProjection ∘L twoLevelHamiltonianCLM e₁ e₂ E₁ E₂‖ =
      |E₂ - E₁| / 2 := by
  rw [twoLevelHamiltonianCLM_commutator_starProjection he₁ he₂ he₁₂ E₁ E₂, norm_smul,
    opNorm_rankOne_sub_rankOne_swap he₁ he₂ he₁₂, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_two]

/-- **Equation `\eqref{HPexnorm}` (`pathCommutatorPMap` unit-sphere supremum form, eq. (3.26))**:
the supremum of `‖pathCommutatorPMap ... 0 f‖` over all unit vectors `f` in the domain of
`twoLevelHamiltonianPMap e₁ e₂ E₁ E₂` equals `|E₂ - E₁| / 2`. -/
theorem sSup_norm_pathCommutatorPMap_twoLevelHamiltonianPMap_zero [CompleteSpace H] {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ)
    (hdom : ∀ f ∈ (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain,
      (twoLevelSubspace e₁ e₂).starProjection f ∈ (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain) :
    sSup ((fun f : (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain ↦
        ‖pathCommutatorPMap (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
          (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
          (twoLevelSubspace e₁ e₂) hdom 0 f‖) '' {f | ‖(f : H)‖ = 1}) =
      |E₂ - E₁| / 2 := by
  set C : H →L[ℂ] H :=
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
      (twoLevelSubspace e₁ e₂).starProjection ∘L twoLevelHamiltonianCLM e₁ e₂ E₁ E₂
  set S : Set (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain := {f | ‖(f : H)‖ = 1}
  have hS_ne : S.Nonempty := ⟨⟨e₁, trivial⟩, he₁⟩
  have hC_apply : ∀ f : (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain,
      pathCommutatorPMap (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) hdom 0 f = C (f : H) := fun f ↦
    pathCommutatorPMap_zero_apply (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
      (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
      (twoLevelSubspace e₁ e₂) hdom f
  have hbdd : BddAbove ((fun f : (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain ↦
      ‖pathCommutatorPMap (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) hdom 0 f‖) '' S) := by
    refine ⟨‖C‖, ?_⟩
    rintro _ ⟨f, hfS, rfl⟩
    dsimp only
    rw [hC_apply f]
    have hle := C.le_opNorm (f : H)
    rwa [hfS, mul_one] at hle
  refine le_antisymm (csSup_le (hS_ne.image _) ?_) ?_
  · rintro _ ⟨f, hfS, rfl⟩
    dsimp only
    rw [hC_apply f, ← opNorm_twoLevelHamiltonianCLM_commutator_starProjection he₁ he₂ he₁₂ E₁ E₂]
    have hle := C.le_opNorm (f : H)
    rwa [hfS, mul_one] at hle
  · have he₁_mem : (⟨e₁, trivial⟩ : (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂).domain) ∈ S := he₁
    have hle := le_csSup hbdd ⟨⟨e₁, trivial⟩, he₁_mem, rfl⟩
    dsimp only at hle
    rw [hC_apply ⟨e₁, trivial⟩] at hle
    change ‖(twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
        (twoLevelSubspace e₁ e₂).starProjection ∘L
          twoLevelHamiltonianCLM e₁ e₂ E₁ E₂) e₁‖ ≤ _ at hle
    rw [twoLevelHamiltonianCLM_commutator_starProjection_apply he₁ he₂ he₁₂ E₁ E₂ e₁,
      twoLevel_inner_self_eq_one he₁, twoLevel_inner_eq_zero_symm he₁₂, one_smul, zero_smul,
      sub_zero, norm_smul, he₂, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_two] at hle
    exact hle

/-- Action of the two-level Hamiltonian on the initial state `e = (1 / √2)(e₁ + e₂)`:
`H e = (1 / √2) (E₁ e₁ + E₂ e₂)`. -/
theorem twoLevelHamiltonianCLM_apply_initialState {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ((E₁ : ℂ) • e₁ + (E₂ : ℂ) • e₂) := by
  rw [twoLevelInitialState_def, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add,
    twoLevelHamiltonianCLM_apply_left he₁ he₁₂ E₁ E₂,
    twoLevelHamiltonianCLM_apply_right he₂ he₁₂ E₁ E₂]

/-- **First identity in `\eqref{HPnormEE}` (eq. (3.27))**:
for `e = twoLevelInitialState e₁ e₂`, `‖H e‖ ^ 2 = (E₁ ^ 2 + E₂ ^ 2) / 2`. -/
theorem norm_twoLevelHamiltonianCLM_initialState_sq {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    ‖twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂)‖ ^ 2 =
      (E₁ ^ 2 + E₂ ^ 2) / 2 := by
  rw [twoLevelHamiltonianCLM_apply_initialState he₁ he₂ he₁₂ E₁ E₂, norm_smul, mul_pow,
    norm_add_smul_sq_of_orthonormal he₁ he₂ he₁₂]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **Second identity in `\eqref{HPnormEE}` (eq. (3.27))**:
for `e = twoLevelInitialState e₁ e₂`, `⟪H e, e⟫_ℂ = ((E₁ + E₂) / 2 : ℝ)`. -/
theorem inner_twoLevelHamiltonianCLM_initialState {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    ⟪twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂),
      twoLevelInitialState e₁ e₂⟫_ℂ = (((E₁ + E₂) / 2 : ℝ) : ℂ) := by
  have he₁_inner : ⟪e₁, e₁⟫_ℂ = 1 := twoLevel_inner_self_eq_one he₁
  have he₂_inner : ⟪e₂, e₂⟫_ℂ = 1 := twoLevel_inner_self_eq_one he₂
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := twoLevel_inner_eq_zero_symm he₁₂
  rw [twoLevelHamiltonianCLM_apply_initialState he₁ he₂ he₁₂ E₁ E₂, twoLevelInitialState_def,
    inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
  simp only [inner_add_left, inner_add_right, inner_smul_left, Complex.conj_ofReal,
    he₁_inner, he₂_inner, he₁₂, he₂₁, mul_one, mul_zero, add_zero, zero_add]
  rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- Real part of the expectation value `⟪H e, e⟫_ℂ` in the initial state `e`. -/
theorem re_inner_twoLevelHamiltonianCLM_initialState {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    RCLike.re ⟪twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂),
      twoLevelInitialState e₁ e₂⟫_ℂ = (E₁ + E₂) / 2 := by
  rw [inner_twoLevelHamiltonianCLM_initialState he₁ he₂ he₁₂ E₁ E₂]
  rfl

/-- **Equation `\eqref{HPnormEE}` (energy dispersion formula, eq. (3.27))**:
`√(‖H e‖ ^ 2 - (Re ⟪H e, e⟫_ℂ) ^ 2) = |E₂ - E₁| / 2`. -/
theorem sqrt_norm_twoLevelHamiltonianCLM_initialState_sq_sub_inner_sq {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    Real.sqrt
        (‖twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂)‖ ^ 2 -
          (RCLike.re ⟪twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂),
            twoLevelInitialState e₁ e₂⟫_ℂ) ^ 2) =
      |E₂ - E₁| / 2 := by
  rw [norm_twoLevelHamiltonianCLM_initialState_sq he₁ he₂ he₁₂ E₁ E₂,
    re_inner_twoLevelHamiltonianCLM_initialState he₁ he₂ he₁₂ E₁ E₂]
  have hident : (E₁ ^ 2 + E₂ ^ 2) / 2 - ((E₁ + E₂) / 2) ^ 2 = ((E₂ - E₁) / 2) ^ 2 := by ring
  rw [hident, Real.sqrt_sq_eq_abs, abs_div, abs_two]

/-- **Combined equation `\eqref{HPnormEE}` (eq. (3.27))**:
`‖[H, P₀]‖ = √(‖H e‖ ^ 2 - (Re ⟪H e, e⟫_ℂ) ^ 2)`. -/
theorem opNorm_twoLevelHamiltonianCLM_commutator_eq_sqrt_variance {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ : ℝ) :
    ‖twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ ∘L (twoLevelSubspace e₁ e₂).starProjection -
        (twoLevelSubspace e₁ e₂).starProjection ∘L twoLevelHamiltonianCLM e₁ e₂ E₁ E₂‖ =
      Real.sqrt
        (‖twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂)‖ ^ 2 -
          (RCLike.re ⟪twoLevelHamiltonianCLM e₁ e₂ E₁ E₂ (twoLevelInitialState e₁ e₂),
            twoLevelInitialState e₁ e₂⟫_ℂ) ^ 2) := by
  rw [opNorm_twoLevelHamiltonianCLM_commutator_starProjection he₁ he₂ he₁₂ E₁ E₂,
    sqrt_norm_twoLevelHamiltonianCLM_initialState_sq_sub_inner_sq he₁ he₂ he₁₂ E₁ E₂]

end CommutatorAndDispersion

/-! ### Part 3: Evolving projection path, difference operator, eigenvalues, and maximal angle
(`\label{Ptau}`, `\label{Pst}`, `\label{lampm}`, `\label{ThetEx}`, eqs. (3.28)–(3.31)) -/

section EvolutionAndMaximalAngle

/-- The unit-modulus phase factor `γ(E₁, E₂, s, t) ∈ ℂ` (`‖γ‖ = 1`) such that
`(1 / 2) (exp(-i(E₂ - E₁)t) - exp(-i(E₂ - E₁)s)) = sin(|E₂ - E₁| / 2 * |t - s|) * γ`. -/
def twoLevelDiffPhase (E₁ E₂ s t : ℝ) : ℂ :=
  (if 0 ≤ (E₂ - E₁) * (t - s) then (-Complex.I) else Complex.I) *
    Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ))

/-- Definitional expansion of `twoLevelDiffPhase`. -/
theorem twoLevelDiffPhase_def (E₁ E₂ s t : ℝ) :
    twoLevelDiffPhase E₁ E₂ s t =
      (if 0 ≤ (E₂ - E₁) * (t - s) then (-Complex.I) else Complex.I) *
        Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ)) := rfl

/-- The phase factor `twoLevelDiffPhase E₁ E₂ s t` has unit modulus (`‖γ‖ = 1`). -/
@[simp]
theorem norm_twoLevelDiffPhase (E₁ E₂ s t : ℝ) :
    ‖twoLevelDiffPhase E₁ E₂ s t‖ = 1 := by
  rw [twoLevelDiffPhase_def, norm_mul]
  have h1 : ‖if 0 ≤ (E₂ - E₁) * (t - s) then (-Complex.I) else Complex.I‖ = 1 := by
    split_ifs <;> simp
  have h2 : ‖Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  rw [h1, h2, mul_one]

theorem twoLevelDiffPhase_mul_star (E₁ E₂ s t : ℝ) :
    twoLevelDiffPhase E₁ E₂ s t * starRingEnd ℂ (twoLevelDiffPhase E₁ E₂ s t) = 1 := by
  simp [Complex.mul_conj', norm_twoLevelDiffPhase]

theorem star_mul_twoLevelDiffPhase (E₁ E₂ s t : ℝ) :
    starRingEnd ℂ (twoLevelDiffPhase E₁ E₂ s t) * twoLevelDiffPhase E₁ E₂ s t = 1 := by
  rw [mul_comm, twoLevelDiffPhase_mul_star]

/-- Trigonometric factorization of `(1 / 2) (exp(-i(E₂ - E₁)t) - exp(-i(E₂ - E₁)s))` into
`sin(|E₂ - E₁| / 2 * |t - s|) * twoLevelDiffPhase E₁ E₂ s t`. -/
theorem half_exp_neg_sub_eq_sin_mul_twoLevelDiffPhase (E₁ E₂ s t : ℝ) :
    (2⁻¹ : ℂ) *
        (Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (s : ℂ))) =
      (Real.sin (|E₂ - E₁| / 2 * |t - s|) : ℂ) * twoLevelDiffPhase E₁ E₂ s t := by
  set θ : ℝ := (E₂ - E₁) / 2 * (t - s)
  have h_signed :
      (2⁻¹ : ℂ) *
          (Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (s : ℂ))) =
        (Real.sin θ : ℂ) *
          ((-Complex.I) *
            Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have ht : -Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (t : ℂ) =
        (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ)) +
          (-(θ : ℂ) * Complex.I) := by
      simp only [θ]; push_cast; ring
    have hs : -Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (s : ℂ) =
        (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ)) +
          ((θ : ℂ) * Complex.I) := by
      simp only [θ]; push_cast; ring
    rw [ht, hs, Complex.exp_add, Complex.exp_add]
    set E : ℂ := Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (((t + s) / 2 : ℝ) : ℂ))
    set u : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
    set v : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (2⁻¹ : ℂ) * (E * u - E * v)
        = (u - v) * (Complex.I * (-Complex.I)) / 2 * E := by rw [hI2]; ring
      _ = (u - v) * Complex.I / 2 * (-Complex.I * E) := by ring
  have habs : |E₂ - E₁| / 2 * |t - s| = |θ| := by
    simp only [θ, abs_mul, abs_div, abs_two]
  rw [h_signed, habs, twoLevelDiffPhase_def]
  split_ifs with h0
  · have hθ : 0 ≤ θ := by
      simp only [θ]; linarith
    rw [abs_of_nonneg hθ]
  · have hθ : θ < 0 := by
      simp only [θ]; linarith [not_le.1 h0]
    rw [abs_of_neg hθ, Real.sin_neg, Complex.ofReal_neg]
    ring

/-- Conjugate trigonometric factorization of `(1 / 2) (exp(i(E₂ - E₁)t) - exp(i(E₂ - E₁)s))` into
`sin(|E₂ - E₁| / 2 * |t - s|) * star (twoLevelDiffPhase E₁ E₂ s t)`. -/
theorem half_exp_pos_sub_eq_sin_mul_star_twoLevelDiffPhase (E₁ E₂ s t : ℝ) :
    (2⁻¹ : ℂ) *
        (Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (s : ℂ))) =
      (Real.sin (|E₂ - E₁| / 2 * |t - s|) : ℂ) *
        starRingEnd ℂ (twoLevelDiffPhase E₁ E₂ s t) := by
  have h := congrArg (starRingEnd ℂ) (half_exp_neg_sub_eq_sin_mul_twoLevelDiffPhase E₁ E₂ s t)
  have hconj (r : ℝ) :
      (starRingEnd ℂ) (Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (r : ℂ))) =
        Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (r : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [_root_.map_mul, map_inv₀, map_ofNat, _root_.map_sub, hconj t, hconj s,
    _root_.map_mul, Complex.conj_ofReal] at h
  exact h

/-- The positive-eigenvalue unit eigenvector `v_+ = (1 / √2) (e₁ + γ • e₂) ∈ span ℂ {e₁, e₂}` of
`P_t - P_s` with eigenvalue `+sin(|E₂ - E₁| / 2 * |t - s|)` (`\label{lampm}`, eq. (3.30)). -/
def twoLevelDiffEigenvecPos (e₁ e₂ : H) (E₁ E₂ s t : ℝ) : H :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₁ + twoLevelDiffPhase E₁ E₂ s t • e₂)

/-- The negative-eigenvalue unit eigenvector `v_- = (1 / √2) (e₁ - γ • e₂) ∈ span ℂ {e₁, e₂}` of
`P_t - P_s` with eigenvalue `-sin(|E₂ - E₁| / 2 * |t - s|)` (`\label{lampm}`, eq. (3.30)). -/
def twoLevelDiffEigenvecNeg (e₁ e₂ : H) (E₁ E₂ s t : ℝ) : H :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₁ - twoLevelDiffPhase E₁ E₂ s t • e₂)

/-- Definitional expansion of `twoLevelDiffEigenvecPos`. -/
theorem twoLevelDiffEigenvecPos_def (e₁ e₂ : H) (E₁ E₂ s t : ℝ) :
    twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₁ + twoLevelDiffPhase E₁ E₂ s t • e₂) := rfl

/-- Definitional expansion of `twoLevelDiffEigenvecNeg`. -/
theorem twoLevelDiffEigenvecNeg_def (e₁ e₂ : H) (E₁ E₂ s t : ℝ) :
    twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₁ - twoLevelDiffPhase E₁ E₂ s t • e₂) := rfl

/-- `twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t` lies in `Submodule.span ℂ {e₁, e₂}`. -/
theorem twoLevelDiffEigenvecPos_mem_span (e₁ e₂ : H) (E₁ E₂ s t : ℝ) :
    twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t ∈ Submodule.span ℂ ({e₁, e₂} : Set H) := by
  rw [twoLevelDiffEigenvecPos_def]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- `twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t` lies in `Submodule.span ℂ {e₁, e₂}`. -/
theorem twoLevelDiffEigenvecNeg_mem_span (e₁ e₂ : H) (E₁ E₂ s t : ℝ) :
    twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t ∈ Submodule.span ℂ ({e₁, e₂} : Set H) := by
  rw [twoLevelDiffEigenvecNeg_def]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- `twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t` is a unit vector when `e₁, e₂` are orthonormal. -/
theorem norm_twoLevelDiffEigenvecPos {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    ‖twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t‖ = 1 := by
  have h12 : ‖e₁ + twoLevelDiffPhase E₁ E₂ s t • e₂‖ ^ 2 = 2 := by
    have h := norm_add_smul_sq_of_orthonormal he₁ he₂ he₁₂ 1 (twoLevelDiffPhase E₁ E₂ s t)
    simp only [one_smul, norm_one, norm_twoLevelDiffPhase] at h
    norm_num at h
    exact h
  have hnorm : ‖e₁ + twoLevelDiffPhase E₁ E₂ s t • e₂‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), h12]
  rw [twoLevelDiffEigenvecPos_def, norm_smul, hnorm, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- `twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t` is a unit vector when `e₁, e₂` are orthonormal. -/
theorem norm_twoLevelDiffEigenvecNeg {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    ‖twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t‖ = 1 := by
  have h12 : ‖e₁ - twoLevelDiffPhase E₁ E₂ s t • e₂‖ ^ 2 = 2 := by
    have h := norm_sub_smul_sq_of_orthonormal he₁ he₂ he₁₂ 1 (twoLevelDiffPhase E₁ E₂ s t)
    simp only [one_smul, norm_one, norm_twoLevelDiffPhase] at h
    norm_num at h
    exact h
  have hnorm : ‖e₁ - twoLevelDiffPhase E₁ E₂ s t • e₂‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), h12]
  rw [twoLevelDiffEigenvecNeg_def, norm_smul, hnorm, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The eigenvectors `twoLevelDiffEigenvecPos` and `twoLevelDiffEigenvecNeg` are mutually
orthogonal. -/
theorem inner_twoLevelDiffEigenvecPos_twoLevelDiffEigenvecNeg {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    ⟪twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t,
      twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t⟫_ℂ = 0 := by
  have he₁_inner : ⟪e₁, e₁⟫_ℂ = 1 := twoLevel_inner_self_eq_one he₁
  have he₂_inner : ⟪e₂, e₂⟫_ℂ = 1 := twoLevel_inner_self_eq_one he₂
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := twoLevel_inner_eq_zero_symm he₁₂
  rw [twoLevelDiffEigenvecPos_def, twoLevelDiffEigenvecNeg_def, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, he₁_inner, he₂_inner, he₁₂, he₂₁, mul_zero, mul_zero,
    sub_zero, zero_sub, mul_one, ← mul_assoc, star_mul_twoLevelDiffPhase]
  ring

variable [CompleteSpace H]

/-- **Stationary-state Schrödinger evolution of an eigenvector**: if `x ∈ A.domain` is an
eigenvector of a self-adjoint operator `A : H →ₗ.[ℂ] H` with real eigenvalue `E`
(`A x = (E : ℂ) • (x : H)`), then `schrodingerUnitary A hA τ (x : H) = exp(-i E τ) • (x : H)`
for every `τ : ℝ`. -/
theorem schrodingerUnitary_apply_of_eigenvalue (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) (τ : ℝ) :
    schrodingerUnitary A hA τ (x : H) =
      Complex.exp (-Complex.I * (E : ℂ) * (τ : ℂ)) • (x : H) := by
  let g : ℝ → H := fun s ↦
    Complex.exp (Complex.I * (E : ℂ) * (s : ℂ)) • schrodingerUnitary A hA s (x : H)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (E : ℂ) * (t : ℂ)) (Complex.I * (E : ℂ)) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul (Complex.I * (E : ℂ))
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * (E : ℂ) * (s : ℂ)) * (Complex.I * (E : ℂ))) s :=
      hlin.cexp
    have hU : HasDerivAt (fun t : ℝ ↦ schrodingerUnitary A hA t (x : H))
        ((-Complex.I * (E : ℂ)) • schrodingerUnitary A hA s (x : H)) s := by
      have hd := hasDerivAt_schrodingerUnitary_apply A hA x s
      rwa [hx, ContinuousLinearMap.map_smul, smul_smul] at hd
    have hprod := hexp.smul hU
    have hzero :
        Complex.exp (Complex.I * (E : ℂ) * (s : ℂ)) •
            ((-Complex.I * (E : ℂ)) • schrodingerUnitary A hA s (x : H)) +
          (Complex.exp (Complex.I * (E : ℂ) * (s : ℂ)) * (Complex.I * (E : ℂ))) •
            schrodingerUnitary A hA s (x : H) = 0 := by
      rw [smul_smul, ← add_smul]
      have hscalar :
          Complex.exp (Complex.I * (E : ℂ) * (s : ℂ)) * (-Complex.I * (E : ℂ)) +
            Complex.exp (Complex.I * (E : ℂ) * (s : ℂ)) * (Complex.I * (E : ℂ)) = 0 := by ring
      rw [hscalar, zero_smul]
    rwa [hzero] at hprod
  have hg_const : g τ = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) τ 0
  have hg0 : g 0 = (x : H) := by
    simp [g]
  have hgτ : Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) • schrodingerUnitary A hA τ (x : H) =
      (x : H) := hg_const.trans hg0
  calc schrodingerUnitary A hA τ (x : H)
      = (Complex.exp (-Complex.I * (E : ℂ) * (τ : ℂ)) *
          Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ))) •
          schrodingerUnitary A hA τ (x : H) := by
        rw [← Complex.exp_add]
        have hadd : -Complex.I * (E : ℂ) * (τ : ℂ) + Complex.I * (E : ℂ) * (τ : ℂ) = 0 := by ring
        rw [hadd, Complex.exp_zero, one_smul]
    _ = Complex.exp (-Complex.I * (E : ℂ) * (τ : ℂ)) •
          (Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) •
            schrodingerUnitary A hA τ (x : H)) :=
        mul_smul _ _ _
    _ = Complex.exp (-Complex.I * (E : ℂ) * (τ : ℂ)) • (x : H) := by rw [hgτ]

/-- Schrödinger evolution of the first bound state `e₁` under the two-level Hamiltonian:
`U(τ) e₁ = exp(-i E₁ τ) • e₁`. -/
theorem schrodingerUnitary_twoLevelHamiltonianPMap_left {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ τ : ℝ) :
    schrodingerUnitary (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) τ e₁ =
      Complex.exp (-Complex.I * (E₁ : ℂ) * (τ : ℂ)) • e₁ :=
  schrodingerUnitary_apply_of_eigenvalue (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) ⟨e₁, trivial⟩ E₁
    (twoLevelHamiltonianPMap_apply_left he₁ he₁₂ E₁ E₂) τ

/-- Schrödinger evolution of the second bound state `e₂` under the two-level Hamiltonian:
`U(τ) e₂ = exp(-i E₂ τ) • e₂`. -/
theorem schrodingerUnitary_twoLevelHamiltonianPMap_right {e₁ e₂ : H}
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ τ : ℝ) :
    schrodingerUnitary (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) τ e₂ =
      Complex.exp (-Complex.I * (E₂ : ℂ) * (τ : ℂ)) • e₂ :=
  schrodingerUnitary_apply_of_eigenvalue (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) ⟨e₂, trivial⟩ E₂
    (twoLevelHamiltonianPMap_apply_right he₂ he₁₂ E₁ E₂) τ

/-- Schrödinger evolution of the initial superposition state `e = (1 / √2)(e₁ + e₂)` under the
two-level Hamiltonian. -/
theorem schrodingerUnitary_twoLevelHamiltonianPMap_initialState {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ τ : ℝ) :
    schrodingerUnitary (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) τ (twoLevelInitialState e₁ e₂) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (Complex.exp (-Complex.I * (E₁ : ℂ) * (τ : ℂ)) • e₁ +
          Complex.exp (-Complex.I * (E₂ : ℂ) * (τ : ℂ)) • e₂) := by
  rw [twoLevelInitialState_def, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add,
    schrodingerUnitary_twoLevelHamiltonianPMap_left he₁ he₁₂ E₁ E₂ τ,
    schrodingerUnitary_twoLevelHamiltonianPMap_right he₂ he₁₂ E₁ E₂ τ]

private lemma schrodingerUnitary_comp_rankOne_comp_neg {e₁ e₂ : H}
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (E₁ E₂ τ : ℝ)
    (h₁ : schrodingerUnitary A hA τ e₁ = Complex.exp (-Complex.I * (E₁ : ℂ) * (τ : ℂ)) • e₁)
    (h₂ : schrodingerUnitary A hA τ e₂ = Complex.exp (-Complex.I * (E₂ : ℂ) * (τ : ℂ)) • e₂) :
    (schrodingerUnitary A hA τ).comp
        ((InnerProductSpace.rankOne ℂ e₂ e₁).comp (schrodingerUnitary A hA (-τ))) =
      Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (τ : ℂ)) •
        InnerProductSpace.rankOne ℂ e₂ e₁ := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.map_smul, h₂, _root_.smul_apply,
    InnerProductSpace.rankOne_apply]
  have h_adj : ⟪e₁, schrodingerUnitary A hA (-τ) x⟫_ℂ =
      ⟪schrodingerUnitary A hA τ e₁, x⟫_ℂ := by
    rw [schrodingerUnitary_neg, ContinuousLinearMap.adjoint_inner_right]
  rw [h_adj, h₁, inner_smul_left, smul_smul, smul_smul, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-Complex.I * (E₁ : ℂ) * (τ : ℂ)) =
      Complex.I * (E₁ : ℂ) * (τ : ℂ) := by
    simp
  rw [hconj, mul_right_comm _ _ (Complex.exp (-Complex.I * (E₂ : ℂ) * (τ : ℂ))),
    mul_comm (Complex.exp (Complex.I * (E₁ : ℂ) * (τ : ℂ))), ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

/-- **Equation `\eqref{Ptau}` (eq. (3.28))**:
for any `τ : ℝ`, the evolving orthogonal projection `P_τ = exp(-i H τ) P₀ exp(i H τ)` is given by
`(1 / 2) (|e₁⟩⟨e₁| + exp(-i(E₂ - E₁)τ) |e₂⟩⟨e₁| + exp(i(E₂ - E₁)τ) |e₁⟩⟨e₂| + |e₂⟩⟨e₂|)`. -/
theorem projectionPath_twoLevelSubspace {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ τ : ℝ) :
    projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) τ =
      (2⁻¹ : ℂ) •
        (InnerProductSpace.rankOne ℂ e₁ e₁ +
          Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (τ : ℂ)) •
            InnerProductSpace.rankOne ℂ e₂ e₁ +
          Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (τ : ℂ)) •
            InnerProductSpace.rankOne ℂ e₁ e₂ +
          InnerProductSpace.rankOne ℂ e₂ e₂) := by
  rw [projectionPath_def, starProjection_twoLevelSubspace he₁ he₂ he₁₂]
  have h₁ := schrodingerUnitary_twoLevelHamiltonianPMap_left he₁ he₁₂ E₁ E₂ τ
  have h₂ := schrodingerUnitary_twoLevelHamiltonianPMap_right he₂ he₁₂ E₁ E₂ τ
  have h11 := schrodingerUnitary_comp_rankOne_comp_neg
    (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) E₁ E₁ τ h₁ h₁
  have h12 := schrodingerUnitary_comp_rankOne_comp_neg
    (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) E₁ E₂ τ h₁ h₂
  have h21 := schrodingerUnitary_comp_rankOne_comp_neg
    (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) E₂ E₁ τ h₂ h₁
  have h22 := schrodingerUnitary_comp_rankOne_comp_neg
    (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
    (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) E₂ E₂ τ h₂ h₂
  have hexp11 : Complex.exp (-Complex.I * ((E₁ - E₁ : ℝ) : ℂ) * (τ : ℂ)) = 1 := by
    simp
  have hexp22 : Complex.exp (-Complex.I * ((E₂ - E₂ : ℝ) : ℂ) * (τ : ℂ)) = 1 := by
    simp
  have hexp21 : Complex.exp (-Complex.I * ((E₁ - E₂ : ℝ) : ℂ) * (τ : ℂ)) =
      Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (τ : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp11, one_smul] at h11
  rw [hexp22, one_smul] at h22
  rw [hexp21] at h21
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h11, h12, h21, h22]

/-- **Equation `\eqref{Pst}` (eq. (3.29))**:
for any `s, t : ℝ`, the projection difference `P_t - P_s` is given by
`(1 / 2)(exp(-i(E₂ - E₁)t) - exp(-i(E₂ - E₁)s)) |e₂⟩⟨e₁| +
 (1 / 2)(exp(i(E₂ - E₁)t) - exp(i(E₂ - E₁)s)) |e₁⟩⟨e₂|`. -/
theorem projectionPath_twoLevelSubspace_sub {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) t -
      projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) s =
      (2⁻¹ : ℂ) •
        (Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (s : ℂ))) •
          InnerProductSpace.rankOne ℂ e₂ e₁ +
      (2⁻¹ : ℂ) •
        (Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * ((E₂ - E₁ : ℝ) : ℂ) * (s : ℂ))) •
          InnerProductSpace.rankOne ℂ e₁ e₂ := by
  rw [projectionPath_twoLevelSubspace he₁ he₂ he₁₂ E₁ E₂ t,
    projectionPath_twoLevelSubspace he₁ he₂ he₁₂ E₁ E₂ s]
  ext x
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply]
  module

/-- Action of `P_t - P_s` on the first bound state `e₁`. -/
theorem projectionPath_twoLevelSubspace_sub_apply_left {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    (projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) t -
      projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) s) e₁ =
      ((Real.sin (|E₂ - E₁| / 2 * |t - s|) : ℂ) * twoLevelDiffPhase E₁ E₂ s t) • e₂ := by
  rw [projectionPath_twoLevelSubspace_sub he₁ he₂ he₁₂ E₁ E₂ s t, smul_smul, smul_smul,
    half_exp_neg_sub_eq_sin_mul_twoLevelDiffPhase,
    half_exp_pos_sub_eq_sin_mul_star_twoLevelDiffPhase]
  simp [InnerProductSpace.rankOne_apply, he₁, twoLevel_inner_eq_zero_symm he₁₂]

/-- Action of `P_t - P_s` on the second bound state `e₂`. -/
theorem projectionPath_twoLevelSubspace_sub_apply_right {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    (projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) t -
      projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) s) e₂ =
      ((Real.sin (|E₂ - E₁| / 2 * |t - s|) : ℂ) *
        starRingEnd ℂ (twoLevelDiffPhase E₁ E₂ s t)) • e₁ := by
  rw [projectionPath_twoLevelSubspace_sub he₁ he₂ he₁₂ E₁ E₂ s t, smul_smul, smul_smul,
    half_exp_neg_sub_eq_sin_mul_twoLevelDiffPhase,
    half_exp_pos_sub_eq_sin_mul_star_twoLevelDiffPhase]
  simp [InnerProductSpace.rankOne_apply, he₁₂, he₂]

/-- **Equation `\eqref{lampm}` (positive eigenvalue `+sin(|E₂ - E₁| / 2 * |t - s|)`, eq. (3.30))**:
`(P_t - P_s) v_+ = sin(|E₂ - E₁| / 2 * |t - s|) • v_+`. -/
theorem projectionPath_twoLevelSubspace_sub_apply_eigenvecPos {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    (projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) t -
      projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) s)
        (twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t) =
      (Real.sin (|E₂ - E₁| / 2 * |t - s|) : ℂ) • twoLevelDiffEigenvecPos e₁ e₂ E₁ E₂ s t := by
  rw [twoLevelDiffEigenvecPos_def, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add,
    ContinuousLinearMap.map_smul,
    projectionPath_twoLevelSubspace_sub_apply_left he₁ he₂ he₁₂ E₁ E₂ s t,
    projectionPath_twoLevelSubspace_sub_apply_right he₁ he₂ he₁₂ E₁ E₂ s t,
    smul_smul, mul_left_comm (twoLevelDiffPhase E₁ E₂ s t), twoLevelDiffPhase_mul_star, mul_one]
  module

/-- **Equation `\eqref{lampm}` (negative eigenvalue `-sin(|E₂ - E₁| / 2 * |t - s|)`, eq. (3.30))**:
`(P_t - P_s) v_- = (-sin(|E₂ - E₁| / 2 * |t - s|)) • v_-`. -/
theorem projectionPath_twoLevelSubspace_sub_apply_eigenvecNeg {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    (projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) t -
      projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) s)
        (twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t) =
      ((-Real.sin (|E₂ - E₁| / 2 * |t - s|) : ℝ) : ℂ) •
        twoLevelDiffEigenvecNeg e₁ e₂ E₁ E₂ s t := by
  rw [twoLevelDiffEigenvecNeg_def, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_smul,
    projectionPath_twoLevelSubspace_sub_apply_left he₁ he₂ he₁₂ E₁ E₂ s t,
    projectionPath_twoLevelSubspace_sub_apply_right he₁ he₂ he₁₂ E₁ E₂ s t,
    smul_smul, mul_left_comm (twoLevelDiffPhase E₁ E₂ s t), twoLevelDiffPhase_mul_star, mul_one,
    Complex.ofReal_neg]
  module

/-- **Operator norm of `P_t - P_s` (`\label{lampm}`, `\label{ThetEx}`, eqs. (3.30)–(3.31))**:
`‖P_t - P_s‖ = |sin(|E₂ - E₁| / 2 * |t - s|)|`. -/
theorem opNorm_projectionPath_twoLevelSubspace_sub {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    ‖projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) t -
      projectionPath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) (twoLevelSubspace e₁ e₂) s‖ =
      |Real.sin (|E₂ - E₁| / 2 * |t - s|)| := by
  rw [projectionPath_twoLevelSubspace_sub he₁ he₂ he₁₂ E₁ E₂ s t, smul_smul, smul_smul,
    half_exp_neg_sub_eq_sin_mul_twoLevelDiffPhase,
    half_exp_pos_sub_eq_sin_mul_star_twoLevelDiffPhase]
  refine opNorm_smul_rankOne_add_smul_rankOne_swap he₁ he₂ he₁₂ ?_ ?_
  · rw [norm_mul, norm_twoLevelDiffPhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, RCLike.norm_conj, norm_twoLevelDiffPhase, mul_one, Complex.norm_real,
      Real.norm_eq_abs]

/-- The projection-gap distance `ρ(P_s, P_t)` between the evolved two-level subspaces at times `s`
and `t` equals `|sin(|E₂ - E₁| / 2 * |t - s|)|`. -/
theorem projectionGap_subspacePath_twoLevelSubspace {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ) :
    (subspacePath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) s).projectionGap
      (subspacePath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) t) =
      |Real.sin (|E₂ - E₁| / 2 * |t - s|)| := by
  rw [Submodule.projectionGap_def, starProjection_subspacePath, starProjection_subspacePath,
    norm_sub_rev, opNorm_projectionPath_twoLevelSubspace_sub he₁ he₂ he₁₂ E₁ E₂ s t]

/-- **Equation `\eqref{ThetEx}` (eq. (3.31))**:
whenever `|E₂ - E₁| / 2 * |t - s| ≤ π / 2`, the maximal angle `ϑ(P_s, P_t)` between the evolved
subspaces at times `s` and `t` equals `|E₂ - E₁| / 2 * |t - s|`. -/
theorem maxPrincipalAngle_subspacePath_twoLevelSubspace {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (E₁ E₂ s t : ℝ)
    (h : |E₂ - E₁| / 2 * |t - s| ≤ Real.pi / 2) :
    (subspacePath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) s).maxPrincipalAngle
      (subspacePath (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂)
        (twoLevelSubspace e₁ e₂) t) =
      |E₂ - E₁| / 2 * |t - s| := by
  have h0 : 0 ≤ |E₂ - E₁| / 2 * |t - s| := by positivity
  have hsin_nonneg : 0 ≤ Real.sin (|E₂ - E₁| / 2 * |t - s|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (h.trans (by linarith [Real.pi_pos]))
  rw [Submodule.maxPrincipalAngle_def,
    projectionGap_subspacePath_twoLevelSubspace he₁ he₂ he₁₂ E₁ E₂ s t,
    abs_of_nonneg hsin_nonneg,
    Real.arcsin_sin (by linarith [Real.pi_pos]) h]

end EvolutionAndMaximalAngle

/-! ### Canonical concrete realization on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteTwoLevelWitness

/-- First canonical basis state `e₁ = (1, 0)` of `EuclideanSpace ℂ (Fin 2)`. -/
def twoLevelBasisLeft : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℂ)

/-- Second canonical basis state `e₂ = (0, 1)` of `EuclideanSpace ℂ (Fin 2)`. -/
def twoLevelBasisRight : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 1 (1 : ℂ)

theorem twoLevelBasisLeft_def :
    twoLevelBasisLeft = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := rfl

theorem twoLevelBasisRight_def :
    twoLevelBasisRight = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := rfl

@[simp]
theorem norm_twoLevelBasisLeft : ‖twoLevelBasisLeft‖ = 1 := by
  simp [twoLevelBasisLeft, EuclideanSpace.single, PiLp.norm_single]

@[simp]
theorem norm_twoLevelBasisRight : ‖twoLevelBasisRight‖ = 1 := by
  simp [twoLevelBasisRight, EuclideanSpace.single, PiLp.norm_single]

@[simp]
theorem inner_twoLevelBasisLeft_twoLevelBasisRight :
    ⟪twoLevelBasisLeft, twoLevelBasisRight⟫_ℂ = 0 := by
  simp [twoLevelBasisLeft, twoLevelBasisRight, EuclideanSpace.inner_single_left,
    EuclideanSpace.single]

/-- The Hilbert space `EuclideanSpace ℂ (Fin 2)` is spanned by `twoLevelBasisLeft` and
`twoLevelBasisRight` (`\label{exmpl}`, lines 1124–1125: "the Hilbert space `H` is the span of the
vectors `e₁` and `e₂`"). -/
theorem span_twoLevelBasis_eq_top :
    Submodule.span ℂ ({twoLevelBasisLeft, twoLevelBasisRight} : Set (EuclideanSpace ℂ (Fin 2))) =
      ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v.ofLp 0 • twoLevelBasisLeft + v.ofLp 1 • twoLevelBasisRight := by
    ext i
    fin_cases i <;>
      simp [twoLevelBasisLeft, twoLevelBasisRight, EuclideanSpace.single]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- Concrete `EuclideanSpace ℂ (Fin 2)` realization of Example 3.10 (`\label{HPexnorm}`,
`\label{ThetEx}`): for any binding energies `E₁, E₂ : ℝ` and times `s, t : ℝ` with
`|E₂ - E₁| / 2 * |t - s| ≤ π / 2`, the commutator norm equals `|E₂ - E₁| / 2` and the maximal
angle between the evolved subspaces at times `s` and `t` equals `|E₂ - E₁| / 2 * |t - s|`. -/
theorem maxPrincipalAngle_subspacePath_twoLevelBasis (E₁ E₂ s t : ℝ)
    (h : |E₂ - E₁| / 2 * |t - s| ≤ Real.pi / 2) :
    ‖twoLevelHamiltonianCLM twoLevelBasisLeft twoLevelBasisRight E₁ E₂ ∘L
        (twoLevelSubspace twoLevelBasisLeft twoLevelBasisRight).starProjection -
      (twoLevelSubspace twoLevelBasisLeft twoLevelBasisRight).starProjection ∘L
        twoLevelHamiltonianCLM twoLevelBasisLeft twoLevelBasisRight E₁ E₂‖ =
      |E₂ - E₁| / 2 ∧
    (subspacePath (twoLevelHamiltonianPMap twoLevelBasisLeft twoLevelBasisRight E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap twoLevelBasisLeft twoLevelBasisRight E₁ E₂)
        (twoLevelSubspace twoLevelBasisLeft twoLevelBasisRight) s).maxPrincipalAngle
      (subspacePath (twoLevelHamiltonianPMap twoLevelBasisLeft twoLevelBasisRight E₁ E₂)
        (isSelfAdjoint_twoLevelHamiltonianPMap twoLevelBasisLeft twoLevelBasisRight E₁ E₂)
        (twoLevelSubspace twoLevelBasisLeft twoLevelBasisRight) t) =
      |E₂ - E₁| / 2 * |t - s| :=
  ⟨opNorm_twoLevelHamiltonianCLM_commutator_starProjection norm_twoLevelBasisLeft
      norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight E₁ E₂,
    maxPrincipalAngle_subspacePath_twoLevelSubspace norm_twoLevelBasisLeft
      norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight E₁ E₂ s t h⟩

end ConcreteTwoLevelWitness

end Papers.arxiv_2111_05677

end
