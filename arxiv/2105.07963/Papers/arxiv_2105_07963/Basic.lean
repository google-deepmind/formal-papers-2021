module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Mohr, Yuji Nakatsukasa, Carolina
   Urzúa-Torres, "Full operator preconditioning and the accuracy of solving linear systems",
   arXiv:2105.07963v1, https://arxiv.org/abs/2105.07963v1, DOI:
   https://doi.org/10.1093/imanum/drad104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.QuasimatrixConditioning

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Full Operator Preconditioning: Foundations, Rounding Barriers, and Operator-Norm Inheritance

Formalization of Sections 1 and 2 ("Introduction" and "Mathematical basics") of
Stephan Mohr, Yuji Nakatsukasa, and Carolina Urzúa-Torres, *Full operator preconditioning and the
accuracy of solving linear systems* (`arXiv:2105.07963v1`,
`main_plain.tex`, lines 110–698), built on
`PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning` and
`PaperLib.NumericalAnalysis.FiniteElement.QuasimatrixConditioning`:

1. **Discretization and error splitting (Sec. 2.1)**: `Matrix.petrovGalerkinMatrix`,
   `discretizeRhs`, `TauCeti.synthesisMap`, `discretizationError`, `numericalError`, and
   backward-stability / Rigal–Gaches conditioning bridges.
2. **FOP and adjoint-basis equivalence (Sec. 1 & 2.2–2.3)**: `(R_l.comp (L.comp R_r))`,
   adjoint-basis equivalence `(R_l† ∘ Ψ)` / `(R_r ∘ Φ)`, left-inverse prototype, and basis scaling.
3. **Matrix preconditioning barrier and diagonal exception (Sec. 2.4)**: Higham rounding upper
   bound `(2 + ε) * ε * ‖R‖ * ‖L‖ * ‖v‖`, `R = L⁻¹` corollary, sharpness lower bound
   `≥ 2 * ε * κ₂(L)` (`≥ ε * κ₂(L)`), Figure 2.1 unitary-diagonal witness (`κ₂(L) = n`), and
   diagonal-preconditioning exception `‖Δ‖ ≤ ε * √n * ‖D * A‖` with `Fin 2` witness.
4. **Operator-norm inheritance (Sec. 2.5)**: `‖petrovGalerkinMatrix L.toLinearMap ψ φ‖ ≤ ‖L‖ *
   Γ_ψ * Γ_φ` and Gram-eigenvalue bounds `√(λ_min(G))`, `√(λ_max(G))`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `discretizeRhs`, `discretizationError`, `numericalError`,
  `petrovGalerkin_mulVec_eq_discretizeRhs_iff`, `norm_sub_synthesisMap_le`,
  `numericalError_le_cond_mul_backwardError`, `totalError_le_of_perturbed_petrovGalerkin`,
  `numericalError_and_totalError_le_of_normwiseBackwardError`.
* `fop_petrovGalerkinMatrix_eq_adjoint`, `fop_rhs_eq_adjoint`, `fop_synthesisMap_eq`,
  `petrovGalerkinMatrix_leftInv_eq_gram`, `petrovGalerkinMatrix_smul_eq_diagonal_mul`,
  `discretizeRhs_smul_left`.
* `matrixPrecondRoundingError_le`, `matrixPrecondRoundingError_inv_le`,
  `exists_matrixPrecondRoundingError_ge_cond`, `fig2_1_unitary_diag_cond`,
  `l2_opNorm_le_sqrt_card_mul_of_abs_le`, `diagonal_precond_entrywise_opNorm_le`,
  `diagonal_precond_fin_two_witness`.
* `l2_opNorm_petrovGalerkinMatrix_clm_le`,
  `sqrt_minEigenvalue_gramMass_le_norm_synthesisMap`,
  `norm_synthesisMap_le_sqrt_maxEigenvalue_gramMass`,
  `l2_opNorm_petrovGalerkinMatrix_clm_le_gram_maxEigenvalue`,
  `exists_fop_adjoint_petrovGalerkin_witness`.

## Source correspondence

`main_plain.tex` (lines 110–698):
* Sec. 1 (``, ``):
  `petrovGalerkinMatrix_leftInv_eq_gram`.
* Sec. 2.1 (``, ``–
  ``): `discretizeRhs`, `discretizationError`,
  `numericalError`, `petrovGalerkin_mulVec_eq_discretizeRhs_iff`,
  `norm_sub_synthesisMap_le`, `numericalError_le_cond_mul_backwardError`,
  `totalError_le_of_perturbed_petrovGalerkin`,
  `numericalError_and_totalError_le_of_normwiseBackwardError`.
* Sec. 2.2–2.3 (``, ``–
  ``): `fop_petrovGalerkinMatrix_eq_adjoint`,
  `fop_rhs_eq_adjoint`, `fop_synthesisMap_eq`,
  `exists_fop_adjoint_petrovGalerkin_witness`.
* Sec. 2.4 (``, ``–
  ``, ``):
  `matrixPrecondRoundingError_le`, `matrixPrecondRoundingError_inv_le`,
  `exists_matrixPrecondRoundingError_ge_cond`, `fig2_1_unitary_diag_cond`,
  `l2_opNorm_le_sqrt_card_mul_of_abs_le`, `diagonal_precond_entrywise_opNorm_le`,
  `diagonal_precond_fin_two_witness`, `petrovGalerkinMatrix_smul_eq_diagonal_mul`,
  `discretizeRhs_smul_left`.
* Sec. 2.5 (``, ``):
  `l2_opNorm_petrovGalerkinMatrix_clm_le`,
  `sqrt_minEigenvalue_gramMass_le_norm_synthesisMap`,
  `norm_synthesisMap_le_sqrt_maxEigenvalue_gramMass`,
  `l2_opNorm_petrovGalerkinMatrix_clm_le_gram_maxEigenvalue`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace InnerProduct Matrix

namespace Papers.arxiv_2105_07963

/-! ### Operator equation discretization, error splitting, and conditioning bridges -/

section Discretization

section Rhs
variable {J W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Discretized Petrov–Galerkin right-hand-side vector `b[j] = ⟪ψ j, f⟫_ℝ` associated with a
test family `ψ : J → W` and right-hand side `f : W`. -/
noncomputable def discretizeRhs (ψ : J → W) (f : W) : J → ℝ := fun j ↦ ⟪ψ j, f⟫

/-- Definitional expansion of `discretizeRhs`. -/
theorem discretizeRhs_def (ψ : J → W) (f : W) : discretizeRhs ψ f = fun j ↦ ⟪ψ j, f⟫ := rfl

@[simp, grind =]
theorem discretizeRhs_apply (ψ : J → W) (f : W) (j : J) : discretizeRhs ψ f j = ⟪ψ j, f⟫ := rfl

@[simp, grind =]
theorem discretizeRhs_zero (ψ : J → W) : discretizeRhs ψ 0 = 0 := by
  ext j; simp [discretizeRhs_apply]

/-- Additivity of `discretizeRhs` in the right-hand side `f`. -/
theorem discretizeRhs_add (ψ : J → W) (f g : W) :
    discretizeRhs ψ (f + g) = discretizeRhs ψ f + discretizeRhs ψ g := by
  ext j; simp [discretizeRhs_apply, inner_add_right]

/-- Real scalar homogeneity of `discretizeRhs` in the right-hand side `f`. -/
theorem discretizeRhs_smul (ψ : J → W) (c : ℝ) (f : W) :
    discretizeRhs ψ (c • f) = c • discretizeRhs ψ f := by
  ext j; simp [discretizeRhs_apply, real_inner_smul_right]

/-- The Petrov–Galerkin matrix equation `petrovGalerkinMatrix L ψ φ *ᵥ u_vec.ofLp =
discretizeRhs ψ f` holds iff `L (TauCeti.synthesisMap ℝ φ u_vec) - f` is orthogonal in `W` to
every test vector `ψ j`. -/
theorem petrovGalerkin_mulVec_eq_discretizeRhs_iff {K V : Type*} [Fintype K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L : V →ₗ[ℝ] W) (ψ : J → W) (φ : K → V)
    (f : W) (u_vec : EuclideanSpace ℝ K) :
    Matrix.petrovGalerkinMatrix L ψ φ *ᵥ u_vec.ofLp = discretizeRhs ψ f ↔
      ∀ j : J, ⟪ψ j, L (TauCeti.synthesisMap ℝ φ u_vec) - f⟫ = 0 := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [Matrix.mulVec_petrovGalerkinMatrix_apply, TauCeti.synthesisMap_apply,
    discretizeRhs_apply, inner_sub_right, sub_eq_zero]

end Rhs

section Errors
variable {K V : Type*} [Fintype K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Discretization error `E_D = ‖u - ū‖_V` between `u : V` and `TauCeti.synthesisMap ℝ φ u_vec`.
-/
noncomputable def discretizationError (u : V) (φ : K → V) (u_vec : EuclideanSpace ℝ K) : ℝ :=
  ‖u - TauCeti.synthesisMap ℝ φ u_vec‖

/-- Definitional expansion of `discretizationError`. -/
theorem discretizationError_def (u : V) (φ : K → V) (u_vec : EuclideanSpace ℝ K) :
    discretizationError u φ u_vec = ‖u - TauCeti.synthesisMap ℝ φ u_vec‖ := rfl

/-- `discretizationError` is unconditionally nonnegative. -/
theorem discretizationError_nonneg (u : V) (φ : K → V) (u_vec : EuclideanSpace ℝ K) :
    0 ≤ discretizationError u φ u_vec := norm_nonneg _

/-- The discretization error of an exact trial synthesis vanishes. -/
theorem discretizationError_self (φ : K → V) (u_vec : EuclideanSpace ℝ K) :
    discretizationError (TauCeti.synthesisMap ℝ φ u_vec) φ u_vec = 0 := by
  simp [discretizationError_def]

@[simp, grind =]
theorem discretizationError_eq_zero_iff (u : V) (φ : K → V) (u_vec : EuclideanSpace ℝ K) :
    discretizationError u φ u_vec = 0 ↔ u = TauCeti.synthesisMap ℝ φ u_vec := by
  rw [discretizationError_def, norm_eq_zero, sub_eq_zero]

/-- Numerical error `E_N = ‖u_vec - u_hat‖_2` between `u_vec` and `u_hat`. -/
noncomputable def numericalError (u_vec u_hat : EuclideanSpace ℝ K) : ℝ := ‖u_vec - u_hat‖

/-- Definitional expansion of `numericalError`. -/
theorem numericalError_def (u_vec u_hat : EuclideanSpace ℝ K) :
    numericalError u_vec u_hat = ‖u_vec - u_hat‖ := rfl

/-- `numericalError` is unconditionally nonnegative. -/
theorem numericalError_nonneg (u_vec u_hat : EuclideanSpace ℝ K) :
    0 ≤ numericalError u_vec u_hat := norm_nonneg _

@[simp, grind =]
theorem numericalError_self (u_vec : EuclideanSpace ℝ K) :
    numericalError u_vec u_vec = 0 := by simp [numericalError_def]

@[simp, grind =]
theorem numericalError_eq_zero_iff (u_vec u_hat : EuclideanSpace ℝ K) :
    numericalError u_vec u_hat = 0 ↔ u_vec = u_hat := by
  rw [numericalError_def, norm_eq_zero, sub_eq_zero]

/-- Symmetry of `numericalError`. -/
theorem numericalError_comm (u_vec u_hat : EuclideanSpace ℝ K) :
    numericalError u_vec u_hat = numericalError u_hat u_vec := by
  rw [numericalError_def, numericalError_def, norm_sub_rev]

/-- **Triangle-inequality total error decomposition**: if `‖TauCeti.synthesisMap ℝ φ v‖ ≤
Γ_φ * ‖v‖` for all `v`, then `‖u - TauCeti.synthesisMap ℝ φ u_hat‖ ≤
discretizationError u φ u_vec + Γ_φ * numericalError u_vec u_hat`. -/
theorem norm_sub_synthesisMap_le (u : V) (φ : K → V)
    (u_vec u_hat : EuclideanSpace ℝ K) {Γ_φ : ℝ}
    (hφ : ∀ v : EuclideanSpace ℝ K, ‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖) :
    ‖u - TauCeti.synthesisMap ℝ φ u_hat‖ ≤
      discretizationError u φ u_vec + Γ_φ * numericalError u_vec u_hat := by
  have hsplit : u - TauCeti.synthesisMap ℝ φ u_hat =
      (u - TauCeti.synthesisMap ℝ φ u_vec) +
        TauCeti.synthesisMap ℝ φ (u_vec - u_hat) := by rw [map_sub]; abel
  rw [hsplit, discretizationError_def, numericalError_def]
  exact (norm_add_le _ _).trans (add_le_add_right (hφ (u_vec - u_hat)) _)

end Errors

section ConditioningBridge
open scoped Matrix.Norms.L2Operator

private lemma inv_toEuclideanLin_mul_self {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ K) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

private lemma nonempty_and_nonneg_of_ne_zero {K V : Type*} [Fintype K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {b : EuclideanSpace ℝ K} (hb : b ≠ 0)
    {φ : K → V} {Γ_φ : ℝ}
    (hφ : ∀ v : EuclideanSpace ℝ K, ‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖) :
    Nonempty K ∧ 0 ≤ Γ_φ := by
  have hne : Nonempty K := not_isEmpty_iff.mp fun _ ↦ hb (Subsingleton.elim _ _)
  obtain ⟨k₀⟩ := hne; classical
  have he1 : ‖(EuclideanSpace.single k₀ (1 : ℝ) : EuclideanSpace ℝ K)‖ = 1 := by
    simp [PiLp.norm_single]
  have h0 := (norm_nonneg _).trans (hφ (EuclideanSpace.single k₀ 1))
  rw [he1, mul_one] at h0; exact ⟨⟨k₀⟩, h0⟩

/-- **Direct backward-error bound without smallness assumption**: if `IsUnit L_mat`,
`L_mat.toEuclideanLin u_vec = b`, and `(L_mat + ΔL).toEuclideanLin u_hat = b`, then
`numericalError u_vec u_hat ≤ L_mat.l2CondNumber * (‖ΔL‖ / ‖L_mat‖) * ‖u_hat‖`. -/
theorem numericalError_le_cond_mul_backwardError {K : Type*} [Fintype K] [DecidableEq K]
    {L_mat ΔL : Matrix K K ℝ} (hL : IsUnit L_mat) {b u_vec u_hat : EuclideanSpace ℝ K}
    (hsol : L_mat.toEuclideanLin u_vec = b) (hback : (L_mat + ΔL).toEuclideanLin u_hat = b) :
    numericalError u_vec u_hat ≤ L_mat.l2CondNumber * (‖ΔL‖ / ‖L_mat‖) * ‖u_hat‖ := by
  by_cases hK : Nonempty K
  · have h1le : 1 ≤ L_mat.l2CondNumber := Matrix.one_le_l2CondNumber hL
    have hL_pos : 0 < ‖L_mat‖ := by
      by_contra hle
      rw [Matrix.l2CondNumber_def, le_antisymm (not_lt.mp hle) (norm_nonneg L_mat), zero_mul]
        at h1le
      linarith
    have hinv : u_vec - u_hat = L_mat⁻¹.toEuclideanLin (ΔL.toEuclideanLin u_hat) := by
      rw [← inv_toEuclideanLin_mul_self hL (u_vec - u_hat), map_sub, hsol, ← hback, map_add,
        LinearMap.add_apply, add_sub_cancel_left]
    have h1 : ‖L_mat⁻¹.toEuclideanLin (ΔL.toEuclideanLin u_hat)‖ ≤
        ‖L_mat⁻¹‖ * ‖ΔL.toEuclideanLin u_hat‖ := by
      simpa [Matrix.toLpLin_apply] using L_mat⁻¹.l2_opNorm_mulVec (ΔL.toEuclideanLin u_hat)
    have h2 : ‖ΔL.toEuclideanLin u_hat‖ ≤ ‖ΔL‖ * ‖u_hat‖ := by
      simpa [Matrix.toLpLin_apply] using ΔL.l2_opNorm_mulVec u_hat
    rw [numericalError_def, hinv]
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans_eq ?_
    rw [Matrix.l2CondNumber_def]; have hne : ‖L_mat‖ ≠ 0 := hL_pos.ne'; field_simp
  · have hempty : IsEmpty K := not_nonempty_iff.mp hK
    have hu0 : u_hat = 0 := Subsingleton.elim _ _
    rw [show numericalError u_vec u_hat = 0 from
      (numericalError_eq_zero_iff u_vec u_hat).mpr (Subsingleton.elim _ _), hu0, norm_zero,
      mul_zero]

/-- **Perturbed Petrov–Galerkin conditioning and total error bound**: combining
`Matrix.div_norm_perturbation_le_l2CondNumber` with `norm_sub_synthesisMap_le`, a
computed solution `u_hat` to `(L_mat + ΔL) u_hat = b + Δb` (with `L_mat.l2CondNumber * ‖ΔL‖ <
‖L_mat‖` and `b ≠ 0`) satisfies both the relative numerical error bound and the full continuous
total error bound. -/
theorem totalError_le_of_perturbed_petrovGalerkin {K V W : Type*} [Fintype K] [DecidableEq K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (ψ : K → W) (φ : K → V) (u : V) (f : W)
    {u_vec u_hat : EuclideanSpace ℝ K} {ΔL : Matrix K K ℝ} {Δb : EuclideanSpace ℝ K} {Γ_φ : ℝ}
    (hφ : ∀ v : EuclideanSpace ℝ K, ‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖)
    (hunit : IsUnit (Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ))
    (hsol : (Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ).toEuclideanLin u_vec =
      WithLp.toLp 2 (discretizeRhs ψ f))
    (hb : WithLp.toLp 2 (discretizeRhs ψ f) ≠ 0)
    (hcond_lt : (Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ).l2CondNumber * ‖ΔL‖ <
      ‖Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ‖)
    (hpert : (Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ + ΔL).toEuclideanLin u_hat =
      WithLp.toLp 2 (discretizeRhs ψ f) + Δb) :
    let L_mat := Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ
    let b := WithLp.toLp 2 (discretizeRhs ψ f)
    let relFactor := (L_mat.l2CondNumber / (1 - L_mat.l2CondNumber * (‖ΔL‖ / ‖L_mat‖))) *
      (‖ΔL‖ / ‖L_mat‖ + ‖Δb‖ / ‖b‖)
    numericalError u_vec u_hat / ‖u_vec‖ ≤ relFactor ∧
      ‖u - TauCeti.synthesisMap ℝ φ u_hat‖ ≤
        discretizationError u φ u_vec + Γ_φ * (relFactor * ‖u_vec‖) := by
  dsimp only; obtain ⟨hK_ne, hφ_nonneg⟩ := nonempty_and_nonneg_of_ne_zero hb hφ
  set L_mat := Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ
  set b := WithLp.toLp 2 (discretizeRhs ψ f)
  have hpert' : (L_mat + ΔL).toEuclideanLin (u_vec + (u_hat - u_vec)) = b + Δb := by
    simpa [add_sub_cancel] using hpert
  obtain ⟨-, hrel⟩ :=
    Matrix.div_norm_perturbation_le_l2CondNumber hunit hsol hb hcond_lt hpert'
  have hrel' : numericalError u_vec u_hat / ‖u_vec‖ ≤
      (L_mat.l2CondNumber / (1 - L_mat.l2CondNumber * (‖ΔL‖ / ‖L_mat‖))) *
        (‖ΔL‖ / ‖L_mat‖ + ‖Δb‖ / ‖b‖) := by
    rwa [← norm_sub_rev u_vec u_hat, ← numericalError_def] at hrel
  have hu_pos : 0 < ‖u_vec‖ := norm_pos_iff.mpr fun hu0 ↦ hb (by rw [← hsol, hu0, map_zero])
  exact ⟨hrel', (norm_sub_synthesisMap_le u φ u_vec u_hat hφ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((div_le_iff₀ hu_pos).mp hrel') hφ_nonneg))⟩

/-- **Rigal–Gaches conditioning and total error bridge**: via
`Matrix.div_norm_sub_sandwich_l2CondNumber` and
`Matrix.exists_rank_le_one_add_toEuclideanLin_eq_and_norm_eq`, for nonsingular `L_mat` solving
`L_mat u_vec = b ≠ 0`, any `u_hat` satisfies `numericalError u_vec u_hat / ‖u_vec‖ ≤
L_mat.l2CondNumber * L_mat.normwiseBackwardError b u_hat 0 ‖b‖`, bounds the total error, and
admits rank-`≤ 1` backward perturbations attaining `L_mat.normwiseBackwardError b u_hat ‖L_mat‖
‖b‖`. -/
theorem numericalError_and_totalError_le_of_normwiseBackwardError {K V : Type*} [Fintype K]
    [DecidableEq K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L_mat : Matrix K K ℝ}
    (hL : IsUnit L_mat) {b u_vec : EuclideanSpace ℝ K} (hsol : L_mat.toEuclideanLin u_vec = b)
    (hb : b ≠ 0) (u : V) (φ : K → V) (u_hat : EuclideanSpace ℝ K) {Γ_φ : ℝ}
    (hφ : ∀ v : EuclideanSpace ℝ K, ‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖) :
    let η₀ := L_mat.normwiseBackwardError b u_hat 0 ‖b‖
    let η := L_mat.normwiseBackwardError b u_hat ‖L_mat‖ ‖b‖
    numericalError u_vec u_hat / ‖u_vec‖ ≤ L_mat.l2CondNumber * η₀ ∧
      ‖u - TauCeti.synthesisMap ℝ φ u_hat‖ ≤
        discretizationError u φ u_vec + Γ_φ * (L_mat.l2CondNumber * η₀ * ‖u_vec‖) ∧
      ∃ (ΔL : Matrix K K ℝ) (Δb : EuclideanSpace ℝ K),
        ΔL.rank ≤ 1 ∧ (L_mat + ΔL).toEuclideanLin u_hat = b + Δb ∧
        ‖ΔL‖ ≤ η * ‖L_mat‖ ∧ ‖Δb‖ = η * ‖b‖ := by
  dsimp only; obtain ⟨hK_ne, hφ_nonneg⟩ := nonempty_and_nonneg_of_ne_zero hb hφ
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hη₀_eq : L_mat.normwiseBackwardError b u_hat 0 ‖b‖ =
      ‖b - L_mat.toEuclideanLin u_hat‖ / ‖b‖ := by
    rw [L_mat.normwiseBackwardError_of_pos b u_hat (by simpa using hb_pos), zero_mul, zero_add]
  have hsand := (Matrix.div_norm_sub_sandwich_l2CondNumber hL hsol hb u_hat).2
  rw [← numericalError_def, ← hη₀_eq] at hsand
  have hu_pos : 0 < ‖u_vec‖ := norm_pos_iff.mpr fun hu0 ↦ hb (by rw [← hsol, hu0, map_zero])
  have htot_le : ‖u - TauCeti.synthesisMap ℝ φ u_hat‖ ≤
      discretizationError u φ u_vec +
        Γ_φ * (L_mat.l2CondNumber * L_mat.normwiseBackwardError b u_hat 0 ‖b‖ * ‖u_vec‖) :=
    (norm_sub_synthesisMap_le u φ u_vec u_hat hφ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((div_le_iff₀ hu_pos).mp hsand) hφ_nonneg))
  have hδ : 0 < ‖L_mat‖ * ‖u_hat‖ + ‖b‖ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb_pos
  obtain ⟨ΔL, Δb, hrank, hpert, hΔL, -, -, hΔb⟩ :=
    L_mat.exists_rank_le_one_add_toEuclideanLin_eq_and_norm_eq b u_hat
      (norm_nonneg _) (norm_nonneg _) hδ
  exact ⟨hsand, htot_le, ΔL, Δb, hrank, hpert, hΔL, hΔb⟩

end ConditioningBridge

end Discretization

/-! ### Full operator preconditioning and adjoint-basis equivalence -/

section AdjointEquivalence

/-- **Adjoint-basis equivalence for FOP Petrov–Galerkin matrices**: preconditioning
`L : V →L[ℝ] W` on the left by `R_l : W →L[ℝ] Wtilde` and on the right by `R_r : Vtilde →L[ℝ] V`
yields the exact same matrix as discretizing `L` with trial family `R_r ∘ Φ` and adjoint test
family `R_l† ∘ Ψ`. -/
theorem fop_petrovGalerkinMatrix_eq_adjoint {J K V Vtilde W Wtilde : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup Vtilde]
    [NormedSpace ℝ Vtilde] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Wtilde] [InnerProductSpace ℝ Wtilde] [CompleteSpace Wtilde]
    (L : V →L[ℝ] W) (R_r : Vtilde →L[ℝ] V) (R_l : W →L[ℝ] Wtilde)
    (Ψ : J → Wtilde) (Φ : K → Vtilde) :
    Matrix.petrovGalerkinMatrix (R_l.comp (L.comp R_r)).toLinearMap Ψ Φ =
      Matrix.petrovGalerkinMatrix L.toLinearMap (R_l† ∘ Ψ) (R_r ∘ Φ) := by
  ext j k
  simp only [Matrix.petrovGalerkinMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact (ContinuousLinearMap.adjoint_inner_left R_l (L (R_r (Φ k))) (Ψ j)).symm

/-- **Adjoint-basis equivalence for FOP right-hand sides**: discretizing `R_l f` with `Ψ` equals
discretizing `f` with the adjoint test family `R_l† ∘ Ψ`. -/
theorem fop_rhs_eq_adjoint {J W Wtilde : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Wtilde] [InnerProductSpace ℝ Wtilde] [CompleteSpace Wtilde]
    (R_l : W →L[ℝ] Wtilde) (Ψ : J → Wtilde) (f : W) :
    discretizeRhs Ψ (R_l f) = discretizeRhs (R_l† ∘ Ψ) f := by
  ext j; simp only [discretizeRhs_apply, Function.comp_apply]
  exact (ContinuousLinearMap.adjoint_inner_left R_l f (Ψ j)).symm

/-- **FOP trial reconstruction identity**: synthesizing coefficients `u_tilde` in `R_r ∘ Φ` equals
applying `R_r` to the synthesis in `Φ`. -/
theorem fop_synthesisMap_eq {K V Vtilde : Type*} [Fintype K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Vtilde] [InnerProductSpace ℝ Vtilde]
    (R_r : Vtilde →L[ℝ] V) (Φ : K → Vtilde) (u_tilde : EuclideanSpace ℝ K) :
    TauCeti.synthesisMap ℝ (R_r ∘ Φ) u_tilde =
      R_r (TauCeti.synthesisMap ℝ Φ u_tilde) := by
  simp only [TauCeti.synthesisMap_apply, Function.comp_apply, map_sum, map_smul]

/-- **Left-inverse FOP prototype**: if `R.comp L = ContinuousLinearMap.id ℝ V`, then the
preconditioned Petrov–Galerkin matrix reduces to the cross inner-product matrix
`(⟪ψ j, φ k⟫_V)` (and to `Matrix.gramMass LinearMap.id φ` when `ψ = φ`), while
`discretizeRhs ψ (R f) = discretizeRhs ψ u` whenever `L u = f`. -/
theorem petrovGalerkinMatrix_leftInv_eq_gram {J K V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (R : W →L[ℝ] V) (hRL : R.comp L = ContinuousLinearMap.id ℝ V)
    (ψ : J → V) (φ : K → V) :
    Matrix.petrovGalerkinMatrix (R.comp L).toLinearMap ψ φ = Matrix.of (fun j k ↦ ⟪ψ j, φ k⟫) ∧
      Matrix.petrovGalerkinMatrix (R.comp L).toLinearMap φ φ = Matrix.gramMass LinearMap.id φ ∧
      ∀ {u : V} {f : W}, L u = f → discretizeRhs ψ (R f) = discretizeRhs ψ u := by
  refine ⟨?_, ?_, fun {u f} hLu ↦ ?_⟩
  · ext j k; simp [Matrix.petrovGalerkinMatrix_apply, hRL]
  · ext j k; simp [Matrix.petrovGalerkinMatrix_apply, Matrix.gramMass_apply, hRL, real_inner_comm]
  · have hRu : R f = u := by
      calc R f = R (L u) := by rw [hLu]
        _ = (R.comp L) u := rfl
        _ = u := by rw [hRL]; rfl
    rw [hRu]

/-- **Diagonal scaling as basis rescaling**: rescaling test vectors by `s : J → ℝ` and trial
vectors by `t : K → ℝ` multiplies `Matrix.petrovGalerkinMatrix L ψ φ` on the left by
`Matrix.diagonal s` and on the right by `Matrix.diagonal t`. -/
theorem petrovGalerkinMatrix_smul_eq_diagonal_mul {J K V W : Type*} [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] [AddCommMonoid V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →ₗ[ℝ] W) (s : J → ℝ) (ψ : J → W) (t : K → ℝ) (φ : K → V) :
    Matrix.petrovGalerkinMatrix L (fun j ↦ s j • ψ j) (fun k ↦ t k • φ k) =
      Matrix.diagonal s * Matrix.petrovGalerkinMatrix L ψ φ * Matrix.diagonal t := by
  ext j k
  simp [Matrix.petrovGalerkinMatrix_apply, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.diagonal_apply]
  ring

/-- Rescaling test vectors by `s : J → ℝ` applies `Matrix.diagonal s` to `discretizeRhs`. -/
theorem discretizeRhs_smul_left {J W : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s : J → ℝ) (ψ : J → W) (f : W) :
    discretizeRhs (fun j ↦ s j • ψ j) f = Matrix.diagonal s *ᵥ discretizeRhs ψ f := by
  ext j; simp [discretizeRhs_apply, real_inner_smul_left, Matrix.mulVec_diagonal]

end AdjointEquivalence

/-! ### Finite-precision matrix preconditioning barrier and diagonal exception -/

section MatrixPreconditioningBarrier
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_diag_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.diagonal ![a, b]‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · simp [Real.norm_of_nonneg ha]
    · simp [Real.norm_of_nonneg hb]
  · refine max_le ?_ ?_
    · simpa [Real.norm_of_nonneg ha] using norm_le_pi_norm ![a, b] 0
    · simpa [Real.norm_of_nonneg hb] using norm_le_pi_norm ![a, b] 1

/-- **Finite-precision matrix-preconditioning error bound**: under Higham's matrix–vector rounding
bounds `‖ζ‖ ≤ ε * ‖L‖ * ‖v‖` and `‖ξ‖ ≤ ε * ‖R‖ * ‖L v + ζ‖` with `0 ≤ ε`, the preconditioned
product error is bounded by `(2 + ε) * ε * ‖R‖ * ‖L‖ * ‖v‖`. -/
theorem matrixPrecondRoundingError_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L R : Matrix ι ι ℝ) (v ζ ξ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hζ : ‖ζ‖ ≤ ε * ‖L‖ * ‖v‖) (hξ : ‖ξ‖ ≤ ε * ‖R‖ * ‖L.toEuclideanLin v + ζ‖) :
    ‖R.toEuclideanLin (L.toEuclideanLin v) -
        (R.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ)‖ ≤
      (2 + ε) * ε * ‖R‖ * ‖L‖ * ‖v‖ := by
  have herr_eq : R.toEuclideanLin (L.toEuclideanLin v) -
      (R.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ) = -(R.toEuclideanLin ζ + ξ) := by
    rw [map_add]; abel
  have hLv : ‖L.toEuclideanLin v‖ ≤ ‖L‖ * ‖v‖ := by
    simpa [Matrix.toLpLin_apply] using L.l2_opNorm_mulVec v
  have hRζ : ‖R.toEuclideanLin ζ‖ ≤ ‖R‖ * ‖ζ‖ := by
    simpa [Matrix.toLpLin_apply] using R.l2_opNorm_mulVec ζ
  have hLvζ : ‖L.toEuclideanLin v + ζ‖ ≤ (1 + ε) * ‖L‖ * ‖v‖ :=
    (norm_add_le _ _).trans ((add_le_add hLv hζ).trans_eq (by ring))
  rw [herr_eq, norm_neg]
  calc
    ‖R.toEuclideanLin ζ + ξ‖ ≤ ‖R.toEuclideanLin ζ‖ + ‖ξ‖ := norm_add_le _ _
    _ ≤ ‖R‖ * ‖ζ‖ + ε * ‖R‖ * ‖L.toEuclideanLin v + ζ‖ := add_le_add hRζ hξ
    _ ≤ ‖R‖ * (ε * ‖L‖ * ‖v‖) + ε * ‖R‖ * ((1 + ε) * ‖L‖ * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hζ (norm_nonneg R))
          (mul_le_mul_of_nonneg_left hLvζ (mul_nonneg hε (norm_nonneg R)))
    _ = (2 + ε) * ε * ‖R‖ * ‖L‖ * ‖v‖ := by ring

/-- **Inverse-preconditioned rounding upper bound**: when `IsUnit L` and `R = L⁻¹`, the rounding
error `‖v - (L⁻¹ (L v + ζ) + ξ)‖` is bounded by `(2 + ε) * ε * L.l2CondNumber * ‖v‖`. -/
theorem matrixPrecondRoundingError_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : IsUnit L) (v ζ ξ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hζ : ‖ζ‖ ≤ ε * ‖L‖ * ‖v‖) (hξ : ‖ξ‖ ≤ ε * ‖L⁻¹‖ * ‖L.toEuclideanLin v + ζ‖) :
    ‖v - (L⁻¹.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ)‖ ≤
      (2 + ε) * ε * L.l2CondNumber * ‖v‖ := by
  have hbound := matrixPrecondRoundingError_le L L⁻¹ v ζ ξ hε hζ hξ
  rw [inv_toEuclideanLin_mul_self hL v] at hbound
  refine hbound.trans_eq ?_; rw [Matrix.l2CondNumber_def]; ring

/-- **Sharpness / worst-case lower bound for matrix preconditioning**: for `[NeZero n]`,
invertible `L : Matrix (Fin n) (Fin n) ℝ`, and `0 < ε`, `L⁻¹.l2CondNumber = L.l2CondNumber` and
there exist `v ≠ 0` and rounding errors `ζ, ξ` satisfying the Higham bounds whose relative error is
at least `2 * ε * L.l2CondNumber` (hence at least `ε * L.l2CondNumber`). -/
theorem exists_matrixPrecondRoundingError_ge_cond {n : ℕ} [NeZero n]
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) {ε : ℝ} (hε : 0 < ε) :
    L⁻¹.l2CondNumber = L.l2CondNumber ∧
      ∃ v ζ ξ : EuclideanSpace ℝ (Fin n),
        v ≠ 0 ∧ ‖ζ‖ ≤ ε * ‖L‖ * ‖v‖ ∧ ‖ξ‖ ≤ ε * ‖L⁻¹‖ * ‖L.toEuclideanLin v + ζ‖ ∧
        2 * ε * L.l2CondNumber ≤
          ‖(L⁻¹.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ) - v‖ / ‖v‖ ∧
        ε * L.l2CondNumber ≤
          ‖(L⁻¹.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ) - v‖ / ‖v‖ := by
  refine ⟨Matrix.l2CondNumber_inv L, ?_⟩
  obtain ⟨v, hv_norm, -, hv_att⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self L
  obtain ⟨u₀, hu₀_norm, -, hu₀_att⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self L⁻¹
  let u : EuclideanSpace ℝ (Fin n) := if 0 ≤ ⟪L.toEuclideanLin v, u₀⟫ then u₀ else -u₀
  have hu_norm : ‖u‖ = 1 := by
    by_cases h : 0 ≤ ⟪L.toEuclideanLin v, u₀⟫ <;> simp [u, h, hu₀_norm]
  have hu_att : ‖L⁻¹.toEuclideanLin u‖ = ‖L⁻¹‖ := by
    by_cases h : 0 ≤ ⟪L.toEuclideanLin v, u₀⟫ <;> simp [u, h, hu₀_att]
  have hu_inner : 0 ≤ ⟪L.toEuclideanLin v, u⟫ := by
    by_cases h : 0 ≤ ⟪L.toEuclideanLin v, u₀⟫
    · simp [u, h]
    · simp only [u, h, ↓reduceIte, inner_neg_right]; linarith [not_le.mp h]
  let ζ : EuclideanSpace ℝ (Fin n) := (ε * ‖L‖) • u
  let ξ : EuclideanSpace ℝ (Fin n) := (ε * ‖L.toEuclideanLin v + ζ‖) • (L⁻¹.toEuclideanLin u)
  have hζ_norm : ‖ζ‖ = ε * ‖L‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg L)), hu_norm, hv_norm,
      mul_one]
  have hξ_norm : ‖ξ‖ = ε * ‖L⁻¹‖ * ‖L.toEuclideanLin v + ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg _)), hu_att]; ring
  have hLvζ_ge : ‖L‖ ≤ ‖L.toEuclideanLin v + ζ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_add_sq_real, hv_att]
    have hinner_ζ : 0 ≤ ⟪L.toEuclideanLin v, ζ⟫ := by
      rw [real_inner_smul_right]; exact mul_nonneg (mul_nonneg hε.le (norm_nonneg L)) hu_inner
    linarith [sq_nonneg ‖ζ‖]
  have herr_eq : (L⁻¹.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ) - v =
      (ε * (‖L‖ + ‖L.toEuclideanLin v + ζ‖)) • L⁻¹.toEuclideanLin u := by
    rw [map_add, inv_toEuclideanLin_mul_self hL v]
    calc
      (v + L⁻¹.toEuclideanLin ζ + ξ) - v
        = (ε * ‖L‖) • L⁻¹.toEuclideanLin u +
            (ε * ‖L.toEuclideanLin v + ζ‖) • L⁻¹.toEuclideanLin u := by
          simp [ζ, ξ, map_smul]; abel
      _ = (ε * (‖L‖ + ‖L.toEuclideanLin v + ζ‖)) • L⁻¹.toEuclideanLin u := by
          rw [← add_smul]; ring_nf
  have herr_ge : 2 * ε * L.l2CondNumber ≤
      ‖(L⁻¹.toEuclideanLin (L.toEuclideanLin v + ζ) + ξ) - v‖ / ‖v‖ := by
    rw [herr_eq, hv_norm, div_one, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hε.le (add_nonneg (norm_nonneg _) (norm_nonneg _))),
      hu_att, Matrix.l2CondNumber_def]
    calc
      2 * ε * (‖L‖ * ‖L⁻¹‖) = ε * (‖L‖ + ‖L‖) * ‖L⁻¹‖ := by ring
      _ ≤ ε * (‖L‖ + ‖L.toEuclideanLin v + ζ‖) * ‖L⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLvζ_ge) hε.le) (norm_nonneg _)
  refine ⟨v, ζ, ξ, norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero),
    hζ_norm.le, hξ_norm.le, herr_ge, ?_⟩
  linarith [mul_nonneg hε.le L.l2CondNumber_nonneg]

/-- **Unitary-diagonal conditioning witness**: for every `[NeZero n]` and every orthogonal matrix
`U ∈ Matrix.unitaryGroup (Fin n) ℝ`, `L = U * diagonal (fun k : Fin n ↦ (k : ℝ) + 1) * star U`
is nonsingular and has exact Euclidean condition number `L.l2CondNumber = n`. -/
theorem fig2_1_unitary_diag_cond {n : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k : Fin n ↦ (k : ℝ) + 1
    let L : Matrix (Fin n) (Fin n) ℝ := U * D * star U
    IsUnit L ∧ L.l2CondNumber = (n : ℝ) := by
  dsimp only; set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k : Fin n ↦ (k : ℝ) + 1
  have hD_unit : IsUnit D := D.isUnit_iff_isUnit_det.mpr <| by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity).isUnit
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨star U, Unitary.mul_star_self_of_mem hU⟩
  have hUs_unit : IsUnit (star U) :=
    isUnit_iff_exists_inv.mpr ⟨U, Unitary.star_mul_self_of_mem hU⟩
  have hDinv : D⁻¹ = Matrix.diagonal fun k : Fin n ↦ ((k : ℝ) + 1)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      rw [show D = Matrix.diagonal (fun k : Fin n ↦ (k : ℝ) + 1) from rfl,
        Matrix.diagonal_mul_diagonal]
      have h1 : (fun k : Fin n ↦ ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹) = 1 :=
        funext fun k ↦ mul_inv_cancel₀ (by positivity)
      rw [h1]; rfl
  have hnormD : ‖D‖ = (n : ℝ) := by
    rw [show D = Matrix.diagonal (fun k : Fin n ↦ (k : ℝ) + 1) from rfl,
      Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun k ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (by positivity)]; exact_mod_cast k.isLt
    · let k_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hk_last : (k_last : ℝ) + 1 = (n : ℝ) := by
        have hnat : (n - 1) + 1 = n := Nat.sub_add_cancel (NeZero.pos n); exact_mod_cast hnat
      have hle := norm_le_pi_norm (fun k : Fin n ↦ (k : ℝ) + 1) k_last
      rwa [Real.norm_of_nonneg (by positivity), hk_last] at hle
  have hnormDinv : ‖D⁻¹‖ = 1 := by
    rw [hDinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)])
    · simpa only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, inv_one, norm_one]
        using norm_le_pi_norm (fun k : Fin n ↦ ((k : ℝ) + 1)⁻¹) 0
  refine ⟨(hU_unit.mul hD_unit).mul hUs_unit, ?_⟩
  rw [Matrix.l2CondNumber_unitary_mul_mul D hU (Unitary.star_mem hU), D.l2CondNumber_def,
    hnormD, hnormDinv, mul_one]

/-- **Entrywise relative perturbation bound via Frobenius–spectral equivalence**: for square
matrices `M, Δ : Matrix (Fin n) (Fin n) ℝ`, if `0 ≤ ε` and `|Δ i j| ≤ ε * |M i j|` for all
`i, j`, then `‖Δ‖ ≤ ε * Real.sqrt n * ‖M‖`. -/
theorem l2_opNorm_le_sqrt_card_mul_of_abs_le {n : ℕ} (M Δ : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hΔ : ∀ i j : Fin n, |Δ i j| ≤ ε * |M i j|) :
    ‖Δ‖ ≤ ε * Real.sqrt n * ‖M‖ := by
  obtain ⟨hΔ_le, -⟩ := Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul Δ
  obtain ⟨-, hM_frob⟩ := Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, ‖Δ i j‖ ^ 2 ≤
      ε ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : ‖Δ i j‖ ^ 2 ≤ (ε * ‖M i j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mpr
        (by simpa only [Real.norm_eq_abs] using hΔ i j)
    linarith [hsq, show (ε * ‖M i j‖) ^ 2 = ε ^ 2 * ‖M i j‖ ^ 2 by ring]
  have hsqrt_le : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖Δ i j‖ ^ 2) ≤
      ε * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) :=
    (Real.sqrt_le_sqrt hsum_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε])
  have hrank_le : M.rank ≤ n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  calc
    ‖Δ‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖Δ i j‖ ^ 2) := hΔ_le
    _ ≤ ε * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) := hsqrt_le
    _ ≤ ε * (Real.sqrt M.rank * ‖M‖) := mul_le_mul_of_nonneg_left hM_frob hε
    _ ≤ ε * (Real.sqrt n * ‖M‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hrank_le)) (norm_nonneg M)) hε
    _ = ε * Real.sqrt n * ‖M‖ := by ring

/-- **Diagonal-preconditioning exception**: for `D = Matrix.diagonal d` and any `A, Δ : Matrix
(Fin n) (Fin n) ℝ`, an entrywise relative perturbation `|Δ i j| ≤ ε * |(D * A) i j|` (`0 ≤ ε`)
satisfies `‖Δ‖ ≤ ε * Real.sqrt n * ‖D * A‖`, independent of `‖D‖ * ‖A‖`. -/
theorem diagonal_precond_entrywise_opNorm_le {n : ℕ} (d : Fin n → ℝ)
    (A Δ : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hΔ : ∀ i j : Fin n, |Δ i j| ≤ ε * |(Matrix.diagonal d * A) i j|) :
    ‖Δ‖ ≤ ε * Real.sqrt n * ‖Matrix.diagonal d * A‖ :=
  l2_opNorm_le_sqrt_card_mul_of_abs_le (Matrix.diagonal d * A) Δ hε hΔ

/-- **Concrete `Fin 2` separation witness for the diagonal exception**: for `1 < C`,
`D = diagonal ![1, C]` and `A = diagonal ![C, 1]` satisfy `D * A = diagonal ![C, C]`,
`‖D * A‖ = C`, `(D * A).l2CondNumber = 1`, `‖D‖ * ‖A‖ = C ^ 2`, and any entrywise `ε`-relative
perturbation `Δ` of `D * A` satisfies `‖Δ‖ ≤ ε * Real.sqrt 2 * C`. -/
theorem diagonal_precond_fin_two_witness {C : ℝ} (hC : 1 < C) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, C]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![C, 1]
    IsUnit D ∧ IsUnit A ∧ IsUnit (D * A) ∧
      D * A = Matrix.diagonal ![C, C] ∧
      ‖D * A‖ = C ∧ (D * A).l2CondNumber = 1 ∧ ‖D‖ * ‖A‖ = C ^ 2 ∧
      ∀ (Δ : Matrix (Fin 2) (Fin 2) ℝ) {ε : ℝ}, 0 ≤ ε →
        (∀ i j : Fin 2, |Δ i j| ≤ ε * |(D * A) i j|) →
        ‖Δ‖ ≤ ε * Real.sqrt 2 * C := by
  dsimp only; set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, C]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![C, 1]
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hDA : D * A = Matrix.diagonal ![C, C] := by
    rw [show D = Matrix.diagonal ![1, C] from rfl, show A = Matrix.diagonal ![C, 1] from rfl,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hDA_inv : (D * A)⁻¹ = Matrix.diagonal ![C⁻¹, C⁻¹] := Matrix.inv_eq_right_inv <| by
    rw [hDA, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hC_pos.ne']
  have hnorm_DA : ‖D * A‖ = C := by
    rw [hDA, l2_opNorm_diag_two hC_pos.le hC_pos.le, max_self]
  have hnorm_DAinv : ‖(D * A)⁻¹‖ = C⁻¹ := by
    rw [hDA_inv, l2_opNorm_diag_two (inv_nonneg.mpr hC_pos.le) (inv_nonneg.mpr hC_pos.le),
      max_self]
  refine ⟨D.isUnit_iff_isUnit_det.mpr (by simp [D, Matrix.det_diagonal, hC_pos.ne']),
    A.isUnit_iff_isUnit_det.mpr (by simp [A, Matrix.det_diagonal, hC_pos.ne']),
    (D * A).isUnit_iff_isUnit_det.mpr (by rw [hDA, Matrix.det_diagonal]; simp [hC_pos.ne']),
    hDA, hnorm_DA,
    by rw [Matrix.l2CondNumber_def, hnorm_DA, hnorm_DAinv, mul_inv_cancel₀ hC_pos.ne'],
    by rw [show D = Matrix.diagonal ![1, C] from rfl, show A = Matrix.diagonal ![C, 1] from rfl,
      l2_opNorm_diag_two zero_le_one hC_pos.le, l2_opNorm_diag_two hC_pos.le zero_le_one,
      max_eq_right hC.le, max_eq_left hC.le]; ring,
    fun Δ ε hε hΔ ↦ ?_⟩
  have hbound := diagonal_precond_entrywise_opNorm_le ![1, C] A Δ hε hΔ
  rw [hnorm_DA] at hbound; exact hbound.trans_eq (by norm_num)

end MatrixPreconditioningBarrier

/-! ### Operator-norm inheritance by the discretized Petrov–Galerkin matrix -/

section OperatorNormInheritance
open scoped Matrix.Norms.L2Operator

/-- **Operator-norm inheritance for continuous linear operators**: if `L : V →L[ℝ] W` and the
test and trial synthesis operators satisfy `‖TauCeti.synthesisMap ℝ ψ w‖ ≤ Γ_ψ * ‖w‖` and
`‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖` (`0 ≤ Γ_ψ, Γ_φ`), then
`‖Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ‖ ≤ ‖L‖ * Γ_ψ * Γ_φ`. -/
theorem l2_opNorm_petrovGalerkinMatrix_clm_le {J K V W : Type*} [Fintype J] [Fintype K]
    [DecidableEq K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (ψ : J → W) (φ : K → V) {Γ_ψ Γ_φ : ℝ}
    (hψ_nonneg : 0 ≤ Γ_ψ) (hφ_nonneg : 0 ≤ Γ_φ)
    (hψ : ∀ w : EuclideanSpace ℝ J, ‖TauCeti.synthesisMap ℝ ψ w‖ ≤ Γ_ψ * ‖w‖)
    (hφ : ∀ v : EuclideanSpace ℝ K, ‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖) :
    ‖Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ‖ ≤ ‖L‖ * Γ_ψ * Γ_φ :=
  Matrix.l2_opNorm_petrovGalerkinMatrix_le L.toLinearMap ψ φ (norm_nonneg L) hψ_nonneg hφ_nonneg
    (fun v _ ↦ L.le_opNorm v) hψ hφ

/-- **Lower Gram-eigenvalue synthesis norm equivalence**: for any positive-definite Gram matrix
`G = Matrix.gramMass LinearMap.id q` on a nonempty finite index type,
`Real.sqrt hG.isHermitian.isSymm.minEigenvalue * ‖z‖ ≤ ‖TauCeti.synthesisMap ℝ q z‖`. -/
theorem sqrt_minEigenvalue_gramMass_le_norm_synthesisMap {I X : Type*} [Fintype I]
    [Nonempty I] [NormedAddCommGroup X] [InnerProductSpace ℝ X] {q : I → X}
    (hG : (Matrix.gramMass LinearMap.id q).PosDef) (z : EuclideanSpace ℝ I) :
    Real.sqrt hG.isHermitian.isSymm.minEigenvalue * ‖z‖ ≤
      ‖TauCeti.synthesisMap ℝ q z‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hG.isSymm_minEigenvalue_pos.le,
    Matrix.norm_synthesisMap_sq_eq_dotProduct_gramMass]
  have hnorm_sq : ‖z‖ ^ 2 = dotProduct z.ofLp z.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hnorm_sq]; exact hG.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le z.ofLp

/-- **Upper Gram-eigenvalue synthesis norm equivalence**: for any positive-definite Gram matrix
`G = Matrix.gramMass LinearMap.id q` on a nonempty finite index type,
`‖TauCeti.synthesisMap ℝ q z‖ ≤ Real.sqrt hG.isHermitian.isSymm.maxEigenvalue * ‖z‖`. -/
theorem norm_synthesisMap_le_sqrt_maxEigenvalue_gramMass {I X : Type*} [Fintype I]
    [Nonempty I] [NormedAddCommGroup X] [InnerProductSpace ℝ X] {q : I → X}
    (hG : (Matrix.gramMass LinearMap.id q).PosDef) (z : EuclideanSpace ℝ I) :
    ‖TauCeti.synthesisMap ℝ q z‖ ≤
      Real.sqrt hG.isHermitian.isSymm.maxEigenvalue * ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hG.maxEigenvalue_pos.le,
    Matrix.norm_synthesisMap_sq_eq_dotProduct_gramMass]
  have hnorm_sq : ‖z‖ ^ 2 = dotProduct z.ofLp z.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hnorm_sq]; exact hG.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul z.ofLp

/-- **Gram-eigenvalue operator-norm inheritance**: for `L : V →L[ℝ] W` and bases `ψ, φ` with
positive-definite Gram matrices `hGψ, hGφ`,
`‖Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ‖ ≤
‖L‖ * Real.sqrt hGψ.isHermitian.isSymm.maxEigenvalue *
Real.sqrt hGφ.isHermitian.isSymm.maxEigenvalue`. -/
theorem l2_opNorm_petrovGalerkinMatrix_clm_le_gram_maxEigenvalue {J K V W : Type*}
    [Fintype J] [Nonempty J] [Fintype K] [Nonempty K] [DecidableEq K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) {ψ : J → W} {φ : K → V}
    (hGψ : (Matrix.gramMass LinearMap.id ψ).PosDef)
    (hGφ : (Matrix.gramMass LinearMap.id φ).PosDef) :
    ‖Matrix.petrovGalerkinMatrix L.toLinearMap ψ φ‖ ≤
      ‖L‖ * Real.sqrt hGψ.isHermitian.isSymm.maxEigenvalue *
        Real.sqrt hGφ.isHermitian.isSymm.maxEigenvalue :=
  l2_opNorm_petrovGalerkinMatrix_clm_le L ψ φ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (norm_synthesisMap_le_sqrt_maxEigenvalue_gramMass hGψ)
    (norm_synthesisMap_le_sqrt_maxEigenvalue_gramMass hGφ)

end OperatorNormInheritance

/-! ### Domain-authentic witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses
open scoped Matrix.Norms.L2Operator

/-- **Concrete `Fin 2` witness for FOP adjoint-basis equivalence and condition-number reduction**:
taking `L(x₀, x₁) = (2 x₀, 3 x₁)`, left preconditioner `R_l(y₀, y₁) = (y₀ / 2, y₁ / 3)`,
`R_r = id`, standard basis `e`, and `f = (2, 3)`, the FOP matrix is `1` (reducing the condition
number from `3 / 2` to `1`) and matches `petrovGalerkinMatrix L.toLinearMap (R_l† ∘ e) (id ∘ e)`
while `discretizeRhs e (R_l f) = ![1, 1]`. -/
theorem exists_fop_adjoint_petrovGalerkin_witness :
    ∃ (L R_l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : Fin 2 → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2)),
      Matrix.petrovGalerkinMatrix (R_l.comp (L.comp (ContinuousLinearMap.id ℝ _))).toLinearMap e e =
        1 ∧
      Matrix.petrovGalerkinMatrix (R_l.comp (L.comp (ContinuousLinearMap.id ℝ _))).toLinearMap e e =
        Matrix.petrovGalerkinMatrix L.toLinearMap (R_l† ∘ e) (ContinuousLinearMap.id ℝ _ ∘ e) ∧
      discretizeRhs e (R_l f) = ![1, 1] ∧
      discretizeRhs e (R_l f) = discretizeRhs (R_l† ∘ e) f ∧
      (Matrix.petrovGalerkinMatrix L.toLinearMap e e).l2CondNumber = 3 / 2 ∧
      (Matrix.petrovGalerkinMatrix (R_l.comp (L.comp (ContinuousLinearMap.id ℝ _))).toLinearMap
        e e).l2CondNumber = 1 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(2 : ℝ), 3])
  let R_l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 3])
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  have hRL_eq : R_l.comp (L.comp (ContinuousLinearMap.id ℝ _)) = ContinuousLinearMap.id ℝ _ := by
    ext x i; fin_cases i <;>
      simp [L, R_l, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hmat1 :
      Matrix.petrovGalerkinMatrix (R_l.comp (L.comp (ContinuousLinearMap.id ℝ _))).toLinearMap e e =
        1 := by
    ext i j; rw [Matrix.petrovGalerkinMatrix_apply, hRL_eq]
    fin_cases i <;> fin_cases j <;> simp [e, PiLp.inner_apply]
  have hRlf : R_l f = WithLp.toLp 2 ![1, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [R_l, f, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hrhs : discretizeRhs e (R_l f) = ![1, 1] := by
    ext i; fin_cases i <;> simp [discretizeRhs_apply, hRlf, e, PiLp.inner_apply]
  have hLmat : Matrix.petrovGalerkinMatrix L.toLinearMap e e = Matrix.diagonal ![(2 : ℝ), 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.petrovGalerkinMatrix_apply, L, e, Matrix.toEuclideanCLM_apply,
        Matrix.toLpLin_apply, PiLp.inner_apply]
  have hLmat_inv : (Matrix.diagonal ![(2 : ℝ), 3])⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 3] :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hL_cond : (Matrix.petrovGalerkinMatrix L.toLinearMap e e).l2CondNumber = 3 / 2 := by
    rw [hLmat, Matrix.l2CondNumber_def, hLmat_inv, l2_opNorm_diag_two (by norm_num) (by norm_num),
      l2_opNorm_diag_two (by norm_num) (by norm_num)]
    norm_num
  exact ⟨L, R_l, e, f, hmat1, fop_petrovGalerkinMatrix_eq_adjoint L _ R_l e e, hrhs,
    fop_rhs_eq_adjoint R_l e f, hL_cond, by rw [hmat1, Matrix.l2CondNumber_one]⟩

end Witnesses

end Papers.arxiv_2105_07963
