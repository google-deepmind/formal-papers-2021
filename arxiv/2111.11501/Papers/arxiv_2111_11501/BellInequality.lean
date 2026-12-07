module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2111_11501.QuantumAnglesDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Bell States, Quantum Correlations, and Bell's Inequality in the Plane

This module formalizes Sections 4.1 and 4.2 of Beneduci, Frion, and Gazeau,
*Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `canonicalTensorBasis`: canonical orthonormal tensor basis of
  `EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)` ordered as
  `|0⟩ ⊗ |0⟩`, `|π/2⟩ ⊗ |π/2⟩`, `|0⟩ ⊗ |π/2⟩`, `|π/2⟩ ⊗ |0⟩`.
- `bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`, `bellState`, `bellBasis`:
  the four Bell states, their orthonormality, the resulting `OrthonormalBasis`, non-separability
  (entanglement), and quantum measurement correlations for `|Φ⁺⟩`.
- `obsTensor`, `inner_bellPsiMinus_sigmaAngle`: tensor-product observable `σ_{φ_a} ⊗ σ_{φ_b}`
  and the singlet expectation `⟨Ψ⁻ | (σ_{φ_a} ⊗ σ_{φ_b}) | Ψ⁻⟩ = -cos (φ_a - φ_b)`.
- `hvExpectation`, `hvDensityMeasure`, `abs_hvExpectation_le_one`,
  `hvExpectation_diag_eq_neg_one_imp`, `baby_bell_inequality`, `bell_trig_ineq_of_singlet`,
  `bell_inequality_violated`, `no_local_hidden_variable_model_for_singlet`,
  `no_local_hidden_variable_density_for_singlet`: local hidden-variable correlation model,
  derivation of the baby Bell inequality and its trigonometric consequences, explicit violation
  for `0 < |η| < π / 4`, and impossibility of reproducing the quantum singlet correlation.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Sections 4.1–4.2:
- Section 4.1, Eq. `\eqref{tensbas}`: `canonicalTensorBasis`.
- Section 4.1, Eq. `\eqref{bell2}`: `bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`,
  `bellPsiMinus`, `bellBasis`, and maximal entanglement / correlation theorems for `|Φ⁺⟩`.
- Section 4.2, classical vs. quantum expectation and baby Bell inequality: `hvExpectation`,
  `inner_bellPsiMinus_sigmaAngle`, `abs_hvExpectation_le_one`,
  `hvExpectation_diag_eq_neg_one_imp`, `baby_bell_inequality`.
- Section 4.2, Eq. `\eqref{ineqsin}` and violation: `bell_trig_ineq_of_singlet`,
  `bell_inequality_violated`, `no_local_hidden_variable_model_for_singlet`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace TensorProduct
open MeasureTheory

namespace Papers.arxiv_2111_11501

section BellBasisAndStates

private def tensorOrderEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (0, 0) => 0
    | (1, 1) => 1
    | (0, 1) => 2
    | (1, 0) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (1, 1)
    | 2 => (0, 1)
    | 3 => (1, 0)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Canonical orthonormal basis of `ℝ² ⊗ ℝ²`:
`|0⟩ ⊗ |0⟩`, `|π/2⟩ ⊗ |π/2⟩`, `|0⟩ ⊗ |π/2⟩`, `|π/2⟩ ⊗ |0⟩`. -/
noncomputable def canonicalTensorBasis :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).tensorProduct
    (EuclideanSpace.basisFun (Fin 2) ℝ)).reindex tensorOrderEquiv

@[simp]
lemma canonicalTensorBasis_zero :
    canonicalTensorBasis 0 = pureKet 0 ⊗ₜ[ℝ] pureKet 0 := by
  simp [canonicalTensorBasis, OrthonormalBasis.reindex_apply, tensorOrderEquiv,
    EuclideanSpace.basisFun_apply, pureKet_zero]

@[simp]
lemma canonicalTensorBasis_one :
    canonicalTensorBasis 1 = pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2) := by
  simp [canonicalTensorBasis, OrthonormalBasis.reindex_apply, tensorOrderEquiv,
    EuclideanSpace.basisFun_apply, pureKet_pi_div_two]

@[simp]
lemma canonicalTensorBasis_two :
    canonicalTensorBasis 2 = pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2) := by
  simp [canonicalTensorBasis, OrthonormalBasis.reindex_apply, tensorOrderEquiv,
    EuclideanSpace.basisFun_apply, pureKet_zero, pureKet_pi_div_two]

@[simp]
lemma canonicalTensorBasis_three :
    canonicalTensorBasis 3 = pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0 := by
  simp [canonicalTensorBasis, OrthonormalBasis.reindex_apply, tensorOrderEquiv,
    EuclideanSpace.basisFun_apply, pureKet_zero, pureKet_pi_div_two]

/-- Bell state `|Φ⁺⟩ = (1 / √2) (|0⟩ ⊗ |0⟩ + |π/2⟩ ⊗ |π/2⟩)`. -/
noncomputable def bellPhiPlus : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) •
    (pureKet 0 ⊗ₜ[ℝ] pureKet 0 + pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2))

/-- Bell state `|Φ⁻⟩ = (1 / √2) (|0⟩ ⊗ |0⟩ - |π/2⟩ ⊗ |π/2⟩)`. -/
noncomputable def bellPhiMinus : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) •
    (pureKet 0 ⊗ₜ[ℝ] pureKet 0 - pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2))

/-- Bell state `|Ψ⁺⟩ = (1 / √2) (|0⟩ ⊗ |π/2⟩ + |π/2⟩ ⊗ |0⟩)`. -/
noncomputable def bellPsiPlus : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) •
    (pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2) + pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0)

/-- Singlet Bell state `|Ψ⁻⟩ = (1 / √2) (-|0⟩ ⊗ |π/2⟩ + |π/2⟩ ⊗ |0⟩)`. -/
noncomputable def bellPsiMinus : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) •
    (-(pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2)) + pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0)

lemma bellPhiPlus_def :
    bellPhiPlus = (1 / Real.sqrt 2) •
      (pureKet 0 ⊗ₜ[ℝ] pureKet 0 + pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) := by rfl

lemma bellPhiMinus_def :
    bellPhiMinus = (1 / Real.sqrt 2) •
      (pureKet 0 ⊗ₜ[ℝ] pureKet 0 - pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) := by rfl

lemma bellPsiPlus_def :
    bellPsiPlus = (1 / Real.sqrt 2) •
      (pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2) + pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0) := by rfl

lemma bellPsiMinus_def :
    bellPsiMinus = (1 / Real.sqrt 2) •
      (-(pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2)) + pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0) := by
  rfl

/-- Family of the four Bell states indexed by `Fin 4`. -/
noncomputable def bellState :
    Fin 4 → EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => bellPhiPlus
  | 1 => bellPhiMinus
  | 2 => bellPsiPlus
  | 3 => bellPsiMinus

lemma bellState_def (i : Fin 4) :
    bellState i = match i with
      | 0 => bellPhiPlus | 1 => bellPhiMinus | 2 => bellPsiPlus | 3 => bellPsiMinus := by rfl

@[simp] lemma bellState_zero : bellState 0 = bellPhiPlus := by rfl
@[simp] lemma bellState_one : bellState 1 = bellPhiMinus := by rfl
@[simp] lemma bellState_two : bellState 2 = bellPsiPlus := by rfl
@[simp] lemma bellState_three : bellState 3 = bellPsiMinus := by rfl

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma inv_sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [← one_div, inv_sqrt_two_sq]

private lemma inv_sqrt_two_mul_self : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  rw [← sq, inv_sqrt_two_sq]

private lemma inner_pureKet_zero_self : ⟪pureKet 0, pureKet 0⟫_ℝ = 1 := by simp
private lemma inner_pureKet_pi_div_two_self :
    ⟪pureKet (Real.pi / 2), pureKet (Real.pi / 2)⟫_ℝ = 1 := by simp
private lemma inner_pureKet_pi_div_two_zero : ⟪pureKet (Real.pi / 2), pureKet 0⟫_ℝ = 0 := by simp

/-- The four Bell states form an orthonormal family in `ℝ² ⊗ ℝ²`. -/
theorem orthonormal_bellState : Orthonormal ℝ bellState := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only [bellState]
     simp only [bellPhiPlus_def, bellPhiMinus_def, bellPsiPlus_def, bellPsiMinus_def,
       real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
       inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
       TensorProduct.inner_tmul, inner_pureKet_zero_self, inner_pureKet_pi_div_two_self,
       inner_pureKet_zero_pi_div_two, inner_pureKet_pi_div_two_zero]
     ring_nf
     try simp only [inv_sqrt_two_inv_sq]
     split_ifs with h
     · first | exact absurd h (by decide) | norm_num
     · norm_num)

@[simp] lemma norm_bellPhiPlus : ‖bellPhiPlus‖ = 1 := orthonormal_bellState.norm_eq_one 0
@[simp] lemma norm_bellPhiMinus : ‖bellPhiMinus‖ = 1 := orthonormal_bellState.norm_eq_one 1
@[simp] lemma norm_bellPsiPlus : ‖bellPsiPlus‖ = 1 := orthonormal_bellState.norm_eq_one 2
@[simp] lemma norm_bellPsiMinus : ‖bellPsiMinus‖ = 1 := orthonormal_bellState.norm_eq_one 3

private lemma bellState_span_top :
    ⊤ ≤ Submodule.span ℝ (Set.range bellState) := by
  have hs (i : Fin 4) : bellState i ∈ Submodule.span ℝ (Set.range bellState) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hhalf : (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    have h : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); field_simp
  have hmem (k : Fin 4) : canonicalTensorBasis k ∈ Submodule.span ℝ (Set.range bellState) := by
    fin_cases k
    · change canonicalTensorBasis 0 ∈ _; rw [canonicalTensorBasis_zero]
      convert Submodule.smul_mem _ (Real.sqrt 2 / 2) (Submodule.add_mem _ (hs 0) (hs 1)) using 1
      simp only [bellState_zero, bellState_one, bellPhiPlus_def, bellPhiMinus_def, smul_add,
        smul_sub, smul_smul, hhalf]; module
    · change canonicalTensorBasis 1 ∈ _; rw [canonicalTensorBasis_one]
      convert Submodule.smul_mem _ (Real.sqrt 2 / 2) (Submodule.sub_mem _ (hs 0) (hs 1)) using 1
      simp only [bellState_zero, bellState_one, bellPhiPlus_def, bellPhiMinus_def, smul_add,
        smul_sub, smul_smul, hhalf]; module
    · change canonicalTensorBasis 2 ∈ _; rw [canonicalTensorBasis_two]
      convert Submodule.smul_mem _ (Real.sqrt 2 / 2) (Submodule.sub_mem _ (hs 2) (hs 3)) using 1
      simp only [bellState_two, bellState_three, bellPsiPlus_def, bellPsiMinus_def, smul_add,
        smul_sub, smul_smul, hhalf]; module
    · change canonicalTensorBasis 3 ∈ _; rw [canonicalTensorBasis_three]
      convert Submodule.smul_mem _ (Real.sqrt 2 / 2) (Submodule.add_mem _ (hs 2) (hs 3)) using 1
      simp only [bellState_two, bellState_three, bellPsiPlus_def, bellPsiMinus_def, smul_add,
        smul_smul, hhalf]; module
  rw [← canonicalTensorBasis.toBasis.span_eq]
  exact Submodule.span_le.mpr fun x ⟨k, hk⟩ ↦ hk ▸ hmem k

/-- The Bell orthonormal basis of `EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bellBasis :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  (Module.Basis.mk orthonormal_bellState.linearIndependent bellState_span_top).toOrthonormalBasis
    (by simpa using orthonormal_bellState)

@[simp]
lemma bellBasis_apply (i : Fin 4) : bellBasis i = bellState i := by simp [bellBasis]

/-- Tensor-product observable `σ_{φ_a} ⊗ σ_{φ_b}` on `ℝ² ⊗ ℝ²`. -/
noncomputable def obsTensor (φ_a φ_b : ℝ) :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  TensorProduct.map (sigmaAngle φ_a).toEuclideanLin (sigmaAngle φ_b).toEuclideanLin

lemma obsTensor_def (φ_a φ_b : ℝ) :
    obsTensor φ_a φ_b =
      TensorProduct.map (sigmaAngle φ_a).toEuclideanLin (sigmaAngle φ_b).toEuclideanLin := by rfl

@[simp]
lemma obsTensor_tmul (φ_a φ_b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    obsTensor φ_a φ_b (u ⊗ₜ[ℝ] v) =
      (sigmaAngle φ_a).toEuclideanLin u ⊗ₜ[ℝ] (sigmaAngle φ_b).toEuclideanLin v := by rfl

private lemma sigmaAngle_toEuclideanLin_zero (φ : ℝ) :
    (sigmaAngle φ).toEuclideanLin (pureKet 0) =
      Real.cos φ • pureKet 0 + Real.sin φ • pureKet (Real.pi / 2) := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma sigmaAngle_toEuclideanLin_pi_div_two (φ : ℝ) :
    (sigmaAngle φ).toEuclideanLin (pureKet (Real.pi / 2)) =
      Real.sin φ • pureKet 0 - Real.cos φ • pureKet (Real.pi / 2) := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [sub_eq_add_neg]

/-- Inner products and Born probabilities of `|Φ⁺⟩` in the canonical tensor basis. -/
theorem bellPhiPlus_inner_zero_zero :
    ⟪pureKet 0 ⊗ₜ[ℝ] pureKet 0, bellPhiPlus⟫_ℝ = 1 / Real.sqrt 2 := by
  simp [bellPhiPlus_def, real_inner_smul_right, inner_add_right]

theorem bellPhiPlus_inner_zero_zero_sq :
    ⟪pureKet 0 ⊗ₜ[ℝ] pureKet 0, bellPhiPlus⟫_ℝ ^ 2 = 1 / 2 := by
  rw [bellPhiPlus_inner_zero_zero, inv_sqrt_two_sq]

theorem bellPhiPlus_inner_pi_pi :
    ⟪pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2), bellPhiPlus⟫_ℝ = 1 / Real.sqrt 2 := by
  simp [bellPhiPlus_def, real_inner_smul_right, inner_add_right]

theorem bellPhiPlus_inner_pi_pi_sq :
    ⟪pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2), bellPhiPlus⟫_ℝ ^ 2 = 1 / 2 := by
  rw [bellPhiPlus_inner_pi_pi, inv_sqrt_two_sq]

theorem bellPhiPlus_inner_zero_pi :
    ⟪pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2), bellPhiPlus⟫_ℝ = 0 := by
  simp [bellPhiPlus_def, real_inner_smul_right, inner_add_right]

theorem bellPhiPlus_inner_pi_zero :
    ⟪pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0, bellPhiPlus⟫_ℝ = 0 := by
  simp [bellPhiPlus_def, real_inner_smul_right, inner_add_right]

/-- Joint measurement probability `⟨Φ⁺ | (E_α ⊗ E_β) | Φ⁺⟩ = (1/2) cos²(α - β)`. -/
theorem bellPhiPlus_joint_proj_prob (α β : ℝ) :
    ⟪bellPhiPlus,
      TensorProduct.map (pureProj α).toEuclideanLin (pureProj β).toEuclideanLin bellPhiPlus⟫_ℝ =
      1 / 2 * Real.cos (α - β) ^ 2 := by
  have hcos_a : Real.cos (α - Real.pi / 2) = Real.sin α := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  have hcos_b : Real.cos (β - Real.pi / 2) = Real.sin β := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  simp only [bellPhiPlus_def, map_smul, map_add, TensorProduct.map_tmul, pureProj_toEuclideanLin,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, TensorProduct.inner_tmul, inner_pureKet, sub_zero,
    hcos_a, hcos_b, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_sub]
  ring_nf; simp only [inv_sqrt_two_inv_sq]; ring

private lemma bellPhiPlus_inner_left_proj
    (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ⟪bellPhiPlus, TensorProduct.map P LinearMap.id bellPhiPlus⟫_ℝ =
      1 / 2 * (⟪pureKet 0, P (pureKet 0)⟫_ℝ +
        ⟪pureKet (Real.pi / 2), P (pureKet (Real.pi / 2))⟫_ℝ) := by
  simp only [bellPhiPlus_def, map_smul, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    TensorProduct.inner_tmul, inner_pureKet_zero_self, inner_pureKet_pi_div_two_self,
    inner_pureKet_zero_pi_div_two, inner_pureKet_pi_div_two_zero]
  ring_nf; simp only [inv_sqrt_two_inv_sq]; ring

private lemma bellPhiPlus_inner_right_proj
    (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ⟪bellPhiPlus, TensorProduct.map LinearMap.id P bellPhiPlus⟫_ℝ =
      1 / 2 * (⟪pureKet 0, P (pureKet 0)⟫_ℝ +
        ⟪pureKet (Real.pi / 2), P (pureKet (Real.pi / 2))⟫_ℝ) := by
  simp only [bellPhiPlus_def, map_smul, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    TensorProduct.inner_tmul, inner_pureKet_zero_self, inner_pureKet_pi_div_two_self,
    inner_pureKet_zero_pi_div_two, inner_pureKet_pi_div_two_zero]
  ring_nf; simp only [inv_sqrt_two_inv_sq]; ring

/-- Marginal probability `⟨Φ⁺ | (E_0 ⊗ I) | Φ⁺⟩ = 1/2` for subsystem `A`. -/
theorem bellPhiPlus_marginal_A_zero :
    ⟪bellPhiPlus, TensorProduct.map (pureProj 0).toEuclideanLin LinearMap.id bellPhiPlus⟫_ℝ =
      1 / 2 := by
  rw [bellPhiPlus_inner_left_proj]; simp [pureProj_toEuclideanLin]

/-- Marginal probability `⟨Φ⁺ | (E_{π/2} ⊗ I) | Φ⁺⟩ = 1/2` for subsystem `A`. -/
theorem bellPhiPlus_marginal_A_pi_div_two :
    ⟪bellPhiPlus,
      TensorProduct.map (pureProj (Real.pi / 2)).toEuclideanLin LinearMap.id bellPhiPlus⟫_ℝ =
      1 / 2 := by
  rw [bellPhiPlus_inner_left_proj]; simp [pureProj_toEuclideanLin]

/-- Marginal probability `⟨Φ⁺ | (I ⊗ E_0) | Φ⁺⟩ = 1/2` for subsystem `B`. -/
theorem bellPhiPlus_marginal_B_zero :
    ⟪bellPhiPlus, TensorProduct.map LinearMap.id (pureProj 0).toEuclideanLin bellPhiPlus⟫_ℝ =
      1 / 2 := by
  rw [bellPhiPlus_inner_right_proj]; simp [pureProj_toEuclideanLin]

/-- Marginal probability `⟨Φ⁺ | (I ⊗ E_{π/2}) | Φ⁺⟩ = 1/2` for subsystem `B`. -/
theorem bellPhiPlus_marginal_B_pi_div_two :
    ⟪bellPhiPlus,
      TensorProduct.map LinearMap.id (pureProj (Real.pi / 2)).toEuclideanLin bellPhiPlus⟫_ℝ =
      1 / 2 := by
  rw [bellPhiPlus_inner_right_proj]; simp [pureProj_toEuclideanLin]

/-- Quantum correlation `⟨Φ⁺ | (σ_{φ_a} ⊗ σ_{φ_b}) | Φ⁺⟩ = cos (φ_a - φ_b)`. -/
theorem inner_bellPhiPlus_obsTensor (φ_a φ_b : ℝ) :
    ⟪bellPhiPlus, obsTensor φ_a φ_b bellPhiPlus⟫_ℝ = Real.cos (φ_a - φ_b) := by
  simp only [bellPhiPlus_def, map_smul, map_add, obsTensor_tmul,
    sigmaAngle_toEuclideanLin_zero, sigmaAngle_toEuclideanLin_pi_div_two,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_right, TensorProduct.inner_tmul, inner_pureKet_zero_self,
    inner_pureKet_pi_div_two_self, inner_pureKet_zero_pi_div_two, inner_pureKet_pi_div_two_zero,
    Real.cos_sub]
  ring_nf
  simp only [inv_sqrt_two_inv_sq]
  ring

/-- Perfect standard-basis correlation `⟨Φ⁺ | (σ_0 ⊗ σ_0) | Φ⁺⟩ = 1`. -/
theorem inner_bellPhiPlus_obsTensor_zero :
    ⟪bellPhiPlus, obsTensor 0 0 bellPhiPlus⟫_ℝ = 1 := by
  simp [inner_bellPhiPlus_obsTensor]

private lemma tmul_det_zero_eq (x : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2))
    (hx : ∃ u v : EuclideanSpace ℝ (Fin 2), x = u ⊗ₜ[ℝ] v) :
    ⟪pureKet 0 ⊗ₜ[ℝ] pureKet 0, x⟫_ℝ *
        ⟪pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2), x⟫_ℝ =
      ⟪pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2), x⟫_ℝ *
        ⟪pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0, x⟫_ℝ := by
  rcases hx with ⟨u, v, rfl⟩
  simp only [TensorProduct.inner_tmul]
  ring

/-- Maximal entanglement: none of the four Bell states is a pure product tensor `u ⊗ v`. -/
theorem bellPhiPlus_not_pure_tensor :
    ¬ ∃ u v : EuclideanSpace ℝ (Fin 2), bellPhiPlus = u ⊗ₜ[ℝ] v := by
  intro hx; have hdet := tmul_det_zero_eq bellPhiPlus hx
  simp [bellPhiPlus_def, real_inner_smul_right, inner_add_right] at hdet

theorem bellPhiMinus_not_pure_tensor :
    ¬ ∃ u v : EuclideanSpace ℝ (Fin 2), bellPhiMinus = u ⊗ₜ[ℝ] v := by
  intro hx; have hdet := tmul_det_zero_eq bellPhiMinus hx
  simp [bellPhiMinus_def, real_inner_smul_right, inner_sub_right] at hdet

theorem bellPsiPlus_not_pure_tensor :
    ¬ ∃ u v : EuclideanSpace ℝ (Fin 2), bellPsiPlus = u ⊗ₜ[ℝ] v := by
  intro hx; have hdet := tmul_det_zero_eq bellPsiPlus hx
  simp [bellPsiPlus_def, real_inner_smul_right, inner_add_right] at hdet

theorem bellPsiMinus_not_pure_tensor :
    ¬ ∃ u v : EuclideanSpace ℝ (Fin 2), bellPsiMinus = u ⊗ₜ[ℝ] v := by
  intro hx; have hdet := tmul_det_zero_eq bellPsiMinus hx
  simp [bellPsiMinus_def, real_inner_smul_right, inner_add_right, inner_neg_right] at hdet

end BellBasisAndStates

section SingletCorrelationAndBellInequality

/-- Quantum singlet expectation:
`⟨Ψ⁻ | (σ_{φ_a} ⊗ σ_{φ_b}) | Ψ⁻⟩ = -cos (φ_a - φ_b)`. -/
theorem inner_bellPsiMinus_sigmaAngle (φ_a φ_b : ℝ) :
    ⟪bellPsiMinus, obsTensor φ_a φ_b bellPsiMinus⟫_ℝ = -Real.cos (φ_a - φ_b) := by
  simp only [bellPsiMinus_def, map_smul, map_add, map_neg, obsTensor_tmul,
    sigmaAngle_toEuclideanLin_zero, sigmaAngle_toEuclideanLin_pi_div_two,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, inner_sub_right, TensorProduct.inner_tmul,
    inner_pureKet_zero_self, inner_pureKet_pi_div_two_self, inner_pureKet_zero_pi_div_two,
    inner_pureKet_pi_div_two_zero, Real.cos_sub]
  ring_nf; simp only [inv_sqrt_two_inv_sq]; ring

/-- Singlet expectation as minus the inner product of directional unit vectors:
`⟨Ψ⁻ | (σ_{φ_a} ⊗ σ_{φ_b}) | Ψ⁻⟩ = -⟨φ_a | φ_b⟩`. -/
theorem inner_bellPsiMinus_sigmaAngle_eq_neg_inner (φ_a φ_b : ℝ) :
    ⟪bellPsiMinus, obsTensor φ_a φ_b bellPsiMinus⟫_ℝ = -⟪pureKet φ_a, pureKet φ_b⟫_ℝ := by
  rw [inner_bellPsiMinus_sigmaAngle, inner_pureKet]

/-- Perfect anti-correlation at equal angles: `⟨Ψ⁻ | (σ_φ ⊗ σ_φ) | Ψ⁻⟩ = -1`. -/
@[simp]
theorem inner_bellPsiMinus_sigmaAngle_self (φ : ℝ) :
    ⟪bellPsiMinus, obsTensor φ φ bellPsiMinus⟫_ℝ = -1 := by
  simp [inner_bellPsiMinus_sigmaAngle]

/-- Equal `+1`-outcome amplitude vanishes in `|Ψ⁻⟩` for any common angle `φ`. -/
theorem bellPsiMinus_inner_same_plus (φ : ℝ) :
    ⟪pureKet (φ / 2) ⊗ₜ[ℝ] pureKet (φ / 2), bellPsiMinus⟫_ℝ = 0 := by
  simp only [bellPsiMinus_def, real_inner_smul_right, inner_add_right, inner_neg_right,
    TensorProduct.inner_tmul, inner_pureKet]
  ring

/-- Equal `-1`-outcome amplitude vanishes in `|Ψ⁻⟩` for any common angle `φ`. -/
theorem bellPsiMinus_inner_same_minus (φ : ℝ) :
    ⟪pureKet ((φ + Real.pi) / 2) ⊗ₜ[ℝ] pureKet ((φ + Real.pi) / 2), bellPsiMinus⟫_ℝ = 0 := by
  simp only [bellPsiMinus_def, real_inner_smul_right, inner_add_right, inner_neg_right,
    TensorProduct.inner_tmul, inner_pureKet]
  ring

/-- Opposite-outcome probability in `|Ψ⁻⟩` at common angle `φ` is `1/2`. -/
theorem bellPsiMinus_inner_opp (φ : ℝ) :
    ⟪pureKet (φ / 2) ⊗ₜ[ℝ] pureKet ((φ + Real.pi) / 2), bellPsiMinus⟫_ℝ ^ 2 = 1 / 2 := by
  simp only [bellPsiMinus_def, real_inner_smul_right, inner_add_right, inner_neg_right,
    TensorProduct.inner_tmul, inner_pureKet, sub_zero]
  have hcos1 : Real.cos ((φ + Real.pi) / 2) = -Real.sin (φ / 2) := by
    rw [show (φ + Real.pi) / 2 = φ / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hcos2 : Real.cos ((φ + Real.pi) / 2 - Real.pi / 2) = Real.cos (φ / 2) := by
    rw [show (φ + Real.pi) / 2 - Real.pi / 2 = φ / 2 by ring]
  have hcos3 : Real.cos (φ / 2 - Real.pi / 2) = Real.sin (φ / 2) := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  rw [hcos1, hcos2, hcos3]
  have hsq :
      (1 / Real.sqrt 2 * (-(Real.cos (φ / 2) * Real.cos (φ / 2)) +
        Real.sin (φ / 2) * -Real.sin (φ / 2))) ^ 2 =
        (1 / Real.sqrt 2) ^ 2 * (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2) ^ 2 := by ring
  rw [hsq, inv_sqrt_two_sq, Real.cos_sq_add_sin_sq]
  norm_num

/-- Classical local hidden-variable expectation `P(φ_a, φ_b) = ∫ ε^A(φ_a, λ) ε^B(φ_b, λ) dμ`. -/
noncomputable def hvExpectation {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    (εA εB : ℝ → Λ → ℝ) (φ_a φ_b : ℝ) : ℝ :=
  ∫ x, εA φ_a x * εB φ_b x ∂μ

lemma hvExpectation_def {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    (εA εB : ℝ → Λ → ℝ) (φ_a φ_b : ℝ) :
    hvExpectation μ εA εB φ_a φ_b = ∫ x, εA φ_a x * εB φ_b x ∂μ := by rfl

/-- Probability measure induced by a nonnegative measurable density `ρ` with `∫ ρ dν = 1`. -/
noncomputable def hvDensityMeasure {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) (ρ : Λ → ℝ) : Measure Λ :=
  ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)

lemma hvDensityMeasure_def {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ) (ρ : Λ → ℝ) :
    hvDensityMeasure ν ρ = ν.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by rfl

lemma isProbabilityMeasure_hvDensityMeasure {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) (ρ : Λ → ℝ) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_int : ∫ x, ρ x ∂ν = 1) : IsProbabilityMeasure (hvDensityMeasure ν ρ) := by
  have hInt : Integrable ρ ν := by
    by_contra hnot
    have h0 : ∫ x, ρ x ∂ν = 0 := integral_undef hnot
    linarith
  refine ⟨?_⟩
  rw [hvDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all ν hρ_nonneg), hρ_int, ENNReal.ofReal_one]

theorem hvExpectation_hvDensityMeasure {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) (ρ : Λ → ℝ) (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (εA εB : ℝ → Λ → ℝ) (φ_a φ_b : ℝ) :
    hvExpectation (hvDensityMeasure ν ρ) εA εB φ_a φ_b =
      ∫ x, ρ x * (εA φ_a x * εB φ_b x) ∂ν := by
  have hfun : (fun x ↦ ENNReal.ofReal (ρ x)) = (fun x ↦ (Real.toNNReal (ρ x) : ENNReal)) := rfl
  rw [hvExpectation_def, hvDensityMeasure_def, hfun,
    integral_withDensity_eq_integral_smul hρ_meas.real_toNNReal]
  refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hρ_nonneg x)]

private lemma hv_pm_one_sq {Λ : Type*} {f : Λ → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (x : Λ) : f x * f x = 1 := by
  rcases hf x with h | h <;> simp [h]

private lemma hv_prod_abs_le_one {Λ : Type*} {f g : Λ → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) (x : Λ) :
    |f x * g x| ≤ 1 := by
  rcases hf x with h1 | h1 <;> rcases hg x with h2 | h2 <;> simp [h1, h2]

private lemma hv_prod_integrable {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] {f g : Λ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf1 : ∀ x, f x = 1 ∨ f x = -1) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    Integrable (fun x ↦ f x * g x) μ :=
  Integrable.of_bound (hfm.mul hgm).aestronglyMeasurable 1 (ae_of_all μ fun x ↦ by
    simpa [Real.norm_eq_abs] using hv_prod_abs_le_one hf1 hg1 x)

/-- Classical expectation bound `|P(φ_a, φ_b)| ≤ 1`. -/
theorem abs_hvExpectation_le_one {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    (φ_a φ_b : ℝ) : |hvExpectation μ εA εB φ_a φ_b| ≤ 1 := by
  rw [hvExpectation_def, ← Real.norm_eq_abs]
  have hle : ‖∫ x, εA φ_a x * εB φ_b x ∂μ‖ ≤ ∫ x, (1 : ℝ) ∂μ :=
    norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (ae_of_all μ fun x ↦ by
      simpa [Real.norm_eq_abs] using hv_prod_abs_le_one (hA1 φ_a) (hB1 φ_b) x)
  simpa [measureReal_def] using hle

/-- Componentwise bounds `-1 ≤ P(φ_a, φ_b) ≤ 1`. -/
theorem hvExpectation_mem_Icc {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    (φ_a φ_b : ℝ) :
    -1 ≤ hvExpectation μ εA εB φ_a φ_b ∧ hvExpectation μ εA εB φ_a φ_b ≤ 1 :=
  abs_le.mp (abs_hvExpectation_le_one μ εA εB hA1 hB1 φ_a φ_b)

/-- Perfect anti-correlation `P(φ, φ) = -1` forces `ε^B(φ, λ) = -ε^A(φ, λ)` `μ`-a.e. -/
theorem hvExpectation_diag_eq_neg_one_imp {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    {φ : ℝ} (hdiag : hvExpectation μ εA εB φ φ = -1) :
    εB φ =ᵐ[μ] fun x ↦ -εA φ x := by
  let g : Λ → ℝ := fun x ↦ 1 + εA φ x * εB φ x
  have hg_nonneg : 0 ≤ g := fun x ↦ by
    dsimp only [g]
    rcases hA1 φ x with ha | ha <;> rcases hB1 φ x with hb | hb <;> simp [ha, hb]
  have hprod_int := hv_prod_integrable μ (hAm φ) (hBm φ) (hA1 φ) (hB1 φ)
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).add hprod_int
  have hg_zero : ∫ x, g x ∂μ = 0 := by
    dsimp only [g]
    rw [integral_add (integrable_const (1 : ℝ)) hprod_int, integral_const,
      smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
      ← hvExpectation_def, hdiag]
    norm_num
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_zero
  filter_upwards [hae] with x hx
  change 1 + εA φ x * εB φ x = 0 at hx
  rcases hA1 φ x with ha | ha <;> rcases hB1 φ x with hb | hb <;> simp_all

/-- Rewrite `P(φ_a, φ_b) = -∫ ε^A(φ_a) ε^A(φ_b) dμ` when `P(φ_b, φ_b) = -1`. -/
theorem hvExpectation_eq_neg_of_diag_eq_neg_one {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    {φ_a φ_b : ℝ} (hdiag : hvExpectation μ εA εB φ_b φ_b = -1) :
    hvExpectation μ εA εB φ_a φ_b = -∫ x, εA φ_a x * εA φ_b x ∂μ := by
  have hae := hvExpectation_diag_eq_neg_one_imp μ εA εB hAm hBm hA1 hB1 hdiag
  rw [hvExpectation_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  change εB φ_b x = -εA φ_b x at hx
  rw [hx]
  ring

/-- Local baby Bell inequality at `(φ_a, φ_b, φ_c)` assuming anti-correlation at `φ_b` and `φ_c`. -/
theorem baby_bell_inequality_at {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    {φ_a φ_b φ_c : ℝ}
    (hdiag_b : hvExpectation μ εA εB φ_b φ_b = -1)
    (hdiag_c : hvExpectation μ εA εB φ_c φ_c = -1) :
    |hvExpectation μ εA εB φ_a φ_b - hvExpectation μ εA εB φ_a φ_c| ≤
      1 + hvExpectation μ εA εB φ_b φ_c := by
  have hPab := hvExpectation_eq_neg_of_diag_eq_neg_one μ εA εB hAm hBm hA1 hB1
    (φ_a := φ_a) hdiag_b
  have hPac := hvExpectation_eq_neg_of_diag_eq_neg_one μ εA εB hAm hBm hA1 hB1
    (φ_a := φ_a) hdiag_c
  have hPbc := hvExpectation_eq_neg_of_diag_eq_neg_one μ εA εB hAm hBm hA1 hB1
    (φ_a := φ_b) hdiag_c
  have hab_int := hv_prod_integrable μ (hAm φ_a) (hAm φ_b) (hA1 φ_a) (hA1 φ_b)
  have hac_int := hv_prod_integrable μ (hAm φ_a) (hAm φ_c) (hA1 φ_a) (hA1 φ_c)
  have hbc_int := hv_prod_integrable μ (hAm φ_b) (hAm φ_c) (hA1 φ_b) (hA1 φ_c)
  have hrhs_int : Integrable (fun x ↦ 1 - εA φ_b x * εA φ_c x) μ :=
    (integrable_const (1 : ℝ)).sub hbc_int
  have hdiff :
      hvExpectation μ εA εB φ_a φ_b - hvExpectation μ εA εB φ_a φ_c =
        ∫ x, εA φ_a x * εA φ_b x * (εA φ_b x * εA φ_c x - 1) ∂μ := by
    rw [hPab, hPac, neg_sub_neg, ← integral_sub hac_int hab_int]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    have hsq := hv_pm_one_sq (hA1 φ_b) x
    calc εA φ_a x * εA φ_c x - εA φ_a x * εA φ_b x
        = εA φ_a x * (εA φ_b x * εA φ_b x) * εA φ_c x - εA φ_a x * εA φ_b x := by
          rw [hsq, mul_one]
      _ = εA φ_a x * εA φ_b x * (εA φ_b x * εA φ_c x - 1) := by ring
  have hbound :
      |∫ x, εA φ_a x * εA φ_b x * (εA φ_b x * εA φ_c x - 1) ∂μ| ≤
        ∫ x, (1 - εA φ_b x * εA φ_c x) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hrhs_int (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases hA1 φ_a x with ha | ha <;> rcases hA1 φ_b x with hb | hb <;>
      rcases hA1 φ_c x with hc | hc <;> simp [ha, hb, hc] <;> norm_num
  have hrhs_eq : ∫ x, (1 - εA φ_b x * εA φ_c x) ∂μ = 1 + hvExpectation μ εA εB φ_b φ_c := by
    rw [integral_sub (integrable_const (1 : ℝ)) hbc_int, integral_const,
      smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, hPbc]
    ring
  rw [hdiff, ← hrhs_eq]
  exact hbound

/-- Baby Bell inequality: if `P(φ, φ) = -1` for all `φ`, then
`|P(φ_a, φ_b) - P(φ_a, φ_c)| ≤ 1 + P(φ_b, φ_c)`. -/
theorem baby_bell_inequality {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    (hdiag : ∀ φ, hvExpectation μ εA εB φ φ = -1) (φ_a φ_b φ_c : ℝ) :
    |hvExpectation μ εA εB φ_a φ_b - hvExpectation μ εA εB φ_a φ_c| ≤
      1 + hvExpectation μ εA εB φ_b φ_c :=
  baby_bell_inequality_at μ εA εB hAm hBm hA1 hB1 (hdiag φ_b) (hdiag φ_c)

/-- Trigonometric consequences of assuming a local hidden-variable model reproduces `-cos`:
1. `|cos (φ_b - φ_a) - cos (φ_c - φ_a)| ≤ 1 - cos (φ_b - φ_c)` for all `φ_a φ_b φ_c`,
2. `|sin² ζ - sin² (η + ζ)| ≤ sin² η` for all `ζ η`. -/
theorem bell_trig_ineq_of_singlet {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1)
    (hP : ∀ φ_a φ_b, hvExpectation μ εA εB φ_a φ_b = -Real.cos (φ_a - φ_b)) :
    (∀ φ_a φ_b φ_c : ℝ,
      |Real.cos (φ_b - φ_a) - Real.cos (φ_c - φ_a)| ≤ 1 - Real.cos (φ_b - φ_c)) ∧
    (∀ ζ η : ℝ, |Real.sin ζ ^ 2 - Real.sin (η + ζ) ^ 2| ≤ Real.sin η ^ 2) := by
  have hdiag : ∀ φ, hvExpectation μ εA εB φ φ = -1 := fun φ ↦ by simp [hP]
  have hcos : ∀ φ_a φ_b φ_c : ℝ,
      |Real.cos (φ_b - φ_a) - Real.cos (φ_c - φ_a)| ≤ 1 - Real.cos (φ_b - φ_c) := by
    intro φ_a φ_b φ_c
    have hbell := baby_bell_inequality μ εA εB hAm hBm hA1 hB1 hdiag φ_a φ_b φ_c
    rw [hP φ_a φ_b, hP φ_a φ_c, hP φ_b φ_c] at hbell
    have heq_lhs :
        |-Real.cos (φ_a - φ_b) - -Real.cos (φ_a - φ_c)| =
          |Real.cos (φ_b - φ_a) - Real.cos (φ_c - φ_a)| := by
      rw [← Real.cos_neg (φ_a - φ_b), ← Real.cos_neg (φ_a - φ_c), neg_sub, neg_sub, ← abs_neg]
      ring_nf
    rw [heq_lhs] at hbell
    linarith
  refine ⟨hcos, fun ζ η ↦ ?_⟩
  have hcos2 (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq x]
  have h := hcos (2 * (η + ζ)) (2 * η) 0
  rw [show 2 * η - 2 * (η + ζ) = -(2 * ζ) by ring, Real.cos_neg, hcos2 ζ,
    zero_sub, Real.cos_neg, hcos2 (η + ζ), sub_zero, hcos2 η] at h
  have hlhs : |(1 - 2 * Real.sin ζ ^ 2) - (1 - 2 * Real.sin (η + ζ) ^ 2)| =
      2 * |Real.sin ζ ^ 2 - Real.sin (η + ζ) ^ 2| := by
    rw [show (1 - 2 * Real.sin ζ ^ 2) - (1 - 2 * Real.sin (η + ζ) ^ 2) =
        2 * (Real.sin (η + ζ) ^ 2 - Real.sin ζ ^ 2) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
  rw [hlhs] at h
  linarith

/-- Reduction at `ζ = η` with `sin η ≠ 0`: `|sin² η - sin²(2η)| ≤ sin² η` implies
`|4 sin² η - 3| ≤ 1`. -/
theorem bell_ineq_sin_eq_imp {η : ℝ} (hsin : Real.sin η ≠ 0)
    (hineq : |Real.sin η ^ 2 - Real.sin (2 * η) ^ 2| ≤ Real.sin η ^ 2) :
    |4 * Real.sin η ^ 2 - 3| ≤ 1 := by
  have hsq : Real.sin η ^ 2 - Real.sin (2 * η) ^ 2 = Real.sin η ^ 2 * (4 * Real.sin η ^ 2 - 3) := by
    rw [Real.sin_two_mul η]
    linear_combination -4 * Real.sin η ^ 2 * Real.cos_sq_add_sin_sq η
  have hpos : 0 < Real.sin η ^ 2 := sq_pos_of_ne_zero hsin
  rw [hsq, abs_mul, abs_of_pos hpos] at hineq
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hineq) hpos

/-- Violation of the Bell inequality for every `η` with `0 < |η| < π / 4`. -/
theorem bell_inequality_violated {η : ℝ} (h0 : 0 < |η|) (hpi : |η| < Real.pi / 4) :
    ¬ (|4 * Real.sin η ^ 2 - 3| ≤ 1) ∧
      ¬ (|Real.sin η ^ 2 - Real.sin (2 * η) ^ 2| ≤ Real.sin η ^ 2) := by
  have hlt := abs_lt.mp hpi
  have hsin_ne : Real.sin η ≠ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.mp h0) with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hlt.1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hlt.2, Real.pi_pos])).ne'
  have hsin_abs : Real.sin |η| < Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin
      ⟨by linarith [abs_nonneg η, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpi
  have hsin_abs_nonneg : 0 ≤ Real.sin |η| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η) (by linarith [Real.pi_pos])
  have hsq_eq : Real.sin η ^ 2 = Real.sin |η| ^ 2 := by
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
  have hsq_lt : Real.sin η ^ 2 < 1 / 2 := by
    rw [hsq_eq, sq]
    have hmul := mul_self_lt_mul_self hsin_abs_nonneg hsin_abs
    rw [Real.sin_pi_div_four, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)] at hmul
    linarith
  have hnot1 : ¬ (|4 * Real.sin η ^ 2 - 3| ≤ 1) := fun hle ↦ by linarith [(abs_le.mp hle).1]
  refine ⟨hnot1, fun hineq ↦ hnot1 (bell_ineq_sin_eq_imp hsin_ne hineq)⟩

/-- Cosine Bell inequality violation for `φ_b = (φ_a + φ_c) / 2` with
`0 < |φ_a - φ_b| < π / 2`. -/
theorem bell_cos_ineq_violated {φ_a φ_b φ_c : ℝ} (hmid : φ_b = (φ_a + φ_c) / 2)
    (h0 : 0 < |φ_a - φ_b|) (hlt : |φ_a - φ_b| < Real.pi / 2) :
    ¬ (|Real.cos (φ_b - φ_a) - Real.cos (φ_c - φ_a)| ≤ 1 - Real.cos (φ_b - φ_c)) := by
  intro hineq
  set η : ℝ := (φ_a - φ_b) / 2
  have hη_abs : |η| = |φ_a - φ_b| / 2 := by
    rw [show η = (φ_a - φ_b) / 2 by rfl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcos2 (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq x]
  have h1 : Real.cos (φ_b - φ_a) = 1 - 2 * Real.sin η ^ 2 := by
    rw [show φ_b - φ_a = -(2 * η) by dsimp [η]; ring, Real.cos_neg, hcos2]
  have h2 : Real.cos (φ_c - φ_a) = 1 - 2 * Real.sin (2 * η) ^ 2 := by
    rw [show φ_c - φ_a = -(2 * (2 * η)) by dsimp [η]; linarith, Real.cos_neg, hcos2]
  have h3 : Real.cos (φ_b - φ_c) = 1 - 2 * Real.sin η ^ 2 := by
    rw [show φ_b - φ_c = 2 * η by dsimp [η]; linarith, hcos2]
  rw [h1, h2, h3, show (1 - 2 * Real.sin η ^ 2) - (1 - 2 * Real.sin (2 * η) ^ 2) =
      2 * (Real.sin (2 * η) ^ 2 - Real.sin η ^ 2) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm] at hineq
  exact (bell_inequality_violated (by linarith) (by linarith)).2 (by linarith)

/-- Bell's theorem: no local hidden-variable model on any measurable probability space can
reproduce the quantum singlet expectation `⟨Ψ⁻ | (σ_{φ_a} ⊗ σ_{φ_b}) | Ψ⁻⟩`. -/
theorem no_local_hidden_variable_model_for_singlet {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1) :
    ¬ (∀ φ_a φ_b : ℝ,
      hvExpectation μ εA εB φ_a φ_b = ⟪bellPsiMinus, obsTensor φ_a φ_b bellPsiMinus⟫_ℝ) := by
  intro hmatch
  have hP : ∀ φ_a φ_b : ℝ, hvExpectation μ εA εB φ_a φ_b = -Real.cos (φ_a - φ_b) := by
    intro φ_a φ_b
    rw [hmatch φ_a φ_b, inner_bellPsiMinus_sigmaAngle]
  have hsin := (bell_trig_ineq_of_singlet μ εA εB hAm hBm hA1 hB1 hP).2 (Real.pi / 6) (Real.pi / 6)
  rw [← two_mul] at hsin
  have hpos : (0 : ℝ) < Real.pi / 6 := div_pos Real.pi_pos (by norm_num)
  have hlt : Real.pi / 6 < Real.pi / 4 := by linarith [Real.pi_pos]
  have hviol := bell_inequality_violated (η := Real.pi / 6)
    (abs_pos.mpr hpos.ne') (by rwa [abs_of_pos hpos])
  exact hviol.2 hsin

/-- Density-based formulation of Bell's theorem matching the paper's integral with `ρ(λ)`. -/
theorem no_local_hidden_variable_density_for_singlet {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) (ρ : Λ → ℝ) (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x ∂ν = 1)
    (εA εB : ℝ → Λ → ℝ)
    (hAm : ∀ φ, Measurable (εA φ)) (hBm : ∀ φ, Measurable (εB φ))
    (hA1 : ∀ φ x, εA φ x = 1 ∨ εA φ x = -1) (hB1 : ∀ φ x, εB φ x = 1 ∨ εB φ x = -1) :
    ¬ (∀ φ_a φ_b : ℝ,
      ∫ x, ρ x * (εA φ_a x * εB φ_b x) ∂ν = ⟪bellPsiMinus, obsTensor φ_a φ_b bellPsiMinus⟫_ℝ) := by
  intro hmatch
  have : IsProbabilityMeasure (hvDensityMeasure ν ρ) :=
    isProbabilityMeasure_hvDensityMeasure ν ρ hρ_nonneg hρ_int
  refine no_local_hidden_variable_model_for_singlet (hvDensityMeasure ν ρ) εA εB
    hAm hBm hA1 hB1 (fun φ_a φ_b ↦ ?_)
  rw [hvExpectation_hvDensityMeasure ν ρ hρ_meas hρ_nonneg εA εB φ_a φ_b]
  exact hmatch φ_a φ_b

end SingletCorrelationAndBellInequality

end Papers.arxiv_2111_11501

end
