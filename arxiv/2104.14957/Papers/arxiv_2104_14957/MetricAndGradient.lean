module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.Defs

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Riemannian Metric, Retraction, Connection, and Riemannian Gradient for GMM Fitting

Establishes the Riemannian inner product, exponential retraction, Levi-Civita connection
properties, and closed-form Riemannian gradient (Theorem 3) on the product
manifold $\mathcal{M} = (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ for the Hosseini–Sra
augmented Gaussian mixture model reformulation and its Wishart/Dirichlet prior penalties.

## Main declarations

- **Intrinsic metric & exponential retraction**: `spdInner_symm`, `spdInner_nonneg`,
  `spdInner_pos_of_ne_zero`, `riemInner_symm`, `riemInner_nonneg`, `riemInner_eq_zero_iff`,
  `posDef_expRetraction`, `expRetraction_zero`, `hasFDerivAt_expRetraction_zero`,
  `fderiv_expRetraction_zero_apply`.
- **Levi-Civita connection**: `spdConnection_torsion_free`, `spdConnection_metric_compatible`.
- **Riemannian gradient (Theorem 3)**: `isTangentVec_riemGradReformulated`,
  `isTangentVec_riemGradPen`, `isTangentVec_riemGradPenalized`,
  `riemInner_riemGradReformulated_eq_fderiv`, `riemInner_riemGradPen_eq_fderiv`,
  `riemInner_riemGradPenalized_eq_fderiv`.

## Source correspondence

- `Chapters/RiemSetting_GMM.tex`:
  - Eqs. (14)–(17) (`\label{inner_intr}`–`\label{Retraction_probl}`): `spdInner_symm`,
    `spdInner_pos_of_ne_zero`, `riemInner_symm`, `riemInner_nonneg`, `riemInner_eq_zero_iff`,
    `posDef_expRetraction`, `expRetraction_zero`, `hasFDerivAt_expRetraction_zero`.
  - Line 395: `spdConnection_torsion_free`, `spdConnection_metric_compatible`.
  - Theorem 3 (`\label{Lemma:grad}`, lines 263–318): `riemInner_riemGradReformulated_eq_fderiv`,
    `riemInner_riemGradPen_eq_fderiv`, `riemInner_riemGradPenalized_eq_fderiv`.

## Formalization Notes

None for the metric, retraction, connection, or Riemannian gradient formulas.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder

namespace Papers.arxiv_2104_14957

/-! ### Intrinsic Riemannian Metric and Exponential Retraction -/

section RiemannianMetricAndRetraction

private lemma isSymm_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    S.IsSymm := by
  simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.1

private lemma isSymm_inv_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    S⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, (isSymm_of_posDef hS).eq]

private lemma isSymm_cfc_sqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt S).IsSymm := by
  have hH : (CFC.sqrt S).IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hH

private lemma isUnit_cfc_sqrt {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S) := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet_sq : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, hsq]
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_sq
    exact hS.det_pos.ne' hdet_sq.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

private lemma isSymm_inv_cfc_sqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt S)⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, (isSymm_cfc_sqrt S).eq]

private lemma inv_eq_inv_cfc_sqrt_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hR_unit : IsUnit R := isUnit_cfc_sqrt hS
  have hR_mul : R * R⁻¹ = 1 :=
    mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  refine inv_eq_right_inv ?_
  calc S * (R⁻¹ * R⁻¹) = (CFC.sqrt S * CFC.sqrt S) * (R⁻¹ * R⁻¹) := by
        rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    _ = R * (R * R⁻¹) * R⁻¹ := by dsimp only [R]; simp only [mul_assoc]
    _ = 1 := by
        rw [hR_mul, mul_one]
        exact mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)

private lemma spdInner_eq_sum_sq {n : ℕ} {S ξ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hξ : ξ.IsSymm) :
    let W : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt S)⁻¹ * ξ * (CFC.sqrt S)⁻¹
    spdInner S ξ ξ = ∑ i, ∑ j, (W j i) ^ 2 := by
  intro W
  let Rinv : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt S)⁻¹
  have hW_symm : Wᵀ = W := by
    simp only [W, transpose_mul, (isSymm_inv_cfc_sqrt S).eq, hξ.eq, mul_assoc]
  have htr : spdInner S ξ ξ = (Wᵀ * W).trace := by
    rw [hW_symm]
    calc (S⁻¹ * ξ * S⁻¹ * ξ).trace
        = (Rinv * (W * (Rinv * ξ))).trace := by
          rw [inv_eq_inv_cfc_sqrt_mul hS]; simp only [W, Rinv, mul_assoc]
      _ = (W * W).trace := by rw [trace_mul_comm]; simp only [W, Rinv, mul_assoc]
  rw [htr]; simp only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]

/-- Symmetry of the affine-invariant intrinsic inner product on symmetric matrices. -/
theorem spdInner_symm {n : ℕ} {S ξ χ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hξ : ξ.IsSymm) (hχ : χ.IsSymm) : spdInner S ξ χ = spdInner S χ ξ := by
  have hSinv : S⁻¹ᵀ = S⁻¹ := (isSymm_inv_of_posDef hS).eq
  calc spdInner S ξ χ = ((S⁻¹ * ξ * S⁻¹ * χ)ᵀ).trace := (trace_transpose _).symm
    _ = (χ * (S⁻¹ * ξ * S⁻¹)).trace := by
      simp only [transpose_mul, mul_assoc, hχ.eq, hSinv, hξ.eq]
    _ = ((S⁻¹ * ξ * S⁻¹) * χ).trace := trace_mul_comm χ (S⁻¹ * ξ * S⁻¹)
    _ = ((S⁻¹ * ξ) * (S⁻¹ * χ)).trace := by simp only [mul_assoc]
    _ = ((S⁻¹ * χ) * (S⁻¹ * ξ)).trace := trace_mul_comm (S⁻¹ * ξ) (S⁻¹ * χ)
    _ = spdInner S χ ξ := by simp only [spdInner_def, mul_assoc]

/-- Strict positivity of `spdInner S ξ ξ` for positive-definite `S` and nonzero symmetric `ξ`. -/
theorem spdInner_pos_of_ne_zero {n : ℕ} {S ξ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hξ : ξ.IsSymm) (hne : ξ ≠ 0) : 0 < spdInner S ξ ξ := by
  have hnn : 0 ≤ spdInner S ξ ξ := by
    rw [spdInner_eq_sum_sq hS hξ]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun hzero ↦ hne ?_
  rw [spdInner_eq_sum_sq hS hξ] at hzero
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  let Rinv : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt S)⁻¹
  let W : Matrix (Fin n) (Fin n) ℝ := Rinv * ξ * Rinv
  have hR_unit := (Matrix.isUnit_iff_isUnit_det R).mp (isUnit_cfc_sqrt hS)
  have hW_zero : W = 0 := by
    ext j i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (W b a)).mp hzero.symm i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      sq_nonneg (W b i)).mp hi j (Finset.mem_univ j))
  calc ξ = (R * Rinv) * ξ * (Rinv * R) := by
        rw [mul_nonsing_inv R hR_unit, nonsing_inv_mul R hR_unit, one_mul, mul_one]
    _ = R * W * R := by simp only [W, mul_assoc]
    _ = 0 := by rw [hW_zero, mul_zero, zero_mul]

/-- Nonnegativity of `spdInner S ξ ξ` for positive-definite `S` and symmetric `ξ`. -/
theorem spdInner_nonneg {n : ℕ} {S ξ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hξ : ξ.IsSymm) : 0 ≤ spdInner S ξ ξ := by
  by_cases h : ξ = 0
  · subst h; simp [spdInner_def]
  · exact (spdInner_pos_of_ne_zero hS hξ h).le

/-- Symmetry of the product Riemannian inner product on $T_{(S,\eta)}\mathcal{M}$. -/
theorem riemInner_symm {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    {ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hξS : IsTangentVec ξS) (hχS : IsTangentVec χS) (ξη χη : Fin (K - 1) → ℝ) :
    riemInner S ξS χS ξη χη = riemInner S χS ξS χη ξη := by
  simp only [riemInner_def]
  rw [Finset.sum_congr rfl fun j _ ↦ spdInner_symm (hS j) (hξS j) (hχS j),
    Finset.sum_congr rfl fun r _ ↦ mul_comm (ξη r) (χη r)]

/-- Nonnegativity of `riemInner S ξS ξS ξη ξη` on $T_{(S,\eta)}\mathcal{M}$. -/
theorem riemInner_nonneg {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hξS : IsTangentVec ξS)
    (ξη : Fin (K - 1) → ℝ) : 0 ≤ riemInner S ξS ξS ξη ξη :=
  add_nonneg (Finset.sum_nonneg fun j _ ↦ spdInner_nonneg (hS j) (hξS j))
    (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (ξη r))

/-- Positive definiteness of `riemInner` on $T_{(S,\eta)}\mathcal{M}$: the squared norm vanishes
iff $(\xi_S, \xi_\eta) = (0, 0)$. -/
theorem riemInner_eq_zero_iff {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hξS : IsTangentVec ξS)
    (ξη : Fin (K - 1) → ℝ) : riemInner S ξS ξS ξη ξη = 0 ↔ ξS = 0 ∧ ξη = 0 := by
  constructor
  · intro hzero
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun j _ ↦ spdInner_nonneg (hS j) (hξS j))
      (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (ξη r))).mp hzero
    refine ⟨funext fun j ↦ ?_, funext fun r ↦ ?_⟩
    · by_contra hne
      exact (spdInner_pos_of_ne_zero (hS j) (hξS j) hne).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ spdInner_nonneg (hS k) (hξS k)).mp
          h1 j (Finset.mem_univ j))
    · exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (ξη k)).mp
          h2 r (Finset.mem_univ r))
  · rintro ⟨rfl, rfl⟩; simp [riemInner_def, spdInner_def]

private lemma posDef_transpose_mul_self_of_isUnit {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUnit C) : (Cᵀ * C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext i j; simp [conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · simp only [star_trivial]
    have hCz : C *ᵥ z ≠ 0 :=
      fun h0 ↦ hz ((Matrix.mulVec_injective_of_isUnit hC) (by simpa using h0))
    have hdot : z ⬝ᵥ ((Cᵀ * C) *ᵥ z) = (C *ᵥ z) ⬝ᵥ (C *ᵥ z) := by
      calc z ⬝ᵥ ((Cᵀ * C) *ᵥ z)
          = z ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ z)) := by rw [Matrix.mulVec_mulVec]
        _ = ((C *ᵥ z) ᵥ* C) ⬝ᵥ z := by rw [Matrix.mulVec_transpose, dotProduct_comm]
        _ = (C *ᵥ z) ⬝ᵥ (C *ᵥ z) := (Matrix.dotProduct_mulVec (C *ᵥ z) C z).symm
    rw [hdot]
    simp only [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hCz
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma posDef_mul_exp_inv_mul {n : ℕ} {S ξ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hξ : ξ.IsSymm) : (S * NormedSpace.exp (S⁻¹ * ξ)).PosDef := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  let Rinv : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt S)⁻¹
  let A : Matrix (Fin n) (Fin n) ℝ := Rinv * ξ * Rinv
  let B : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp ((1 / 2 : ℝ) • A)
  let C : Matrix (Fin n) (Fin n) ℝ := B * R
  obtain ⟨uR, huR⟩ := isUnit_cfc_sqrt hS
  have hR_unit_obj : IsUnit R := ⟨uR, huR⟩
  have hR_unit := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit_obj
  have hR_mul : R * Rinv = 1 := mul_nonsing_inv R hR_unit
  have hinvR_mul : Rinv * R = 1 := nonsing_inv_mul R hR_unit
  have hR_symm : Rᵀ = R := (isSymm_cfc_sqrt S).eq
  have hA_symm : Aᵀ = A := by
    dsimp only [A, Rinv]; simp only [transpose_mul, hξ.eq, mul_assoc, (isSymm_inv_cfc_sqrt S).eq]
  have hB_symm : Bᵀ = B := by rw [← Matrix.exp_transpose]; congr 1; rw [transpose_smul, hA_symm]
  have hexpA : NormedSpace.exp A = Bᵀ * B := by
    have hA_half : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A = A := by module
    rw [hB_symm, ← hA_half,
      Matrix.exp_add_of_commute ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • A) (Commute.refl _)]
  have hconj : NormedSpace.exp (S⁻¹ * ξ) = Rinv * NormedSpace.exp A * R := by
    have huR' : (uR : Matrix (Fin n) (Fin n) ℝ) = R := huR
    have hRinv_eq : (↑uR⁻¹ : Matrix (Fin n) (Fin n) ℝ) = Rinv := by
      calc (↑uR⁻¹ : Matrix (Fin n) (Fin n) ℝ)
          = (Rinv * R) * ↑uR⁻¹ := by rw [hinvR_mul, one_mul]
        _ = Rinv * ((uR : Matrix (Fin n) (Fin n) ℝ) * ↑uR⁻¹) := by rw [← huR', mul_assoc]
        _ = Rinv := by rw [Units.mul_inv, mul_one]
    have harg :
        S⁻¹ * ξ = (↑uR⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A * (uR : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hRinv_eq, huR, inv_eq_inv_cfc_sqrt_mul hS]
      calc (Rinv * Rinv) * ξ = (Rinv * Rinv * ξ) * (Rinv * R) := by rw [hinvR_mul, mul_one]
        _ = Rinv * A * R := by simp only [A, Rinv, mul_assoc]
    rw [harg, Matrix.exp_units_conj' uR A, hRinv_eq, huR]
  have hfact : S * NormedSpace.exp (S⁻¹ * ξ) = Cᵀ * C := by
    calc S * NormedSpace.exp (S⁻¹ * ξ)
        = (CFC.sqrt S * CFC.sqrt S) * (Rinv * NormedSpace.exp A * R) := by
          rw [hconj, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
      _ = R * (R * Rinv) * (Bᵀ * B) * R := by dsimp only [R]; rw [hexpA]; simp only [mul_assoc]
      _ = Rᵀ * Bᵀ * B * R := by rw [hR_mul, mul_one, hR_symm]; simp only [mul_assoc]
      _ = Cᵀ * C := by simp only [C, transpose_mul, mul_assoc]
  have hcomm : Commute ((1 / 2 : ℝ) • A) ((-(1 / 2 : ℝ)) • A) :=
    ((Commute.refl A).smul_left (1 / 2 : ℝ)).smul_right (-(1 / 2 : ℝ))
  have hB_unit : IsUnit B := ⟨⟨B, NormedSpace.exp ((-(1 / 2 : ℝ)) • A),
    by rw [← Matrix.exp_add_of_commute _ _ hcomm,
      show (1 / 2 : ℝ) • A + (-(1 / 2 : ℝ)) • A = 0 by module, NormedSpace.exp_zero],
    by rw [← Matrix.exp_add_of_commute _ _ hcomm.symm,
      show (-(1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • A = 0 by module, NormedSpace.exp_zero]⟩, rfl⟩
  rw [hfact]; exact posDef_transpose_mul_self_of_isUnit (hB_unit.mul hR_unit_obj)

/-- The exponential retraction maps tangent vectors $(\xi_S, \xi_\eta) \in T_{(S,\eta)}\mathcal{M}$
back onto the manifold $\mathcal{M} = (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$. -/
theorem posDef_expRetraction {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hξS : IsTangentVec ξS) (ξη : Fin (K - 1) → ℝ) :
    IsReformulatedParam (expRetraction S η ξS ξη).1 :=
  fun j ↦ posDef_mul_exp_inv_mul (hS j) (hξS j)

/-- The exponential retraction at the zero tangent vector equals the base point $(S, \eta)$. -/
@[simp]
theorem expRetraction_zero {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η : Fin (K - 1) → ℝ) :
    expRetraction S η 0 0 = (S, η) := by simp [expRetraction_def, NormedSpace.exp_zero]

end RiemannianMetricAndRetraction

/-! ### Levi-Civita Connection Torsion-Freeness -/

section LeviCivitaTorsionFree

/-- Torsion-freeness of the Levi-Civita connection `spdConnection` on $\mathbb{P}^n$:
$\nabla_{X}^{(pd)} Y(S) - \nabla_{Y}^{(pd)} X(S) = \mathrm{D}Y(S)[X(S)] - \mathrm{D}X(S)[Y(S)]$. -/
theorem spdConnection_torsion_free {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    spdConnection Y S (X S) - spdConnection X S (Y S) =
      fderiv ℝ Y S (X S) - fderiv ℝ X S (Y S) := by
  simp only [spdConnection_def, add_comm (Y S * S⁻¹ * X S)]; abel

end LeviCivitaTorsionFree

/-! ### Differential Calculus on $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ -/

section DifferentialCalculus

open scoped Matrix.Norms.Operator

/-- The differential of the exponential retraction at $(0, 0)$ is the identity map. -/
theorem hasFDerivAt_expRetraction_zero {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        expRetraction S η p.1 p.2)
      (ContinuousLinearMap.id ℝ
        ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))) (0, 0) := by
  have h1 : HasFDerivAt
      (fun ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
        fun j ↦ S j * NormedSpace.exp ((S j)⁻¹ * ξS j))
      (ContinuousLinearMap.id ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) 0 := by
    have hpi : HasFDerivAt
        (fun (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (j : Fin K) ↦
          S j * NormedSpace.exp ((S j)⁻¹ * ξS j))
        (ContinuousLinearMap.pi fun j : Fin K ↦
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin K)
            (φ := fun _ ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j) 0 :=
      hasFDerivAt_pi.mpr fun j ↦ ?_
    · convert hpi using 1; ext ξS j; simp
    · let Lleft : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ]
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        ContinuousLinearMap.mul ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (S j)
      let Linv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ]
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        ContinuousLinearMap.mul ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (S j)⁻¹
      have h0 : Linv 0 = 0 := map_zero Linv
      have hexp0 : HasFDerivAt
          (NormedSpace.exp : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →
            Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ContinuousLinearMap.id ℝ _) (Linv 0) := by
        rw [h0]; exact hasFDerivAt_exp_zero
      have hcomp := (Lleft.hasFDerivAt.comp 0 (hexp0.comp 0 Linv.hasFDerivAt)).comp 0
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin K)
          (φ := fun _ ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j).hasFDerivAt
      have hfn : (fun ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
          S j * NormedSpace.exp ((S j)⁻¹ * ξS j)) =
          (Lleft ∘ NormedSpace.exp ∘ Linv) ∘
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin K)
              (φ := fun _ ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j) := rfl
      have hderiv_eq :
          ((Lleft.comp ((ContinuousLinearMap.id ℝ _).comp Linv)).comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin K)
              (φ := fun _ ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j)) =
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin K)
            (φ := fun _ ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j := by
        ext ξS : 1
        change S j * ((S j)⁻¹ * ξS j) = ξS j
        rw [← mul_assoc, mul_nonsing_inv (S j) (isUnit_iff_ne_zero.mpr (hS j).det_pos.ne'), one_mul]
      rw [hfn]
      exact hcomp.congr_fderiv hderiv_eq
  have h2 : HasFDerivAt (fun ξη : Fin (K - 1) → ℝ ↦ fun r ↦ η r + ξη r)
      (ContinuousLinearMap.id ℝ (Fin (K - 1) → ℝ)) 0 := by
    have hadd :=
      (hasFDerivAt_const η (0 : Fin (K - 1) → ℝ)).add
        (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin (K - 1) → ℝ))
    have hid0 : (0 : (Fin (K - 1) → ℝ) →L[ℝ] (Fin (K - 1) → ℝ)) +
        ContinuousLinearMap.id ℝ (Fin (K - 1) → ℝ) =
        ContinuousLinearMap.id ℝ (Fin (K - 1) → ℝ) := zero_add _
    exact hid0 ▸ hadd
  have hfst := h1.comp ((0 : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), (0 : Fin (K - 1) → ℝ))
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))
  have hsnd := h2.comp ((0 : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), (0 : Fin (K - 1) → ℝ))
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))
  have hprod := hfst.prodMk hsnd
  have hid :
      ((ContinuousLinearMap.id ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).comp
          (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin (K - 1) → ℝ))).prod
        ((ContinuousLinearMap.id ℝ (Fin (K - 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin (K - 1) → ℝ))) =
      ContinuousLinearMap.id ℝ
        ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) := by ext p <;> rfl
  have hexp_eq :
      (fun x : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        (((fun ξS j ↦ S j * NormedSpace.exp ((S j)⁻¹ * ξS j)) ∘ Prod.fst) x,
          ((fun ξη r ↦ η r + ξη r) ∘ Prod.snd) x)) = fun p ↦ expRetraction S η p.1 p.2 := rfl
  erw [hid, hexp_eq] at hprod; exact hprod

/-- Evaluation of `fderiv ℝ (fun p ↦ expRetraction S η p.1 p.2) (0, 0)` on `(ξS, ξη)`. -/
theorem fderiv_expRetraction_zero_apply {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    fderiv ℝ
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        expRetraction S η p.1 p.2)
      (0, 0) (ξS, ξη) = (ξS, ξη) :=
  DFunLike.congr_fun (hasFDerivAt_expRetraction_zero hS η).fderiv (ξS, ξη)

private lemma matrix_inv_eq_ring_inverse (n : ℕ) :
    (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) = Ring.inverse := by
  ext M : 1
  by_cases hM : IsUnit M
  · obtain ⟨u, rfl⟩ := hM
    rw [inv_eq_right_inv (Units.mul_inv u), Ring.inverse_unit u]
  · have hM_det : M.det = 0 := by
      by_contra hd; exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
    simp [Matrix.inv_def, hM_det, Ring.inverse_non_unit _ hM]

private lemma hasFDerivAt_matrix_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, rfl⟩ := hA.isUnit
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) ↑u⁻¹ ↑u⁻¹)
      (u : Matrix (Fin n) (Fin n) ℝ) := by
    simpa only [Ring.inverse_unit u] using hasFDerivAt_ringInverse u
  rw [inv_eq_right_inv (Units.mul_inv u)]
  exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M ↦
    congrFun (matrix_inv_eq_ring_inverse n) M)

private def quadFormCLM {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun B : Matrix (Fin n) (Fin n) ℝ ↦ y ⬝ᵥ (B *ᵥ y)
     map_add' := fun B₁ B₂ ↦ by simp [add_mulVec, dotProduct_add]
     map_smul' := fun c B ↦ by simp [smul_mulVec, dotProduct_smul] } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma hasFDerivAt_quadForm_inv {n : ℕ} (y : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ y ⬝ᵥ (M⁻¹ *ᵥ y))
      ((quadFormCLM y).comp
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹)) A :=
  (quadFormCLM y).hasFDerivAt.comp A (hasFDerivAt_matrix_inv hA)

/-- Trace inner product identity
$\langle y y^T - A, H \rangle_A = y^T A^{-1} H A^{-1} y - \mathrm{tr}(A^{-1} H)$. -/
theorem trace_inv_mul_vecMulVec_sub_self {n : ℕ} (y : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (H : Matrix (Fin n) (Fin n) ℝ) :
    spdInner A (Matrix.vecMulVec y y - A) H = y ⬝ᵥ ((A⁻¹ * H * A⁻¹) *ᵥ y) - (A⁻¹ * H).trace := by
  have h1 : (A⁻¹ * Matrix.vecMulVec y y * A⁻¹ * H).trace = y ⬝ᵥ ((A⁻¹ * H * A⁻¹) *ᵥ y) := by
    calc (A⁻¹ * Matrix.vecMulVec y y * A⁻¹ * H).trace
        = ((A⁻¹ * Matrix.vecMulVec y y) * (A⁻¹ * H)).trace := by simp only [mul_assoc]
      _ = ((A⁻¹ * H) * (A⁻¹ * Matrix.vecMulVec y y)).trace := trace_mul_comm _ _
      _ = ((A⁻¹ * H * A⁻¹) * Matrix.vecMulVec y y).trace := by simp only [mul_assoc]
      _ = (Matrix.vecMulVec ((A⁻¹ * H * A⁻¹) *ᵥ y) y).trace := by rw [mul_vecMulVec]
      _ = ((A⁻¹ * H * A⁻¹) *ᵥ y) ⬝ᵥ y := trace_vecMulVec _ _
      _ = y ⬝ᵥ ((A⁻¹ * H * A⁻¹) *ᵥ y) := dotProduct_comm _ _
  have h2 : (A⁻¹ * A * A⁻¹ * H).trace = (A⁻¹ * H).trace := by
    rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mul]
  simp only [spdInner_def, mul_sub, sub_mul, trace_sub, h1, h2]

/-- Metric compatibility of the Levi-Civita connection `spdConnection` with respect to the
intrinsic inner product `spdInner` along any tangent direction `V` at `S.PosDef`. -/
theorem spdConnection_metric_compatible {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hX : DifferentiableAt ℝ X S) (hY : DifferentiableAt ℝ Y S)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun M ↦ spdInner M (X M) (Y M)) S V =
      spdInner S (spdConnection X S V) (Y S) + spdInner S (X S) (spdConnection Y S V) := by
  let dInv : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    -ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) S⁻¹ S⁻¹
  have hinv : HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) dInv S :=
    hasFDerivAt_matrix_inv hS
  have h1 := HasFDerivAt.fun_mul' hinv hX.hasFDerivAt
  have h2 := HasFDerivAt.fun_mul' h1 hinv
  have h3 := HasFDerivAt.fun_mul' h2 hY.hasFDerivAt
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have htr := trCLM.hasFDerivAt.comp S h3
  have htr_apply : fderiv ℝ (fun M ↦ (M⁻¹ * X M * M⁻¹ * Y M).trace) S V =
      (((S⁻¹ * X S * S⁻¹) • fderiv ℝ Y S +
        MulOpposite.op (Y S) •
          ((S⁻¹ * X S) • dInv +
            MulOpposite.op S⁻¹ •
              (S⁻¹ • fderiv ℝ X S + MulOpposite.op (X S) • dInv))) V).trace :=
    DFunLike.congr_fun htr.fderiv V
  have hdInv : dInv V = -(S⁻¹ * V * S⁻¹) := rfl
  have hcyc : (S⁻¹ * X S * S⁻¹ * Y S * S⁻¹ * V).trace =
      (S⁻¹ * V * S⁻¹ * X S * S⁻¹ * Y S).trace := by
    calc (S⁻¹ * X S * S⁻¹ * Y S * S⁻¹ * V).trace
        = ((S⁻¹ * X S * S⁻¹ * Y S * S⁻¹) * V).trace := rfl
      _ = (V * (S⁻¹ * X S * S⁻¹ * Y S * S⁻¹)).trace := trace_mul_comm _ _
      _ = ((V * S⁻¹ * X S * S⁻¹ * Y S) * S⁻¹).trace := by simp only [mul_assoc]
      _ = (S⁻¹ * (V * S⁻¹ * X S * S⁻¹ * Y S)).trace := trace_mul_comm _ _
      _ = (S⁻¹ * V * S⁻¹ * X S * S⁻¹ * Y S).trace := by simp only [mul_assoc]
  have hLHS : fderiv ℝ (fun M ↦ spdInner M (X M) (Y M)) S V =
      (S⁻¹ * X S * S⁻¹ * fderiv ℝ Y S V).trace -
        (S⁻¹ * X S * S⁻¹ * V * S⁻¹ * Y S).trace +
        (S⁻¹ * fderiv ℝ X S V * S⁻¹ * Y S).trace -
        (S⁻¹ * V * S⁻¹ * X S * S⁻¹ * Y S).trace := by
    change fderiv ℝ (fun M ↦ (M⁻¹ * X M * M⁻¹ * Y M).trace) S V = _
    rw [htr_apply]
    simp only [add_apply, smul_apply, hdInv, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, mul_neg, neg_mul, add_mul,
      trace_add, trace_neg, mul_assoc]
    ring
  have hRHS1 : spdInner S (spdConnection X S V) (Y S) =
      (S⁻¹ * fderiv ℝ X S V * S⁻¹ * Y S).trace -
        (1 / 2 : ℝ) * (S⁻¹ * V * S⁻¹ * X S * S⁻¹ * Y S).trace -
        (1 / 2 : ℝ) * (S⁻¹ * X S * S⁻¹ * V * S⁻¹ * Y S).trace := by
    simp only [spdInner_def, spdConnection_def, mul_sub, sub_mul, mul_add, add_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, trace_sub, trace_add, trace_smul,
      smul_eq_mul, mul_assoc]
    ring
  have hRHS2 : spdInner S (X S) (spdConnection Y S V) =
      (S⁻¹ * X S * S⁻¹ * fderiv ℝ Y S V).trace -
        (1 / 2 : ℝ) * (S⁻¹ * X S * S⁻¹ * V * S⁻¹ * Y S).trace -
        (1 / 2 : ℝ) * (S⁻¹ * X S * S⁻¹ * Y S * S⁻¹ * V).trace := by
    simp only [spdInner_def, spdConnection_def, mul_sub, mul_add,
      Algebra.mul_smul_comm, trace_sub, trace_add, trace_smul,
      smul_eq_mul, mul_assoc]
    ring
  rw [hLHS, hRHS1, hRHS2, hcyc]
  ring

/-- Differentiability of $A \mapsto q_{\mathcal{N}}(y; A)$ at any positive-definite $A$. -/
theorem differentiableAt_qGaussian {d : ℕ} (y : Fin (d + 1) → ℝ)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.PosDef) :
    DifferentiableAt ℝ (qGaussian y) A := by
  have hdet_pos : 0 < A.det := hA.det_pos
  have hev : (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦ qGaussian y M) =ᶠ[nhds A]
      fun M ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.exp (-(1 / 2 : ℝ) * Real.log M.det) *
          Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (M⁻¹ *ᵥ y)))) := by
    have hopen : IsOpen {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ | 0 < M.det} :=
      isOpen_lt continuous_const continuous_id.matrix_det
    filter_upwards [hopen.mem_nhds hdet_pos] with M hM
    simp only [qGaussian_def, Real.rpow_def_of_pos hM]; ring_nf
  have hdet_part : HasFDerivAt (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * Real.log M.det)) _ A :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt A
      ((Matrix.hasFDerivAt_log_det_of_posDef hA).const_smul (-(1 / 2 : ℝ)))
  have hquad_part : HasFDerivAt (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (M⁻¹ *ᵥ y)))) _ A :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt A
      (((hasFDerivAt_quadForm_inv y hA).neg.const_add (1 : ℝ)).const_smul (1 / 2 : ℝ))
  exact (((HasFDerivAt.fun_mul hdet_part hquad_part).const_mul
    ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr_of_eventuallyEq hev).differentiableAt

/-- Directional derivative of $A \mapsto q_{\mathcal{N}}(y; A)$ at $A \succ 0$ along $H$. -/
theorem fderiv_qGaussian_apply {d : ℕ} (y : Fin (d + 1) → ℝ)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.PosDef)
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    fderiv ℝ (qGaussian y) A H =
      (1 / 2 : ℝ) * qGaussian y A * spdInner A (Matrix.vecMulVec y y - A) H := by
  have hdet_pos : 0 < A.det := hA.det_pos
  have hev : (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦ qGaussian y M) =ᶠ[nhds A]
      fun M ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.exp (-(1 / 2 : ℝ) * Real.log M.det) *
          Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (M⁻¹ *ᵥ y)))) := by
    have hopen : IsOpen {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ | 0 < M.det} :=
      isOpen_lt continuous_const continuous_id.matrix_det
    filter_upwards [hopen.mem_nhds hdet_pos] with M hM
    simp only [qGaussian_def, Real.rpow_def_of_pos hM]; ring_nf
  have hdet_part : HasFDerivAt (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * Real.log M.det)) _ A :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt A
      ((Matrix.hasFDerivAt_log_det_of_posDef hA).const_smul (-(1 / 2 : ℝ)))
  have hquad_part : HasFDerivAt (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (M⁻¹ *ᵥ y)))) _ A :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt A
      (((hasFDerivAt_quadForm_inv y hA).neg.const_add (1 : ℝ)).const_smul (1 / 2 : ℝ))
  have hq := ((HasFDerivAt.fun_mul hdet_part hquad_part).const_mul
    ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr_of_eventuallyEq hev
  erw [DFunLike.congr_fun hq.fderiv H]
  have hrpow : Real.exp (-(1 / 2 : ℝ) * Real.log A.det) = A.det ^ (-(1 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hA.det_pos]; ring_nf
  change (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      (Real.exp (-(1 / 2 : ℝ) * Real.log A.det) *
        (Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (A⁻¹ *ᵥ y))) *
          ((1 / 2 : ℝ) * -(y ⬝ᵥ (-(A⁻¹ * H * A⁻¹) *ᵥ y)))) +
       Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (A⁻¹ *ᵥ y))) *
        (Real.exp (-(1 / 2 : ℝ) * Real.log A.det) * (-(1 / 2 : ℝ) * (A⁻¹ * H).trace))) =
    (1 / 2 : ℝ) * qGaussian y A * spdInner A (Matrix.vecMulVec y y - A) H
  simp only [qGaussian_def, hrpow, trace_inv_mul_vecMulVec_sub_self y hA H,
    neg_mulVec, dotProduct_neg, neg_neg]
  ring

private lemma hasFDerivAt_matrixPenalty {d : ℕ} (ρ β : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.PosDef) :
    HasFDerivAt
      (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
        -(ρ / 2) * Real.log M.det - (β / 2) * (Ψ * M⁻¹).trace)
      ((-(ρ / 2)) •
        ((⟨traceLinearMap (Fin (d + 1)) ℝ ℝ, continuous_id.matrix_trace⟩ :
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) A⁻¹)) -
        (β / 2) •
          ((traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap.comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) Ψ).comp
              (-ContinuousLinearMap.mulLeftRight ℝ
                (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) A⁻¹ A⁻¹)))) A :=
  ((Matrix.hasFDerivAt_log_det_of_posDef hA).const_mul (-(ρ / 2))).sub
    ((((traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap.comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) Ψ)).hasFDerivAt.comp
        A (hasFDerivAt_matrix_inv hA)).const_mul (β / 2))

private lemma fderiv_matrixPenalty_apply {d : ℕ} (ρ β : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.PosDef)
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    fderiv ℝ (matrixPenalty ρ β Ψ) A H = spdInner A (-(1 / 2 : ℝ) • (ρ • A - β • Ψ)) H := by
  have hdef : matrixPenalty ρ β Ψ = fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      -(ρ / 2) * Real.log M.det - (β / 2) * (Ψ * M⁻¹).trace := rfl
  rw [hdef]; erw [DFunLike.congr_fun (hasFDerivAt_matrixPenalty ρ β Ψ hA).fderiv H]
  have htr1 : (A⁻¹ * A * A⁻¹ * H).trace = (A⁻¹ * H).trace := by
    rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mul]
  have htr2 : (A⁻¹ * Ψ * A⁻¹ * H).trace = (Ψ * (A⁻¹ * H * A⁻¹)).trace := by
    calc (A⁻¹ * Ψ * A⁻¹ * H).trace
        = ((A⁻¹ * Ψ) * (A⁻¹ * H)).trace := by simp only [mul_assoc]
      _ = ((A⁻¹ * H) * (A⁻¹ * Ψ)).trace := trace_mul_comm _ _
      _ = ((A⁻¹ * H * A⁻¹) * Ψ).trace := by simp only [mul_assoc]
      _ = (Ψ * (A⁻¹ * H * A⁻¹)).trace := trace_mul_comm _ _
  have htr3 : (Ψ * -(A⁻¹ * H * A⁻¹)).trace = -(Ψ * (A⁻¹ * H * A⁻¹)).trace := by
    rw [mul_neg, trace_neg]
  change -(ρ / 2) * (A⁻¹ * H).trace - (β / 2) * (Ψ * -(A⁻¹ * H * A⁻¹)).trace =
    spdInner A (-(1 / 2 : ℝ) • (ρ • A - β • Ψ)) H
  simp only [spdInner_def, smul_sub, mul_sub, sub_mul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, htr1, htr2, htr3]
  ring

private def fullEtaCLM {K : ℕ} (k : Fin K) : (Fin (K - 1) → ℝ) →L[ℝ] ℝ :=
  if h : k.1 < K - 1 then ContinuousLinearMap.proj ⟨k.1, h⟩ else 0

private lemma fullEtaCLM_apply {K : ℕ} (k : Fin K) (η : Fin (K - 1) → ℝ) :
    fullEtaCLM k η = fullEta η k := by
  simp only [fullEtaCLM, fullEta_def]; split_ifs <;> rfl

private lemma hasFDerivAt_fullEta {K : ℕ} (k : Fin K) (η : Fin (K - 1) → ℝ) :
    HasFDerivAt (fun η' : Fin (K - 1) → ℝ ↦ fullEta η' k) (fullEtaCLM k) η := by
  have heq : (fun η' : Fin (K - 1) → ℝ ↦ fullEta η' k) = fullEtaCLM k :=
    funext fun x ↦ (fullEtaCLM_apply k x).symm
  rw [heq]; exact (fullEtaCLM k).hasFDerivAt

/-- Reduction of $\sum_{k=1}^K f_k (\xi_\eta)_k$ to $\sum_{r=1}^{K-1} f_r (\xi_\eta)_r$ using
$(\xi_\eta)_K = 0$. -/
theorem sum_fin_K_mul_fullEta {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ) (ξη : Fin (K - 1) → ℝ) :
    ∑ k : Fin K, f k * fullEta ξη k =
      ∑ r : Fin (K - 1), f ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * ξη r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Fin.sum_univ_castSucc]
  have hlast : f (Fin.last m) * fullEta ξη (Fin.last m) = 0 := by simp [fullEta_def]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [fullEta_def, Fin.val_castSucc, Nat.succ_sub_one, r.2, ↓reduceDIte]; rfl

/-- Differentiability of `softmaxWeight · j` for $K \ge 1$. -/
theorem differentiableAt_softmaxWeight {K : ℕ} (hK : 1 ≤ K)
    (η : Fin (K - 1) → ℝ) (j : Fin K) :
    DifferentiableAt ℝ (fun η' : Fin (K - 1) → ℝ ↦ softmaxWeight η' j) η := by
  have : NeZero K := ⟨by omega⟩
  have hnum : DifferentiableAt ℝ (fun η' : Fin (K - 1) → ℝ ↦ Real.exp (fullEta η' j)) η :=
    ((Real.hasDerivAt_exp _).comp_hasFDerivAt η (hasFDerivAt_fullEta j η)).differentiableAt
  have hden : DifferentiableAt ℝ
      (fun η' : Fin (K - 1) → ℝ ↦ ∑ k : Fin K, Real.exp (fullEta η' k)) η :=
    DifferentiableAt.fun_sum fun k _ ↦
      ((Real.hasDerivAt_exp _).comp_hasFDerivAt η (hasFDerivAt_fullEta k η)).differentiableAt
  exact DifferentiableAt.mul hnum
    (((hasDerivAt_inv (sum_exp_fullEta_pos η).ne').comp_hasFDerivAt η
      hden.hasFDerivAt).differentiableAt)

/-- Directional derivative of `softmaxWeight · j` along `ξη` for $K \ge 1$. -/
theorem fderiv_softmaxWeight_apply {K : ℕ} (hK : 1 ≤ K)
    (η ξη : Fin (K - 1) → ℝ) (j : Fin K) :
    fderiv ℝ (fun η' : Fin (K - 1) → ℝ ↦ softmaxWeight η' j) η ξη =
      softmaxWeight η j * (fullEta ξη j - ∑ k : Fin K, softmaxWeight η k * fullEta ξη k) := by
  have : NeZero K := ⟨by omega⟩
  have hnum : HasFDerivAt (fun η' : Fin (K - 1) → ℝ ↦ Real.exp (fullEta η' j))
      (Real.exp (fullEta η j) • fullEtaCLM j) η :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt η (hasFDerivAt_fullEta j η)
  have hden : HasFDerivAt (fun η' : Fin (K - 1) → ℝ ↦ ∑ k : Fin K, Real.exp (fullEta η' k))
      (∑ k ∈ (Finset.univ : Finset (Fin K)), Real.exp (fullEta η k) • fullEtaCLM k) η :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (Real.hasDerivAt_exp _).comp_hasFDerivAt η (hasFDerivAt_fullEta k η)
  have hdiv := HasFDerivAt.mul hnum
    ((hasDerivAt_inv (sum_exp_fullEta_pos η).ne').comp_hasFDerivAt η hden)
  have hsm : (fun η' : Fin (K - 1) → ℝ ↦ softmaxWeight η' j) =
      fun η' ↦ Real.exp (fullEta η' j) * (∑ k : Fin K, Real.exp (fullEta η' k))⁻¹ :=
    funext fun η' ↦ div_eq_mul_inv _ _
  rw [hsm]; erw [DFunLike.congr_fun hdiv.fderiv ξη]
  set Z := ∑ k : Fin K, Real.exp (fullEta η k)
  have hZ : 0 < Z := sum_exp_fullEta_pos η
  simp only [add_apply, smul_apply, sum_apply, Function.comp_apply,
    fullEtaCLM_apply, smul_eq_mul, softmaxWeight_def]
  change Real.exp (fullEta η j) *
      (-(Z ^ 2)⁻¹ * ∑ k : Fin K, Real.exp (fullEta η k) * fullEta ξη k) +
      Z⁻¹ * (Real.exp (fullEta η j) * fullEta ξη j) =
    (Real.exp (fullEta η j) / Z) *
      (fullEta ξη j - ∑ k : Fin K, (Real.exp (fullEta η k) / Z) * fullEta ξη k)
  have hsum_div : (∑ k : Fin K, (Real.exp (fullEta η k) / Z) * fullEta ξη k) =
      (∑ k : Fin K, Real.exp (fullEta η k) * fullEta ξη k) / Z := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_div]; field_simp [hZ.ne']; ring

private lemma hasFDerivAt_weightPenalty {K : ℕ} (hK : 1 ≤ K) (ζ : ℝ) (η : Fin (K - 1) → ℝ) :
    HasFDerivAt (weightPenalty ζ)
      (ζ • ((∑ j ∈ (Finset.univ : Finset (Fin K)), fullEtaCLM j) -
        (K : ℝ) • ((∑ k : Fin K, Real.exp (fullEta η k))⁻¹ •
          ∑ k ∈ (Finset.univ : Finset (Fin K)), Real.exp (fullEta η k) • fullEtaCLM k))) η := by
  have : NeZero K := ⟨by omega⟩
  have hsum_lin : HasFDerivAt (fun η' : Fin (K - 1) → ℝ ↦ ∑ j : Fin K, fullEta η' j)
      (∑ j ∈ (Finset.univ : Finset (Fin K)), fullEtaCLM j) η :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hasFDerivAt_fullEta j η
  have hden : HasFDerivAt (fun η' : Fin (K - 1) → ℝ ↦ ∑ k : Fin K, Real.exp (fullEta η' k))
      (∑ k ∈ (Finset.univ : Finset (Fin K)), Real.exp (fullEta η k) • fullEtaCLM k) η :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (Real.hasDerivAt_exp _).comp_hasFDerivAt η (hasFDerivAt_fullEta k η)
  have hlog := ((Real.hasDerivAt_log (sum_exp_fullEta_pos η).ne').comp_hasFDerivAt η
    hden).const_mul (K : ℝ)
  exact (hsum_lin.sub hlog).const_mul ζ

private lemma fderiv_weightPenalty_apply {K : ℕ} (hK : 1 ≤ K) (ζ : ℝ) (η ξη : Fin (K - 1) → ℝ) :
    fderiv ℝ (weightPenalty ζ) η ξη =
      ∑ r : Fin (K - 1),
        (ζ * (1 - (K : ℝ) * softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩)) * ξη r := by
  have : NeZero K := ⟨by omega⟩
  rw [DFunLike.congr_fun (hasFDerivAt_weightPenalty hK ζ η).fderiv ξη]
  set Z := ∑ k : Fin K, Real.exp (fullEta η k)
  simp only [smul_apply, sub_apply, sum_apply, fullEtaCLM_apply, smul_eq_mul]
  have hdiv_sum : (∑ k : Fin K, Real.exp (fullEta η k) * fullEta ξη k) / Z =
      ∑ k : Fin K, softmaxWeight η k * fullEta ξη k := by
    simp only [softmaxWeight_def, Z, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrewrite :
      ζ * (∑ j : Fin K, fullEta ξη j -
        (K : ℝ) * (Z⁻¹ * ∑ k : Fin K, Real.exp (fullEta η k) * fullEta ξη k)) =
      ∑ k : Fin K, (ζ * (1 - (K : ℝ) * softmaxWeight η k)) * fullEta ξη k := by
    rw [inv_mul_eq_div, hdiv_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrewrite, sum_fin_K_mul_fullEta hK]

end DifferentialCalculus

/-! ### Theorem 3: Riemannian Gradient Formulas -/

section RiemannianGradient

open scoped Matrix.Norms.Operator

/-- The Riemannian gradient of the unpenalized log-likelihood lies in $T_\theta \mathcal{M}$. -/
theorem isTangentVec_riemGradReformulated {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) : IsTangentVec (riemGradReformulated x S η).1 := fun l ↦ by
  rw [IsSymm]; simp only [riemGradReformulated_def, transpose_smul, transpose_sum, transpose_sub,
    transpose_vecMulVec, (isSymm_of_posDef (hS l)).eq]

/-- The Riemannian gradient of the Wishart/Dirichlet penalty lies in $T_\theta \mathcal{M}$. -/
theorem isTangentVec_riemGradPen {d K : ℕ} (ρ β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.IsSymm)
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) : IsTangentVec (riemGradPen ρ β ζ Ψ S η).1 := fun l ↦ by
  rw [IsSymm]; simp only [riemGradPen_def, transpose_smul, transpose_sub,
    (isSymm_of_posDef (hS l)).eq, hΨ.eq]

/-- The Riemannian gradient of the penalized log-likelihood lies in $T_\theta \mathcal{M}$. -/
theorem isTangentVec_riemGradPenalized {d K m : ℕ} (ρ β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) : IsTangentVec (riemGradPenalized ρ β ζ Ψ x S η).1 := fun l ↦ by
  rw [IsSymm]; simp only [riemGradPenalized_def, transpose_add,
    (isTangentVec_riemGradReformulated x hS η l).eq,
    (isTangentVec_riemGradPen ρ β ζ hΨ hS η l).eq]

/-- Differentiability of `compDensity x · · i j` at `(S, η)`. -/
theorem differentiableAt_compDensity {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (j : Fin K) :
    DifferentiableAt ℝ
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        compDensity x p.1 p.2 i j) (S, η) := by
  have h1 : DifferentiableAt ℝ
      ((fun η' : Fin (K - 1) → ℝ ↦ softmaxWeight η' j) ∘ Prod.snd) (S, η) :=
    (differentiableAt_softmaxWeight hK η j).comp (S, η) (differentiableAt_snd (𝕜 := ℝ))
  have h2 : DifferentiableAt ℝ
      ((qGaussian (augObs (x i))) ∘ (ContinuousLinearMap.proj (R := ℝ) j) ∘ Prod.fst) (S, η) :=
    (differentiableAt_qGaussian (augObs (x i)) (hS j)).comp (S, η)
      ((ContinuousLinearMap.proj (R := ℝ) j).differentiableAt.comp (S, η)
        (differentiableAt_fst (𝕜 := ℝ)))
  exact h1.mul h2

/-- Directional derivative of `compDensity x · · i j` at `(S, η)` along `(ξS, ξη)`. -/
theorem fderiv_compDensity_apply {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (j : Fin K)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    fderiv ℝ
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        compDensity x p.1 p.2 i j) (S, η) (ξS, ξη) =
      compDensity x S η i j * ((1 / 2 : ℝ) * hessCoeffA (augObs (x i)) S ξS ξη j -
        ∑ k : Fin K, softmaxWeight η k * fullEta ξη k) := by
  have hsoft := (differentiableAt_softmaxWeight hK η j).hasFDerivAt.comp (S, η)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))
  have hq := (differentiableAt_qGaussian (augObs (x i)) (hS j)).hasFDerivAt.comp
    (S, η) ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp (S, η)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        (F := Fin (K - 1) → ℝ)))
  erw [DFunLike.congr_fun (HasFDerivAt.mul hsoft hq).fderiv (ξS, ξη)]
  have hcoeff : spdInner (S j) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S j) (ξS j) +
      2 * fullEta ξη j = hessCoeffA (augObs (x i)) S ξS ξη j := by
    rw [trace_inv_mul_vecMulVec_sub_self (augObs (x i)) (hS j) (ξS j), hessCoeffA_def]
  simp only [add_apply, smul_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, fderiv_softmaxWeight_apply hK, compDensity_def]
  erw [fderiv_qGaussian_apply (augObs (x i)) (hS j) (ξS j)]
  rw [← hcoeff]; ring

private lemma hasFDerivAt_reformulatedLogLik {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        reformulatedLogLik x p.1 p.2)
      (∑ i ∈ (Finset.univ : Finset (Fin m)),
        (∑ j : Fin K, compDensity x S η i j)⁻¹ •
          ∑ j ∈ (Finset.univ : Finset (Fin K)),
            fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i j) (S, η)) (S, η) := by
  have : NeZero K := ⟨by omega⟩
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
  have hden : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        ∑ j : Fin K, compDensity x p.1 p.2 i j) _ (S, η) :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (differentiableAt_compDensity hK x hS η i j).hasFDerivAt
  have hden_pos : 0 < ∑ j : Fin K, compDensity x S η i j :=
    Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j) Finset.univ_nonempty
  exact (Real.hasDerivAt_log hden_pos.ne').comp_hasFDerivAt (S, η) hden

private lemma hasFDerivAt_totalPenalty {d K : ℕ} (hK : 1 ≤ K) (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        totalPenalty ρ β ζ Ψ p.1 p.2)
      ((∑ j ∈ (Finset.univ : Finset (Fin K)),
          (fderiv ℝ (matrixPenalty ρ β Ψ) (S j)).comp
            ((ContinuousLinearMap.proj (R := ℝ) j).comp
              (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
                (Fin (K - 1) → ℝ)))) +
        (fderiv ℝ (weightPenalty ζ) η).comp
          (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin (K - 1) → ℝ))) (S, η) := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          matrixPenalty ρ β Ψ (p.1 j))
        ((fderiv ℝ (matrixPenalty ρ β Ψ) (S j)).comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
              (Fin (K - 1) → ℝ)))) (S, η) := by
    intro j _
    have hmp : HasFDerivAt (matrixPenalty ρ β Ψ) _ (S j) := hasFDerivAt_matrixPenalty ρ β Ψ (hS j)
    rw [hmp.fderiv]
    exact hmp.comp (S, η)
      ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp (S, η)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
          (F := Fin (K - 1) → ℝ)))
  have hmat : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        ∑ j : Fin K, matrixPenalty ρ β Ψ (p.1 j))
      (∑ j ∈ (Finset.univ : Finset (Fin K)),
        (fderiv ℝ (matrixPenalty ρ β Ψ) (S j)).comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
              (Fin (K - 1) → ℝ)))) (S, η) := HasFDerivAt.fun_sum hj
  have hwt : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        weightPenalty ζ p.2)
      ((fderiv ℝ (weightPenalty ζ) η).comp
        (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
          (Fin (K - 1) → ℝ))) (S, η) := by
    have hwp := hasFDerivAt_weightPenalty hK ζ η
    rw [hwp.fderiv]
    exact hwp.comp (S, η)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        (F := Fin (K - 1) → ℝ))
  exact hmat.add hwt

/-- **Theorem 3 (`\label{Lemma:grad}`, unpenalized part)**: `riemGradReformulated` represents the
differential of `reformulatedLogLik` with respect to the Riemannian metric `riemInner`. -/
theorem riemInner_riemGradReformulated_eq_fderiv {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    riemInner S (riemGradReformulated x S η).1 ξS (riemGradReformulated x S η).2 ξη =
      fderiv ℝ
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          reformulatedLogLik x p.1 p.2)
        (S, η) (ξS, ξη) := by
  have : NeZero K := ⟨by omega⟩
  erw [DFunLike.congr_fun (hasFDerivAt_reformulatedLogLik hK x hS η).fderiv (ξS, ξη)]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_compDensity_apply hK x hS]
  have hrewrite :
      (∑ i : Fin m, (∑ k : Fin K, compDensity x S η i k)⁻¹ *
        ∑ j : Fin K, compDensity x S η i j *
          ((1 / 2 : ℝ) * hessCoeffA (augObs (x i)) S ξS ξη j -
            ∑ k : Fin K, softmaxWeight η k * fullEta ξη k)) =
      ∑ i : Fin m, ∑ j : Fin K, responsibility x S η i j *
        ((1 / 2 : ℝ) * hessCoeffA (augObs (x i)) S ξS ξη j -
          ∑ k : Fin K, softmaxWeight η k * fullEta ξη k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [responsibility_def, inv_mul_eq_div]; ring
  rw [hrewrite]
  have h1 : ∀ i j,
      responsibility x S η i j *
        ((1 / 2 : ℝ) * hessCoeffA (augObs (x i)) S ξS ξη j -
          ∑ k : Fin K, softmaxWeight η k * fullEta ξη k) =
      spdInner (S j)
        ((1 / 2 : ℝ) • (responsibility x S η i j •
          (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S j))) (ξS j) +
      (responsibility x S η i j * fullEta ξη j -
        responsibility x S η i j * ∑ k : Fin K, softmaxWeight η k * fullEta ξη k) := by
    intro i j
    have hcoeff : hessCoeffA (augObs (x i)) S ξS ξη j =
        spdInner (S j) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S j) (ξS j) +
          2 * fullEta ξη j := by
      rw [trace_inv_mul_vecMulVec_sub_self (augObs (x i)) (hS j) (ξS j), hessCoeffA_def]
    rw [hcoeff]
    simp only [spdInner_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  simp only [h1, Finset.sum_add_distrib]; rw [Finset.sum_comm]; symm; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [riemGradReformulated_def, spdInner_def, Finset.smul_sum,
      Finset.sum_mul, Finset.mul_sum, trace_sum]
  · have hη_eq :
        (∑ i : Fin m, ∑ j : Fin K,
          (responsibility x S η i j * fullEta ξη j -
            responsibility x S η i j * ∑ k : Fin K, softmaxWeight η k * fullEta ξη k)) =
        ∑ k : Fin K, (∑ i : Fin m, (responsibility x S η i k -
          softmaxWeight η k * ∑ j : Fin K, responsibility x S η i j)) * fullEta ξη k := by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin K, (responsibility x S η i j * fullEta ξη j -
            responsibility x S η i j * ∑ k : Fin K, softmaxWeight η k * fullEta ξη k)) =
          ∑ k : Fin K, (responsibility x S η i k -
            softmaxWeight η k * ∑ j : Fin K, responsibility x S η i j) * fullEta ξη k := by
        intro i
        have hswap :
            (∑ j : Fin K, responsibility x S η i j *
              ∑ k : Fin K, softmaxWeight η k * fullEta ξη k) =
            ∑ k : Fin K, (softmaxWeight η k * ∑ j : Fin K, responsibility x S η i j) *
              fullEta ξη k := by
          rw [← Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        simp only [Finset.sum_sub_distrib, hswap, sub_mul]
      simp only [hinner]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    rw [hη_eq]
    exact sum_fin_K_mul_fullEta hK
      (fun k ↦ ∑ i : Fin m, (responsibility x S η i k -
        softmaxWeight η k * ∑ j : Fin K, responsibility x S η i j)) ξη

/-- **Theorem 3 (`\label{Lemma:grad}`, penalty part)**: `riemGradPen` represents the
differential of `totalPenalty` with respect to the Riemannian metric `riemInner`. -/
theorem riemInner_riemGradPen_eq_fderiv {d K : ℕ} (hK : 1 ≤ K) (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    riemInner S (riemGradPen ρ β ζ Ψ S η).1 ξS (riemGradPen ρ β ζ Ψ S η).2 ξη =
      fderiv ℝ
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          totalPenalty ρ β ζ Ψ p.1 p.2) (S, η) (ξS, ξη) := by
  erw [DFunLike.congr_fun (hasFDerivAt_totalPenalty hK ρ β ζ Ψ hS η).fderiv (ξS, ξη)]
  simp only [add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderiv_matrixPenalty_apply ρ β Ψ (hS _), fderiv_weightPenalty_apply hK]
  simp [riemInner_def, riemGradPen_def]

/-- **Theorem 3 (`\label{Lemma:grad}`, penalized objective)**: `riemGradPenalized` represents the
differential of `penalizedLogLik` with respect to the Riemannian metric `riemInner`. -/
theorem riemInner_riemGradPenalized_eq_fderiv {d K m : ℕ} (hK : 1 ≤ K) (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    riemInner S (riemGradPenalized ρ β ζ Ψ x S η).1 ξS
        (riemGradPenalized ρ β ζ Ψ x S η).2 ξη =
      fderiv ℝ
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          penalizedLogLik ρ β ζ Ψ x p.1 p.2) (S, η) (ξS, ξη) := by
  have hd1 := (hasFDerivAt_reformulatedLogLik hK x hS η).differentiableAt
  have hd2 := (hasFDerivAt_totalPenalty hK ρ β ζ Ψ hS η).differentiableAt
  have heq :
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        penalizedLogLik ρ β ζ Ψ x p.1 p.2) =
      fun p ↦ reformulatedLogLik x p.1 p.2 + totalPenalty ρ β ζ Ψ p.1 p.2 := rfl
  rw [heq]; erw [DFunLike.congr_fun (fderiv_add hd1 hd2) (ξS, ξη)]
  change riemInner S (riemGradPenalized ρ β ζ Ψ x S η).1 ξS
      (riemGradPenalized ρ β ζ Ψ x S η).2 ξη =
    fderiv ℝ (fun p ↦ reformulatedLogLik x p.1 p.2) (S, η) (ξS, ξη) +
      fderiv ℝ (fun p ↦ totalPenalty ρ β ζ Ψ p.1 p.2) (S, η) (ξS, ξη)
  rw [← riemInner_riemGradReformulated_eq_fderiv hK x hS η ξS ξη,
    ← riemInner_riemGradPen_eq_fderiv hK ρ β ζ Ψ hS η ξS ξη]
  simp [riemInner_def, riemGradPenalized_def, spdInner_def, mul_add, add_mul, trace_add,
    Finset.sum_add_distrib]; ring

end RiemannianGradient

end Papers.arxiv_2104_14957
