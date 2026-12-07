module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CauchyBinetMinors
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2108_08694.ChiralAndStrain
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Tensorial Self-Duality Equation for the Second BPS Submodel (eq. (273) → (277))

Formalization of the tensorial self-duality equation eq. (273) of `arXiv:2108.08694v3`
(Fadhilla–Gunara–Atmaja), its exact reduction to the eigenvalue product equations eq. (277),
orthonormal frame transformation and direct instantiation on the even-dimensional generalized
hedgehog ansatz (yielding `w_i² = 1` rigidity for `k ≥ 2`), and the general Laplace-expansion
contraction identity showing saturation of the pointwise metric-weighted second-submodel
AM–GM bound.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2108_08694


/-! ### 1. Antisymmetrized Minors and Tensorial Self-Duality (eq. (273)) -/

/-- Antisymmetrized `k × k` minor `det (J[A, I])`, representing `φ^{a₁}_{[i₁} ⋯ φ^{a_k}_{i_k]}`
as in eq. (98) and eq. (273) of `arXiv:2108.08694v3`. -/
def antisymMinor (k m n : ℕ) (J : Matrix (Fin m) (Fin n) ℝ)
    (A : Fin k → Fin m) (I : Fin k → Fin n) : ℝ :=
  (Matrix.of fun p q ↦ J (A p) (I q)).det

/-- Definitional unfolding of `antisymMinor`. -/
theorem antisymMinor_def (k m n : ℕ) (J : Matrix (Fin m) (Fin n) ℝ)
    (A : Fin k → Fin m) (I : Fin k → Fin n) :
    antisymMinor k m n J A I = (Matrix.of fun p q ↦ J (A p) (I q)).det := by rfl

/-- Evaluation formula for `antisymMinor` as a submatrix determinant. -/
@[simp]
theorem antisymMinor_apply (k m n : ℕ) (J : Matrix (Fin m) (Fin n) ℝ)
    (A : Fin k → Fin m) (I : Fin k → Fin n) :
    antisymMinor k m n J A I = (J.submatrix A I).det := by rfl

/-- Augmented `(d + 1) × (d + 1)` matrix `[φ, J col 0, …, J col (d - 1)]`. -/
def augmentedSkyrmeMatrix (d : ℕ) (φ : Fin (d + 1) → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun a ↦ Fin.cons (α := fun _ ↦ ℝ) (φ a) (fun i ↦ J a i)

/-- Definitional unfolding of `augmentedSkyrmeMatrix`. -/
theorem augmentedSkyrmeMatrix_def (d : ℕ) (φ : Fin (d + 1) → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    augmentedSkyrmeMatrix d φ J =
      Matrix.of fun a ↦ Fin.cons (α := fun _ ↦ ℝ) (φ a) (fun i ↦ J a i) := by rfl

/-- Zeroth column of `augmentedSkyrmeMatrix` is `φ`. -/
@[simp]
theorem augmentedSkyrmeMatrix_apply_zero (d : ℕ) (φ : Fin (d + 1) → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (a : Fin (d + 1)) :
    augmentedSkyrmeMatrix d φ J a 0 = φ a := by rfl

/-- Successor columns of `augmentedSkyrmeMatrix` are columns of `J`. -/
@[simp]
theorem augmentedSkyrmeMatrix_apply_succ (d : ℕ) (φ : Fin (d + 1) → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (a : Fin (d + 1)) (i : Fin d) :
    augmentedSkyrmeMatrix d φ J a i.succ = J a i := by rfl

/-- **Second-submodel tensorial self-duality equation** (eq. (273) of `arXiv:2108.08694v3`):
for sign `σ : ℝ`, target field `φ : Fin (2 * k + 1) → ℝ`, Jacobian `J`, and positive diagonal
inverse metric `gInv : Fin (2 * k) → ℝ` (with covariant Riemannian Levi-Civita tensor
`ε_{i₁…i_{2k}} = √(det g) [i₁…i_{2k}] = (∏ m, √(gInv m))⁻¹ [i₁…i_{2k}]`), every `k × k` minor
`φ^{a₁}_{[i₁} ⋯ φ^{a_k}_{i_k]}` equals its Hodge-dual contraction. -/
def IsSecondSubmodelSelfDualTensor (k : ℕ) (σ : ℝ) (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) (gInv : Fin (2 * k) → ℝ) : Prop :=
  ∀ (A : Fin k → Fin (2 * k + 1)) (I : Fin k → Fin (2 * k)),
    antisymMinor k (2 * k + 1) (2 * k) J A I =
      σ * (((Nat.factorial k : ℝ) ^ 2)⁻¹) *
        (∏ m : Fin (2 * k), Real.sqrt (gInv m))⁻¹ *
        ∑ p : Equiv.Perm (Fin (2 * k)), ∑ q : Equiv.Perm (Fin (2 * k + 1)),
          if (∀ t : Fin k, p (Fin.cast (two_mul k).symm (Fin.castAdd k t)) = I t) ∧
              (∀ t : Fin k, q (Fin.castLE (by omega) (Fin.castAdd k t)) = A t) then
            (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
              (∏ m : Fin k, gInv (p (Fin.cast (two_mul k).symm (Fin.natAdd k m)))) *
              antisymMinor k (2 * k + 1) (2 * k) J
                (fun m ↦ q (Fin.castLE (by omega) (Fin.natAdd k m)))
                (fun m ↦ p (Fin.cast (two_mul k).symm (Fin.natAdd k m))) *
              φ (q (Fin.last (2 * k)))
          else 0

/-- Characterization of `IsSecondSubmodelSelfDualTensor` for the unit metric `gInv = fun _ ↦ 1`.
-/
theorem isSecondSubmodelSelfDualTensor_one_metric_iff (k : ℕ) (σ : ℝ) (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) :
    IsSecondSubmodelSelfDualTensor k σ φ J (fun _ ↦ 1) ↔
      ∀ (A : Fin k → Fin (2 * k + 1)) (I : Fin k → Fin (2 * k)),
        antisymMinor k (2 * k + 1) (2 * k) J A I =
          σ * (((Nat.factorial k : ℝ) ^ 2)⁻¹) *
            ∑ p : Equiv.Perm (Fin (2 * k)), ∑ q : Equiv.Perm (Fin (2 * k + 1)),
              if (∀ t : Fin k, p (Fin.cast (two_mul k).symm (Fin.castAdd k t)) = I t) ∧
                  (∀ t : Fin k, q (Fin.castLE (by omega) (Fin.castAdd k t)) = A t) then
                (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
                  antisymMinor k (2 * k + 1) (2 * k) J
                    (fun m ↦ q (Fin.castLE (by omega) (Fin.natAdd k m)))
                    (fun m ↦ p (Fin.cast (two_mul k).symm (Fin.natAdd k m))) *
                  φ (q (Fin.last (2 * k)))
              else 0 := by
  simp [IsSecondSubmodelSelfDualTensor]

/-! ### 2. Permutation Factorizations and Block-Determinant Laplace Contraction -/

private abbrev fH {k : ℕ} (t : Fin k) : Fin (2 * k + 1) :=
  Fin.castLE (by omega) (Fin.castAdd k t)

private abbrev fM {k : ℕ} (m : Fin k) : Fin (2 * k + 1) :=
  Fin.castLE (by omega) (Fin.natAdd k m)

private abbrev gH {k : ℕ} (t : Fin k) : Fin (2 * k) :=
  Fin.cast (two_mul k).symm (Fin.castAdd k t)

private abbrev gM {k : ℕ} (m : Fin k) : Fin (2 * k) :=
  Fin.cast (two_mul k).symm (Fin.natAdd k m)

private lemma antisymMinor_weightedJacobian {k d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (gInv : Fin d → ℝ) (A : Fin k → Fin (d + 1)) (I : Fin k → Fin d) :
    antisymMinor k (d + 1) d (weightedJacobian J gInv) A I =
      (∏ t : Fin k, Real.sqrt (gInv (I t))) * antisymMinor k (d + 1) d J A I := by
  rw [antisymMinor_apply, antisymMinor_apply]
  have hsub : (weightedJacobian J gInv).submatrix A I =
      J.submatrix A I * Matrix.diagonal (fun t ↦ Real.sqrt (gInv (I t))) := by
    ext r c; simp [weightedJacobian_apply]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

private lemma prod_perm_split_sqrt {k : ℕ} (gInv : Fin (2 * k) → ℝ)
    (p : Equiv.Perm (Fin (2 * k))) :
    (∏ t : Fin k, Real.sqrt (gInv (p (gH t)))) *
        (∏ m : Fin k, Real.sqrt (gInv (p (gM m)))) =
      ∏ m : Fin (2 * k), Real.sqrt (gInv m) := by
  let e : Fin (k + k) ≃ Fin (2 * k) := (Fin.castOrderIso (two_mul k).symm).toEquiv
  change (∏ t : Fin k, Real.sqrt (gInv (p (e (Fin.castAdd k t))))) *
      (∏ m : Fin k, Real.sqrt (gInv (p (e (Fin.natAdd k m))))) = _
  rw [← Fin.prod_univ_add (fun x : Fin (k + k) ↦ Real.sqrt (gInv (p (e x))))]
  exact Fintype.prod_equiv (e.trans p) _ _ fun _ ↦ rfl

/-- For any positive diagonal inverse metric `∀ i, 0 < gInv i`, `IsSecondSubmodelSelfDualTensor`
for `(J, gInv)` is equivalent to `IsSecondSubmodelSelfDualTensor` for
`(weightedJacobian J gInv, fun _ ↦ 1)`. -/
theorem isSecondSubmodelSelfDualTensor_iff_weightedJacobian {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i) :
    IsSecondSubmodelSelfDualTensor k σ φ J gInv ↔
      IsSecondSubmodelSelfDualTensor k σ φ (weightedJacobian J gInv) (fun _ ↦ 1) := by
  rw [IsSecondSubmodelSelfDualTensor, isSecondSubmodelSelfDualTensor_one_metric_iff]
  refine forall₂_congr fun A I ↦ ?_
  have hI_pos : 0 < ∏ t : Fin k, Real.sqrt (gInv (I t)) :=
    Finset.prod_pos fun t _ ↦ Real.sqrt_pos.mpr (hg (I t))
  rw [(mul_left_cancel_iff_of_pos hI_pos).symm, ← antisymMinor_weightedJacobian]
  have hpull : ∀ (c : ℝ) (f : Equiv.Perm (Fin (2 * k)) → Equiv.Perm (Fin (2 * k + 1)) → ℝ),
      (∏ t : Fin k, Real.sqrt (gInv (I t))) *
        (σ * c * (∏ m : Fin (2 * k), Real.sqrt (gInv m))⁻¹ * ∑ p, ∑ q, f p q) =
      σ * c * ∑ p, ∑ q,
        ((∏ t : Fin k, Real.sqrt (gInv (I t))) *
          (∏ m : Fin (2 * k), Real.sqrt (gInv m))⁻¹) * f p q := fun c f ↦ by
    simp_rw [← Finset.mul_sum]; ring
  rw [hpull]
  have hsum :
      (∑ p : Equiv.Perm (Fin (2 * k)), ∑ q : Equiv.Perm (Fin (2 * k + 1)),
        (∏ t : Fin k, Real.sqrt (gInv (I t))) * (∏ m : Fin (2 * k), Real.sqrt (gInv m))⁻¹ *
          (if (∀ t : Fin k, p (gH t) = I t) ∧ (∀ t : Fin k, q (fH t) = A t) then
            (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
              (∏ m : Fin k, gInv (p (gM m))) *
              antisymMinor k (2 * k + 1) (2 * k) J (fun m ↦ q (fM m)) (fun m ↦ p (gM m)) *
              φ (q (Fin.last (2 * k))) else 0)) =
      ∑ p : Equiv.Perm (Fin (2 * k)), ∑ q : Equiv.Perm (Fin (2 * k + 1)),
        if (∀ t : Fin k, p (gH t) = I t) ∧ (∀ t : Fin k, q (fH t) = A t) then
          (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
            antisymMinor k (2 * k + 1) (2 * k) (weightedJacobian J gInv)
              (fun m ↦ q (fM m)) (fun m ↦ p (gM m)) *
            φ (q (Fin.last (2 * k))) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h
    · have hI_eq : (∏ t : Fin k, Real.sqrt (gInv (I t))) =
          ∏ t : Fin k, Real.sqrt (gInv (p (gH t))) :=
        Finset.prod_congr rfl fun t _ ↦ by rw [h.1 t]
      have htail_sq : (∏ m : Fin k, gInv (p (gM m))) =
          (∏ m : Fin k, Real.sqrt (gInv (p (gM m)))) ^ 2 := by
        rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun m _ ↦ (Real.sq_sqrt (hg _).le).symm
      rw [antisymMinor_weightedJacobian, hI_eq, ← prod_perm_split_sqrt gInv p, htail_sq]
      have hU₁ : (∏ t : Fin k, Real.sqrt (gInv (p (gH t)))) ≠ 0 :=
        (Finset.prod_pos fun t _ ↦ Real.sqrt_pos.mpr (hg _)).ne'
      have hU₂ : (∏ m : Fin k, Real.sqrt (gInv (p (gM m)))) ≠ 0 :=
        (Finset.prod_pos fun m _ ↦ Real.sqrt_pos.mpr (hg _)).ne'
      field_simp [hU₁, hU₂]
    · simp
  rw [hsum]

private lemma antisymMinor_eq_zero_of_not_inj_row {k m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {A : Fin k → Fin m} {I : Fin k → Fin n}
    (hA : ¬ Function.Injective A) : antisymMinor k m n J A I = 0 := by
  obtain ⟨_, _, heq, hne⟩ := Function.not_injective_iff.mp hA
  exact Matrix.det_zero_of_row_eq hne (funext fun q ↦ by simp [heq])

private lemma antisymMinor_eq_zero_of_not_inj_col {k m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {A : Fin k → Fin m} {I : Fin k → Fin n}
    (hI : ¬ Function.Injective I) : antisymMinor k m n J A I = 0 := by
  obtain ⟨_, _, heq, hne⟩ := Function.not_injective_iff.mp hI
  exact Matrix.det_zero_of_column_eq hne fun p ↦ by simp [heq]

private lemma prod_ite_eq_zero_of_ne {k : ℕ} {α : Type*} [DecidableEq α] {f g : Fin k → α}
    (h : ∃ t₀, f t₀ ≠ g t₀) : (∏ t : Fin k, if f t = g t then (1 : ℝ) else 0) = 0 := by
  obtain ⟨t₀, ht₀⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right_iff.mpr fun he ↦ (ht₀ he).elim)

private def blockCols {k : ℕ} (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ)
    (φ : Fin (2 * k + 1) → ℝ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.of fun a j ↦
    if hj : j.val < k then X a ⟨j.val, hj⟩
    else if hj2 : j.val < 2 * k then C a ⟨j.val - k, by omega⟩
    else φ a

private def augBlock {k : ℕ} (A : Fin k → Fin (2 * k + 1))
    (C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ) (φ : Fin (2 * k + 1) → ℝ) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  blockCols (Matrix.of fun a t ↦ if a = A t then 1 else 0) C φ

private lemma blockCols_mul_left {k : ℕ} (Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ)
    (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ) (φ : Fin (2 * k + 1) → ℝ) :
    Q * blockCols X C φ = blockCols (Q * X) (Q * C) (Q *ᵥ φ) := by
  ext a j; simp only [Matrix.mul_apply, blockCols, Matrix.of_apply, Matrix.mulVec, dotProduct]
  split_ifs <;> rfl

private lemma blockCols_fH {k : ℕ} (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ)
    (φ : Fin (2 * k + 1) → ℝ) (a : Fin (2 * k + 1)) (t : Fin k) :
    blockCols X C φ a (fH t) = X a t := by simp [blockCols, fH, t.isLt]

private lemma blockCols_fM {k : ℕ} (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ)
    (φ : Fin (2 * k + 1) → ℝ) (a : Fin (2 * k + 1)) (m : Fin k) :
    blockCols X C φ a (fM m) = C a m := by
  simp only [blockCols, Matrix.of_apply, fM, Fin.val_castLE, Fin.val_natAdd,
    show ¬ k + m.val < k by omega, show k + m.val < 2 * k by omega, ↓reduceDIte]
  exact congrArg (C a) (Fin.ext (by simp))

private lemma blockCols_last {k : ℕ} (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ)
    (φ : Fin (2 * k + 1) → ℝ) (a : Fin (2 * k + 1)) :
    blockCols X C φ a (Fin.last (2 * k)) = φ a := by
  simp [blockCols, show ¬ (2 * k < k) by omega]

private lemma sign_sq_one {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
  exact_mod_cast (by rw [← sq, ← Units.val_pow_eq_pow_val, Int.units_sq]; rfl :
    (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1)

private def finMidEmbed (k : ℕ) : Fin k ≃ {j : Fin (2 * k + 1) // k ≤ j.val ∧ j.val < 2 * k} :=
  ⟨fun m ↦ ⟨fM m, by simp [fM], by simp [fM]; omega⟩,
   fun j ↦ ⟨j.1.val - k, by have := j.2.2; omega⟩,
   fun m ↦ Fin.ext (by simp [fM]),
   fun j ↦ Subtype.ext (Fin.ext (by have := j.2.1; dsimp [fM]; omega))⟩

private def finHeadEmbed (k : ℕ) : Fin k ≃ {j : Fin (2 * k + 1) // j.val < k} :=
  ⟨fun t ↦ ⟨fH t, by simp [fH]⟩, fun j ↦ ⟨j.1.val, j.2⟩,
   fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩

private def finTailEmbed (k : ℕ) : Fin k ≃ {j : Fin (2 * k) // k ≤ j.val} :=
  ⟨fun m ↦ ⟨gM m, by simp [gM]⟩, fun j ↦ ⟨j.1.val - k, by have := j.1.isLt; omega⟩,
   fun m ↦ Fin.ext (by simp [gM]),
   fun j ↦ Subtype.ext (Fin.ext (by have := j.2; dsimp [gM]; omega))⟩

private lemma fin_split_2k1 {k : ℕ} (j : Fin (2 * k + 1)) :
    (∃ t : Fin k, j = fH t) ∨ (∃ m : Fin k, j = fM m) ∨ j = Fin.last (2 * k) := by
  have hj := j.isLt; by_cases h1 : j.val < k
  · exact Or.inl ⟨⟨j.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : j.val < 2 * k
    · exact Or.inr (Or.inl ⟨⟨j.val - k, by omega⟩, Fin.ext (by dsimp [fM]; omega)⟩)
    · exact Or.inr (Or.inr (Fin.ext (by simp only [Fin.val_last]; omega)))

private lemma prod_split_2k1 {k : ℕ} (F : Fin (2 * k + 1) → ℝ) :
    (∏ j : Fin (2 * k + 1), F j) =
      (∏ t : Fin k, F (fH t)) * (∏ m : Fin k, F (fM m)) * F (Fin.last (2 * k)) := by
  let e : Fin ((k + k) + 1) ≃ Fin (2 * k + 1) := (Fin.castOrderIso (by omega)).toEquiv
  rw [← Equiv.prod_comp e F, Fin.prod_univ_castSucc, Fin.prod_univ_add,
    show e (Fin.last (k + k)) = Fin.last (2 * k) from Fin.ext (by simp [e])]; rfl

private lemma prod_blockCols_eq {k : ℕ} (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ)
    (φ : Fin (2 * k + 1) → ℝ) (q : Equiv.Perm (Fin (2 * k + 1))) :
    (∏ j : Fin (2 * k + 1), blockCols X C φ (q j) j) =
      (∏ t : Fin k, X (q (fH t)) t) * (∏ m : Fin k, C (q (fM m)) m) *
        φ (q (Fin.last (2 * k))) := by
  rw [prod_split_2k1 (fun j ↦ blockCols X C φ (q j) j), blockCols_last]
  simp_rw [blockCols_fH, blockCols_fM]

private lemma sum_q_eq_factorial_mul_det_augBlock {k : ℕ} (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) (A : Fin k → Fin (2 * k + 1))
    (B : Fin k → Fin (2 * k)) :
    (∑ q : Equiv.Perm (Fin (2 * k + 1)),
        if ∀ t : Fin k, q (fH t) = A t then
          (Equiv.Perm.sign q : ℝ) *
            antisymMinor k (2 * k + 1) (2 * k) J (fun m ↦ q (fM m)) B *
            φ (q (Fin.last (2 * k))) else 0) =
      (Nat.factorial k : ℝ) * (augBlock A (J.submatrix id B) φ).det := by
  classical
  have hreidx : ∀ π : Equiv.Perm (Fin k), (augBlock A (J.submatrix id B) φ).det =
      ∑ q : Equiv.Perm (Fin (2 * k + 1)),
        ((Equiv.Perm.sign q : ℝ) * (Equiv.Perm.sign π : ℝ) *
          (∏ t : Fin k, if q (fH t) = A t then (1 : ℝ) else 0) *
          (∏ m : Fin k, J (q (fM (π m))) (B m)) * φ (q (Fin.last (2 * k)))) := fun π ↦ by
    let π_ext := π.extendDomain (finMidEmbed k)
    let eQ : Equiv.Perm (Fin (2 * k + 1)) ≃ Equiv.Perm (Fin (2 * k + 1)) :=
      ⟨(· * π_ext), (· * π_ext⁻¹), fun _ ↦ by simp, fun _ ↦ by simp⟩
    rw [Matrix.det_apply]; refine (Fintype.sum_equiv eQ _ _ fun q ↦ ?_).symm
    have h1 : ∀ t, (q * π.extendDomain (finMidEmbed k)) (fH t) = q (fH t) := fun t ↦
      congrArg q (Equiv.Perm.extendDomain_apply_not_subtype π (finMidEmbed k) (by simp [fH]))
    have h2 : ∀ m, (q * π.extendDomain (finMidEmbed k)) (fM m) = q (fM (π m)) := fun m ↦ by
      change q (π_ext (finMidEmbed k m).1) = _; rw [Equiv.Perm.extendDomain_apply_image]; rfl
    have h3 : (q * π.extendDomain (finMidEmbed k)) (Fin.last (2 * k)) = q (Fin.last (2 * k)) :=
      congrArg q (Equiv.Perm.extendDomain_apply_not_subtype π (finMidEmbed k) (by simp))
    simp only [Units.smul_def, zsmul_eq_mul, eQ, Equiv.coe_fn_mk, Equiv.Perm.sign_mul, π_ext,
      Equiv.Perm.sign_extendDomain, Units.val_mul, Int.cast_mul, augBlock, prod_blockCols_eq,
      h1, h2, h3, Matrix.of_apply, Matrix.submatrix_apply, id_eq]; ring
  rw [show (Nat.factorial k : ℝ) * (augBlock A (J.submatrix id B) φ).det =
      ∑ π : Equiv.Perm (Fin k), (augBlock A (J.submatrix id B) φ).det by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul],
    Finset.sum_congr rfl fun π _ ↦ hreidx π, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hA : ∀ t : Fin k, q (fH t) = A t
  · have hp1 : (∏ t : Fin k, if q (fH t) = A t then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun t _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hA t)).elim
    rw [ite_eq_left_iff.mpr fun h ↦ (h hA).elim, antisymMinor_apply, Matrix.det_apply]
    simp only [hp1, mul_one, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hA h).elim,
      Finset.sum_eq_zero fun _ _ ↦ by rw [prod_ite_eq_zero_of_ne (not_forall.mp hA)]; ring]

private lemma sum_p_augBlock_eq {k : ℕ} (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) (A : Fin k → Fin (2 * k + 1))
    (I : Fin k → Fin (2 * k)) (p₀ : Equiv.Perm (Fin (2 * k)))
    (hp₀ : ∀ t : Fin k, p₀ (gH t) = I t) :
    (∑ p : Equiv.Perm (Fin (2 * k)),
        if ∀ t : Fin k, p (gH t) = I t then
          (Equiv.Perm.sign p : ℝ) * (augBlock A (J.submatrix id fun m ↦ p (gM m)) φ).det
        else 0) =
      (Nat.factorial k : ℝ) * (Equiv.Perm.sign p₀ : ℝ) *
        (augBlock A (J.submatrix id fun m ↦ p₀ (gM m)) φ).det := by
  classical
  have hsub : ∀ {p : Equiv.Perm (Fin (2 * k))}, (∀ t : Fin k, p (gH t) = I t) →
      ∀ x : Fin (2 * k), k ≤ ((p₀⁻¹ * p) x).val ↔ k ≤ x.val := fun {p} hp x ↦ by
    constructor <;> intro hkx <;> by_contra hx
    · have : (p₀⁻¹ * p) x = x := by
        rw [Equiv.Perm.mul_apply, (Fin.ext rfl : x = gH ⟨x.val, by omega⟩), hp _, ← hp₀ _,
          ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      rw [this] at hkx; omega
    · set y := (p₀⁻¹ * p) x
      have hy1 : p₀ y = I ⟨y.val, by omega⟩ := by
        conv_lhs => rw [(Fin.ext rfl : y = gH ⟨y.val, by omega⟩)]
        exact hp₀ _
      have hy2 : p y = I ⟨y.val, by omega⟩ := by
        conv_lhs => rw [(Fin.ext rfl : y = gH ⟨y.val, by omega⟩)]
        exact hp _
      have hxy : x = y := p.injective ((by simp [y] : p x = p₀ y).trans (hy1.trans hy2.symm))
      rw [← hxy] at hx; omega
  let tailEquiv : Equiv.Perm (Fin k) ≃
      {p : Equiv.Perm (Fin (2 * k)) // ∀ t : Fin k, p (gH t) = I t} :=
    { toFun := fun π ↦ ⟨p₀ * π.extendDomain (finTailEmbed k), fun t ↦ by
        rw [Equiv.Perm.mul_apply,
          Equiv.Perm.extendDomain_apply_not_subtype π (finTailEmbed k) (by simp [gH]), hp₀ t]⟩
      invFun := fun ⟨p, hp⟩ ↦
        Equiv.permCongr (finTailEmbed k).symm ((p₀⁻¹ * p).subtypePerm (hsub hp))
      left_inv := fun π ↦ Equiv.ext fun m ↦ by
        apply (finTailEmbed k).injective; apply Subtype.ext
        simp [Equiv.Perm.extendDomain_apply_image]
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by
        by_cases hx : k ≤ x.val
        · have hext : (Equiv.permCongr (finTailEmbed k).symm ((p₀⁻¹ * p).subtypePerm
              (hsub hp))).extendDomain (finTailEmbed k) x = (p₀⁻¹ * p) x := by
            rw [Equiv.Perm.extendDomain_apply_subtype _ (finTailEmbed k) hx]
            simp [Equiv.permCongr_apply]
          change p₀ _ = p x; rw [hext, ← Equiv.Perm.mul_apply, mul_inv_cancel_left]
        · change p₀ _ = p x
          rw [Equiv.Perm.extendDomain_apply_not_subtype _ (finTailEmbed k) hx,
            (Fin.ext rfl : x = gH ⟨x.val, by omega⟩), hp₀, hp]) }
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter _)
    (p := fun p : Equiv.Perm (Fin (2 * k)) ↦ ∀ t : Fin k, p (gH t) = I t) (fun _ ↦ by simp),
    ← tailEquiv.sum_comp]
  have hconst : ∀ π : Equiv.Perm (Fin k),
      (Equiv.Perm.sign (tailEquiv π).1 : ℝ) *
        (augBlock A (J.submatrix id fun m ↦ (tailEquiv π).1 (gM m)) φ).det =
      (Equiv.Perm.sign p₀ : ℝ) *
        (augBlock A (J.submatrix id fun m ↦ p₀ (gM m)) φ).det := fun π ↦ by
    have htail : ∀ m : Fin k, (tailEquiv π).1 (gM m) = p₀ (gM (π m)) := fun m ↦ by
      change (p₀ * π.extendDomain (finTailEmbed k)) (finTailEmbed k m).1 = _
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_image]; rfl
    let π_mid := π.extendDomain (finMidEmbed k)
    have hmat : augBlock A (J.submatrix id fun m ↦ (tailEquiv π).1 (gM m)) φ =
        (augBlock A (J.submatrix id fun m ↦ p₀ (gM m)) φ).submatrix id π_mid := by
      ext a j; rcases fin_split_2k1 j with ⟨t, rfl⟩ | ⟨m, rfl⟩ | rfl
      · have h1 : π_mid (fH t) = fH t :=
          Equiv.Perm.extendDomain_apply_not_subtype π (finMidEmbed k) (by simp [fH])
        simp [augBlock, h1, blockCols_fH]
      · have h2 : π_mid (fM m) = fM (π m) := by
          change π.extendDomain (finMidEmbed k) (finMidEmbed k m).1 = _
          rw [Equiv.Perm.extendDomain_apply_image]; rfl
        simp [augBlock, h2, blockCols_fM, htail]
      · have h3 : π_mid (Fin.last (2 * k)) = Fin.last (2 * k) :=
          Equiv.Perm.extendDomain_apply_not_subtype π (finMidEmbed k) (by simp)
        simp [augBlock, h3, blockCols_last]
    rw [hmat, Matrix.det_permute', show (Equiv.Perm.sign (tailEquiv π).1 : ℝ) =
        (Equiv.Perm.sign p₀ : ℝ) * (Equiv.Perm.sign π : ℝ) by
      change (Equiv.Perm.sign (p₀ * π.extendDomain (finTailEmbed k)) : ℝ) = _
      simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain]]
    simp only [π_mid, Equiv.Perm.sign_extendDomain, mul_assoc]
    rw [← mul_assoc ((Equiv.Perm.sign π : ℤ) : ℝ), sign_sq_one π, one_mul]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

private def permOfInjective {k : ℕ} (I : Fin k → Fin (2 * k)) (hI : Function.Injective I) :
    Equiv.Perm (Fin (2 * k)) :=
  let S : Finset (Fin (2 * k)) := Finset.univ.image I
  have hCcard : (Finset.univ \ S : Finset (Fin (2 * k))).card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_image_of_injective Finset.univ hI]
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  let eC := Matrix.finEquivOfCard (Finset.univ \ S) hCcard
  let f (x : Fin (2 * k)) : Fin (2 * k) :=
    if hx : x.val < k then I ⟨x.val, hx⟩ else (eC ⟨x.val - k, by omega⟩).1
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun a b hab ↦ by
    by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
      simp only [f, ha, hb, ↓reduceDIte] at hab
    · exact Fin.ext (by simpa using congrArg Fin.val (hI hab))
    · exact ((Finset.mem_sdiff.mp (eC _).2).2
        (hab ▸ Finset.mem_image_of_mem I (Finset.mem_univ _))).elim
    · exact ((Finset.mem_sdiff.mp (eC _).2).2
        (hab.symm ▸ Finset.mem_image_of_mem I (Finset.mem_univ _))).elim
    · have he := eC.injective (Subtype.ext hab)
      exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega), rfl⟩)

private lemma permOfInjective_head {k : ℕ} (I : Fin k → Fin (2 * k)) (hI : Function.Injective I)
    (t : Fin k) : permOfInjective I hI (gH t) = I t := by simp [permOfInjective, gH, t.isLt]

private lemma permOfInjective_tail_mem {k : ℕ} (I : Fin k → Fin (2 * k))
    (hI : Function.Injective I) (m : Fin k) :
    permOfInjective I hI (gM m) ∈ Finset.univ \ Finset.univ.image I := by
  simp only [permOfInjective, gM, Equiv.ofBijective_apply, Fin.val_cast, Fin.val_natAdd,
    show ¬ k + m.val < k by omega, ↓reduceDIte]
  exact (Matrix.finEquivOfCard _ _ _).2

private lemma isSecondSubmodelSelfDualTensor_one_metric_reduced {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    (A : Fin k → Fin (2 * k + 1)) (I : Fin k → Fin (2 * k))
    (p₀ : Equiv.Perm (Fin (2 * k))) (hp₀ : ∀ t : Fin k, p₀ (gH t) = I t) :
    σ * (((Nat.factorial k : ℝ) ^ 2)⁻¹) *
        ∑ p : Equiv.Perm (Fin (2 * k)), ∑ q : Equiv.Perm (Fin (2 * k + 1)),
          (if (∀ t : Fin k, p (gH t) = I t) ∧ (∀ t : Fin k, q (fH t) = A t) then
            (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
              antisymMinor k (2 * k + 1) (2 * k) J (fun m ↦ q (fM m)) (fun m ↦ p (gM m)) *
              φ (q (Fin.last (2 * k))) else 0) =
      σ * (Equiv.Perm.sign p₀ : ℝ) *
        (augBlock A (J.submatrix id fun m ↦ p₀ (gM m)) φ).det := by
  have hinner : ∀ p : Equiv.Perm (Fin (2 * k)),
      (∑ q : Equiv.Perm (Fin (2 * k + 1)),
        if (∀ t : Fin k, p (gH t) = I t) ∧ (∀ t : Fin k, q (fH t) = A t) then
          (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
            antisymMinor k (2 * k + 1) (2 * k) J (fun m ↦ q (fM m)) (fun m ↦ p (gM m)) *
            φ (q (Fin.last (2 * k))) else 0) =
      (Nat.factorial k : ℝ) * (if ∀ t : Fin k, p (gH t) = I t then
        (Equiv.Perm.sign p : ℝ) * (augBlock A (J.submatrix id fun m ↦ p (gM m)) φ).det
      else 0) := fun p ↦ by
    by_cases hp : ∀ t : Fin k, p (gH t) = I t
    · simp only [eq_true hp, true_and, ↓reduceIte]
      rw [mul_left_comm (Nat.factorial k : ℝ),
        ← sum_q_eq_factorial_mul_det_augBlock φ J A (fun m ↦ p (gM m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · simp only [eq_false hp, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  simp_rw [hinner, ← Finset.mul_sum, sum_p_augBlock_eq φ J A I p₀ hp₀]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma sum_det_submatrix_mul_augBlock {k : ℕ}
    (X C : Matrix (Fin (2 * k + 1)) (Fin k) ℝ) (φ : Fin (2 * k + 1) → ℝ) :
    (∑ A : Fin k → Fin (2 * k + 1), (X.submatrix A id).det * (augBlock A C φ).det) =
      (Nat.factorial k : ℝ) * (blockCols X C φ).det := by
  classical
  have hdet : ∀ A : Fin k → Fin (2 * k + 1), (X.submatrix A id).det * (augBlock A C φ).det =
      ∑ q : Equiv.Perm (Fin (2 * k + 1)), ∑ π : Equiv.Perm (Fin k),
        (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign q : ℝ) *
          (∏ t : Fin k, if q (fH t) = A t then (1 : ℝ) else 0) *
          (∏ t : Fin k, X (A t) (π t)) * (∏ m : Fin k, C (q (fM m)) m) *
          φ (q (Fin.last (2 * k))) := fun A ↦ by
    have hX : (X.submatrix A id).det = ∑ π : Equiv.Perm (Fin k),
        (Equiv.Perm.sign π : ℝ) * ∏ t : Fin k, X (A t) (π t) := by
      rw [Matrix.det_apply]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun π ↦ ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul,
        Matrix.submatrix_apply, id_eq]
      exact congrArg _ (Fintype.prod_equiv π _ _ fun _ ↦ by simp)
    rw [hX, Matrix.det_apply (augBlock A C φ), Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [augBlock, prod_blockCols_eq]; simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    ring
  simp_rw [hdet]; rw [Finset.sum_comm]
  have hq : ∀ q : Equiv.Perm (Fin (2 * k + 1)),
      (∑ A : Fin k → Fin (2 * k + 1), ∑ π : Equiv.Perm (Fin k),
        (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign q : ℝ) *
          (∏ t : Fin k, if q (fH t) = A t then (1 : ℝ) else 0) *
          (∏ t : Fin k, X (A t) (π t)) * (∏ m : Fin k, C (q (fM m)) m) *
          φ (q (Fin.last (2 * k)))) =
      ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign q : ℝ) *
        (∏ t : Fin k, X (q (fH t)) (π t)) * (∏ m : Fin k, C (q (fM m)) m) *
        φ (q (Fin.last (2 * k))) := fun q ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_eq_single (fun t ↦ q (fH t))]
    · simp
    · intro A _ hne
      have hne' : ∃ t₀, q (fH t₀) ≠ A t₀ := by
        by_contra hall; push Not at hall; exact hne (funext fun t ↦ (hall t).symm)
      rw [prod_ite_eq_zero_of_ne hne']; ring
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hq]; rw [Finset.sum_comm]
  have hrhs : ∀ π : Equiv.Perm (Fin k),
      (∑ q : Equiv.Perm (Fin (2 * k + 1)),
        (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign q : ℝ) *
          (∏ t : Fin k, X (q (fH t)) (π t)) * (∏ m : Fin k, C (q (fM m)) m) *
          φ (q (Fin.last (2 * k)))) = (blockCols X C φ).det := fun π ↦ by
    let π_hd := π.extendDomain (finHeadEmbed k)
    let eQ : Equiv.Perm (Fin (2 * k + 1)) ≃ Equiv.Perm (Fin (2 * k + 1)) :=
      ⟨(· * π_hd), (· * π_hd⁻¹), fun _ ↦ by simp, fun _ ↦ by simp⟩
    rw [Matrix.det_apply]; refine (Fintype.sum_equiv eQ _ _ fun q ↦ ?_).symm
    have h1 : ∀ t, (q * π.extendDomain (finHeadEmbed k)) (fH t) = q (fH (π t)) := fun t ↦ by
      change q (π_hd (finHeadEmbed k t).1) = _; rw [Equiv.Perm.extendDomain_apply_image]; rfl
    have h2 : ∀ m, (q * π.extendDomain (finHeadEmbed k)) (fM m) = q (fM m) := fun m ↦
      congrArg q (Equiv.Perm.extendDomain_apply_not_subtype π (finHeadEmbed k) (by simp [fM]))
    have h3 : (q * π.extendDomain (finHeadEmbed k)) (Fin.last (2 * k)) = q (Fin.last (2 * k)) :=
      congrArg q (Equiv.Perm.extendDomain_apply_not_subtype π (finHeadEmbed k) (by simp; omega))
    simp only [Units.smul_def, zsmul_eq_mul, eQ, Equiv.coe_fn_mk, Equiv.Perm.sign_mul, π_hd,
      Equiv.Perm.sign_extendDomain, Units.val_mul, Int.cast_mul, prod_blockCols_eq, h1, h2, h3]
    rw [Equiv.prod_comp π (fun t ↦ X (q (fH t)) t), ← mul_assoc (Equiv.Perm.sign π : ℝ),
      mul_comm (Equiv.Perm.sign π : ℝ) (Equiv.Perm.sign q : ℝ),
      mul_assoc (Equiv.Perm.sign q : ℝ), sign_sq_one π, mul_one]; ring
  simp_rw [hrhs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma cauchyBinet_ordered {k : ℕ} {m : Type*} [Fintype m]
    (P : Matrix (Fin k) m ℝ) (Q : Matrix m (Fin k) ℝ) :
    (∑ A : Fin k → m, (P.submatrix id A).det * (Q.submatrix A id).det) =
      (Nat.factorial k : ℝ) * (P * Q).det := by
  classical
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      (∑ A : Fin k → m, (∏ r : Fin k, P r (A (σ r))) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Q.submatrix A id).det)) = (P * Q).det := fun σ ↦ by
    rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix P Q]
    let e : (Fin k → m) ≃ (Fin k → m) :=
      ⟨(· ∘ σ.symm), (· ∘ σ), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
    refine (Fintype.sum_equiv e _ _ fun A ↦ ?_).symm
    have hdet : ((Q.submatrix (A ∘ σ.symm) id)).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Q.submatrix A id).det := by
      change (Q.submatrix A id |>.submatrix σ.symm id).det = _
      rw [Matrix.det_permute, Equiv.Perm.sign_symm]
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply] at hdet ⊢
    rw [hdet, ← mul_assoc ((Equiv.Perm.sign σ : ℤ) : ℝ), sign_sq_one σ, one_mul]
  rw [← show (∑ σ : Equiv.Perm (Fin k), ∑ A : Fin k → m, (∏ r : Fin k, P r (A (σ r))) *
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Q.submatrix A id).det)) =
      (Nat.factorial k : ℝ) * (P * Q).det by
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp_rw [show ∀ σ : Equiv.Perm (Fin k), (∏ r : Fin k, P r (A (σ r))) *
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Q.submatrix A id).det) =
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, P r (A (σ r))) * (Q.submatrix A id).det
    from fun _ ↦ by ring, ← Finset.sum_mul]
  congr 1; rw [Matrix.det_apply (P.submatrix id A)]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
  exact congrArg _ (Fintype.prod_equiv σ _ _ fun _ ↦ by simp)


/-! ### 3. Diagonal Frame Reduction to Eigenvalue Self-Duality (eq. (273) → (277)) -/

private def finCastSuccEmbed (k : ℕ) :
    Fin (2 * k) ≃ {i : Fin (2 * k + 1) // i ≠ Fin.last (2 * k)} :=
  ⟨fun i ↦ ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩, fun i ↦ Fin.castPred i.1 i.2,
   fun _ ↦ by simp, fun _ ↦ Subtype.ext (by simp)⟩

private def permShift {k : ℕ} (p₀ : Equiv.Perm (Fin (2 * k))) :
    Equiv.Perm (Fin (2 * k + 1)) :=
  finRotate (2 * k + 1) * p₀.extendDomain (finCastSuccEmbed k)

private lemma permShift_castSucc {k : ℕ} (p₀ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k)) :
    permShift p₀ i.castSucc = (p₀ i).succ := by
  change finRotate (2 * k + 1)
    (p₀.extendDomain (finCastSuccEmbed k) (finCastSuccEmbed k i).1) = _
  rw [Equiv.Perm.extendDomain_apply_image]
  change finRotate (2 * k + 1) (p₀ i).castSucc = (p₀ i).succ; exact Fin.ext (by simp)

private lemma permShift_last {k : ℕ} (p₀ : Equiv.Perm (Fin (2 * k))) :
    permShift p₀ (Fin.last (2 * k)) = 0 := by
  change finRotate (2 * k + 1) (p₀.extendDomain (finCastSuccEmbed k) (Fin.last (2 * k))) = 0
  rw [Equiv.Perm.extendDomain_apply_not_subtype p₀ (finCastSuccEmbed k) (by simp), finRotate_last]

private lemma sign_permShift {k : ℕ} (p₀ : Equiv.Perm (Fin (2 * k))) :
    (Equiv.Perm.sign (permShift p₀) : ℝ) = (Equiv.Perm.sign p₀ : ℝ) := by
  have hrot : ((Equiv.Perm.sign (finRotate (2 * k + 1)) : ℤ) : ℝ) = 1 := by
    rw [_root_.sign_finRotate, Nat.add_sub_cancel, pow_mul]; norm_num
  rw [permShift, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain, Units.val_mul,
    Int.cast_mul, hrot, one_mul]

private lemma one_metric_rhs_eq_zero {k : ℕ} (σ : ℝ) (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) (A : Fin k → Fin (2 * k + 1))
    (I : Fin k → Fin (2 * k))
    (h_empty : ∀ (p : Equiv.Perm (Fin (2 * k))) (q : Equiv.Perm (Fin (2 * k + 1))),
      ¬ ((∀ t : Fin k, p (gH t) = I t) ∧ (∀ t : Fin k, q (fH t) = A t))) :
    σ * (((Nat.factorial k : ℝ) ^ 2)⁻¹) *
        ∑ p : Equiv.Perm (Fin (2 * k)), ∑ q : Equiv.Perm (Fin (2 * k + 1)),
          (if (∀ t : Fin k, p (gH t) = I t) ∧ (∀ t : Fin k, q (fH t) = A t) then
            (Equiv.Perm.sign p : ℝ) * (Equiv.Perm.sign q : ℝ) *
              antisymMinor k (2 * k + 1) (2 * k) J (fun m ↦ q (fM m)) (fun m ↦ p (gM m)) *
              φ (q (Fin.last (2 * k))) else 0) = 0 := by
  rw [Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
    ite_eq_right_iff.mpr fun h ↦ (h_empty p q h).elim, mul_zero]

private lemma inj_of_perm_eq {k m : ℕ} {f g : Fin k → Fin m}
    (p : Equiv.Perm (Fin m)) (hp : ∀ t, p (g t) = f t) (hg : Function.Injective g) :
    Function.Injective f := fun t₁ t₂ h ↦
  hg (p.injective ((hp t₁).trans (h.trans (hp t₂).symm)))

private lemma fH_inj (k : ℕ) : Function.Injective (fH (k := k)) :=
  fun _ _ h ↦ Fin.ext (by simpa [fH] using congrArg Fin.val h)

private lemma gH_inj (k : ℕ) : Function.Injective (gH (k := k)) :=
  fun _ _ h ↦ Fin.ext (by simpa [gH] using congrArg Fin.val h)

private lemma det_augBlock_diagonal_aux {k : ℕ} (lam : Fin (2 * k) → ℝ)
    {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    (hJ0 : ∀ i, J 0 i = 0) (hJdiag : ∀ a i, J a.succ i = if a = i then lam i else 0)
    (I : Fin k → Fin (2 * k)) (p₀ : Equiv.Perm (Fin (2 * k)))
    (hp₀_h : ∀ t : Fin k, p₀ (gH t) = I t) (τ : Equiv.Perm (Fin k)) :
    (augBlock (fun t ↦ (I (τ t)).succ) (J.submatrix id fun m ↦ p₀ (gM m))
        (Pi.single 0 1)).det =
      (Equiv.Perm.sign p₀ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ∏ m : Fin k, lam (p₀ (gM m)) := by
  let B : Fin k → Fin (2 * k) := fun m ↦ p₀ (gM m)
  let M := augBlock (fun t ↦ (I (τ t)).succ) (J.submatrix id B) (Pi.single 0 1)
  let rPerm : Equiv.Perm (Fin (2 * k + 1)) := permShift p₀ * τ.extendDomain (finHeadEmbed k)
  have hr_head : ∀ t : Fin k, rPerm (fH t) = (I (τ t)).succ := fun t ↦ by
    change permShift p₀ (τ.extendDomain (finHeadEmbed k) (finHeadEmbed k t).1) = _
    rw [Equiv.Perm.extendDomain_apply_image,
      (Fin.ext rfl : (finHeadEmbed k (τ t)).1 = (gH (τ t)).castSucc), permShift_castSucc, hp₀_h]
  have hr_mid : ∀ m : Fin k, rPerm (fM m) = (B m).succ := fun m ↦ by
    change permShift p₀ (τ.extendDomain (finHeadEmbed k) (fM m)) = _
    rw [Equiv.Perm.extendDomain_apply_not_subtype τ (finHeadEmbed k) (by simp [fM]),
      (Fin.ext rfl : fM m = (gM m).castSucc), permShift_castSucc]
  have hr_last : rPerm (Fin.last (2 * k)) = 0 := by
    change permShift p₀ (τ.extendDomain (finHeadEmbed k) (Fin.last (2 * k))) = 0
    rw [Equiv.Perm.extendDomain_apply_not_subtype τ (finHeadEmbed k) (by simp; omega)]
    exact permShift_last p₀
  let d : Fin (2 * k + 1) → ℝ := fun j ↦
    if h : k ≤ j.val ∧ j.val < 2 * k then lam (B ⟨j.val - k, by omega⟩) else 1
  have hd_head : ∀ t : Fin k, d (fH t) = 1 := fun t ↦ by
    dsimp only [d]; simp [fH, show ¬ k ≤ t.val by have := t.isLt; omega]
  have hd_mid : ∀ m : Fin k, d (fM m) = lam (B m) := fun m ↦ by
    have hm1 : k ≤ (fM m).val ∧ (fM m).val < 2 * k := by simp [fM]; omega
    simp only [d, hm1]; exact congrArg (lam ∘ B) (Fin.ext (by simp [fM]))
  have hd_last : d (Fin.last (2 * k)) = 1 := by dsimp only [d]; simp
  have hsub : M.submatrix rPerm id = Matrix.diagonal d := by
    ext a b; rw [Matrix.submatrix_apply, id_eq]; dsimp only [M]; rw [augBlock]
    rcases fin_split_2k1 b with ⟨t, rfl⟩ | ⟨m, rfl⟩ | rfl
    · rw [blockCols_fH, Matrix.of_apply]; by_cases hab : a = fH t
      · subst hab; rw [Matrix.diagonal_apply_eq, hd_head, hr_head]; simp
      · have hne : rPerm a ≠ (I (τ t)).succ :=
          fun h ↦ hab (rPerm.injective (h.trans (hr_head t).symm))
        rw [Matrix.diagonal_apply_ne _ hab]; simp [hne]
    · rw [blockCols_fM, Matrix.submatrix_apply, id_eq]; by_cases hab : a = fM m
      · subst hab; rw [Matrix.diagonal_apply_eq, hd_mid, hr_mid, hJdiag]; simp
      · have hne : rPerm a ≠ (B m).succ := fun h ↦ hab (rPerm.injective (h.trans (hr_mid m).symm))
        rw [Matrix.diagonal_apply_ne _ hab]
        rcases Fin.eq_zero_or_eq_succ (rPerm a) with h0 | ⟨x, hx⟩
        · rw [h0, hJ0]
        · rw [hx, hJdiag]; exact ite_eq_right_iff.mpr fun h ↦ (hne (by rw [hx, h])).elim
    · rw [blockCols_last]; by_cases hab : a = Fin.last (2 * k)
      · subst hab; rw [Matrix.diagonal_apply_eq, hd_last, hr_last, Pi.single_eq_same]
      · have hne : rPerm a ≠ 0 := fun h ↦ hab (rPerm.injective (h.trans hr_last.symm))
        rw [Matrix.diagonal_apply_ne _ hab, Pi.single_eq_of_ne hne]
  have hmul : M.det = (Equiv.Perm.sign rPerm : ℝ) * (M.submatrix rPerm id).det := by
    rw [Matrix.det_permute, ← mul_assoc, sign_sq_one rPerm, one_mul]
  rw [hmul, hsub, Matrix.det_diagonal, prod_split_2k1 d, hd_last,
    Finset.prod_congr rfl (fun t _ ↦ hd_head t), Finset.prod_congr rfl (fun m _ ↦ hd_mid m),
    Finset.prod_const_one, one_mul, mul_one]
  simp only [rPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain, Units.val_mul,
    Int.cast_mul, sign_permShift]; rfl

private lemma det_augBlock_diagonal {k : ℕ} (lam : Fin (2 * k) → ℝ)
    {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    (hJ0 : ∀ i, J 0 i = 0) (hJdiag : ∀ a i, J a.succ i = if a = i then lam i else 0)
    (I : Fin k → Fin (2 * k)) (hI : Function.Injective I) (τ : Equiv.Perm (Fin k)) :
    (augBlock (fun t ↦ (I (τ t)).succ) (J.submatrix id fun m ↦ permOfInjective I hI (gM m))
        (Pi.single 0 1)).det =
      (Equiv.Perm.sign (permOfInjective I hI) : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ∏ j ∈ Finset.univ \ Finset.univ.image I, lam j := by
  let p₀ := permOfInjective I hI
  rw [det_augBlock_diagonal_aux lam hJ0 hJdiag I p₀ (permOfInjective_head I hI) τ]
  have hB_inj : Function.Injective (fun m : Fin k ↦ p₀ (gM m)) := fun m₁ m₂ hm ↦
    Fin.ext (by simpa [gM] using congrArg Fin.val (p₀.injective hm))
  have himg : Finset.univ.image (fun m : Fin k ↦ p₀ (gM m)) =
      Finset.univ \ Finset.univ.image I :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact permOfInjective_tail_mem I hI m)
      (by
        rw [Finset.card_image_of_injective Finset.univ hB_inj,
          Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injective Finset.univ hI]
        simp only [Finset.card_univ, Fintype.card_fin]; omega)
  rw [← himg, Finset.prod_image fun _ _ _ _ h ↦ hB_inj h]

/-- **Diagonal frame equivalence with eq. (277)** (`\eqref{self-dualSubmodel2Eig}`):
for a target-normal field `φ = Pi.single 0 1` and diagonal Jacobian `J` (`J 0 i = 0`,
`J a.succ i = if a = i then lam i else 0`) with unit metric `gInv = fun _ ↦ 1`,
`IsSecondSubmodelSelfDualTensor k σ (Pi.single 0 1) J (fun _ ↦ 1)` holds if and only if
every `k`-subset `S ⊆ Fin (2 * k)` satisfies `∏_{i ∈ S} lam i - σ * ∏_{j ∉ S} lam j = 0`. -/
theorem isSecondSubmodelSelfDualTensor_diagonal_iff (k : ℕ) (σ : ℝ) (lam : Fin (2 * k) → ℝ)
    {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ} (hJ0 : ∀ i, J 0 i = 0)
    (hJdiag : ∀ a i, J a.succ i = if a = i then lam i else 0) :
    IsSecondSubmodelSelfDualTensor k σ (Pi.single 0 1) J (fun _ ↦ 1) ↔
      ∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        (∏ i ∈ S, lam i) - σ * (∏ j ∈ Finset.univ \ S, lam j) = 0 := by
  rw [isSecondSubmodelSelfDualTensor_one_metric_iff]
  constructor
  · intro hsd S hS
    let eS := Matrix.finEquivOfCard S (Finset.mem_powersetCard.mp hS).2
    let I : Fin k → Fin (2 * k) := fun t ↦ (eS t).1
    have hI : Function.Injective I := fun _ _ h ↦ eS.injective (Subtype.ext h)
    have hI_img : Finset.univ.image I = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, I]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eS t).2, fun hx ↦ ⟨eS.symm ⟨x, hx⟩, by simp⟩⟩
    have hcond := hsd (fun t ↦ (I t).succ) I
    rw [isSecondSubmodelSelfDualTensor_one_metric_reduced (fun t ↦ (I t).succ) I
      (permOfInjective I hI) (permOfInjective_head I hI)] at hcond
    have hlhs : antisymMinor k (2 * k + 1) (2 * k) J (fun t ↦ (I t).succ) I = ∏ i ∈ S, lam i := by
      have hsub : J.submatrix (fun t ↦ (I t).succ) I = Matrix.diagonal (fun t ↦ lam (I t)) := by
        ext p q; by_cases hpq : p = q <;> simp [hJdiag, hpq, hI.ne]
      rw [antisymMinor_apply, hsub, Matrix.det_diagonal, ← hI_img,
        Finset.prod_image fun _ _ _ _ h ↦ hI h]
    have haug := det_augBlock_diagonal lam hJ0 hJdiag I hI 1
    simp only [Equiv.Perm.coe_one, id_eq, map_one, Units.val_one, Int.cast_one, mul_one,
      hI_img] at haug
    rw [hlhs, haug, ← mul_assoc, mul_assoc σ, sign_sq_one (permOfInjective I hI), mul_one] at hcond
    linarith
  · intro hprod A I
    by_cases hI : Function.Injective I
    · by_cases hA : Function.Injective A
      · let p₀ := permOfInjective I hI
        rw [isSecondSubmodelSelfDualTensor_one_metric_reduced A I p₀ (permOfInjective_head I hI)]
        by_cases hA0 : ∃ t₀ : Fin k, A t₀ = 0
        · obtain ⟨t₀, ht₀⟩ := hA0
          have hlhs0 : antisymMinor k (2 * k + 1) (2 * k) J A I = 0 := by
            rw [antisymMinor_apply]
            exact Matrix.det_eq_zero_of_row_eq_zero t₀ fun q ↦ by simp [ht₀, hJ0]
          have hrhs0 : (augBlock A (J.submatrix id fun m ↦ p₀ (gM m))
              (Pi.single 0 1)).det = 0 := by
            refine Matrix.det_zero_of_column_eq (fun h ↦ by
              have := congrArg Fin.val h; simp [fH] at this; omega : fH t₀ ≠ Fin.last (2 * k))
              fun a ↦ ?_
            rw [augBlock, blockCols_fH, blockCols_last, Matrix.of_apply, ht₀, Pi.single_apply]
          rw [hlhs0, hrhs0, mul_zero]
        · push Not at hA0
          let A' : Fin k → Fin (2 * k) := fun t ↦ Fin.pred (A t) (hA0 t)
          have hA'_succ : ∀ t, A t = (A' t).succ := fun t ↦ (Fin.succ_pred (A t) (hA0 t)).symm
          have hA'_inj : Function.Injective A' :=
            fun t₁ t₂ h ↦ hA (by rw [hA'_succ t₁, hA'_succ t₂, h])
          let S_A : Finset (Fin (2 * k)) := Finset.univ.image A'
          let S_I : Finset (Fin (2 * k)) := Finset.univ.image I
          by_cases hS : S_A = S_I
          · have hmem : ∀ t : Fin k, ∃ s : Fin k, I s = A' t := fun t ↦ by
              have htA : A' t ∈ S_A := Finset.mem_image_of_mem A' (Finset.mem_univ t)
              rw [hS] at htA; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp htA; exact ⟨s, hs⟩
            let τ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun t ↦ Classical.choose (hmem t))
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ h ↦ hA'_inj (by
                dsimp only at h
                rw [← Classical.choose_spec (hmem t₁),
                  ← Classical.choose_spec (hmem t₂), h]), rfl⟩)
            have hA_eq : A = fun t ↦ (I (τ t)).succ := funext fun t ↦ by
              change A t = (I (Classical.choose (hmem t))).succ
              rw [hA'_succ t, Classical.choose_spec (hmem t)]
            rw [hA_eq]
            have hlhs : antisymMinor k (2 * k + 1) (2 * k) J (fun t ↦ (I (τ t)).succ) I =
                (Equiv.Perm.sign τ : ℝ) * ∏ i ∈ S_I, lam i := by
              have hsub : J.submatrix (fun t ↦ (I (τ t)).succ) I =
                  (Matrix.diagonal (fun t ↦ lam (I t))).submatrix τ id := by
                ext p q; by_cases hpq : τ p = q <;> simp [hJdiag, hpq, hI.ne]
              rw [antisymMinor_apply, hsub, Matrix.det_permute, Matrix.det_diagonal]
              exact congrArg _ (Finset.prod_image fun _ _ _ _ h ↦ hI h).symm
            have haug := det_augBlock_diagonal lam hJ0 hJdiag I hI τ
            have hprod_eq := sub_eq_zero.mp (hprod S_I (Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ S_I,
                by rw [Finset.card_image_of_injective Finset.univ hI]; simp⟩))
            dsimp only [p₀]
            rw [hlhs, haug, ← mul_assoc, mul_assoc σ,
              ← mul_assoc (Equiv.Perm.sign (permOfInjective I hI) : ℝ),
              sign_sq_one (permOfInjective I hI), one_mul,
              show Finset.univ.image I = S_I from rfl, hprod_eq]; ring
          · have hdiff : (S_I \ S_A).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
              exact hS (Finset.eq_of_subset_of_card_le hemp (by
                rw [Finset.card_image_of_injective Finset.univ hA'_inj,
                  Finset.card_image_of_injective Finset.univ hI])).symm
            obtain ⟨_, hy⟩ := hdiff; obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
            obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hyI
            have hlhs0 : antisymMinor k (2 * k + 1) (2 * k) J A I = 0 := by
              rw [antisymMinor_apply]; refine Matrix.det_eq_zero_of_column_eq_zero t₁ fun p ↦ ?_
              simp only [Matrix.submatrix_apply, hA'_succ p, hJdiag]
              exact ite_eq_right_iff.mpr fun h ↦
                (hyA (h ▸ Finset.mem_image_of_mem A' (Finset.mem_univ p))).elim
            have hrhs0 : (augBlock A (J.submatrix id fun m ↦ p₀ (gM m))
                (Pi.single 0 1)).det = 0 := by
              refine Matrix.det_eq_zero_of_row_eq_zero (I t₁).succ fun j ↦ ?_
              rcases fin_split_2k1 j with ⟨t, rfl⟩ | ⟨m, rfl⟩ | rfl
              · simp only [augBlock, blockCols_fH, Matrix.of_apply, hA'_succ t]
                exact ite_eq_right_iff.mpr fun h ↦
                  (hyA (Fin.succ_inj.mp h ▸ Finset.mem_image_of_mem A' (Finset.mem_univ t))).elim
              · simp only [augBlock, blockCols_fM, Matrix.submatrix_apply, id_eq, hJdiag]
                exact ite_eq_right_iff.mpr fun h ↦
                  ((Finset.mem_sdiff.mp (h ▸ permOfInjective_tail_mem I hI m)).2
                    (Finset.mem_image_of_mem I (Finset.mem_univ t₁))).elim
              · simp [augBlock, blockCols_last]
            rw [hlhs0, hrhs0, mul_zero]
      · rw [antisymMinor_eq_zero_of_not_inj_row J hA,
          one_metric_rhs_eq_zero σ (Pi.single 0 1) J A I fun _ q hq ↦
            hA (inj_of_perm_eq q hq.2 (fH_inj k))]
    · rw [antisymMinor_eq_zero_of_not_inj_col J hI,
        one_metric_rhs_eq_zero σ (Pi.single 0 1) J A I fun p _ hp ↦
          hI (inj_of_perm_eq p hp.1 (gH_inj k))]

/-! ### 4. Orthonormal Frame Transformation and Even Hedgehog Rigidity -/

private lemma isSecondSubmodelSelfDualTensor_orthogonal_mul_mp {k : ℕ} {σ : ℝ}
    {φ₀ : Fin (2 * k + 1) → ℝ} {J₀ : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ} (hQ : Qᵀ * Q = 1)
    (h : IsSecondSubmodelSelfDualTensor k σ (Q *ᵥ φ₀) (Q * J₀) (fun _ ↦ 1)) :
    IsSecondSubmodelSelfDualTensor k (Q.det * σ) φ₀ J₀ (fun _ ↦ 1) := by
  rw [isSecondSubmodelSelfDualTensor_one_metric_iff] at h ⊢; intro A I
  by_cases hI : Function.Injective I
  · let p₀ := permOfInjective I hI; let B : Fin k → Fin (2 * k) := fun m ↦ p₀ (gM m)
    rw [isSecondSubmodelSelfDualTensor_one_metric_reduced A I p₀ (permOfInjective_head I hI)]
    have hCB := cauchyBinet_ordered (Qᵀ.submatrix A id) ((Q * J₀).submatrix id I)
    have hPR : Qᵀ.submatrix A id * (Q * J₀).submatrix id I = J₀.submatrix A I := by
      ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      calc (∑ c, Qᵀ (A p) c * ∑ b, Q c b * J₀ b (I q))
          = ∑ b, (∑ c, Qᵀ (A p) c * Q c b) * J₀ b (I q) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ b, (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (A p) b * J₀ b (I q) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Matrix.mul_apply, hQ]
        _ = J₀ (A p) (I q) := by simp [Matrix.one_apply]
    rw [hPR] at hCB
    have hterm : ∀ C : Fin k → Fin (2 * k + 1),
        ((Qᵀ.submatrix A id).submatrix id C).det * (((Q * J₀).submatrix id I).submatrix C id).det =
          (σ * (Equiv.Perm.sign p₀ : ℝ)) * (((Q.submatrix id A).submatrix C id).det *
            (augBlock C (Q * (J₀.submatrix id B)) (Q *ᵥ φ₀)).det) := fun C ↦ by
      have hC := h C I
      rw [isSecondSubmodelSelfDualTensor_one_metric_reduced C I p₀ (permOfInjective_head I hI)]
        at hC
      have hJsub : (Q * J₀).submatrix id B = Q * (J₀.submatrix id B) := by
        ext a m; simp [Matrix.mul_apply]
      change antisymMinor k (2 * k + 1) (2 * k) (Q * J₀) C I = _ at hC
      rw [antisymMinor_apply, hJsub] at hC
      rw [show (Qᵀ.submatrix A id).submatrix id C = (Q.submatrix C A)ᵀ by ext; rfl,
        Matrix.det_transpose,
        show ((Q * J₀).submatrix id I).submatrix C id = (Q * J₀).submatrix C I from rfl, hC,
        show (Q.submatrix id A).submatrix C id = Q.submatrix C A from rfl]; ring
    have hsum_aug := sum_det_submatrix_mul_augBlock (Q.submatrix id A)
      (Q * (J₀.submatrix id B)) (Q *ᵥ φ₀)
    have hblk : blockCols (Q.submatrix id A) (Q * (J₀.submatrix id B)) (Q *ᵥ φ₀) =
        Q * augBlock A (J₀.submatrix id B) φ₀ := by
      rw [augBlock, blockCols_mul_left]; congr 1; ext a t; simp [Matrix.mul_apply]
    rw [hblk, Matrix.det_mul] at hsum_aug
    have htotal : (Nat.factorial k : ℝ) * antisymMinor k (2 * k + 1) (2 * k) J₀ A I =
        (Nat.factorial k : ℝ) * ((Q.det * σ) * (Equiv.Perm.sign p₀ : ℝ) *
          (augBlock A (J₀.submatrix id B) φ₀).det) := by
      change (Nat.factorial k : ℝ) * (J₀.submatrix A I).det = _
      rw [← hCB]; simp_rw [hterm]; rw [← Finset.mul_sum, hsum_aug]; ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) htotal
  · rw [antisymMinor_eq_zero_of_not_inj_col J₀ hI,
      one_metric_rhs_eq_zero (Q.det * σ) φ₀ J₀ A I fun p _ hp ↦
        hI (inj_of_perm_eq p hp.1 (gH_inj k))]

/-- Orthonormal frame covariance of `IsSecondSubmodelSelfDualTensor`: left-multiplying `(φ₀, J₀)`
by an orthogonal matrix `Q` (`Qᵀ * Q = 1`) twists the self-duality sign `σ` by `Q.det`. -/
theorem isSecondSubmodelSelfDualTensor_orthogonal_mul {k : ℕ} {σ : ℝ}
    {φ₀ : Fin (2 * k + 1) → ℝ} {J₀ : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ} (hQ : Qᵀ * Q = 1) :
    IsSecondSubmodelSelfDualTensor k σ (Q *ᵥ φ₀) (Q * J₀) (fun _ ↦ 1) ↔
      IsSecondSubmodelSelfDualTensor k (Q.det * σ) φ₀ J₀ (fun _ ↦ 1) := by
  refine ⟨isSecondSubmodelSelfDualTensor_orthogonal_mul_mp hQ, fun h ↦ ?_⟩
  have hQ' : (Qᵀ)ᵀ * Qᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ
  have hdet_sq : Q.det * Q.det = 1 := by
    calc Q.det * Q.det = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = 1 := by rw [hQ, Matrix.det_one]
  have hφ : Qᵀ *ᵥ (Q *ᵥ φ₀) = φ₀ := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hJ : Qᵀ * (Q * J₀) = J₀ := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hsig : Qᵀ.det * (Q.det * σ) = σ := by
    rw [Matrix.det_transpose, ← mul_assoc, hdet_sq, one_mul]
  have hres := isSecondSubmodelSelfDualTensor_orthogonal_mul_mp hQ' (by rw [hφ, hJ]; exact h)
  rw [hsig] at hres; exact hres

/-- Reduction of `IsSecondSubmodelSelfDualTensor` to eq. (277) for any orthonormal frame `Q`
whose zeroth column is `φ` and whose remaining columns align with `weightedJacobian J gInv`. -/
theorem isSecondSubmodelSelfDualTensor_iff_of_orthonormalFrame {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv lam : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i)
    {Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ} (hQ : Qᵀ * Q = 1)
    (hφ : ∀ a, Q a 0 = φ a) (hJ : ∀ a i, weightedJacobian J gInv a i = Q a i.succ * lam i) :
    IsSecondSubmodelSelfDualTensor k σ φ J gInv ↔
      ∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        (∏ i ∈ S, lam i) - (Q.det * σ) * (∏ j ∈ Finset.univ \ S, lam j) = 0 := by
  let J₀ : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ :=
    Matrix.of (Fin.cases (fun _ ↦ 0) (fun a i ↦ if a = i then lam i else 0))
  have hQφ : Q *ᵥ Pi.single 0 (1 : ℝ) = φ := funext fun a ↦ by
    simpa [Matrix.mulVec_single] using hφ a
  have hQJ : Q * J₀ = weightedJacobian J gInv := by
    ext a i; rw [Matrix.mul_apply, Fin.sum_univ_succ, hJ a i]
    have h0 : J₀ 0 i = 0 := rfl
    have hs : ∀ b : Fin (2 * k), J₀ b.succ i = if b = i then lam i else 0 := fun _ ↦ rfl
    simp [h0, hs]
  rw [isSecondSubmodelSelfDualTensor_iff_weightedJacobian hg, ← hQφ, ← hQJ,
    isSecondSubmodelSelfDualTensor_orthogonal_mul hQ]
  exact isSecondSubmodelSelfDualTensor_diagonal_iff k (Q.det * σ) lam (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Existence of an orthonormal frame `Q` adapted to a spherical Jacobian `J` with orthogonal
columns `(weightedJacobian J gInv)ᵀ * (weightedJacobian J gInv) = diagonal (fun i ↦ lam i ^ 2)`.
-/
theorem exists_orthonormalFrame_of_orthogonal_cols {k : ℕ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv lam : Fin (2 * k) → ℝ} (hφ : ∑ a : Fin (2 * k + 1), φ a ^ 2 = 1)
    (hJφ : Jᵀ *ᵥ φ = 0)
    (horth : metricStrainTensor J gInv = Matrix.diagonal (fun i ↦ lam i ^ 2)) :
    ∃ Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ,
      Qᵀ * Q = 1 ∧ (∀ a, Q a 0 = φ a) ∧
        (∀ a i, weightedJacobian J gInv a i = Q a i.succ * lam i) := by
  classical
  let s : Set (Fin (2 * k + 1)) := insert 0 (Fin.succ '' {i : Fin (2 * k) | lam i ≠ 0})
  let v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin (2 * k + 1)) :=
    Fin.cases (WithLp.toLp 2 φ) fun i ↦
      if lam i = 0 then 0 else (lam i)⁻¹ • WithLp.toLp 2 (fun a ↦ weightedJacobian J gInv a i)
  have hinner_0i : ∀ i : Fin (2 * k),
      ⟪WithLp.toLp 2 φ, WithLp.toLp 2 (fun a ↦ weightedJacobian J gInv a i)⟫_ℝ = 0 := fun i ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, weightedJacobian_apply]
    have h0i : (∑ a, J a i * Real.sqrt (gInv i) * φ a) = Real.sqrt (gInv i) * (Jᵀ *ᵥ φ) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h0i, hJφ, Pi.zero_apply, mul_zero]
  have hinner_ij : ∀ i j : Fin (2 * k),
      ⟪WithLp.toLp 2 (fun a ↦ weightedJacobian J gInv a i),
        WithLp.toLp 2 (fun a ↦ weightedJacobian J gInv a j)⟫_ℝ =
        if i = j then lam i ^ 2 else 0 := fun i j ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hM := congrArg (fun M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ ↦ M i j) horth
    rw [metricStrainTensor_def, Matrix.mul_apply, Matrix.diagonal_apply] at hM
    simpa [mul_comm] using hM
  have hv_orth : ∀ x ∈ s, ∀ y ∈ s, ⟪v x, v y⟫_ℝ = if x = y then 1 else 0 := by
    intro x hx y hy; rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
    · simp only [↓reduceIte, v, Fin.cases_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simpa [← sq] using hφ
    · simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, v, Fin.cases_zero, Fin.cases_succ,
        ite_eq_right_iff.mpr fun h ↦ (hj h).elim, real_inner_smul_right, hinner_0i j, mul_zero]
    · simp only [Fin.succ_ne_zero i, ↓reduceIte, v, Fin.cases_zero, Fin.cases_succ,
        ite_eq_right_iff.mpr fun h ↦ (hi h).elim, real_inner_smul_left]
      rw [real_inner_comm, hinner_0i i, mul_zero]
    · have hi' : lam i ≠ 0 := hi; have hj' : lam j ≠ 0 := hj
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, v, Fin.cases_succ,
          ite_eq_right_iff.mpr fun h ↦ (hi' h).elim, real_inner_smul_left,
          real_inner_smul_right, hinner_ij i i]; field_simp [hi']
      · simp only [Fin.succ_inj, hij, ↓reduceIte, v, Fin.cases_succ,
          ite_eq_right_iff.mpr fun h ↦ (hi' h).elim, ite_eq_right_iff.mpr fun h ↦ (hj' h).elim,
          real_inner_smul_left, real_inner_smul_right, hinner_ij i j, mul_zero]
  have hs_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨x, hx⟩ ⟨y, hy⟩
    simpa [Subtype.ext_iff] using hv_orth x hx y hy
  obtain ⟨b, hb⟩ := hs_orth.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k + 1))) = Fintype.card _)
  let Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ := Matrix.of fun a j ↦ b j a
  refine ⟨Q, ?_, fun a ↦ by simp [Q, hb 0 (Set.mem_insert 0 _), v], fun a i ↦ ?_⟩
  · ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hbo := (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
    rw [PiLp.inner_apply] at hbo; simpa [Q, RCLike.inner_apply, conj_trivial, mul_comm] using hbo
  · by_cases hi : lam i = 0
    · have hzero : (∑ a' : Fin (2 * k + 1), weightedJacobian J gInv a' i ^ 2) = 0 := by
        have hM := congrArg (fun M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ ↦ M i i) horth
        rw [metricStrainTensor_def, Matrix.mul_apply, Matrix.diagonal_apply_eq, hi] at hM
        simpa [← sq] using hM
      rw [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hzero a (Finset.mem_univ a)), hi, mul_zero]
    · have hbi : b i.succ = v i.succ := hb i.succ (Set.mem_insert_of_mem 0 ⟨i, hi, rfl⟩)
      simp only [Q, Matrix.of_apply, hbi, v, Fin.cases_succ,
        ite_eq_right_iff.mpr fun h ↦ (hi h).elim, PiLp.smul_apply, smul_eq_mul]; field_simp [hi]

/-- Unsigned (`|lam i|`) specialization of `exists_orthonormalFrame_of_orthogonal_cols`. -/
theorem exists_orthonormalFrame_abs_of_orthogonal_cols {k : ℕ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv lam : Fin (2 * k) → ℝ} (hφ : ∑ a : Fin (2 * k + 1), φ a ^ 2 = 1)
    (hJφ : Jᵀ *ᵥ φ = 0)
    (horth : metricStrainTensor J gInv = Matrix.diagonal (fun i ↦ lam i ^ 2)) :
    ∃ Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ,
      Qᵀ * Q = 1 ∧ (∀ a, Q a 0 = φ a) ∧
        (∀ a i, weightedJacobian J gInv a i = Q a i.succ * |lam i|) :=
  exists_orthonormalFrame_of_orthogonal_cols hφ hJφ (by simpa only [sq_abs] using horth)

/-- Exact characterization of `IsSecondSubmodelSelfDualTensor` for any orthogonal-column
spherical Jacobian `J`. -/
theorem isSecondSubmodelSelfDualTensor_of_orthogonal_cols {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv lam : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i)
    (hφ : ∑ a : Fin (2 * k + 1), φ a ^ 2 = 1) (hJφ : Jᵀ *ᵥ φ = 0)
    (horth : metricStrainTensor J gInv = Matrix.diagonal (fun i ↦ lam i ^ 2)) :
    IsSecondSubmodelSelfDualTensor k σ φ J gInv ↔
      ∃ Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ,
        Qᵀ * Q = 1 ∧ (∀ a, Q a 0 = φ a) ∧
          (∀ a i, weightedJacobian J gInv a i = Q a i.succ * lam i) ∧
          (∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
            (∏ i ∈ S, lam i) - (Q.det * σ) * (∏ j ∈ Finset.univ \ S, lam j) = 0) :=
  ⟨fun hsd ↦ let ⟨Q, hQ, hQφ, hQJ⟩ := exists_orthonormalFrame_of_orthogonal_cols hφ hJφ horth
    ⟨Q, hQ, hQφ, hQJ,
      (isSecondSubmodelSelfDualTensor_iff_of_orthonormalFrame hg hQ hQφ hQJ).mp hsd⟩,
   fun ⟨_Q, hQ, hQφ, hQJ, hsd⟩ ↦
    (isSecondSubmodelSelfDualTensor_iff_of_orthonormalFrame hg hQ hQφ hQJ).mpr hsd⟩

/-- Unsigned (`|lam i|`) version of `isSecondSubmodelSelfDualTensor_of_orthogonal_cols`. -/
theorem isSecondSubmodelSelfDualTensor_abs_of_orthogonal_cols {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv lam : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i)
    (hφ : ∑ a : Fin (2 * k + 1), φ a ^ 2 = 1) (hJφ : Jᵀ *ᵥ φ = 0)
    (horth : metricStrainTensor J gInv = Matrix.diagonal (fun i ↦ lam i ^ 2)) :
    IsSecondSubmodelSelfDualTensor k σ φ J gInv ↔
      ∃ Q : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ,
        Qᵀ * Q = 1 ∧ (∀ a, Q a 0 = φ a) ∧
          (∀ a i, weightedJacobian J gInv a i = Q a i.succ * |lam i|) ∧
          (∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
            (∏ i ∈ S, |lam i|) - (Q.det * σ) * (∏ j ∈ Finset.univ \ S, |lam j|) = 0) :=
  isSecondSubmodelSelfDualTensor_of_orthogonal_cols hg hφ hJφ (by simpa only [sq_abs] using horth)

private lemma selfDual_sq_eq_aux {k : ℕ} {lam : Fin (2 * k) → ℝ} {τ : ℝ}
    (hcard : k ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card)
    (hsd : ∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
      (∏ i ∈ S, lam i) - τ * (∏ j ∈ Finset.univ \ S, lam j) = 0) :
    (∀ i, lam i ≠ 0) ∧ (∀ i j, lam i ^ 2 = lam j ^ 2) := by
  have hne : ∀ i, lam i ≠ 0 := by
    obtain ⟨R, hRA, hRcard⟩ := Finset.exists_subset_card_eq hcard
    have hcomp_prod : (∏ y ∈ Finset.univ \ R, lam y) ≠ 0 := fun hcomp ↦ by
      have h0 := hsd R (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩)
      rw [hcomp, mul_zero, sub_zero] at h0
      exact (Finset.prod_ne_zero_iff.mpr fun x hx ↦ (Finset.mem_filter.mp (hRA hx)).2) h0
    intro i; by_cases hiR : i ∈ R
    · exact (Finset.mem_filter.mp (hRA hiR)).2
    · exact Finset.prod_ne_zero_iff.mp hcomp_prod i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiR⟩)
  refine ⟨hne, fun i j ↦ ?_⟩; rcases eq_or_ne i j with rfl | hij; · rfl
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 i
  let W : Finset (Fin (2 * k)) := Finset.univ \ {i, j}
  have hWcard : W.card = 2 * k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨R, hRW, hRcard⟩ := Finset.exists_subset_card_eq (s := W) (n := k - 1) (by omega)
  have hiR : i ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRW h)).2 (by simp)
  have hjR : j ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRW h)).2 (by simp)
  let Q : Finset (Fin (2 * k)) := W \ R
  have hiQ : i ∉ Q := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (by simp)
  have hjQ : j ∉ Q := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (by simp)
  have hc : ∀ u v : Fin (2 * k), (u = i ∧ v = j) ∨ (u = j ∧ v = i) →
      Finset.univ \ insert u R = insert v Q := fun u v huv ↦ by
    ext x; simp only [W, Q, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all
  have hp₁ := hsd (insert i R) (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiR, hRcard]; omega⟩)
  have hp₂ := hsd (insert j R) (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjR, hRcard]; omega⟩)
  rw [hc i j (Or.inl ⟨rfl, rfl⟩), Finset.prod_insert hiR, Finset.prod_insert hjQ] at hp₁
  rw [hc j i (Or.inr ⟨rfl, rfl⟩), Finset.prod_insert hjR, Finset.prod_insert hiQ] at hp₂
  have hmul : (lam i ^ 2 - lam j ^ 2) * ∏ x ∈ R, lam x = 0 := by
    linear_combination lam i * hp₁ - lam j * hp₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hne x))

/-- Non-vanishing and equal-squares (`λ_i² = λ_j²`) consequence of
`IsSecondSubmodelSelfDualTensor` for any orthogonal-column spherical Jacobian with at least `k`
nonzero singular values. -/
theorem isSecondSubmodelSelfDualTensor_sq_eq_of_orthogonal_cols {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv lam : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i)
    (hφ : ∑ a : Fin (2 * k + 1), φ a ^ 2 = 1) (hJφ : Jᵀ *ᵥ φ = 0)
    (horth : metricStrainTensor J gInv = Matrix.diagonal (fun i ↦ lam i ^ 2))
    (hcard : k ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card)
    (hsd : IsSecondSubmodelSelfDualTensor k σ φ J gInv) :
    (∀ i, lam i ≠ 0) ∧ (∀ i j, lam i ^ 2 = lam j ^ 2) :=
  selfDual_sq_eq_aux hcard
    ((isSecondSubmodelSelfDualTensor_of_orthogonal_cols hg hφ hJφ horth).mp hsd).choose_spec.2.2.2

/-! ### 5. Laplace-Expansion Contraction and Pointwise AM–GM Saturation -/

private lemma blockCols_perm_augmentedSkyrmeMatrix {k : ℕ} (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) (I : Fin k → Fin (2 * k))
    (hI : Function.Injective I) :
    (blockCols (J.submatrix id I) (J.submatrix id fun m ↦ permOfInjective I hI (gM m)) φ).det =
      (Equiv.Perm.sign (permOfInjective I hI) : ℝ) * (augmentedSkyrmeMatrix (2 * k) φ J).det := by
  let p₀ := permOfInjective I hI
  have hmat : blockCols (J.submatrix id I) (J.submatrix id fun m ↦ p₀ (gM m)) φ =
      (augmentedSkyrmeMatrix (2 * k) φ J).submatrix id (permShift p₀) := by
    ext a j; rcases fin_split_2k1 j with ⟨t, rfl⟩ | ⟨m, rfl⟩ | rfl
    · change blockCols (J.submatrix id I) _ φ a (fH t) =
        augmentedSkyrmeMatrix (2 * k) φ J a (permShift p₀ (gH t).castSucc)
      rw [blockCols_fH, permShift_castSucc, permOfInjective_head]; rfl
    · change blockCols _ (J.submatrix id fun m ↦ p₀ (gM m)) φ a (fM m) =
        augmentedSkyrmeMatrix (2 * k) φ J a (permShift p₀ (gM m).castSucc)
      rw [blockCols_fM, permShift_castSucc]; rfl
    · rw [blockCols_last, Matrix.submatrix_apply, id_eq, permShift_last]; rfl
  rw [hmat, Matrix.det_permute', sign_permShift]

private lemma det_augmentedSkyrmeMatrix_weighted {k : ℕ} (φ : Fin (2 * k + 1) → ℝ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) (gInv : Fin (2 * k) → ℝ) :
    (augmentedSkyrmeMatrix (2 * k) φ (weightedJacobian J gInv)).det =
      (∏ i : Fin (2 * k), Real.sqrt (gInv i)) * (augmentedSkyrmeMatrix (2 * k) φ J).det := by
  have haug : augmentedSkyrmeMatrix (2 * k) φ (weightedJacobian J gInv) =
      augmentedSkyrmeMatrix (2 * k) φ J *
        Matrix.diagonal (Fin.cons (α := fun _ ↦ ℝ) 1 (fun i ↦ Real.sqrt (gInv i))) := by
    ext a j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [Matrix.mul_diagonal]
  rw [haug, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, one_mul]; ring

/-- **Flat Laplace-expansion contraction identity**: if `(φ, J)` satisfies
`IsSecondSubmodelSelfDualTensor k σ φ J (fun _ ↦ 1)`, then
`skyrmeTermAntisym k J = σ * C(2k, k) * det (augmentedSkyrmeMatrix (2 * k) φ J)`. -/
theorem skyrmeTermAntisym_eq_of_isSecondSubmodelSelfDualTensor {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    (hsd : IsSecondSubmodelSelfDualTensor k σ φ J (fun _ ↦ 1)) :
    skyrmeTermAntisym k J =
      σ * (Nat.choose (2 * k) k : ℝ) * (augmentedSkyrmeMatrix (2 * k) φ J).det := by
  classical
  rw [isSecondSubmodelSelfDualTensor_one_metric_iff] at hsd; rw [skyrmeTermAntisym_def]
  have hI_sum : ∀ I : Fin k → Fin (2 * k),
      (∑ A : Fin k → Fin (2 * k + 1), (J.submatrix A I).det ^ 2) =
        if Function.Injective I then
          σ * (Nat.factorial k : ℝ) * (augmentedSkyrmeMatrix (2 * k) φ J).det
        else 0 := fun I ↦ by
    by_cases hI : Function.Injective I
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hI).elim]
      let p₀ := permOfInjective I hI; let B : Fin k → Fin (2 * k) := fun m ↦ p₀ (gM m)
      have hterm : ∀ A : Fin k → Fin (2 * k + 1),
          (J.submatrix A I).det ^ 2 = σ * (Equiv.Perm.sign p₀ : ℝ) *
            (((J.submatrix id I).submatrix A id).det * (augBlock A (J.submatrix id B) φ).det) :=
        fun A ↦ by
          have hA := hsd A I
          rw [isSecondSubmodelSelfDualTensor_one_metric_reduced A I p₀
            (permOfInjective_head I hI)] at hA
          change (J.submatrix A I).det =
            σ * (Equiv.Perm.sign p₀ : ℝ) * (augBlock A (J.submatrix id B) φ).det at hA
          rw [sq]; conv_lhs => lhs; rw [hA]
          change _ = σ * (Equiv.Perm.sign p₀ : ℝ) *
            ((J.submatrix A I).det * (augBlock A (J.submatrix id B) φ).det); ring
      rw [show (∑ A : Fin k → Fin (2 * k + 1), (J.submatrix A I).det ^ 2) =
          σ * (Equiv.Perm.sign p₀ : ℝ) * ∑ A : Fin k → Fin (2 * k + 1),
            ((J.submatrix id I).submatrix A id).det * (augBlock A (J.submatrix id B) φ).det by
          simp_rw [hterm, ← Finset.mul_sum],
        sum_det_submatrix_mul_augBlock, blockCols_perm_augmentedSkyrmeMatrix φ J I hI]
      let s : ℝ := (Equiv.Perm.sign (permOfInjective I hI) : ℝ); dsimp only [p₀]
      rw [show σ * s * ((Nat.factorial k : ℝ) * (s * (augmentedSkyrmeMatrix (2 * k) φ J).det)) =
        σ * (s * s) * (Nat.factorial k : ℝ) * (augmentedSkyrmeMatrix (2 * k) φ J).det by ring,
        sign_sq_one (permOfInjective I hI), mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hI h).elim]
      exact Finset.sum_eq_zero fun A _ ↦ by
        rw [show (J.submatrix A I).det = 0 from antisymMinor_eq_zero_of_not_inj_col J hI,
          sq, zero_mul]
  simp_rw [hI_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S_inj := Finset.univ.filter (Function.Injective : (Fin k → Fin (2 * k)) → Prop)
  have hcard : S_inj.card = Nat.factorial k * Nat.choose (2 * k) k := by
    rw [← Fintype.card_coe S_inj, Fintype.card_congr
      ((Equiv.subtypeEquivRight fun _ ↦ by simp [S_inj]).trans
        (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin (2 * k)))),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
  rw [show (Finset.univ.filter (Function.Injective : (Fin k → Fin (2 * k)) → Prop)).card =
      Nat.factorial k * Nat.choose (2 * k) k from hcard, Nat.cast_mul, zpow_neg, zpow_two]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- **Metric-weighted Laplace-expansion contraction identity**: for `∀ i, 0 < gInv i`,
`IsSecondSubmodelSelfDualTensor k σ φ J gInv` implies
`skyrmeTermAntisymMetric k J gInv = σ * C(2k, k) * (∏ i, √(gInv i)) * det(aug[φ, J])`. -/
theorem skyrmeTermAntisymMetric_eq_of_isSecondSubmodelSelfDualTensor {k : ℕ} {σ : ℝ}
    {φ : Fin (2 * k + 1) → ℝ} {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    {gInv : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i)
    (hsd : IsSecondSubmodelSelfDualTensor k σ φ J gInv) :
    skyrmeTermAntisymMetric k J gInv =
      σ * (Nat.choose (2 * k) k : ℝ) * (∏ i : Fin (2 * k), Real.sqrt (gInv i)) *
        (augmentedSkyrmeMatrix (2 * k) φ J).det := by
  rw [skyrmeTermAntisymMetric_eq_skyrmeTermAntisym k J fun i ↦ (hg i).le,
    skyrmeTermAntisym_eq_of_isSecondSubmodelSelfDualTensor
      ((isSecondSubmodelSelfDualTensor_iff_weightedJacobian hg).mp hsd),
    det_augmentedSkyrmeMatrix_weighted]; ring

/-- Absolute-value version of `skyrmeTermAntisymMetric_eq_of_isSecondSubmodelSelfDualTensor`
when `σ ^ 2 = 1`. -/
theorem skyrmeTermAntisymMetric_abs_eq_of_isSecondSubmodelSelfDualTensor {k : ℕ} {σ : ℝ}
    (hσ : σ ^ 2 = 1) {φ : Fin (2 * k + 1) → ℝ}
    {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ} {gInv : Fin (2 * k) → ℝ}
    (hg : ∀ i, 0 < gInv i) (hsd : IsSecondSubmodelSelfDualTensor k σ φ J gInv) :
    skyrmeTermAntisymMetric k J gInv =
      (Nat.choose (2 * k) k : ℝ) * (∏ i : Fin (2 * k), Real.sqrt (gInv i)) *
        |(augmentedSkyrmeMatrix (2 * k) φ J).det| := by
  have hσ_abs : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]
  rw [← abs_of_nonneg (skyrmeTermAntisymMetric_nonneg k J fun i ↦ (hg i).le),
    skyrmeTermAntisymMetric_eq_of_isSecondSubmodelSelfDualTensor hg hsd]
  simp only [abs_mul, hσ_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.choose (2 * k) k),
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _), one_mul]

/-- **Pointwise AM–GM saturation from tensorial self-duality**: for `σ ^ 2 = 1`, `∀ i, 0 < gInv i`,
`∑ φ^2 = 1`, and `Jᵀ *ᵥ φ = 0`, `IsSecondSubmodelSelfDualTensor k σ φ J gInv` saturates the
metric-weighted AM–GM lower bound
`skyrmeTermAntisymMetric k J gInv = C(2k, k) √(det (metricStrainTensor J gInv))`. -/
theorem skyrmeTermAntisymMetric_saturates_amgm_of_isSecondSubmodelSelfDualTensor {k : ℕ}
    {σ : ℝ} (hσ : σ ^ 2 = 1) {φ : Fin (2 * k + 1) → ℝ}
    {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ} {gInv : Fin (2 * k) → ℝ}
    (hg : ∀ i, 0 < gInv i) (hφ : ∑ a : Fin (2 * k + 1), φ a ^ 2 = 1) (hJφ : Jᵀ *ᵥ φ = 0)
    (hsd : IsSecondSubmodelSelfDualTensor k σ φ J gInv) :
    skyrmeTermAntisymMetric k J gInv =
      (Nat.choose (2 * k) k : ℝ) * Real.sqrt (metricStrainTensor J gInv).det := by
  let F := augmentedSkyrmeMatrix (2 * k) φ (weightedJacobian J gInv); let G := Fᵀ * F
  have hG00 : G 0 0 = 1 := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, F, augmentedSkyrmeMatrix_apply_zero]
    simpa [← sq] using hφ
  have hG0s : ∀ j : Fin (2 * k), G 0 j.succ = 0 := fun j ↦ by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, F, augmentedSkyrmeMatrix_apply_zero,
      augmentedSkyrmeMatrix_apply_succ, weightedJacobian_apply]
    have hdot : (∑ a : Fin (2 * k + 1), φ a * (J a j * Real.sqrt (gInv j))) =
        Real.sqrt (gInv j) * (Jᵀ *ᵥ φ) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, hJφ, Pi.zero_apply, mul_zero]
  have hGsub : G.submatrix Fin.succ Fin.succ = metricStrainTensor J gInv := by
    ext i j; simp [G, F, Matrix.mul_apply, metricStrainTensor_apply, mul_assoc, mul_left_comm]
  have hFG : F.det ^ 2 = G.det := by
    calc F.det ^ 2 = Fᵀ.det * F.det := by rw [sq, Matrix.det_transpose]
      _ = G.det := (Matrix.det_mul Fᵀ F).symm
  have hFsq : F.det ^ 2 = (metricStrainTensor J gInv).det := by
    rw [hFG, Matrix.det_succ_row_zero G, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, hG00, Fin.succAbove_zero, hGsub, Fin.val_succ,
      hG0s, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hsqrt_det : Real.sqrt (metricStrainTensor J gInv).det =
      (∏ i : Fin (2 * k), Real.sqrt (gInv i)) * |(augmentedSkyrmeMatrix (2 * k) φ J).det| := by
    rw [← hFsq, Real.sqrt_sq_eq_abs, det_augmentedSkyrmeMatrix_weighted, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  rw [hsqrt_det, ← mul_assoc]
  exact skyrmeTermAntisymMetric_abs_eq_of_isSecondSubmodelSelfDualTensor hσ hg hsd

/-- Sphere-map specialization of
`skyrmeTermAntisymMetric_saturates_amgm_of_isSecondSubmodelSelfDualTensor`:
tensorial self-duality at `x` saturates `secondSubmodel_amgm_bound_metric_of_sphere`, equating
`skyrmeTermAntisymMetric k (skyrmeJacobian φ x) gInv`, `C(2k, k) √(det (metricStrainTensor))`,
and `C(2k, k) √(∏ gInv) |B_0(x)|`. -/
theorem skyrmeTermAntisymMetric_saturates_amgm_of_sphere {k : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    {φ : EuclideanSpace ℝ (Fin (2 * k)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin (2 * k))}
    (hdiff : DifferentiableAt ℝ φ x) {gInv : Fin (2 * k) → ℝ} (hg : ∀ i, 0 < gInv i)
    (hsd : IsSecondSubmodelSelfDualTensor k σ (φ x) (skyrmeJacobian φ x) gInv) :
    skyrmeTermAntisymMetric k (skyrmeJacobian φ x) gInv =
        (Nat.choose (2 * k) k : ℝ) *
          Real.sqrt (metricStrainTensor (skyrmeJacobian φ x) gInv).det ∧
      (Nat.choose (2 * k) k : ℝ) *
          Real.sqrt (metricStrainTensor (skyrmeJacobian φ x) gInv).det =
        (Nat.choose (2 * k) k : ℝ) * Real.sqrt (∏ i : Fin (2 * k), gInv i) *
          |topologicalChargeDensity φ x| := by
  have hφ_sum : ∑ a : Fin (2 * k + 1), φ x a ^ 2 = 1 := by
    have h := (real_inner_self_eq_norm_sq (φ x)).trans (hsphere x)
    rw [PiLp.inner_apply] at h; simpa [RCLike.inner_apply, conj_trivial, ← sq] using h
  have hJφ : (skyrmeJacobian φ x)ᵀ *ᵥ (φ x) = 0 := funext fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, skyrmeJacobian_apply,
      Pi.zero_apply, mul_comm]
    simpa [mul_comm] using skyrmeField_inner_deriv_eq_zero hsphere hdiff i
  have h1 := skyrmeTermAntisymMetric_saturates_amgm_of_isSecondSubmodelSelfDualTensor hσ hg
    hφ_sum hJφ hsd
  have haug_eq : augmentedSkyrmeMatrix (2 * k) (φ x) (skyrmeJacobian φ x) =
      augmentedSkyrmeFrame φ x := by
    ext a j; refine Fin.cases ?_ (fun i ↦ ?_) j <;>
      simp [augmentedSkyrmeFrame_apply_zero, augmentedSkyrmeFrame_apply_succ]
  have hprod_sqrt : (∏ i : Fin (2 * k), Real.sqrt (gInv i)) =
      Real.sqrt (∏ i : Fin (2 * k), gInv i) := by
    rw [← Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _), ← Finset.prod_pow]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hg i).le
  have h2 := skyrmeTermAntisymMetric_abs_eq_of_isSecondSubmodelSelfDualTensor hσ hg hsd
  rw [haug_eq, ← topologicalChargeDensity_def, hprod_sqrt] at h2
  exact ⟨h1, h1.symm.trans h2⟩

end Papers.arxiv_2108_08694
