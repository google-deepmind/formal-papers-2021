module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Spyridon Pougkakiotis, John
   W. Pearson, "General-purpose preconditioning for regularized interior point methods",
   arXiv:2107.06822v1, https://arxiv.org/abs/2107.06822. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06822.PreconditionerRNE

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Analysis of Preconditioned Normal Equations and $LDL^\top$ Preconditioner (Sec. 2.1–2.2)

This module formalizes Theorem 2.1 (`spectral_analysis_normalPrecond`) and Section 2.2
(the implicit $LDL^\top$-based normal equations preconditioner) of Jacek Gondzio, Spyridon
Pougkakiotis, and John W. Pearson, *"General-purpose preconditioning for regularized interior point
methods"* (`arXiv:2107.06822v2`), under standard Lean axioms.

## Main declarations

- Spectral analysis of $P_{NE}^{-1} \mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$
  (Theorem 2.1): `symmNormalPrecond`, `symmNormalPrecond_def`, `posDef_symmNormalPrecond`,
  `one_le_maxEigenvalue_symmNormalPrecond`, `spectral_analysis_normalPrecond`.
- Implicit $LDL^\top$-based preconditioner (Section 2.2): `permReducedConstraint`,
  `permApproxInvHessianBlock2`, `permNormalPrecondColOnly`, `posDef_permNormalPrecondColOnly`,
  `permNormalPrecond_kr_zero_eq_permNormalPrecondColOnly`, `ldlPrecondSaddle`,
  `isSymm_ldlPrecondSaddle`, `isUnit_ldlPrecondSaddle`, `ldlPrecondSaddle_solve_eq`,
  `ldlPrecondSaddle_factorization`.

## Source correspondence

- `` (Theorem 2.1): `symmNormalPrecond`,
  `posDef_symmNormalPrecond`, `one_le_maxEigenvalue_symmNormalPrecond`,
  `spectral_analysis_normalPrecond`.
- `` (``, Eq. 2.7; ``, Eq. 2.8):
  `permReducedConstraint`, `permApproxInvHessianBlock2`, `permNormalPrecondColOnly`,
  `permNormalPrecond_kr_zero_eq_permNormalPrecondColOnly`, `ldlPrecondSaddle`,
  `isSymm_ldlPrecondSaddle`, `isUnit_ldlPrecondSaddle`, `ldlPrecondSaddle_solve_eq`,
  `ldlPrecondSaddle_factorization`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_06822

/-! ### 1. Spectral Analysis of the Preconditioned Normal Equations (Theorem 2.1) -/

/-- Symmetrized preconditioned approximate normal equations matrix
$\widetilde{M}_{NE} = P_{NE}^{-1/2} (\mathscr{P}_r \widehat{M} \mathscr{P}_r^\top) P_{NE}^{-1/2}$
for positive semidefinite `Q` and `0 < ρ`, `0 < δ`. -/
noncomputable def symmNormalPrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (_ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (_ : 0 < ρ) (hδ : 0 < δ) : Matrix (Fin m) (Fin m) ℝ :=
  (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt *
    (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ) *
    (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt

/-- Definitional unfolding of `symmNormalPrecond`. -/
theorem symmNormalPrecond_def {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ =
      (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt *
        (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
          (Pr.permMatrix ℝ)ᵀ) *
        (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt := by
  rfl

/-- Positive definiteness of `symmNormalPrecond`. -/
theorem posDef_symmNormalPrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).PosDef := by
  refine (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ
    hδ).posDef_invSqrt_mul_mul_invSqrt ?_
  rw [permMatrix_mul_mul_transpose]
  exact (posDef_approxNormalMatrix hQ A Pc hkc diag1 diag2 hρ hδ).submatrix Pr.injective

/-- When `0 < m`, the largest eigenvalue of `symmNormalPrecond` is at least `1`. -/
theorem one_le_maxEigenvalue_symmNormalPrecond {n m kc kr : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    1 ≤ (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ
      hδ).isHermitian.isSymm.maxEigenvalue := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set hP := posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set S := Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ
  set hSymPos := posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  have hS_sub := perm_approxNormalMatrix_submatrix_eq_fromBlocks hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
  change S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) = _ at hS_sub
  have hge : ∀ w : Fin m → ℝ, (w ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w) ≤
      w ⬝ᵥ (S *ᵥ w)) → w ≠ 0 → 1 ≤ hSymPos.isHermitian.isSymm.maxEigenvalue := by
    intro w hle hw0
    set v := CFC.sqrt (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ) *ᵥ w
    have hv0 : v ≠ 0 := fun h0 ↦ by
      have hv1 := congrArg (hP.invSqrt *ᵥ ·) h0
      rw [mulVec_mulVec, hP.invSqrt_mul_sqrt, one_mulVec, mulVec_zero] at hv1
      exact hw0 hv1
    have hv_dot : v ⬝ᵥ v = w ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w) := by
      set P₀ := permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
      have hsq_sym : (CFC.sqrt P₀)ᵀ = CFC.sqrt P₀ := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      calc v ⬝ᵥ v
          = (CFC.sqrt P₀ *ᵥ w) ⬝ᵥ (CFC.sqrt P₀ *ᵥ w) := rfl
        _ = ((CFC.sqrt P₀ *ᵥ w) ᵥ* CFC.sqrt P₀) ⬝ᵥ w := by
            rw [dotProduct_mulVec]
        _ = ((CFC.sqrt P₀)ᵀ *ᵥ (CFC.sqrt P₀ *ᵥ w)) ⬝ᵥ w := by
            rw [← mulVec_transpose]
        _ = (((CFC.sqrt P₀)ᵀ * CFC.sqrt P₀) *ᵥ w) ⬝ᵥ w := by
            rw [mulVec_mulVec]
        _ = (P₀ *ᵥ w) ⬝ᵥ w := by
            rw [hsq_sym, CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg]
        _ = w ⬝ᵥ (P₀ *ᵥ w) := dotProduct_comm _ _
    have hSv_dot : v ⬝ᵥ ((hP.invSqrt * S * hP.invSqrt) *ᵥ v) = w ⬝ᵥ (S *ᵥ w) := by
      have hinvv : hP.invSqrt *ᵥ v = w := by
        dsimp [v]; rw [mulVec_mulVec, hP.invSqrt_mul_sqrt, one_mulVec]
      calc v ⬝ᵥ ((hP.invSqrt * S * hP.invSqrt) *ᵥ v)
          = v ⬝ᵥ (hP.invSqrt *ᵥ (S *ᵥ (hP.invSqrt *ᵥ v))) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (hP.invSqrt *ᵥ v) ⬝ᵥ (S *ᵥ (hP.invSqrt *ᵥ v)) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hP.isSymm_invSqrt.eq]
        _ = w ⬝ᵥ (S *ᵥ w) := by rw [hinvv]
    have hmax := hSymPos.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v
    have hv_pos : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv0
    change v ⬝ᵥ ((hP.invSqrt * S * hP.invSqrt) *ᵥ v) ≤
      hSymPos.isHermitian.isSymm.maxEigenvalue * (v ⬝ᵥ v) at hmax
    rw [hSv_dot, hv_dot] at hmax
    have hle' : w ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w) ≤
        hSymPos.isHermitian.isSymm.maxEigenvalue *
          (w ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w)) :=
      hle.trans hmax
    rw [← hv_dot] at hle'
    nlinarith
  by_cases hkr_pos : 0 < kr
  · let e₀ : Fin kr → ℝ := Pi.single ⟨0, hkr_pos⟩ 1
    let w : Fin m → ℝ := Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ (finSplitEquiv hkr).symm
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (finSplitEquiv hkr (Sum.inl ⟨0, hkr_pos⟩))
      simp [w, e₀] at this
    have hSw : w ⬝ᵥ (S *ᵥ w) =
        e₀ ⬝ᵥ (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
      have h1 := congrArg (fun M ↦ Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
          (M *ᵥ Sum.elim e₀ (0 : Fin (m - kr) → ℝ))) hS_sub
      rw [fromBlocks_mulVec] at h1
      have hR : Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
          Sum.elim
            (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ Sum.inl) +
              (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ *ᵥ
                (Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ Sum.inr))
            (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *ᵥ
                (Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ Sum.inl) +
              permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ Sum.inr)) =
          e₀ ⬝ᵥ (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
        simp [dotProduct, Fintype.sum_sum_type]
      have hL : Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
          (S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ
            Sum.elim e₀ (0 : Fin (m - kr) → ℝ)) = w ⬝ᵥ (S *ᵥ w) := by
        rw [submatrix_mulVec_equiv]
        have heq : Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ (finSplitEquiv hkr).symm = w := rfl
        have := dotProduct_comp_equiv_symm (Sum.elim e₀ (0 : Fin (m - kr) → ℝ)) (S *ᵥ w)
          (finSplitEquiv hkr).symm
        change Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
            ((S *ᵥ (Sum.elim e₀ (0 : Fin (m - kr) → ℝ) ∘ (finSplitEquiv hkr).symm)) ∘
              finSplitEquiv hkr) = w ⬝ᵥ (S *ᵥ w)
        rw [heq]
        simp [w]
      rw [hL, hR] at h1
      exact h1
    have hPw : w ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w) =
        e₀ ⬝ᵥ (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
      rw [permNormalPrecond_def, submatrix_mulVec_equiv]
      have heq : (w ∘ (finSplitEquiv hkr).symm.symm) = Sum.elim e₀ (0 : Fin (m - kr) → ℝ) := by
        ext (i | j) <;> simp [w]
      rw [heq, fromBlocks_mulVec]
      simp only [zero_mulVec, add_zero, zero_add]
      have hcmp := dotProduct_comp_equiv_symm w
        (Sum.elim (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀)
          (0 : Fin (m - kr) → ℝ)) (finSplitEquiv hkr)
      simpa [w, dotProduct, Fintype.sum_sum_type] using hcmp
    exact hge w (by rw [hSw, hPw]) hw0
  · have hkr0 : kr = 0 := Nat.eq_zero_of_not_pos hkr_pos
    have hm_kr : 0 < m - kr := by omega
    let e₀ : Fin (m - kr) → ℝ := Pi.single ⟨0, hm_kr⟩ 1
    let w : Fin m → ℝ := Sum.elim (0 : Fin kr → ℝ) e₀ ∘ (finSplitEquiv hkr).symm
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (finSplitEquiv hkr (Sum.inr ⟨0, hm_kr⟩))
      simp [w, e₀] at this
    have hSw : w ⬝ᵥ (S *ᵥ w) =
        e₀ ⬝ᵥ (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
      have h1 := congrArg (fun M ↦ Sum.elim (0 : Fin kr → ℝ) e₀ ⬝ᵥ
          (M *ᵥ Sum.elim (0 : Fin kr → ℝ) e₀)) hS_sub
      rw [fromBlocks_mulVec] at h1
      have hR : Sum.elim (0 : Fin kr → ℝ) e₀ ⬝ᵥ
          Sum.elim
            (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) e₀ ∘ Sum.inl) +
              (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) e₀ ∘ Sum.inr))
            (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) e₀ ∘ Sum.inl) +
              permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) e₀ ∘ Sum.inr)) =
          e₀ ⬝ᵥ (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
        simp [dotProduct, Fintype.sum_sum_type]
      have hL : Sum.elim (0 : Fin kr → ℝ) e₀ ⬝ᵥ
          (S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ
            Sum.elim (0 : Fin kr → ℝ) e₀) = w ⬝ᵥ (S *ᵥ w) := by
        rw [submatrix_mulVec_equiv]
        have heq : Sum.elim (0 : Fin kr → ℝ) e₀ ∘ (finSplitEquiv hkr).symm = w := rfl
        have := dotProduct_comp_equiv_symm (Sum.elim (0 : Fin kr → ℝ) e₀) (S *ᵥ w)
          (finSplitEquiv hkr).symm
        change Sum.elim (0 : Fin kr → ℝ) e₀ ⬝ᵥ
            ((S *ᵥ (Sum.elim (0 : Fin kr → ℝ) e₀ ∘ (finSplitEquiv hkr).symm)) ∘
              finSplitEquiv hkr) = w ⬝ᵥ (S *ᵥ w)
        rw [heq]
        simp [w]
      rw [hL, hR] at h1
      exact h1
    have hPw : w ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w) =
        e₀ ⬝ᵥ (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
      rw [permNormalPrecond_def, submatrix_mulVec_equiv]
      have heq : (w ∘ (finSplitEquiv hkr).symm.symm) = Sum.elim (0 : Fin kr → ℝ) e₀ := by
        ext (i | j) <;> simp [w]
      rw [heq, fromBlocks_mulVec]
      simp only [zero_mulVec, add_zero, zero_add]
      have hcmp := dotProduct_comp_equiv_symm w
        (Sum.elim (0 : Fin kr → ℝ)
          (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀))
        (finSplitEquiv hkr)
      simpa [w, dotProduct, Fintype.sum_sum_type] using hcmp
    have hB21_nn : 0 ≤ e₀ ⬝ᵥ ((scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
        (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ) *ᵥ e₀) := by
      simpa [star_trivial] using
        (posSemidef_self_mul_conjTranspose
          (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)).dotProduct_mulVec_nonneg e₀
    have hdiff : e₀ ⬝ᵥ (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) ≤
        e₀ ⬝ᵥ (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ e₀) := by
      rw [droppedNormalBlock22_def, sub_mulVec, dotProduct_sub]
      linarith
    exact hge w (by rw [hSw, hPw]; exact hdiff) hw0

private lemma symmNormalPrecond_charpoly_eq_leftPrecond {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).charpoly =
      ((permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
        (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
          (Pr.permMatrix ℝ)ᵀ)).charpoly := by
  set hP := posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set S := Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ
  change (hP.invSqrt * S * hP.invSqrt).charpoly =
    ((permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ * S).charpoly
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hP.invSqrt_mul_invSqrt]

private lemma card_eigenvalues_one_le_symmNormalPrecond {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    m - (2 * kr + kc) ≤
      (Finset.univ.filter fun i : Fin m ↦
        (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian.eigenvalues i =
          1).card := by
  set T := symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  set hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
  set hP := posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set S := Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ
  have hS_sub := perm_approxNormalMatrix_submatrix_eq_fromBlocks hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
  change S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) = _ at hS_sub
  set M21 := permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
  set B21 := scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
  set D := S - permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  have hD_rank : D.rank ≤ 2 * kr + kc := by
    let e := finSplitEquiv hkr
    have hD_sub : D.submatrix e e =
        Matrix.fromBlocks 0 M21ᵀ M21 (B21 * B21ᵀ) := by
      have hP_sub : (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).submatrix e e =
          Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
            (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) := by
        rw [permNormalPrecond_def]
        ext (i | i) (j | j) <;> simp [e]
      change (S - permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).submatrix e e = _
      have hsub : (S - permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).submatrix e e =
          S.submatrix e e -
            (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).submatrix e e := rfl
      rw [hsub, hS_sub, hP_sub]
      ext (i | i) (j | j)
      · simp
      · simp
      · simp
      · change permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ i j -
            droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ i j = (B21 * B21ᵀ) i j
        rw [droppedNormalBlock22_def]
        simp [B21]
    have hD_eq : D.rank = (D.submatrix e e).rank := (D.rank_submatrix e e).symm
    let U : Matrix (Fin kr ⊕ Fin (m - kr)) ((Fin kr ⊕ Fin kr) ⊕ Fin kc) ℝ :=
      Matrix.fromRows
        (Matrix.fromCols (Matrix.fromCols (1 : Matrix (Fin kr) (Fin kr) ℝ)
          (0 : Matrix (Fin kr) (Fin kr) ℝ)) (0 : Matrix (Fin kr) (Fin kc) ℝ))
        (Matrix.fromCols (Matrix.fromCols (0 : Matrix (Fin (m - kr)) (Fin kr) ℝ) M21) B21)
    let V : Matrix ((Fin kr ⊕ Fin kr) ⊕ Fin kc) (Fin kr ⊕ Fin (m - kr)) ℝ :=
      Matrix.fromRows
        (Matrix.fromRows
          (Matrix.fromCols (0 : Matrix (Fin kr) (Fin kr) ℝ) M21ᵀ)
          (Matrix.fromCols (1 : Matrix (Fin kr) (Fin kr) ℝ)
            (0 : Matrix (Fin kr) (Fin (m - kr)) ℝ)))
        (Matrix.fromCols (0 : Matrix (Fin kc) (Fin kr) ℝ) B21ᵀ)
    have hfb_fac : Matrix.fromBlocks (0 : Matrix (Fin kr) (Fin kr) ℝ) M21ᵀ M21 (B21 * B21ᵀ) =
        U * V := by
      ext (i | i) (j | j) <;>
        simp [U, V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hD_eq, hD_sub, hfb_fac]
    exact (rank_mul_le_left U V).trans ((rank_le_card_width U).trans (by simp; omega))
  have hT_sub_one : T - 1 = hP.invSqrt * D * hP.invSqrt := by
    calc T - 1 = hP.invSqrt * S * hP.invSqrt -
          hP.invSqrt * permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ * hP.invSqrt := by
          rw [hP.invSqrt_mul_self_mul_invSqrt]; rfl
      _ = hP.invSqrt * D * hP.invSqrt := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
  have hT_rank : (T - 1).rank ≤ 2 * kr + kc := by
    rw [hT_sub_one]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hD_rank)
  have hcard_one : (Finset.univ.filter fun i : Fin m ↦ hT.eigenvalues i = 1).card =
      (T - 1).nullity := by
    have hspec : T - 1 =
        (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          diagonal (fun i ↦ hT.eigenvalues i - 1) *
          (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
      have h0 : T = (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          diagonal (fun i ↦ hT.eigenvalues i) *
          (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hT.spectral_theorem
      have hu : (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hT.eigenvectorUnitary
      calc T - 1 = (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
            diagonal (fun i ↦ hT.eigenvalues i) *
            (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ -
            (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) *
            (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
            rw [Matrix.mul_one, hu, ← h0]
        _ = (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
            (diagonal (fun i ↦ hT.eigenvalues i) - 1) *
            (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hu1 : IsUnit (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).det := by
      refine isUnit_det_of_right_inverse
        (B := (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ) ?_
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hT.eigenvectorUnitary
    have hu2 : IsUnit (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ.det := by
      rw [det_conjTranspose]; exact hu1.star
    rw [hspec, nullity_congr hu1 hu2, nullity_diagonal]
    congr 1; ext i; simp [sub_eq_zero]
  have hrn := (T - 1).rank_add_nullity
  simp only [Fintype.card_fin] at hrn
  omega

private lemma eigenvalue_mem_interval_symmNormalPrecond {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
    let B21 := scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
    let B22 := scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ
    let hB21_psd : (B21 * B21ᵀ).PosSemidef :=
      (conjTranspose_eq_transpose_of_trivial B21) ▸ posSemidef_self_mul_conjTranspose B21
    let hB22_psd : (B22 * B22ᵀ).PosSemidef :=
      (conjTranspose_eq_transpose_of_trivial B22) ▸ posSemidef_self_mul_conjTranspose B22
    let upperRatio :=
      hB21_psd.isHermitian.isSymm.maxEigenvalue /
      (δ + hB22_psd.isHermitian.isSymm.minEigenvalue)
    ∀ i : Fin m,
      (0 < kc → 0 < kr →
        hT.eigenvalues i ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2))
          (2 + upperRatio)) ∧
      (0 < kc → kr = 0 →
        hT.eigenvalues i ∈ Set.Icc 1 (1 + upperRatio)) ∧
      (kc = 0 → 0 < kr →
        hT.eigenvalues i ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2) := by
  intro hT B B21 B22 hB21_psd hB22_psd upperRatio i
  set lam := hT.eigenvalues i
  set P := permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  set hP := posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set S := Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ
  set z : Fin m → ℝ := (hT.eigenvectorBasis i).ofLp
  have hz0 : z ≠ 0 := fun h0 ↦
    hT.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 (by simpa [z] using h0))
  have hz_eig : symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ *ᵥ z = lam • z :=
    hT.mulVec_eigenvectorBasis i
  set v : Fin m → ℝ := hP.invSqrt *ᵥ z
  have hv0 : v ≠ 0 := fun h0 ↦ hz0 (by
    have h1 := congrArg (CFC.sqrt P *ᵥ ·) h0
    rw [mulVec_mulVec, hP.sqrt_mul_invSqrt, one_mulVec, mulVec_zero] at h1
    exact h1)
  have hSv : S *ᵥ v = lam • (P *ᵥ v) := by
    have hmul : hP.invSqrt *ᵥ (S *ᵥ (hP.invSqrt *ᵥ z)) = lam • z := by
      have hT_eq : symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ =
          hP.invSqrt * S * hP.invSqrt := rfl
      rw [hT_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hz_eig
      exact hz_eig
    have hPinv : P *ᵥ (hP.invSqrt *ᵥ z) = CFC.sqrt P *ᵥ z := by
      calc P *ᵥ (hP.invSqrt *ᵥ z)
          = (CFC.sqrt P * CFC.sqrt P * hP.invSqrt) *ᵥ z := by
            rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, mulVec_mulVec]
        _ = (CFC.sqrt P * (CFC.sqrt P * hP.invSqrt)) *ᵥ z := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt P *ᵥ z := by rw [hP.sqrt_mul_invSqrt, Matrix.mul_one]
    have h1 := congrArg (CFC.sqrt P *ᵥ ·) hmul
    rw [mulVec_mulVec, hP.sqrt_mul_invSqrt, one_mulVec, mulVec_smul, ← hPinv] at h1
    exact h1
  set M11 := permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  set M21 := permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
  set M22 := permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  set M22t := droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  have hM11_pd := posDef_permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  have hM22t_pd := posDef_droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set w := v ∘ finSplitEquiv hkr
  set v1 : Fin kr → ℝ := w ∘ Sum.inl
  set v2 : Fin (m - kr) → ℝ := w ∘ Sum.inr
  have hv_split : v ∘ finSplitEquiv hkr = Sum.elim v1 v2 := by ext (a | b) <;> rfl
  have hS_sub := perm_approxNormalMatrix_submatrix_eq_fromBlocks hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
  change S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) =
    Matrix.fromBlocks M11 M21ᵀ M21 M22 at hS_sub
  have hP_sub : P.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) =
      Matrix.fromBlocks M11 0 0 M22t := by
    rw [show P = permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ from rfl,
      permNormalPrecond_def]
    ext (a | a) (b | b) <;> simp [M11, M22t]
  have hSv_comp : S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ Sum.elim v1 v2 =
      lam • (P.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ Sum.elim v1 v2) := by
    rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv]
    have hcomp_v : Sum.elim v1 v2 ∘ (finSplitEquiv hkr).symm = v := by
      ext x; exact (congrFun hv_split ((finSplitEquiv hkr).symm x)).symm.trans (by simp)
    rw [hcomp_v, hSv]
    rfl
  rw [hS_sub, hP_sub, fromBlocks_mulVec, fromBlocks_mulVec] at hSv_comp
  simp only [zero_mulVec, add_zero, zero_add] at hSv_comp
  have hb1 : M11 *ᵥ v1 + M21ᵀ *ᵥ v2 = lam • (M11 *ᵥ v1) := by
    ext a
    simpa [Sum.elim_inl] using congrFun hSv_comp (Sum.inl a)
  have hb2 : M21 *ᵥ v1 + M22 *ᵥ v2 = lam • (M22t *ᵥ v2) := by
    ext b
    simpa [Sum.elim_inr] using congrFun hSv_comp (Sum.inr b)
  have hlam_pos : 0 < lam := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ
    hδ).isHermitian.posDef_iff_eigenvalues_pos.mp
      (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ) i
  have hlam_lb : δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2) ≤ lam := by
    have hP_ub := permNormalPrecond_le_add_sigmax_sq hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
    have hPv_ub : v ⬝ᵥ (P *ᵥ v) ≤
        (δ + (toEuclideanLin B).singularValues 0 ^ 2) * (v ⬝ᵥ v) := by
      have h := (Matrix.le_iff.mp hP_ub).dotProduct_mulVec_nonneg v
      rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul] at h
      exact h
    have hS_pd : S.PosDef := by
      rw [show S = Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
          (Pr.permMatrix ℝ)ᵀ from rfl, permMatrix_mul_mul_transpose]
      exact (posDef_approxNormalMatrix hQ A Pc hkc diag1 diag2 hρ hδ).submatrix Pr.injective
    have hS_lb : δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ S := by
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
      · rw [isHermitian_iff_isSymm]
        exact hS_pd.isHermitian.isSymm.sub (isSymm_one.smul δ)
      · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul]
        rw [show S = Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
            (Pr.permMatrix ℝ)ᵀ from rfl,
          ← scaledConstraint_mul_transpose_add_smul_one hQ A Pc Pr hkc diag1 diag2 hρ δ]
        have hBB : (B * Bᵀ).PosSemidef := by
          simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
        have hu := hBB.dotProduct_mulVec_nonneg u
        rw [star_trivial] at hu
        rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        linarith
    have hSv_lb : δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := by
      have h := (Matrix.le_iff.mp hS_lb).dotProduct_mulVec_nonneg v
      rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul] at h
      exact h
    have hSv_eq : v ⬝ᵥ (S *ᵥ v) = lam * (v ⬝ᵥ (P *ᵥ v)) := by
      rw [hSv, dotProduct_smul, smul_eq_mul]
    have hden_pos : 0 < δ + (toEuclideanLin B).singularValues 0 ^ 2 :=
      add_pos_of_pos_of_nonneg hδ (sq_nonneg _)
    have hvv_pos : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv0
    rw [div_le_iff₀ hden_pos]
    have hchain :
        δ * (v ⬝ᵥ v) ≤ lam * (δ + (toEuclideanLin B).singularValues 0 ^ 2) * (v ⬝ᵥ v) := by
      calc δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := hSv_lb
        _ = lam * (v ⬝ᵥ (P *ᵥ v)) := hSv_eq
        _ ≤ lam * ((δ + (toEuclideanLin B).singularValues 0 ^ 2) * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hPv_ub hlam_pos.le
        _ = lam * (δ + (toEuclideanLin B).singularValues 0 ^ 2) * (v ⬝ᵥ v) := by ring
    exact le_of_mul_le_mul_right hchain hvv_pos
  have hB21_gram : (B21 * B21ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B21
  have hB22_gram : (B22 * B22ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B22
  have hratio_ub : ∀ u : Fin (m - kr) → ℝ, u ≠ 0 →
      (u ⬝ᵥ ((B21 * B21ᵀ) *ᵥ u)) / (u ⬝ᵥ (M22t *ᵥ u)) ≤ upperRatio := by
    intro u hu0
    have hu_pos : 0 < u ⬝ᵥ u := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := u)).mpr hu0
    have hnum : u ⬝ᵥ ((B21 * B21ᵀ) *ᵥ u) ≤
        hB21_gram.isHermitian.isSymm.maxEigenvalue * (u ⬝ᵥ u) :=
      hB21_gram.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul u
    have hden : (δ + hB22_gram.isHermitian.isSymm.minEigenvalue) * (u ⬝ᵥ u) ≤
        u ⬝ᵥ (M22t *ᵥ u) := by
      rw [show M22t = droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ from rfl,
        droppedNormalBlock22_eq, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hmin := hB22_gram.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le u
      linarith
    have hne_kr : Nonempty (Fin (m - kr)) := by
      by_contra h0
      have h_empty : IsEmpty (Fin (m - kr)) := not_nonempty_iff.mp h0
      exact hu0 (funext fun x ↦ (h_empty.false x).elim)
    have hmin_nn : 0 ≤ hB22_gram.isHermitian.isSymm.minEigenvalue := by
      obtain ⟨e, he1, heig⟩ := hB22_gram.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
      have hnn := hB22_gram.dotProduct_mulVec_nonneg e
      rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, he1, mul_one] at hnn
      exact hnn
    have hmax_nn : 0 ≤ hB21_gram.isHermitian.isSymm.maxEigenvalue := by
      obtain ⟨e, he1, heig⟩ := hB21_gram.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
      have hnn := hB21_gram.dotProduct_mulVec_nonneg e
      rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, he1, mul_one] at hnn
      exact hnn
    have hden_pos : 0 < (δ + hB22_gram.isHermitian.isSymm.minEigenvalue) * (u ⬝ᵥ u) :=
      mul_pos (add_pos_of_pos_of_nonneg hδ hmin_nn) hu_pos
    have h1 : (u ⬝ᵥ ((B21 * B21ᵀ) *ᵥ u)) / (u ⬝ᵥ (M22t *ᵥ u)) ≤
        (hB21_gram.isHermitian.isSymm.maxEigenvalue * (u ⬝ᵥ u)) /
          ((δ + hB22_gram.isHermitian.isSymm.minEigenvalue) * (u ⬝ᵥ u)) :=
      div_le_div₀ (mul_nonneg hmax_nn hu_pos.le) hnum hden_pos hden
    have h2 : (hB21_gram.isHermitian.isSymm.maxEigenvalue * (u ⬝ᵥ u)) /
          ((δ + hB22_gram.isHermitian.isSymm.minEigenvalue) * (u ⬝ᵥ u)) = upperRatio := by
      change (hB21_gram.isHermitian.isSymm.maxEigenvalue * (u ⬝ᵥ u)) /
        ((δ + hB22_gram.isHermitian.isSymm.minEigenvalue) * (u ⬝ᵥ u)) =
        hB21_psd.isHermitian.isSymm.maxEigenvalue / (δ + hB22_psd.isHermitian.isSymm.minEigenvalue)
      rw [mul_div_mul_right _ _ hu_pos.ne']
    exact h1.trans_eq h2
  have hlam_ub_both : lam ≤ 2 + upperRatio := by
    by_cases hlam1 : lam ≤ 1
    · have hu_nn : 0 ≤ upperRatio := by
        by_cases hne_kr : Nonempty (Fin (m - kr))
        · have hmin_nn : 0 ≤ hB22_gram.isHermitian.isSymm.minEigenvalue := by
            obtain ⟨e, he1, heig⟩ :=
              hB22_gram.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
            have hnn := hB22_gram.dotProduct_mulVec_nonneg e
            rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, he1, mul_one] at hnn
            exact hnn
          have hmax_nn : 0 ≤ hB21_gram.isHermitian.isSymm.maxEigenvalue := by
            obtain ⟨e, he1, heig⟩ :=
              hB21_gram.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
            have hnn := hB21_gram.dotProduct_mulVec_nonneg e
            rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, he1, mul_one] at hnn
            exact hnn
          exact div_nonneg hmax_nn (add_pos_of_pos_of_nonneg hδ hmin_nn).le
        · have _ : IsEmpty (Fin (m - kr)) := not_nonempty_iff.mp hne_kr
          have h1 : hB21_gram.isHermitian.isSymm.maxEigenvalue = 0 := by
            rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
          have h2 : hB22_gram.isHermitian.isSymm.minEigenvalue = 0 := by
            rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
          change hB21_psd.isHermitian.isSymm.maxEigenvalue /
            (δ + hB22_psd.isHermitian.isSymm.minEigenvalue) ≥ 0
          have h1' : hB21_psd.isHermitian.isSymm.maxEigenvalue = 0 := h1
          have h2' : hB22_psd.isHermitian.isSymm.minEigenvalue = 0 := h2
          rw [h1', h2', zero_div]
      linarith
    · have hlam_gt1 : 1 < lam := lt_of_not_ge hlam1
      have hne1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam_gt1.ne'
      have hv1_eq : v1 = (lam - 1)⁻¹ • (M11⁻¹ *ᵥ (M21ᵀ *ᵥ v2)) := by
        have hM11_det : IsUnit M11.det := (isUnit_iff_isUnit_det M11).mp hM11_pd.isUnit
        have hM11v1 : (lam - 1) • (M11 *ᵥ v1) = M21ᵀ *ᵥ v2 := by
          ext a
          have ha := congrFun hb1 a
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
          linarith
        have hv1_lhs : (lam - 1) • v1 = M11⁻¹ *ᵥ (M21ᵀ *ᵥ v2) := by
          rw [← hM11v1, ← mulVec_smul, mulVec_mulVec, nonsing_inv_mul M11 hM11_det, one_mulVec]
        rw [← hv1_lhs, smul_smul, inv_mul_cancel₀ hne1, one_smul]
      have hv2_ne : v2 ≠ 0 := by
        intro hv20
        have hv10 : v1 = 0 := by rw [hv1_eq, hv20, mulVec_zero, mulVec_zero, smul_zero]
        apply hv0
        ext x
        have hx := congrFun hv_split ((finSplitEquiv hkr).symm x)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx
        rcases hxm : (finSplitEquiv hkr).symm x with a | b
        · simpa [hxm, hv10] using hx
        · simpa [hxm, hv20] using hx
      have hquad2 : v2 ⬝ᵥ (M21 *ᵥ v1) + v2 ⬝ᵥ (M22 *ᵥ v2) = lam * (v2 ⬝ᵥ (M22t *ᵥ v2)) := by
        have h := congrArg (v2 ⬝ᵥ ·) hb2
        simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using h
      have hM21_term : v2 ⬝ᵥ (M21 *ᵥ v1) =
          (lam - 1)⁻¹ * (v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2)) := by
        rw [hv1_eq, mulVec_smul, dotProduct_smul, smul_eq_mul]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      have hM22_term : v2 ⬝ᵥ (M22 *ᵥ v2) = v2 ⬝ᵥ (M22t *ᵥ v2) + v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2) := by
        have hadd : M22 = M22t + B21 * B21ᵀ := by
          rw [show M22t = droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ from rfl,
            droppedNormalBlock22_def]
          abel
        rw [hadd, add_mulVec, dotProduct_add]
      have hS_psd : (M21 * M11⁻¹ * M21ᵀ).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hM11_pd.inv.posSemidef.conjTranspose_mul_mul_same M21ᵀ
      have hS_nn : 0 ≤ v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2) := by
        simpa [star_trivial] using hS_psd.dotProduct_mulVec_nonneg v2
      have hM22t_pos : 0 < v2 ⬝ᵥ (M22t *ᵥ v2) := by
        simpa only [star_trivial] using hM22t_pd.dotProduct_mulVec_pos hv2_ne
      set a := (v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2)) / (v2 ⬝ᵥ (M22t *ᵥ v2))
      set b := (v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2)) / (v2 ⬝ᵥ (M22t *ᵥ v2))
      have ha_nn : 0 ≤ a := div_nonneg hS_nn hM22t_pos.le
      have hb_ub : b ≤ upperRatio := hratio_ub v2 hv2_ne
      have hquad_alg : a + (lam - 1) * (1 + b) = lam * (lam - 1) := by
        have hmul := congrArg (· * (lam - 1)) hquad2
        rw [hM21_term, hM22_term] at hmul
        have h_scaled :
            (v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2)) +
              (lam - 1) * (v2 ⬝ᵥ (M22t *ᵥ v2) + v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2)) =
              lam * (lam - 1) * (v2 ⬝ᵥ (M22t *ᵥ v2)) := by
          calc (v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2)) +
                (lam - 1) * (v2 ⬝ᵥ (M22t *ᵥ v2) + v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2))
              = ((lam - 1)⁻¹ * (v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2)) +
                  (v2 ⬝ᵥ (M22t *ᵥ v2) + v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2))) * (lam - 1) := by
                  field_simp [hne1]
            _ = lam * (v2 ⬝ᵥ (M22t *ᵥ v2)) * (lam - 1) := hmul
            _ = lam * (lam - 1) * (v2 ⬝ᵥ (M22t *ᵥ v2)) := by ring
        have h_div := congrArg (· / (v2 ⬝ᵥ (M22t *ᵥ v2))) h_scaled
        have ha_def : a * (v2 ⬝ᵥ (M22t *ᵥ v2)) = v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2) :=
          div_mul_cancel₀ _ hM22t_pos.ne'
        have hb_def : b * (v2 ⬝ᵥ (M22t *ᵥ v2)) = v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2) :=
          div_mul_cancel₀ _ hM22t_pos.ne'
        rw [← ha_def, ← hb_def] at h_div
        field_simp [hM22t_pos.ne'] at h_div
        exact h_div
      have hupper : lam ≤ 2 + b := by
        have ha_lt : a < 1 + b := by
          have hSchur_pos : 0 < v2 ⬝ᵥ (M22 *ᵥ v2) - v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2) := by
            let u : Fin m → ℝ :=
              Sum.elim (-(M11⁻¹ *ᵥ (M21ᵀ *ᵥ v2))) v2 ∘ (finSplitEquiv hkr).symm
            have hu_ne : u ≠ 0 := fun h0 ↦ by
              apply hv2_ne
              ext x
              have := congrFun h0 (finSplitEquiv hkr (Sum.inr x))
              simpa [u] using this
            have hS_pd : S.PosDef := by
              rw [show S = Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
                  (Pr.permMatrix ℝ)ᵀ from rfl, permMatrix_mul_mul_transpose]
              exact (posDef_approxNormalMatrix hQ A Pc hkc diag1 diag2 hρ hδ).submatrix Pr.injective
            have hu_pos : 0 < u ⬝ᵥ (S *ᵥ u) := by
              simpa [star_trivial] using hS_pd.dotProduct_mulVec_pos hu_ne
            have hu_eq : u ⬝ᵥ (S *ᵥ u) =
                v2 ⬝ᵥ (M22 *ᵥ v2) - v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2) := by
              set z1 := -(M11⁻¹ *ᵥ (M21ᵀ *ᵥ v2))
              have hcomp := congrArg (fun M ↦ Sum.elim z1 v2 ⬝ᵥ (M *ᵥ Sum.elim z1 v2)) hS_sub
              have hL : Sum.elim z1 v2 ⬝ᵥ
                  (S.submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ Sum.elim z1 v2) =
                  u ⬝ᵥ (S *ᵥ u) := by
                rw [submatrix_mulVec_equiv]
                have h1 := dotProduct_comp_equiv_symm (Sum.elim z1 v2) (S *ᵥ u)
                  (finSplitEquiv hkr).symm
                simp [u, z1] at h1 ⊢
              rw [hL, fromBlocks_mulVec] at hcomp
              have hM11_det : IsUnit M11.det := (isUnit_iff_isUnit_det M11).mp hM11_pd.isUnit
              have hz1_eq : M11 *ᵥ z1 + M21ᵀ *ᵥ v2 = 0 := by
                dsimp [z1]
                rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv M11 hM11_det, one_mulVec,
                  neg_add_cancel]
              have hR : Sum.elim z1 v2 ⬝ᵥ
                  Sum.elim (M11 *ᵥ (Sum.elim z1 v2 ∘ Sum.inl) + M21ᵀ *ᵥ (Sum.elim z1 v2 ∘ Sum.inr))
                    (M21 *ᵥ (Sum.elim z1 v2 ∘ Sum.inl) + M22 *ᵥ (Sum.elim z1 v2 ∘ Sum.inr)) =
                  v2 ⬝ᵥ (M22 *ᵥ v2) - v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2) := by
                have hlhs : Sum.elim z1 v2 ⬝ᵥ
                    Sum.elim (M11 *ᵥ z1 + M21ᵀ *ᵥ v2) (M21 *ᵥ z1 + M22 *ᵥ v2) =
                    z1 ⬝ᵥ (M11 *ᵥ z1 + M21ᵀ *ᵥ v2) + v2 ⬝ᵥ (M21 *ᵥ z1 + M22 *ᵥ v2) := by
                  simp [dotProduct, Fintype.sum_sum_type]
                simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
                rw [hlhs, hz1_eq, dotProduct_zero, zero_add, dotProduct_add]
                dsimp [z1]
                rw [mulVec_neg, dotProduct_neg]
                simp only [mulVec_mulVec, Matrix.mul_assoc]
                ring
              exact hcomp.trans hR
            linarith
          have hab : (1 + b - a) * (v2 ⬝ᵥ (M22t *ᵥ v2)) =
              v2 ⬝ᵥ (M22 *ᵥ v2) - v2 ⬝ᵥ ((M21 * M11⁻¹ * M21ᵀ) *ᵥ v2) := by
            dsimp [a, b]
            field_simp [hM22t_pos.ne']
            linarith
          have : 0 < 1 + b - a := by nlinarith
          linarith
        by_contra hgt
        push Not at hgt
        have hprod_pos : 0 < lam * (lam - (2 + b)) := mul_pos (by linarith) (by linarith)
        have hprod_eq : lam * (lam - (2 + b)) = a - (1 + b) := by
          calc lam * (lam - (2 + b))
              = lam * (lam - 1) - (lam - 1) * (1 + b) - (1 + b) := by ring
            _ = a - (1 + b) := by linarith [hquad_alg]
        linarith
      linarith
  refine ⟨fun _ _ ↦ ⟨hlam_lb, hlam_ub_both⟩, fun _ hkr0 ↦ ⟨?_, ?_⟩, fun hkc0 _ ↦ ⟨hlam_lb, ?_⟩⟩
  · have hv1_empty : IsEmpty (Fin kr) := by simp [hkr0]
    have hv1_0 : v1 = 0 := Subsingleton.elim _ _
    rw [hv1_0, mulVec_zero, zero_add] at hb2
    have hv2_ne : v2 ≠ 0 := by
      intro hv20
      apply hv0
      ext x
      have hx := congrFun hv_split ((finSplitEquiv hkr).symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx
      rcases hxm : (finSplitEquiv hkr).symm x with a | b
      · exact (hv1_empty.false a).elim
      · simpa [hxm, hv20] using hx
    have hdot := congrArg (v2 ⬝ᵥ ·) hb2
    rw [dotProduct_smul, smul_eq_mul] at hdot
    have hadd : M22 = M22t + B21 * B21ᵀ := by
      rw [show M22t = droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ from rfl,
        droppedNormalBlock22_def]
      abel
    rw [hadd, add_mulVec, dotProduct_add] at hdot
    have hM22t_pos : 0 < v2 ⬝ᵥ (M22t *ᵥ v2) := by
      simpa only [star_trivial] using hM22t_pd.dotProduct_mulVec_pos hv2_ne
    have hB21_nn : 0 ≤ v2 ⬝ᵥ ((B21 * B21ᵀ) *ᵥ v2) := by
      simpa [star_trivial] using hB21_gram.dotProduct_mulVec_nonneg v2
    rw [← div_eq_iff hM22t_pos.ne'] at hdot
    rw [← hdot, add_div, div_self hM22t_pos.ne']
    exact le_add_of_nonneg_right (div_nonneg hB21_nn hM22t_pos.le)
  · have hv1_empty : IsEmpty (Fin kr) := by simp [hkr0]
    have hv1_0 : v1 = 0 := Subsingleton.elim _ _
    rw [hv1_0, mulVec_zero, zero_add] at hb2
    have hv2_ne : v2 ≠ 0 := by
      intro hv20
      apply hv0
      ext x
      have hx := congrFun hv_split ((finSplitEquiv hkr).symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx
      rcases hxm : (finSplitEquiv hkr).symm x with a | b
      · exact (hv1_empty.false a).elim
      · simpa [hxm, hv20] using hx
    have hdot := congrArg (v2 ⬝ᵥ ·) hb2
    rw [dotProduct_smul, smul_eq_mul] at hdot
    have hadd : M22 = M22t + B21 * B21ᵀ := by
      rw [show M22t = droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ from rfl,
        droppedNormalBlock22_def]
      abel
    rw [hadd, add_mulVec, dotProduct_add] at hdot
    have hM22t_pos : 0 < v2 ⬝ᵥ (M22t *ᵥ v2) := by
      simpa only [star_trivial] using hM22t_pd.dotProduct_mulVec_pos hv2_ne
    rw [← div_eq_iff hM22t_pos.ne'] at hdot
    rw [← hdot, add_div, div_self hM22t_pos.ne']
    exact add_le_add_right (hratio_ub v2 hv2_ne) 1
  · have hB21_0 : B21 = 0 := by
      subst hkc0
      ext a b
      exact Fin.elim0 b
    have hmax_0 : hB21_gram.isHermitian.isSymm.maxEigenvalue = 0 := by
      have h0 : B21 * B21ᵀ = 0 := by rw [hB21_0, Matrix.zero_mul]
      by_cases hne_kr : Nonempty (Fin (m - kr))
      · refine le_antisymm ?_ ?_
        · refine hB21_gram.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
          simp [h0]
        · obtain ⟨e, he1, heig⟩ :=
            hB21_gram.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
          have hnn := hB21_gram.dotProduct_mulVec_nonneg e
          rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, he1, mul_one] at hnn
          exact hnn
      · have _ : IsEmpty (Fin (m - kr)) := not_nonempty_iff.mp hne_kr
        rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    have hup_0 : upperRatio = 0 := by
      change hB21_psd.isHermitian.isSymm.maxEigenvalue /
        (δ + hB22_psd.isHermitian.isSymm.minEigenvalue) = 0
      have hmax_0' : hB21_psd.isHermitian.isSymm.maxEigenvalue = 0 := hmax_0
      rw [hmax_0', zero_div]
    linarith

/-- **Spectral Analysis of the Preconditioned Regularized Normal Equations**:
For any positive semidefinite `Q`, constraint matrix `A`, permutations `Pc`, `Pr`, drop counts
`kc ≤ n`, `kr ≤ m`, diagonal approximation flags `diag1, diag2`, and regularization parameters
`0 < ρ`, `0 < δ`, the preconditioned normal equations matrix
$P_{NE,(k_c, k_r)}^{-1} \mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$ (similar to the symmetric
positive definite matrix `symmNormalPrecond`) has at least $\max\{m - (2k_r + k_c), 0\}$ eigenvalues
equal to `1` (counted with multiplicity via `charpoly.roots`), and all remaining eigenvalues lie in:
- $[\delta / (\delta + \sigma_{\max}(B)^2), 2 + \lambda_{\max}(B_{21}B_{21}^\top) /
  (\delta + \lambda_{\min}(B_{22}B_{22}^\top))]$ when `kc > 0` and `kr > 0`,
- $[1, 1 + \lambda_{\max}(B_{21}B_{21}^\top) /
  (\delta + \lambda_{\min}(B_{22}B_{22}^\top))]$ when `kc > 0` and `kr = 0`,
- $[\delta / (\delta + \sigma_{\max}(B)^2), 2]$ when `kc = 0` and `kr > 0`. -/
theorem spectral_analysis_normalPrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
    let B21 := scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
    let B22 := scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ
    let hB21_psd : (B21 * B21ᵀ).PosSemidef :=
      (conjTranspose_eq_transpose_of_trivial B21) ▸ posSemidef_self_mul_conjTranspose B21
    let hB22_psd : (B22 * B22ᵀ).PosSemidef :=
      (conjTranspose_eq_transpose_of_trivial B22) ▸ posSemidef_self_mul_conjTranspose B22
    let upperRatio :=
      hB21_psd.isHermitian.isSymm.maxEigenvalue /
      (δ + hB22_psd.isHermitian.isSymm.minEigenvalue)
    m - (2 * kr + kc) ≤
      Multiset.count (1 : ℝ)
        ((permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
          (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
            (Pr.permMatrix ℝ)ᵀ)).charpoly.roots ∧
      (∀ i : Fin m,
        (0 < kc → 0 < kr →
          hT.eigenvalues i ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2))
            (2 + upperRatio)) ∧
        (0 < kc → kr = 0 →
          hT.eigenvalues i ∈ Set.Icc 1 (1 + upperRatio)) ∧
        (kc = 0 → 0 < kr →
          hT.eigenvalues i ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2)) := by
  intro hT B B21 B22 hB21_psd hB22_psd upperRatio
  refine ⟨?_, eigenvalue_mem_interval_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ⟩
  rw [← symmNormalPrecond_charpoly_eq_leftPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ,
    hT.roots_charpoly_eq_eigenvalues]
  have hcount :
      Multiset.count (1 : ℝ) (Multiset.map (RCLike.ofReal ∘ hT.eigenvalues) Finset.univ.val) =
        (Finset.univ.filter fun i : Fin m ↦ hT.eigenvalues i = 1).card := by
    rw [Multiset.count_map]
    simp only [Finset.card_def, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    congr 1
    exact Multiset.filter_congr fun i _ ↦ eq_comm
  rw [hcount]
  exact card_eigenvalues_one_le_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ

/-! ### 2. Implicit $LDL^\top$-Based Normal Equations Preconditioner (Section 2.2) -/

/-- Reduced constraint matrix $A^{(:,\mathcal{B})}$ obtained by keeping the last `n - kc` columns of
$A \mathscr{P}_c$ (i.e., dropping the `kc` columns in $\mathcal{N}$). -/
def permReducedConstraint {n m kc : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) : Matrix (Fin m) (Fin (n - kc)) ℝ :=
  (A * Pc.permMatrix ℝ).submatrix id (finSplitEquiv hkc ∘ Sum.inr)

/-- Definitional unfolding of `permReducedConstraint`. -/
theorem permReducedConstraint_def {n m kc : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    permReducedConstraint A Pc hkc =
      (A * Pc.permMatrix ℝ).submatrix id (finSplitEquiv hkc ∘ Sum.inr) := by
  rfl

/-- Inverse regularized Hessian on the kept block $\mathcal{B}$,
$\widehat{G}^{(\mathcal{B},\mathcal{B})} = (\widehat{Q}_2 + \rho I_{n - k_c})^{-1}$. -/
noncomputable def permApproxInvHessianBlock2 {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin (n - kc)) (Fin (n - kc)) ℝ :=
  (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)⁻¹

/-- Definitional unfolding of `permApproxInvHessianBlock2`. -/
theorem permApproxInvHessianBlock2_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag2 : Bool) (ρ : ℝ) :
    permApproxInvHessianBlock2 Q Pc hkc diag2 ρ =
      (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)⁻¹ := by
  rfl

/-- Column-dropping normal equations preconditioner
$P_{NE,(|\mathcal{N}|, 0)} = A^{(:,\mathcal{B})} \widehat{G}^{(\mathcal{B},\mathcal{B})}
(A^{(:,\mathcal{B})})^\top + \delta I_m$. -/
noncomputable def permNormalPrecondColOnly {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) (ρ δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  permReducedConstraint A Pc hkc * permApproxInvHessianBlock2 Q Pc hkc diag2 ρ *
    (permReducedConstraint A Pc hkc)ᵀ + δ • 1

/-- Definitional unfolding of `permNormalPrecondColOnly`. -/
theorem permNormalPrecondColOnly_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) (ρ δ : ℝ) :
    permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ =
      permReducedConstraint A Pc hkc * permApproxInvHessianBlock2 Q Pc hkc diag2 ρ *
        (permReducedConstraint A Pc hkc)ᵀ + δ • 1 := by
  rfl

/-- Positive definiteness of `permNormalPrecondColOnly` for `0 < ρ` and `0 < δ`. -/
theorem posDef_permNormalPrecondColOnly {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ).PosDef := by
  rw [permNormalPrecondColOnly_def, add_comm]
  have hG2 : (permApproxInvHessianBlock2 Q Pc hkc diag2 ρ).PosDef := by
    rw [permApproxInvHessianBlock2_def, approxHessianBlock2_def]
    exact (posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc) hρ).inv
  exact (PosDef.one.smul hδ).add_posSemidef
    (posSemidef_mul_posSemidef_mul_transpose hG2.posSemidef (permReducedConstraint A Pc hkc))

/-- Identification of the column-dropping preconditioner `permNormalPrecond` (with `Pr = 1`,
`kr = 0`) and `permNormalPrecondColOnly`. -/
theorem permNormalPrecond_kr_zero_eq_permNormalPrecondColOnly {n m kc : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (δ : ℝ) :
    permNormalPrecond Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ δ =
      permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ := by
  rw [permNormalPrecond_kr_zero, droppedNormalBlock22_eq, permNormalPrecondColOnly_def]
  set G := approxInvHessian Q Pc hkc diag1 diag2 ρ
  set G1 := (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1)⁻¹
  set G2 := permApproxInvHessianBlock2 Q Pc hkc diag2 ρ
  have hG1_pd : G1.PosDef := by
    rw [show G1 = (blockDiagChoice diag1 (hessianBlock1 Q Pc hkc) + ρ • 1)⁻¹ from by
      simp [G1, approxHessianBlock1_def]]
    exact (posDef_blockDiagChoice_add_smul_one diag1 (posSemidef_hessianBlock1 hQ Pc hkc) hρ).inv
  have hG2_pd : G2.PosDef := by
    rw [show G2 = (blockDiagChoice diag2 (hessianBlock2 Q Pc hkc) + ρ • 1)⁻¹ from by
      simp [G2, permApproxInvHessianBlock2_def, approxHessianBlock2_def]]
    exact (posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc) hρ).inv
  let e := finSplitEquiv hkc
  let S := Pc.permMatrix ℝ *
    (Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm *
    (Pc.permMatrix ℝ)ᵀ
  have hS_psd : S.PosSemidef := by
    rw [show S = Pc.permMatrix ℝ *
        (Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm *
        (Pc.permMatrix ℝ)ᵀ from rfl, permMatrix_mul_mul_transpose]
    have hfb : (Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
      · have hs1 : (CFC.sqrt G1).IsSymm := by
          rw [← isHermitian_iff_isSymm]
          exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G1)).isHermitian
        have hs2 : (CFC.sqrt G2).IsSymm := by
          rw [← isHermitian_iff_isSymm]
          exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G2)).isHermitian
        rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
          hs1.eq, hs2.eq]
      · rw [star_trivial]
        have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (a | b) <;> rfl
        rw [hz, fromBlocks_mulVec]
        simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr]
        have h1 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G1)).dotProduct_mulVec_nonneg
          (z ∘ Sum.inl)
        have h2 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G2)).dotProduct_mulVec_nonneg
          (z ∘ Sum.inr)
        rw [star_trivial] at h1 h2
        exact add_nonneg h1 h2
    exact (hfb.submatrix e.symm).submatrix Pc
  have hS_sq : S * S = G := by
    have hsq1 : CFC.sqrt G1 * CFC.sqrt G1 = G1 :=
      CFC.sqrt_mul_sqrt_self G1 hG1_pd.posSemidef.nonneg
    have hsq2 : CFC.sqrt G2 * CFC.sqrt G2 = G2 :=
      CFC.sqrt_mul_sqrt_self G2 hG2_pd.posSemidef.nonneg
    have hmid :
        ((Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm) *
        ((Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm) =
        (Matrix.fromBlocks G1 0 0 G2).submatrix e.symm e.symm := by
      rw [submatrix_mul_equiv _ _ e.symm e.symm e.symm, fromBlocks_multiply]
      simp [hsq1, hsq2]
    calc S * S
        = Pc.permMatrix ℝ *
            (((Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm) *
            ((Pc.permMatrix ℝ)ᵀ * Pc.permMatrix ℝ) *
            ((Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm)) *
            (Pc.permMatrix ℝ)ᵀ := by simp only [S, Matrix.mul_assoc]
      _ = Pc.permMatrix ℝ * (Matrix.fromBlocks G1 0 0 G2).submatrix e.symm e.symm *
            (Pc.permMatrix ℝ)ᵀ := by
          rw [permMatrix_transpose_mul_self, Matrix.mul_one, hmid]
      _ = G := (approxInvHessian_eq_perm_fromBlocks hQ Pc hkc diag1 diag2 hρ).symm
  have hG_pd := posDef_approxInvHessian hQ Pc hkc diag1 diag2 hρ
  have hsqrt_eq : CFC.sqrt G = S :=
    (CFC.sqrt_eq_iff G S hG_pd.posSemidef.nonneg hS_psd.nonneg).mpr hS_sq
  have hB_sub : (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ).submatrix
      (finCongr (Nat.sub_zero m).symm) id =
      permReducedConstraint A Pc hkc * CFC.sqrt G2 := by
    have hSP : S * Pc.permMatrix ℝ = Pc.permMatrix ℝ *
        (Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm := by
      simp only [S, Matrix.mul_assoc, permMatrix_transpose_mul_self, Matrix.mul_one]
    have hmul_eq : A * CFC.sqrt G * Pc.permMatrix ℝ = A * Pc.permMatrix ℝ *
        (Matrix.fromBlocks (CFC.sqrt G1) 0 0 (CFC.sqrt G2)).submatrix e.symm e.symm := by
      rw [hsqrt_eq, Matrix.mul_assoc A S (Pc.permMatrix ℝ), hSP, ← Matrix.mul_assoc A]
    ext i j
    have hidx : finSplitEquiv (Nat.zero_le m) (Sum.inr (finCongr (Nat.sub_zero m).symm i)) = i := by
      ext; simp [finSplitEquiv_def]
    rw [Matrix.submatrix_apply, scaledBlock22_def, Matrix.submatrix_apply, scaledConstraint_def,
      permMatrix_one, Matrix.one_mul, Function.comp_apply, hidx]
    have hpt := congrFun (congrFun hmul_eq i) (e (Sum.inr j))
    dsimp only [Function.comp_apply, id_eq] at hpt ⊢
    rw [hpt, permReducedConstraint_def]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
    simp [e]
  have hB22_gram :
      ((scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ *
        (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ)ᵀ).submatrix
        (finCongr (Nat.sub_zero m).symm) (finCongr (Nat.sub_zero m).symm)) =
      permReducedConstraint A Pc hkc * G2 * (permReducedConstraint A Pc hkc)ᵀ := by
    have hmul_sub : (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ *
        (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ)ᵀ).submatrix
        (finCongr (Nat.sub_zero m).symm) (finCongr (Nat.sub_zero m).symm) =
        (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ).submatrix
          (finCongr (Nat.sub_zero m).symm) id *
        ((scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ).submatrix
          (finCongr (Nat.sub_zero m).symm) id)ᵀ := by
      rw [transpose_submatrix]
      exact submatrix_mul _ _ _ id _ Function.bijective_id
    rw [hmul_sub, hB_sub, transpose_mul]
    have hsq2 : CFC.sqrt G2 * (CFC.sqrt G2)ᵀ = G2 :=
      hG2_pd.posSemidef.sqrt_mul_transpose_sqrt
    calc (permReducedConstraint A Pc hkc * CFC.sqrt G2) *
          ((CFC.sqrt G2)ᵀ * (permReducedConstraint A Pc hkc)ᵀ)
        = permReducedConstraint A Pc hkc * (CFC.sqrt G2 * (CFC.sqrt G2)ᵀ) *
            (permReducedConstraint A Pc hkc)ᵀ := by simp only [Matrix.mul_assoc]
      _ = permReducedConstraint A Pc hkc * G2 * (permReducedConstraint A Pc hkc)ᵀ := by
          rw [hsq2]
  have hgram_eq :
      (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ *
        (scaledBlock22 Q A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ)ᵀ).submatrix
        (finCongr (Nat.sub_zero m).symm) (finCongr (Nat.sub_zero m).symm) =
      permReducedConstraint A Pc hkc * G2 * (permReducedConstraint A Pc hkc)ᵀ := hB22_gram
  ext i j
  have h1 := congrFun (congrFun hgram_eq i) j
  rw [Matrix.submatrix_apply] at h1
  rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply, h1]
  simp [Matrix.one_apply]

/-- Implicit saddle-point matrix $\widetilde{P}_{NE}$ used in the $LDL^\top$ preconditioner:
$\widetilde{P}_{NE} = \begin{bmatrix} -(\widehat{Q}_2 + \rho I_{n - k_c}) &
(A^{(:,\mathcal{B})})^\top \\ A^{(:,\mathcal{B})} & \delta I_m \end{bmatrix}$. -/
def ldlPrecondSaddle {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin (n - kc) ⊕ Fin m) (Fin (n - kc) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-(approxHessianBlock2 Q Pc hkc diag2 + ρ • 1))
    (permReducedConstraint A Pc hkc)ᵀ (permReducedConstraint A Pc hkc) (δ • 1)

/-- Definitional unfolding of `ldlPrecondSaddle`. -/
theorem ldlPrecondSaddle_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) (ρ δ : ℝ) :
    ldlPrecondSaddle Q A Pc hkc diag2 ρ δ =
      Matrix.fromBlocks (-(approxHessianBlock2 Q Pc hkc diag2 + ρ • 1))
        (permReducedConstraint A Pc hkc)ᵀ (permReducedConstraint A Pc hkc) (δ • 1) := by
  rfl

/-- Symmetry of `ldlPrecondSaddle` when `Q` is symmetric. -/
theorem isSymm_ldlPrecondSaddle {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) (ρ δ : ℝ) : (ldlPrecondSaddle Q A Pc hkc diag2 ρ δ).IsSymm := by
  have hB2 : (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1).IsSymm := by
    rw [approxHessianBlock2_def]
    refine IsSymm.add (isSymm_blockDiagChoice diag2 ?_) (isSymm_one.smul ρ)
    rw [hessianBlock2_def, IsSymm, transpose_submatrix, transpose_mul, transpose_mul,
      transpose_transpose, hQ.eq, Matrix.mul_assoc]
  rw [ldlPrecondSaddle_def, IsSymm, fromBlocks_transpose, transpose_neg, transpose_transpose,
    hB2.eq, (isSymm_one.smul δ).eq]

/-- Nonsingularity (`IsUnit`) of `ldlPrecondSaddle` for positive semidefinite `Q` and
`0 < ρ`, `0 < δ`. -/
theorem isUnit_ldlPrecondSaddle {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    IsUnit (ldlPrecondSaddle Q A Pc hkc diag2 ρ δ) := by
  refine mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  have hsub : ldlPrecondSaddle Q A Pc hkc diag2 ρ δ *ᵥ
      Sum.elim ((u - v) ∘ Sum.inl) ((u - v) ∘ Sum.inr) =
      Sum.elim (0 : Fin (n - kc) → ℝ) (0 : Fin m → ℝ) := by
    have heq : Sum.elim ((u - v) ∘ Sum.inl) ((u - v) ∘ Sum.inr) = u - v := by
      ext (a | b) <;> rfl
    have hz : (0 : Fin (n - kc) ⊕ Fin m → ℝ) =
        Sum.elim (0 : Fin (n - kc) → ℝ) (0 : Fin m → ℝ) := by
      ext (a | b) <;> rfl
    rw [heq, mulVec_sub, huv, sub_self, hz]
  have hF := (posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc)
    hρ).isUnit
  have hsub' : Matrix.fromBlocks (-(blockDiagChoice diag2 (hessianBlock2 Q Pc hkc) + ρ • 1))
      (permReducedConstraint A Pc hkc)ᵀ (permReducedConstraint A Pc hkc) (δ • 1) *ᵥ
      Sum.elim ((u - v) ∘ Sum.inl) ((u - v) ∘ Sum.inr) =
      Sum.elim (0 : Fin (n - kc) → ℝ) (0 : Fin m → ℝ) := by
    simpa [ldlPrecondSaddle_def, approxHessianBlock2_def] using hsub
  obtain ⟨hw2, hw1⟩ := (general_saddle_mulVec_eq_iff hF (permReducedConstraint A Pc hkc) δ
    ((u - v) ∘ Sum.inl) (0 : Fin (n - kc) → ℝ) ((u - v) ∘ Sum.inr) (0 : Fin m → ℝ)).mp hsub'
  simp only [mulVec_zero, add_zero] at hw2
  have hP := (posDef_permNormalPrecondColOnly hQ A Pc hkc diag2 hρ hδ).isUnit
  have hw2_0 : (u - v) ∘ Sum.inr = 0 :=
    (mulVec_injective_iff_isUnit.mpr hP) (by simpa [permNormalPrecondColOnly_def,
      permApproxInvHessianBlock2_def, approxHessianBlock2_def] using hw2)
  rw [hw2_0, mulVec_zero, sub_zero, mulVec_zero] at hw1
  refine sub_eq_zero.mp ?_
  ext (a | b)
  · exact congrFun hw1 a
  · exact congrFun hw2_0 b

/-- Exact Schur equivalence for the $LDL^\top$ saddle-point solve:
$\widetilde{P}_{NE} (w_1, w_2)^\top = (0, y)^\top$ if and only if
$w_2 = P_{NE,(|\mathcal{N}|, 0)}^{-1} y$ and
$w_1 = (\widehat{Q}_2 + \rho I_{n - k_c})^{-1} (A^{(:,\mathcal{B})})^\top w_2$. -/
theorem ldlPrecondSaddle_solve_eq {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (w₁ : Fin (n - kc) → ℝ) (w₂ y : Fin m → ℝ) :
    ldlPrecondSaddle Q A Pc hkc diag2 ρ δ *ᵥ Sum.elim w₁ w₂ =
        Sum.elim (0 : Fin (n - kc) → ℝ) y ↔
      w₂ = (permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ)⁻¹ *ᵥ y ∧
        w₁ = permApproxInvHessianBlock2 Q Pc hkc diag2 ρ *ᵥ
          ((permReducedConstraint A Pc hkc)ᵀ *ᵥ w₂) := by
  have hF := (posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc)
    hρ).isUnit
  rw [ldlPrecondSaddle_def, approxHessianBlock2_def, general_saddle_mulVec_eq_iff hF]
  simp only [mulVec_zero, add_zero, sub_zero]
  rw [← approxHessianBlock2_def, ← permApproxInvHessianBlock2_def, ← permNormalPrecondColOnly_def]
  have hP_det : IsUnit (permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_permNormalPrecondColOnly hQ A Pc hkc diag2 hρ hδ).isUnit
  constructor
  · rintro ⟨hw2, hw1⟩
    refine ⟨?_, hw1⟩
    rw [← hw2, mulVec_mulVec, nonsing_inv_mul _ hP_det, one_mulVec]
  · rintro ⟨rfl, hw1⟩
    exact ⟨by rw [mulVec_mulVec, mul_nonsing_inv _ hP_det, one_mulVec], hw1⟩

/-- Quasi-definite block $L D L^\top$ factorization of $\widetilde{P}_{NE}$ (Vanderbei):
for positive semidefinite `Q` and `0 < ρ`, `0 < δ`, $\widetilde{P}_{NE}$ admits an explicit
unit-lower-triangular block $L D L^\top$ factorization $\widetilde{P}_{NE} = L D L^\top$
(in block-index order `(a | b)` where `Sum.inl a` precedes `Sum.inr b` via `Sum.Lex`) where
$D = \mathrm{diag}(-D_1, D_2)$ with $D_1 > 0$ and $D_2 > 0$. -/
theorem ldlPrecondSaddle_factorization {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (L : Matrix (Fin (n - kc) ⊕ Fin m) (Fin (n - kc) ⊕ Fin m) ℝ)
      (d : Fin (n - kc) ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ = ldlPrecondSaddle Q A Pc hkc diag2 ρ δ := by
  have hF_pd : (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1).PosDef := by
    rw [approxHessianBlock2_def]
    exact posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc) hρ
  have hP_pd : (permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ).PosDef :=
    posDef_permNormalPrecondColOnly hQ A Pc hkc diag2 hρ hδ
  let L₁ := LDL.lower hF_pd
  let D₁ := LDL.diagEntries hF_pd
  let L₂ := LDL.lower hP_pd
  let D₂ := LDL.diagEntries hP_pd
  let B := permReducedConstraint A Pc hkc
  let F := approxHessianBlock2 Q Pc hkc diag2 + ρ • 1
  let L₂₁ := -B * (L₁ᵀ)⁻¹ * (LDL.diag hF_pd)⁻¹
  let L : Matrix (Fin (n - kc) ⊕ Fin m) (Fin (n - kc) ⊕ Fin m) ℝ :=
    Matrix.fromBlocks L₁ 0 L₂₁ L₂
  let d : Fin (n - kc) ⊕ Fin m → ℝ := Sum.elim (-D₁) D₂
  refine ⟨L, d, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : toLex (ofLex i) < toLex (ofLex j) := by
      simpa only [toLex_ofLex] using (OrderDual.toDual_lt_toDual.mp hij)
    rcases hi : ofLex i with a | b <;> rcases hj : ofLex j with a' | b'
    · have hij'' : toLex (Sum.inl a : Fin (n - kc) ⊕ Fin m) <
          toLex (Sum.inl a' : Fin (n - kc) ⊕ Fin m) := by simpa [hi, hj] using hij'
      have ha : a < a' := Sum.Lex.inl_lt_inl_iff.mp hij''
      change L (ofLex i) (ofLex j) = 0
      rw [hi, hj]
      exact LDL.isLowerTriangular_lower hF_pd (OrderDual.toDual_lt_toDual.mpr ha)
    · change L (ofLex i) (ofLex j) = 0
      rw [hi, hj]
      exact rfl
    · simp [hi, hj] at hij'
    · have hij'' : toLex (Sum.inr b : Fin (n - kc) ⊕ Fin m) <
          toLex (Sum.inr b' : Fin (n - kc) ⊕ Fin m) := by simpa [hi, hj] using hij'
      have hb : b < b' := Sum.Lex.inr_lt_inr_iff.mp hij''
      change L (ofLex i) (ofLex j) = 0
      rw [hi, hj]
      exact LDL.isLowerTriangular_lower hP_pd (OrderDual.toDual_lt_toDual.mpr hb)
  · rintro (a | b)
    · exact LDL.lower_apply_diag hF_pd a
    · exact LDL.lower_apply_diag hP_pd b
  · rintro (a | b)
    · exact Or.inl ⟨a, rfl, neg_lt_zero.mpr (LDL.diagEntries_pos hF_pd a)⟩
    · exact Or.inr ⟨b, rfl, LDL.diagEntries_pos hP_pd b⟩
  · have hD_eq : Matrix.diagonal d =
        Matrix.fromBlocks (-LDL.diag hF_pd) 0 0 (LDL.diag hP_pd) := by
      ext (a | b) (a' | b')
      · by_cases h : a = a' <;> simp [d, D₁, LDL.diag, Matrix.diagonal, h]
      · simp [d, Matrix.diagonal]
      · simp [d, Matrix.diagonal]
      · by_cases h : b = b' <;> simp [d, D₂, LDL.diag, Matrix.diagonal, h]
    have hF_fac : L₁ * LDL.diag hF_pd * L₁ᵀ = F := by
      simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hF_pd
    have hP_fac : L₂ * LDL.diag hP_pd * L₂ᵀ = permNormalPrecondColOnly Q A Pc hkc diag2 ρ δ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hP_pd
    have hL1_det : IsUnit L₁.det := by
      have htri : L₁.IsLowerTriangular := LDL.isLowerTriangular_lower hF_pd
      have hdet1 : L₁.det = 1 := by
        rw [det_of_isLowerTriangular L₁ htri]
        simp [L₁, LDL.lower_apply_diag]
      rw [hdet1]; exact isUnit_one
    have hL1T_det : IsUnit (L₁ᵀ).det := by rw [det_transpose]; exact hL1_det
    have hD1_pd : (LDL.diag hF_pd).PosDef := by
      rw [LDL.diag_eq_lowerInv_conj]
      exact hF_pd.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_of_invertible (LDL.lowerInv hF_pd))
    have hD1_det : IsUnit (LDL.diag hF_pd).det := (isUnit_iff_isUnit_det _).mp hD1_pd.isUnit
    have hD1_sym : (LDL.diag hF_pd)ᵀ = LDL.diag hF_pd := hD1_pd.isHermitian.isSymm.eq
    have hD1_inv_sym : ((LDL.diag hF_pd)⁻¹)ᵀ = (LDL.diag hF_pd)⁻¹ := by
      rw [transpose_nonsing_inv, hD1_sym]
    have hL21_T : L₂₁ᵀ = -((LDL.diag hF_pd)⁻¹ * (L₁⁻¹ * Bᵀ)) := by
      dsimp [L₂₁]
      rw [transpose_mul, transpose_mul, transpose_neg, hD1_inv_sym, transpose_nonsing_inv,
        transpose_transpose, Matrix.mul_neg, Matrix.mul_neg]
    have hF_inv : (L₁ᵀ)⁻¹ * (LDL.diag hF_pd)⁻¹ * L₁⁻¹ = F⁻¹ := by
      have hmul : (L₁ * LDL.diag hF_pd * L₁ᵀ) * ((L₁ᵀ)⁻¹ * (LDL.diag hF_pd)⁻¹ * L₁⁻¹) = 1 := by
        calc (L₁ * LDL.diag hF_pd * L₁ᵀ) * ((L₁ᵀ)⁻¹ * (LDL.diag hF_pd)⁻¹ * L₁⁻¹)
            = L₁ * LDL.diag hF_pd * (L₁ᵀ * (L₁ᵀ)⁻¹) * (LDL.diag hF_pd)⁻¹ * L₁⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = L₁ * (LDL.diag hF_pd * (LDL.diag hF_pd)⁻¹) * L₁⁻¹ := by
              rw [mul_nonsing_inv _ hL1T_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = L₁ * L₁⁻¹ := by rw [mul_nonsing_inv _ hD1_det, Matrix.mul_one]
          _ = 1 := mul_nonsing_inv _ hL1_det
      rw [hF_fac] at hmul
      exact (Matrix.inv_eq_right_inv hmul).symm
    rw [hD_eq, show L = Matrix.fromBlocks L₁ 0 L₂₁ L₂ from rfl, fromBlocks_transpose,
      transpose_zero, fromBlocks_multiply, fromBlocks_multiply, ldlPrecondSaddle_def]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h11 : L₁ * (-LDL.diag hF_pd) * L₁ᵀ = -F := by
      rw [Matrix.mul_neg, Matrix.neg_mul, hF_fac]
    have h12 : L₁ * (-LDL.diag hF_pd) * L₂₁ᵀ = Bᵀ := by
      rw [hL21_T]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      calc L₁ * LDL.diag hF_pd * ((LDL.diag hF_pd)⁻¹ * (L₁⁻¹ * Bᵀ))
          = L₁ * (LDL.diag hF_pd * (LDL.diag hF_pd)⁻¹) * (L₁⁻¹ * Bᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (L₁ * L₁⁻¹) * Bᵀ := by
            rw [mul_nonsing_inv _ hD1_det, Matrix.mul_one, Matrix.mul_assoc]
        _ = Bᵀ := by rw [mul_nonsing_inv _ hL1_det, Matrix.one_mul]
    have h21 : L₂₁ * (-LDL.diag hF_pd) * L₁ᵀ = B := by
      dsimp [L₂₁]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      calc B * (L₁ᵀ)⁻¹ * (LDL.diag hF_pd)⁻¹ * LDL.diag hF_pd * L₁ᵀ
          = B * (L₁ᵀ)⁻¹ * ((LDL.diag hF_pd)⁻¹ * LDL.diag hF_pd) * L₁ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = B * ((L₁ᵀ)⁻¹ * L₁ᵀ) := by
            rw [nonsing_inv_mul _ hD1_det, Matrix.mul_one, Matrix.mul_assoc]
        _ = B := by rw [nonsing_inv_mul _ hL1T_det, Matrix.mul_one]
    have h22 : L₂₁ * (-LDL.diag hF_pd) * L₂₁ᵀ + L₂ * LDL.diag hP_pd * L₂ᵀ = δ • 1 := by
      have hterm1 : L₂₁ * (-LDL.diag hF_pd) * L₂₁ᵀ = -(B * F⁻¹ * Bᵀ) := by
        calc L₂₁ * (-LDL.diag hF_pd) * L₂₁ᵀ
            = -(B * L₁ᵀ⁻¹ * (LDL.diag hF_pd)⁻¹ * LDL.diag hF_pd *
                ((LDL.diag hF_pd)⁻¹ * (L₁⁻¹ * Bᵀ))) := by
              rw [hL21_T]
              simp [L₂₁, Matrix.mul_assoc]
          _ = -(B * ((L₁ᵀ)⁻¹ * ((LDL.diag hF_pd)⁻¹ * LDL.diag hF_pd) *
                (LDL.diag hF_pd)⁻¹ * L₁⁻¹) * Bᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = -(B * ((L₁ᵀ)⁻¹ * (LDL.diag hF_pd)⁻¹ * L₁⁻¹) * Bᵀ) := by
              rw [nonsing_inv_mul _ hD1_det, Matrix.mul_one]
          _ = -(B * F⁻¹ * Bᵀ) := by rw [hF_inv]
      rw [hterm1, hP_fac]
      change -(B * F⁻¹ * Bᵀ) + (B * F⁻¹ * Bᵀ + δ • 1) = δ • 1
      abel
    rw [h11, h12, h21, h22]

end Papers.arxiv_2107_06822
