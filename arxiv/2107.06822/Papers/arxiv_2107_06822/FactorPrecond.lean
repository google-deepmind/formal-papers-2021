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

public import Papers.arxiv_2107_06822.PreconditionerSpectral

import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Factorization-Based Preconditioners for Regularized Saddle-Point Systems (Section 3.2)

This module formalizes Section 3.2 (and the arbitrary-symmetric-permutation quasi-definite
$LDL^\top$ property cited in Section 2.2) of Jacek Gondzio, Spyridon Pougkakiotis, and John W.
Pearson, *"General-purpose preconditioning for regularized interior point methods"*
(`arXiv:2107.06822v2`), under standard Lean axioms.

## Main declarations

- Block and arbitrarily permuted quasi-definite $LDL^\top$ factorizations:
  `fromBlocks_quasiDef_factorization`, `saddleMatrix_factorization`,
  `perm_fromBlocks_quasiDef_factorization`, `perm_ldlPrecondSaddle_factorization`,
  `perm_saddleMatrix_factorization`.
- Factorization preconditioner $P_K = L |D|^{1/2}$, positive definiteness of $P_K P_K^\top$, and
  exact $\{-1, 1\}$ spectrum: `factorPrecond`, `isUnit_factorPrecond`,
  `factorPrecond_mul_transpose_eq`, `posDef_factorPrecond_mul_transpose`,
  `factorPrecond_inv_mul_eq_abs_inv_mul`, `factorPrecond_inv_mul_eq_sign`,
  `precond_saddleMatrix_eq_sign`, `spectrum_factorPrecond_saddleMatrix`,
  `eigenvalues_factorPrecond_saddleMatrix`.
- Sparsified saddle-point matrix $\widehat{K}$ and preconditioner $\widehat{P}_K$:
  `sparsifiedConstraint`, `sparsifiedSaddleMatrix`, `isSymm_sparsifiedSaddleMatrix`,
  `isUnit_sparsifiedSaddleMatrix`, `sparsifiedNormalMatrix_eq_permNormalPrecondColOnly`,
  `sparsifiedSaddleMatrix_mulVec_eq_iff`, `sparsifiedSaddleMatrix_factorization`,
  `spectrum_sparsifiedFactorPrecond`, `sparsifiedFactorPrecond_on_saddleMatrix`,
  `sparsifiedSaddleMatrix_eq_saddleMatrix_of_diagonal_kc_zero`.
- Source discrepancy counterexample for the unregularized literal display:
  `unregSparsifiedSaddleMatrix`, `not_exists_invertible_ldl_unregSparsifiedSaddle`.

## Source correspondence

- `` (Section 2.2,
  `Preconditioning_Regularized_Normal_Equations.tex` L412):
  `perm_fromBlocks_quasiDef_factorization`, `perm_ldlPrecondSaddle_factorization`.
- `` (Section
  3.2, `Preconditioning_Regularized_Normal_Equations.tex` L472–486):
  `saddleMatrix_factorization`, `perm_saddleMatrix_factorization`, `factorPrecond`,
  `factorPrecond_mul_transpose_eq`, `posDef_factorPrecond_mul_transpose`,
  `factorPrecond_inv_mul_eq_sign`, `spectrum_factorPrecond_saddleMatrix`,
  `sparsifiedConstraint`, `sparsifiedSaddleMatrix`, `sparsifiedSaddleMatrix_factorization`,
  `spectrum_sparsifiedFactorPrecond`, `sparsifiedFactorPrecond_on_saddleMatrix`.

## Formalization Notes

- In the unnumbered display of Section 3.2 (L479), the `(1,1)` block of $\widehat{K}$ is
  printed literally as $-\widehat{Q}$ rather than $-(\widehat{Q} + \rho I_n)$, whereas L485
  discusses the role of $\rho$ in stabilizing the $1 \times 1$ $LDL^\top$ pivots of $\widehat{K}$.
  Without $+\rho I_n$, even for $m = 2 < n = 4$, $k_c = 1$, non-diagonal $Q \succeq 0$ with strict
  $(\mathcal{N}, \mathcal{B})$ diagonal ordering and $\widehat{Q} \ne Q$, full-row-rank $A$, and
  $\delta = 1$, `unregSparsifiedSaddleMatrix` is singular and admits no $1 \times 1$-pivot
  $L D L^\top$ factorization with invertible `L` and nonzero `d` (nor invertible `factorPrecond`)
  under any symmetric permutation (`not_exists_invertible_ldl_unregSparsifiedSaddle`).
-/

public section

open Matrix Polynomial
open scoped MatrixOrder

namespace Papers.arxiv_2107_06822

/-! ### 1. Quasi-Definite Block $LDL^\top$ Factorization of Saddle-Point Matrices -/

/-- Quasi-definite block $L D L^\top$ factorization of a symmetric saddle-point matrix whose
`(1,1)` block `F` and Schur complement `B * F⁻¹ * Bᵀ + M₂` are positive definite. -/
theorem fromBlocks_quasiDef_factorization {n₁ n₂ : ℕ} {F : Matrix (Fin n₁) (Fin n₁) ℝ}
    (hF : F.PosDef) (B : Matrix (Fin n₂) (Fin n₁) ℝ) {M₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hS : (B * F⁻¹ * Bᵀ + M₂).PosDef) :
    ∃ (L : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (d : Fin n₁ ⊕ Fin n₂ → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ = Matrix.fromBlocks (-F) Bᵀ B M₂ := by
  let L₁ := LDL.lower hF
  let D₁ := LDL.diagEntries hF
  let L₂ := LDL.lower hS
  let D₂ := LDL.diagEntries hS
  let L₂₁ := -B * (L₁ᵀ)⁻¹ * (LDL.diag hF)⁻¹
  let L : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
    Matrix.fromBlocks L₁ 0 L₂₁ L₂
  let d : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (-D₁) D₂
  refine ⟨L, d, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : toLex (ofLex i) < toLex (ofLex j) := by
      simpa only [toLex_ofLex] using (OrderDual.toDual_lt_toDual.mp hij)
    rcases hi : ofLex i with a | b <;> rcases hj : ofLex j with a' | b'
    · have hij'' : toLex (Sum.inl a : Fin n₁ ⊕ Fin n₂) <
          toLex (Sum.inl a' : Fin n₁ ⊕ Fin n₂) := by simpa [hi, hj] using hij'
      have ha : a < a' := Sum.Lex.inl_lt_inl_iff.mp hij''
      change L (ofLex i) (ofLex j) = 0
      rw [hi, hj]
      exact LDL.isLowerTriangular_lower hF (OrderDual.toDual_lt_toDual.mpr ha)
    · change L (ofLex i) (ofLex j) = 0
      rw [hi, hj]
      rfl
    · simp [hi, hj] at hij'
    · have hij'' : toLex (Sum.inr b : Fin n₁ ⊕ Fin n₂) <
          toLex (Sum.inr b' : Fin n₁ ⊕ Fin n₂) := by simpa [hi, hj] using hij'
      have hb : b < b' := Sum.Lex.inr_lt_inr_iff.mp hij''
      change L (ofLex i) (ofLex j) = 0
      rw [hi, hj]
      exact LDL.isLowerTriangular_lower hS (OrderDual.toDual_lt_toDual.mpr hb)
  · rintro (a | b)
    · exact LDL.lower_apply_diag hF a
    · exact LDL.lower_apply_diag hS b
  · rintro (a | b)
    · exact Or.inl ⟨a, rfl, neg_lt_zero.mpr (LDL.diagEntries_pos hF a)⟩
    · exact Or.inr ⟨b, rfl, LDL.diagEntries_pos hS b⟩
  · have hD_eq : Matrix.diagonal d =
        Matrix.fromBlocks (-LDL.diag hF) 0 0 (LDL.diag hS) := by
      ext (a | b) (a' | b')
      · by_cases h : a = a' <;> simp [d, D₁, LDL.diag, Matrix.diagonal, h]
      · simp [d, Matrix.diagonal]
      · simp [d, Matrix.diagonal]
      · by_cases h : b = b' <;> simp [d, D₂, LDL.diag, Matrix.diagonal, h]
    have hF_fac : L₁ * LDL.diag hF * L₁ᵀ = F := by
      simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hF
    have hS_fac : L₂ * LDL.diag hS * L₂ᵀ = B * F⁻¹ * Bᵀ + M₂ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS
    have hL1_det : IsUnit L₁.det := by
      have htri : L₁.IsLowerTriangular := LDL.isLowerTriangular_lower hF
      have hdet1 : L₁.det = 1 := by
        rw [det_of_isLowerTriangular L₁ htri]
        simp [L₁, LDL.lower_apply_diag]
      rw [hdet1]
      exact isUnit_one
    have hL1T_det : IsUnit (L₁ᵀ).det := by rw [det_transpose]; exact hL1_det
    have hD1_pd : (LDL.diag hF).PosDef := by
      rw [LDL.diag_eq_lowerInv_conj]
      exact hF.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_of_invertible (LDL.lowerInv hF))
    have hD1_det : IsUnit (LDL.diag hF).det := (isUnit_iff_isUnit_det _).mp hD1_pd.isUnit
    have hD1_sym : (LDL.diag hF)ᵀ = LDL.diag hF := hD1_pd.isHermitian.isSymm.eq
    have hD1_inv_sym : ((LDL.diag hF)⁻¹)ᵀ = (LDL.diag hF)⁻¹ := by
      rw [transpose_nonsing_inv, hD1_sym]
    have hL21_T : L₂₁ᵀ = -((LDL.diag hF)⁻¹ * (L₁⁻¹ * Bᵀ)) := by
      dsimp [L₂₁]
      rw [transpose_mul, transpose_mul, transpose_neg, hD1_inv_sym, transpose_nonsing_inv,
        transpose_transpose, Matrix.mul_neg, Matrix.mul_neg]
    have hF_inv : (L₁ᵀ)⁻¹ * (LDL.diag hF)⁻¹ * L₁⁻¹ = F⁻¹ := by
      have hmul : (L₁ * LDL.diag hF * L₁ᵀ) * ((L₁ᵀ)⁻¹ * (LDL.diag hF)⁻¹ * L₁⁻¹) = 1 := by
        calc (L₁ * LDL.diag hF * L₁ᵀ) * ((L₁ᵀ)⁻¹ * (LDL.diag hF)⁻¹ * L₁⁻¹)
            = L₁ * LDL.diag hF * (L₁ᵀ * (L₁ᵀ)⁻¹) * (LDL.diag hF)⁻¹ * L₁⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = L₁ * (LDL.diag hF * (LDL.diag hF)⁻¹) * L₁⁻¹ := by
              rw [mul_nonsing_inv _ hL1T_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = L₁ * L₁⁻¹ := by rw [mul_nonsing_inv _ hD1_det, Matrix.mul_one]
          _ = 1 := mul_nonsing_inv _ hL1_det
      rw [hF_fac] at hmul
      exact (Matrix.inv_eq_right_inv hmul).symm
    rw [hD_eq, show L = Matrix.fromBlocks L₁ 0 L₂₁ L₂ from rfl, fromBlocks_transpose,
      transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h11 : L₁ * (-LDL.diag hF) * L₁ᵀ = -F := by
      rw [Matrix.mul_neg, Matrix.neg_mul, hF_fac]
    have h12 : L₁ * (-LDL.diag hF) * L₂₁ᵀ = Bᵀ := by
      rw [hL21_T]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      calc L₁ * LDL.diag hF * ((LDL.diag hF)⁻¹ * (L₁⁻¹ * Bᵀ))
          = L₁ * (LDL.diag hF * (LDL.diag hF)⁻¹) * (L₁⁻¹ * Bᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (L₁ * L₁⁻¹) * Bᵀ := by
            rw [mul_nonsing_inv _ hD1_det, Matrix.mul_one, Matrix.mul_assoc]
        _ = Bᵀ := by rw [mul_nonsing_inv _ hL1_det, Matrix.one_mul]
    have h21 : L₂₁ * (-LDL.diag hF) * L₁ᵀ = B := by
      dsimp [L₂₁]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      calc B * (L₁ᵀ)⁻¹ * (LDL.diag hF)⁻¹ * LDL.diag hF * L₁ᵀ
          = B * (L₁ᵀ)⁻¹ * ((LDL.diag hF)⁻¹ * LDL.diag hF) * L₁ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = B * ((L₁ᵀ)⁻¹ * L₁ᵀ) := by
            rw [nonsing_inv_mul _ hD1_det, Matrix.mul_one, Matrix.mul_assoc]
        _ = B := by rw [nonsing_inv_mul _ hL1T_det, Matrix.mul_one]
    have h22 : L₂₁ * (-LDL.diag hF) * L₂₁ᵀ + L₂ * LDL.diag hS * L₂ᵀ = M₂ := by
      have hterm1 : L₂₁ * (-LDL.diag hF) * L₂₁ᵀ = -(B * F⁻¹ * Bᵀ) := by
        calc L₂₁ * (-LDL.diag hF) * L₂₁ᵀ
            = -(B * L₁ᵀ⁻¹ * (LDL.diag hF)⁻¹ * LDL.diag hF *
                ((LDL.diag hF)⁻¹ * (L₁⁻¹ * Bᵀ))) := by
              rw [hL21_T]
              simp [L₂₁, Matrix.mul_assoc]
          _ = -(B * ((L₁ᵀ)⁻¹ * ((LDL.diag hF)⁻¹ * LDL.diag hF) *
                (LDL.diag hF)⁻¹ * L₁⁻¹) * Bᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = -(B * ((L₁ᵀ)⁻¹ * (LDL.diag hF)⁻¹ * L₁⁻¹) * Bᵀ) := by
              rw [nonsing_inv_mul _ hD1_det, Matrix.mul_one]
          _ = -(B * F⁻¹ * Bᵀ) := by rw [hF_inv]
      rw [hterm1, hS_fac]
      abel
    rw [h11, h12, h21, h22]

/-- Quasi-definite block $L D L^\top$ factorization of the exact regularized saddle-point matrix
$K = \mathrm{saddleMatrix}\,Q\,A\,\rho\,\delta$: for positive semidefinite `Q` and `0 < ρ`,
`0 < δ`, $K$ admits an explicit unit-lower-triangular $L D L^\top$ factorization with `n` negative
and `m` positive diagonal entries in `D`. -/
theorem saddleMatrix_factorization {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (d : Fin n ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ = saddleMatrix Q A ρ δ := by
  have hS : (A * (regHessian Q ρ)⁻¹ * Aᵀ + δ • 1).PosDef := by
    simpa [regNormalMatrix_def, invRegHessian_def] using posDef_regNormalMatrix hQ A hρ hδ
  simpa [saddleMatrix_def] using
    fromBlocks_quasiDef_factorization (posDef_regHessian hQ hρ) A hS

private lemma toLex_lt_iff_finSumFinEquiv_lt {n₁ n₂ : ℕ} (x y : Fin n₁ ⊕ Fin n₂) :
    toLex x < toLex y ↔ finSumFinEquiv x < finSumFinEquiv y := by
  rcases x with a | b <;> rcases y with a' | b'
  · simp [← Fin.val_fin_lt, finSumFinEquiv_apply_left]
  · simp only [Sum.Lex.inl_lt_inr, true_iff, ← Fin.val_fin_lt, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simp only [Sum.Lex.not_inr_lt_inl, false_iff, not_lt, ← Fin.val_fin_le,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simp [← Fin.val_fin_lt, finSumFinEquiv_apply_right]

private lemma fin_cons_dotProduct_mulVec {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hM : M.IsSymm) (c : ℝ) (u : Fin k → ℝ) :
    Fin.cons c u ⬝ᵥ (M *ᵥ Fin.cons c u) =
      M 0 0 * c ^ 2 + 2 * c * ((fun i ↦ M i.succ 0) ⬝ᵥ u) +
        u ⬝ᵥ ((Matrix.of fun i j ↦ M i.succ j.succ) *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Matrix.of_apply]
  have hsym : ∀ j : Fin k, M 0 j.succ = M j.succ 0 := fun j ↦ hM.apply j.succ 0
  simp only [hsym, mul_add, Finset.sum_add_distrib]
  have hterm : ∑ i : Fin k, u i * (M i.succ 0 * c) = c * ∑ i : Fin k, M i.succ 0 * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hterm]
  ring

private lemma schur_succ_dotProduct_mulVec {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d₀ : ℝ) (u : Fin k → ℝ) :
    u ⬝ᵥ ((Matrix.of fun i j : Fin k ↦ M i.succ j.succ -
        d₀⁻¹ * M i.succ 0 * M j.succ 0) *ᵥ u) =
      u ⬝ᵥ ((Matrix.of fun i j : Fin k ↦ M i.succ j.succ) *ᵥ u) -
        d₀⁻¹ * ((fun i : Fin k ↦ M i.succ 0) ⬝ᵥ u) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  calc ∑ x : Fin k, u x * ∑ y : Fin k, d₀⁻¹ * M x.succ 0 * M y.succ 0 * u y
      = ∑ x : Fin k, ∑ y : Fin k, u x * (d₀⁻¹ * M x.succ 0 * M y.succ 0 * u y) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    _ = d₀⁻¹ * (∑ x : Fin k, M x.succ 0 * u x) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma perm_quasiDef_ldl_aux :
    ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) (negIdx : Fin N → Bool),
      M.IsSymm →
      (∀ u : Fin N → ℝ, u ≠ 0 → (∀ i, negIdx i = false → u i = 0) → u ⬝ᵥ (M *ᵥ u) < 0) →
      (∀ u : Fin N → ℝ, u ≠ 0 → (∀ i, negIdx i = true → u i = 0) → 0 < u ⬝ᵥ (M *ᵥ u)) →
      ∃ (L : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ),
        L.IsLowerTriangular ∧
        (∀ i, L i i = 1) ∧
        (∀ i, if negIdx i then d i < 0 else 0 < d i) ∧
        L * Matrix.diagonal d * Lᵀ = M
  | 0, M, _, _, _, _ =>
    ⟨1, Fin.elim0, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      by ext i; exact Fin.elim0 i⟩
  | k + 1, M, negIdx, hM, hneg, hpos => by
    let d₀ : ℝ := M 0 0
    let v : Fin k → ℝ := fun i ↦ M i.succ 0
    let M' : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ M i.succ j.succ - d₀⁻¹ * v i * v j
    let negIdx' : Fin k → Bool := fun i ↦ negIdx i.succ
    let e₀ : Fin (k + 1) → ℝ := Fin.cons 1 0
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
    have he₀_quad : e₀ ⬝ᵥ (M *ᵥ e₀) = d₀ := by
      rw [fin_cons_dotProduct_mulVec hM 1 0]
      simp [d₀]
    have hd₀_sign : if negIdx 0 then d₀ < 0 else 0 < d₀ := by
      cases h0 : negIdx 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← he₀_quad]
        refine hpos e₀ he₀_ne (Fin.cases ?_ fun i _ ↦ rfl)
        intro ht; rw [h0] at ht; cases ht
      · simp only [↓reduceIte]
        rw [← he₀_quad]
        refine hneg e₀ he₀_ne (Fin.cases ?_ fun i _ ↦ rfl)
        intro hf; rw [h0] at hf; cases hf
    have hd₀_ne : d₀ ≠ 0 := by
      cases h0 : negIdx 0 <;> simp [h0] at hd₀_sign
      · exact hd₀_sign.ne'
      · exact hd₀_sign.ne
    have hM'_symm : M'.IsSymm := by
      ext i j
      simp only [M', v, transpose_apply, Matrix.of_apply, hM.apply j.succ i.succ]
      ring
    have hcons_ne : ∀ (c : ℝ) {u : Fin k → ℝ}, u ≠ 0 → (Fin.cons c u : Fin (k + 1) → ℝ) ≠ 0 := by
      intro c u hu h0
      apply hu
      ext i
      simpa using congrFun h0 i.succ
    have hquad_zero : ∀ u : Fin k → ℝ,
        u ⬝ᵥ (M' *ᵥ u) = Fin.cons 0 u ⬝ᵥ (M *ᵥ Fin.cons 0 u) - d₀⁻¹ * (v ⬝ᵥ u) ^ 2 := by
      intro u
      rw [schur_succ_dotProduct_mulVec M d₀ u, fin_cons_dotProduct_mulVec hM 0 u]
      simp [v]
    have hquad_opt : ∀ u : Fin k → ℝ,
        u ⬝ᵥ (M' *ᵥ u) = Fin.cons (-d₀⁻¹ * (v ⬝ᵥ u)) u ⬝ᵥ (M *ᵥ Fin.cons (-d₀⁻¹ * (v ⬝ᵥ u)) u) := by
      intro u
      rw [schur_succ_dotProduct_mulVec M d₀ u, fin_cons_dotProduct_mulVec hM (-d₀⁻¹ * (v ⬝ᵥ u)) u]
      have hd : M 0 0 = d₀ := rfl
      rw [hd]
      set s := v ⬝ᵥ u
      field_simp [hd₀_ne]
      ring
    have hneg' : ∀ u : Fin k → ℝ, u ≠ 0 → (∀ i, negIdx' i = false → u i = 0) →
        u ⬝ᵥ (M' *ᵥ u) < 0 := by
      intro u hu hsupp
      cases h0 : negIdx 0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hd₀_sign
        rw [hquad_zero u]
        have hw : Fin.cons 0 u ⬝ᵥ (M *ᵥ Fin.cons 0 u) < 0 :=
          hneg (Fin.cons 0 u) (hcons_ne 0 hu) (Fin.cases (fun _ ↦ rfl) fun i hi ↦ hsupp i hi)
        have hsq_nn : 0 ≤ d₀⁻¹ * (v ⬝ᵥ u) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hd₀_sign.le) (sq_nonneg _)
        linarith
      · rw [hquad_opt u]
        refine hneg _ (hcons_ne _ hu) (Fin.cases ?_ fun i hi ↦ hsupp i hi)
        intro hf; rw [h0] at hf; cases hf
    have hpos' : ∀ u : Fin k → ℝ, u ≠ 0 → (∀ i, negIdx' i = true → u i = 0) →
        0 < u ⬝ᵥ (M' *ᵥ u) := by
      intro u hu hsupp
      cases h0 : negIdx 0
      · rw [hquad_opt u]
        refine hpos _ (hcons_ne _ hu) (Fin.cases ?_ fun i hi ↦ hsupp i hi)
        intro ht; rw [h0] at ht; cases ht
      · simp only [h0, ↓reduceIte] at hd₀_sign
        rw [hquad_zero u]
        have hw : 0 < Fin.cons 0 u ⬝ᵥ (M *ᵥ Fin.cons 0 u) :=
          hpos (Fin.cons 0 u) (hcons_ne 0 hu) (Fin.cases (fun _ ↦ rfl) fun i hi ↦ hsupp i hi)
        have hsq_le : d₀⁻¹ * (v ⬝ᵥ u) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hd₀_sign.le) (sq_nonneg _)
        linarith
    obtain ⟨L', d', hL'_tri, hL'_diag, hd'_sign, hL'_fac⟩ :=
      perm_quasiDef_ldl_aux k M' negIdx' hM'_symm hneg' hpos'
    let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
        (fun i ↦ Fin.cases (d₀⁻¹ * v i) (fun j ↦ L' i j)))
    let d : Fin (k + 1) → ℝ := Fin.cons d₀ d'
    refine ⟨L, d, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      revert hij'
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij'; exact absurd hij' (lt_irrefl 0)
      · intro _ _; simp [L]
      · intro _ hij'; exact absurd hij' (Fin.not_lt_zero _)
      · intro j' i' hij'
        simp only [L, Matrix.of_apply, Fin.cases_succ]
        exact hL'_tri (OrderDual.toDual_lt_toDual.mpr (Fin.succ_lt_succ_iff.mp hij'))
    · refine Fin.cases (by simp [L]) (fun i ↦ ?_)
      simp [L, hL'_diag i]
    · refine Fin.cases hd₀_sign (fun i ↦ hd'_sign i)
    · ext r s
      have hmul_rs : (L * Matrix.diagonal d * Lᵀ) r s =
          L r 0 * d₀ * L s 0 + ∑ m : Fin k, L r m.succ * d' m * L s m.succ := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [Matrix.mul_diagonal, transpose_apply, d]
      rw [hmul_rs]
      refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ s
      · simp [L, d₀]
      · intro j
        have h0j : M 0 j.succ = v j := hM.apply j.succ 0
        rw [h0j]
        simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul,
          Finset.sum_const_zero, add_zero, one_mul]
        field_simp [hd₀_ne]
      · intro i
        simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero,
          Finset.sum_const_zero, add_zero, mul_one]
        dsimp [v]
        field_simp [hd₀_ne]
      · intro j i
        have hij_M : M i.succ j.succ = d₀⁻¹ * v i * v j + M' i j := by
          dsimp [M']; ring
        rw [hij_M]
        simp only [L, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
        have hsub : ∑ m : Fin k, L' i m * d' m * L' j m = M' i j := by
          rw [← hL'_fac, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [Matrix.mul_diagonal, transpose_apply]
        rw [hsub]
        field_simp [hd₀_ne]

/-- Arbitrary-symmetric-permutation quasi-definite $L D L^\top$ factorization: for positive
definite `F` (`n₁ × n₁`) and `E` (`n₂ × n₂`), every symmetric permutation
`P.permMatrix ℝ * Matrix.fromBlocks (-F) Bᵀ B E * (P.permMatrix ℝ)ᵀ` admits a
unit-lower-triangular $L D L^\top$ factorization in `ofLex` order whose diagonal entry `d i` is
strictly negative when `P i` lies in `Fin n₁` and strictly positive when `P i` lies in `Fin n₂`. -/
theorem perm_fromBlocks_quasiDef_factorization {n₁ n₂ : ℕ} {F : Matrix (Fin n₁) (Fin n₁) ℝ}
    (hF : F.PosDef) (B : Matrix (Fin n₂) (Fin n₁) ℝ) {E : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hE : E.PosDef) (P : Equiv.Perm (Fin n₁ ⊕ Fin n₂)) :
    ∃ (L : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (d : Fin n₁ ⊕ Fin n₂ → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, P i = Sum.inl a ∧ d i < 0) ∨ (∃ b, P i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ =
        P.permMatrix ℝ * Matrix.fromBlocks (-F) Bᵀ B E * (P.permMatrix ℝ)ᵀ := by
  let K : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ := Matrix.fromBlocks (-F) Bᵀ B E
  let e : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := finSumFinEquiv.symm
  let π : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := e.trans P
  let M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ := K.submatrix π π
  let negIdx : Fin (n₁ + n₂) → Bool := fun i ↦
    match π i with
    | Sum.inl _ => true
    | Sum.inr _ => false
  have hK_symm : K.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_neg, transpose_transpose,
      hF.isHermitian.isSymm.eq, hE.isHermitian.isSymm.eq]
  have hM_symm : M.IsSymm := hK_symm.submatrix π
  have hM_quad : ∀ u : Fin (n₁ + n₂) → ℝ,
      u ⬝ᵥ (M *ᵥ u) = (u ∘ π.symm) ⬝ᵥ (K *ᵥ (u ∘ π.symm)) := by
    intro u
    change u ⬝ᵥ (K.submatrix π π *ᵥ u) = _
    rw [submatrix_mulVec_equiv, dotProduct, dotProduct, ← Equiv.sum_comp π.symm]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  have hneg : ∀ u : Fin (n₁ + n₂) → ℝ, u ≠ 0 → (∀ i, negIdx i = false → u i = 0) →
      u ⬝ᵥ (M *ᵥ u) < 0 := by
    intro u hu hsupp
    let w : Fin n₁ ⊕ Fin n₂ → ℝ := u ∘ π.symm
    have hw_inr : w ∘ Sum.inr = 0 := by
      ext b
      have hb : negIdx (π.symm (Sum.inr b)) = false := by simp [negIdx]
      exact hsupp _ hb
    have hw_eq : w = Sum.elim (w ∘ Sum.inl) (0 : Fin n₂ → ℝ) := by
      ext (a | b)
      · rfl
      · exact congrFun hw_inr b
    have hwinl_ne : w ∘ Sum.inl ≠ 0 := by
      intro h0
      apply hu
      ext i
      have hw0 : w (π i) = 0 := by rw [hw_eq]; rcases π i with a | b <;> simp [h0]
      simpa [w] using hw0
    rw [hM_quad u]
    change w ⬝ᵥ (K *ᵥ w) < 0
    have hquad_inl : w ⬝ᵥ (K *ᵥ w) = -((w ∘ Sum.inl) ⬝ᵥ (F *ᵥ (w ∘ Sum.inl))) := by
      rw [hw_eq]
      dsimp [K]
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type, neg_mulVec, mul_neg, Finset.sum_neg_distrib]
    rw [hquad_inl]
    have hpd := hF.dotProduct_mulVec_pos hwinl_ne
    rw [star_trivial] at hpd
    exact neg_lt_zero.mpr hpd
  have hpos : ∀ u : Fin (n₁ + n₂) → ℝ, u ≠ 0 → (∀ i, negIdx i = true → u i = 0) →
      0 < u ⬝ᵥ (M *ᵥ u) := by
    intro u hu hsupp
    let w : Fin n₁ ⊕ Fin n₂ → ℝ := u ∘ π.symm
    have hw_inl : w ∘ Sum.inl = 0 := by
      ext a
      have ha : negIdx (π.symm (Sum.inl a)) = true := by simp [negIdx]
      exact hsupp _ ha
    have hw_eq : w = Sum.elim (0 : Fin n₁ → ℝ) (w ∘ Sum.inr) := by
      ext (a | b)
      · exact congrFun hw_inl a
      · rfl
    have hwinr_ne : w ∘ Sum.inr ≠ 0 := by
      intro h0
      apply hu
      ext i
      have hw0 : w (π i) = 0 := by rw [hw_eq]; rcases π i with a | b <;> simp [h0]
      simpa [w] using hw0
    rw [hM_quad u]
    change 0 < w ⬝ᵥ (K *ᵥ w)
    have hquad_inr : w ⬝ᵥ (K *ᵥ w) = (w ∘ Sum.inr) ⬝ᵥ (E *ᵥ (w ∘ Sum.inr)) := by
      rw [hw_eq]
      dsimp [K]
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hquad_inr]
    have hpd := hE.dotProduct_mulVec_pos hwinr_ne
    rwa [star_trivial] at hpd
  obtain ⟨L₀, d₀, hL₀_tri, hL₀_diag, hd₀_sign, hL₀_fac⟩ :=
    perm_quasiDef_ldl_aux (n₁ + n₂) M negIdx hM_symm hneg hpos
  let L : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ := L₀.submatrix e.symm e.symm
  let d : Fin n₁ ⊕ Fin n₂ → ℝ := d₀ ∘ e.symm
  refine ⟨L, d, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hxy' : toLex (ofLex x) < toLex (ofLex y) := by
      simpa only [toLex_ofLex] using OrderDual.toDual_lt_toDual.mp hxy
    have he_lt : e.symm (ofLex x) < e.symm (ofLex y) :=
      (toLex_lt_iff_finSumFinEquiv_lt (ofLex x) (ofLex y)).mp hxy'
    exact hL₀_tri (OrderDual.toDual_lt_toDual.mpr he_lt)
  · intro i
    exact hL₀_diag (e.symm i)
  · intro i
    have hs := hd₀_sign (e.symm i)
    have hπ : π (e.symm i) = P i := by simp [π]
    rcases hPi : P i with a | b
    · left
      refine ⟨a, rfl, ?_⟩
      dsimp [d]
      simpa [negIdx, hπ, hPi] using hs
    · right
      refine ⟨b, rfl, ?_⟩
      dsimp [d]
      simpa [negIdx, hπ, hPi] using hs
  · have hdiag_sub : Matrix.diagonal d = (Matrix.diagonal d₀).submatrix e.symm e.symm := by
      ext i j
      by_cases hij : i = j <;> simp [d, Matrix.diagonal, hij, e.symm.injective.eq_iff]
    calc L * Matrix.diagonal d * Lᵀ
        = L₀.submatrix e.symm e.symm * (Matrix.diagonal d₀).submatrix e.symm e.symm *
            (L₀ᵀ).submatrix e.symm e.symm := by rw [hdiag_sub, transpose_submatrix]
      _ = (L₀ * Matrix.diagonal d₀ * L₀ᵀ).submatrix e.symm e.symm := by
            rw [submatrix_mul_equiv, submatrix_mul_equiv]
      _ = M.submatrix e.symm e.symm := by rw [hL₀_fac]
      _ = K.submatrix P P := by
            ext i j; simp [M, π]
      _ = P.permMatrix ℝ * K * (P.permMatrix ℝ)ᵀ := (permMatrix_mul_mul_transpose P K).symm

/-- Any symmetric permutation of the reduced $L D L^\top$ saddle-point preconditioner
`ldlPrecondSaddle Q A Pc hkc diag2 ρ δ` admits a unit-lower-triangular $L D L^\top$ factorization
with `n - kc` negative and `m` positive diagonal pivots. -/
theorem perm_ldlPrecondSaddle_factorization {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (P : Equiv.Perm (Fin (n - kc) ⊕ Fin m)) :
    ∃ (L : Matrix (Fin (n - kc) ⊕ Fin m) (Fin (n - kc) ⊕ Fin m) ℝ)
        (d : Fin (n - kc) ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, P i = Sum.inl a ∧ d i < 0) ∨ (∃ b, P i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ =
        P.permMatrix ℝ * ldlPrecondSaddle Q A Pc hkc diag2 ρ δ * (P.permMatrix ℝ)ᵀ := by
  rw [ldlPrecondSaddle_def, approxHessianBlock2_def]
  exact perm_fromBlocks_quasiDef_factorization
    (posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc) hρ)
    (permReducedConstraint A Pc hkc) (PosDef.one.smul hδ) P

/-- Any symmetric permutation of `saddleMatrix Q A ρ δ` admits a unit-lower-triangular
$L D L^\top$ factorization with `n` negative and `m` positive diagonal pivots. -/
theorem perm_saddleMatrix_factorization {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (P : Equiv.Perm (Fin n ⊕ Fin m)) :
    ∃ (L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (d : Fin n ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, P i = Sum.inl a ∧ d i < 0) ∨ (∃ b, P i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ =
        P.permMatrix ℝ * saddleMatrix Q A ρ δ * (P.permMatrix ℝ)ᵀ := by
  rw [saddleMatrix_def]
  exact perm_fromBlocks_quasiDef_factorization (posDef_regHessian hQ hρ) A (PosDef.one.smul hδ) P

/-! ### 2. Factorization Preconditioner $P_K = L |D|^{1/2}$ and Preconditioned Spectrum -/

/-- Factorization-based preconditioner $P_K = L |D|^{1/2}$ formed from a lower-triangular factor
`L` and diagonal entries `d`. -/
noncomputable def factorPrecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  L * Matrix.diagonal (fun i ↦ Real.sqrt |d i|)

/-- Definitional unfolding of `factorPrecond`. -/
theorem factorPrecond_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (d : ι → ℝ) :
    factorPrecond L d = L * Matrix.diagonal (fun i ↦ Real.sqrt |d i|) := by
  rfl

/-- Unit determinant of a unit-lower-triangular matrix in `ofLex` order. -/
theorem det_of_isLowerTriangular_ofLex {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder (Lex ι)] {L : Matrix ι ι ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1) :
    L.det = 1 := by
  rw [← det_submatrix_equiv_self (ofLex : Lex ι ≃ ι) L,
    det_of_isLowerTriangular (L.submatrix ofLex ofLex) hL]
  simp [hdiag]

/-- Nonsingularity (`IsUnit`) of a unit-lower-triangular matrix in `ofLex` order. -/
theorem isUnit_of_isLowerTriangular_ofLex {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder (Lex ι)] {L : Matrix ι ι ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1) :
    IsUnit L :=
  (isUnit_iff_isUnit_det L).mpr
    (by rw [det_of_isLowerTriangular_ofLex hL hdiag]; exact isUnit_one)

private lemma isUnit_diagonal_sqrt_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal fun i ↦ Real.sqrt |d i|) := by
  refine (isUnit_iff_isUnit_det _).mpr ?_
  rw [det_diagonal]
  refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  exact (Real.sqrt_pos.mpr (abs_pos.mpr (hd i))).ne'

/-- Nonsingularity (`IsUnit`) of `factorPrecond L d` when `L` is invertible and `d` has no zero
entries. -/
theorem isUnit_factorPrecond_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : IsUnit L) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (factorPrecond L d) := by
  rw [factorPrecond_def]
  exact hL.mul (isUnit_diagonal_sqrt_abs hd)

/-- Nonsingularity (`IsUnit`) of `factorPrecond L d` for unit-lower-triangular `L` (in `ofLex`
order) and nonzero diagonal `d`. -/
theorem isUnit_factorPrecond {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder (Lex ι)]
    {L : Matrix ι ι ℝ} (hL : (L.submatrix ofLex ofLex).IsLowerTriangular)
    (hdiag : ∀ i, L i i = 1) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (factorPrecond L d) :=
  isUnit_factorPrecond_of_isUnit (isUnit_of_isLowerTriangular_ofLex hL hdiag) hd

/-- Exact Gram factorization $P_K P_K^\top = L |D| L^\top$ of `factorPrecond L d`. -/
theorem factorPrecond_mul_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (d : ι → ℝ) :
    factorPrecond L d * (factorPrecond L d)ᵀ = L * Matrix.diagonal (fun i ↦ |d i|) * Lᵀ := by
  rw [factorPrecond_def, transpose_mul, diagonal_transpose]
  calc L * Matrix.diagonal (fun i ↦ Real.sqrt |d i|) *
        (Matrix.diagonal (fun i ↦ Real.sqrt |d i|) * Lᵀ)
      = L * (Matrix.diagonal (fun i ↦ Real.sqrt |d i|) *
          Matrix.diagonal (fun i ↦ Real.sqrt |d i|)) * Lᵀ := by
        simp only [Matrix.mul_assoc]
    _ = L * Matrix.diagonal (fun i ↦ |d i|) * Lᵀ := by
        have hd_eq : (fun i ↦ Real.sqrt |d i| * Real.sqrt |d i|) = fun i ↦ |d i| :=
          funext fun i ↦ Real.mul_self_sqrt (abs_nonneg (d i))
        rw [diagonal_mul_diagonal, hd_eq]

/-- Symmetric positive definiteness of the MINRES inner-product preconditioner
$P_K P_K^\top = L |D| L^\top$ for invertible `L` and nonzero `d`. -/
theorem posDef_factorPrecond_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : IsUnit L) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (factorPrecond L d * (factorPrecond L d)ᵀ).PosDef := by
  set P := factorPrecond L d
  have hP_unit : IsUnit P := isUnit_factorPrecond_of_isUnit hL hd
  have hPT_det : IsUnit (Pᵀ).det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det P).mp hP_unit
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_transpose]
  · rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have hw0 : Pᵀ *ᵥ x ≠ 0 := by
      intro h0
      have hx0 : ((Pᵀ)⁻¹ * Pᵀ) *ᵥ x = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
      rw [nonsing_inv_mul (Pᵀ) hPT_det, one_mulVec] at hx0
      exact hx hx0
    obtain ⟨i, hi⟩ : ∃ i, (Pᵀ *ᵥ x) i ≠ 0 := Function.ne_iff.mp hw0
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Exact preconditioned identity $P_K^{-1} K P_K^{-\top} = |D|^{-1} D$ for any invertible `L`
and nonzero `d` satisfying $L D L^\top = K$. -/
theorem factorPrecond_inv_mul_eq_abs_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L K : Matrix ι ι ℝ} (hL : IsUnit L) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    (hfac : L * Matrix.diagonal d * Lᵀ = K) :
    (factorPrecond L d)⁻¹ * K * ((factorPrecond L d)⁻¹)ᵀ =
      Matrix.diagonal (fun i ↦ |d i|⁻¹ * d i) := by
  set S : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.sqrt |d i|)
  have hS_unit : IsUnit S := isUnit_diagonal_sqrt_abs hd
  have hL_det : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hLT_det : IsUnit (Lᵀ).det := by rw [det_transpose]; exact hL_det
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv : S⁻¹ = Matrix.diagonal (fun i ↦ (Real.sqrt |d i|)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsq : Real.sqrt |d i| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr (hd i))).ne'
      simp [inv_mul_cancel₀ hsq]
    · simp [hij]
  have hP_inv : (factorPrecond L d)⁻¹ = S⁻¹ * L⁻¹ := by
    rw [factorPrecond_def]
    apply Matrix.inv_eq_left_inv
    calc (S⁻¹ * L⁻¹) * (L * S)
        = S⁻¹ * (L⁻¹ * L) * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * S := by rw [nonsing_inv_mul L hL_det, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul S hS_det
  have hS_inv_T : (S⁻¹)ᵀ = S⁻¹ := by rw [hS_inv, diagonal_transpose]
  have hP_inv_T : ((factorPrecond L d)⁻¹)ᵀ = (Lᵀ)⁻¹ * S⁻¹ := by
    rw [hP_inv, transpose_mul, hS_inv_T, transpose_nonsing_inv]
  rw [hP_inv_T, hP_inv, ← hfac]
  calc (S⁻¹ * L⁻¹) * (L * Matrix.diagonal d * Lᵀ) * ((Lᵀ)⁻¹ * S⁻¹)
      = S⁻¹ * (L⁻¹ * L) * Matrix.diagonal d * (Lᵀ * (Lᵀ)⁻¹) * S⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = S⁻¹ * Matrix.diagonal d * S⁻¹ := by
        rw [nonsing_inv_mul L hL_det, Matrix.mul_one, mul_nonsing_inv (Lᵀ) hLT_det,
          Matrix.mul_one]
    _ = Matrix.diagonal (fun i ↦ |d i|⁻¹ * d i) := by
        rw [hS_inv, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        ext i
        have hsq : Real.sqrt |d i| * Real.sqrt |d i| = |d i| :=
          Real.mul_self_sqrt (abs_nonneg (d i))
        calc (Real.sqrt |d i|)⁻¹ * d i * (Real.sqrt |d i|)⁻¹
            = ((Real.sqrt |d i|) * (Real.sqrt |d i|))⁻¹ * d i := by
              rw [mul_inv]; ring
          _ = |d i|⁻¹ * d i := by rw [hsq]

/-- Sign form of the preconditioned identity:
$P_K^{-1} K P_K^{-\top} = \mathrm{diag}(i \mapsto 1 \text{ if } 0 < d_i \text{ else } -1)$. -/
theorem factorPrecond_inv_mul_eq_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L K : Matrix ι ι ℝ} (hL : IsUnit L) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    (hfac : L * Matrix.diagonal d * Lᵀ = K) :
    (factorPrecond L d)⁻¹ * K * ((factorPrecond L d)⁻¹)ᵀ =
      Matrix.diagonal (fun i ↦ if 0 < d i then 1 else -1) := by
  rw [factorPrecond_inv_mul_eq_abs_inv_mul hL hd hfac]
  congr 1
  ext i
  split_ifs with hpos
  · rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · have hneg : d i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hd i)
    rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ (hd i)]

/-- Preconditioned exact saddle-point matrix equals $\mathrm{diag}(-I_n, I_m)$. -/
theorem precond_saddleMatrix_eq_sign {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ)
    {L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} {d : Fin n ⊕ Fin m → ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hd : ∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i))
    (hfac : L * Matrix.diagonal d * Lᵀ = saddleMatrix Q A ρ δ) :
    (factorPrecond L d)⁻¹ * saddleMatrix Q A ρ δ * ((factorPrecond L d)⁻¹)ᵀ =
      Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) := by
  have hne : ∀ i, d i ≠ 0 := by
    intro i
    rcases hd i with ⟨_, _, hi⟩ | ⟨_, _, hi⟩
    · exact hi.ne
    · exact hi.ne'
  rw [factorPrecond_inv_mul_eq_sign (isUnit_of_isLowerTriangular_ofLex hL hdiag) hne hfac]
  congr 1
  ext (a | b)
  · rcases hd (Sum.inl a) with ⟨_, _, ha⟩ | ⟨_, h, _⟩
    · simp [not_lt.mpr ha.le]
    · cases h
  · rcases hd (Sum.inr b) with ⟨_, h, _⟩ | ⟨_, _, hb⟩
    · cases h
    · simp [hb]

/-- Characteristic polynomial equality between the left-preconditioned matrix
`(P * Pᵀ)⁻¹ * K` and the symmetrically preconditioned matrix `P⁻¹ * K * (P⁻¹)ᵀ`. -/
theorem charpoly_mul_transpose_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P K : Matrix ι ι ℝ} (hP : IsUnit P) :
    ((P * Pᵀ)⁻¹ * K).charpoly = (P⁻¹ * K * (P⁻¹)ᵀ).charpoly := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPT_det : IsUnit (Pᵀ).det := by rw [det_transpose]; exact hP_det
  have hinv : (P * Pᵀ)⁻¹ = (P⁻¹)ᵀ * P⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [transpose_nonsing_inv]
    calc ((Pᵀ)⁻¹ * P⁻¹) * (P * Pᵀ)
        = (Pᵀ)⁻¹ * (P⁻¹ * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ)⁻¹ * Pᵀ := by rw [nonsing_inv_mul P hP_det, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul (Pᵀ) hPT_det
  rw [hinv, Matrix.mul_assoc, Matrix.charpoly_mul_comm ((P⁻¹)ᵀ) (P⁻¹ * K), Matrix.mul_assoc]

/-- Spectrum equality between `(P * Pᵀ)⁻¹ * K` and `P⁻¹ * K * (P⁻¹)ᵀ` for any invertible `P`. -/
theorem spectrum_mul_transpose_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P K : Matrix ι ι ℝ} (hP : IsUnit P) :
    spectrum ℝ ((P * Pᵀ)⁻¹ * K) = spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ) := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPT_det : IsUnit (Pᵀ).det := by rw [det_transpose]; exact hP_det
  let U : Matrix ι ι ℝ := (P⁻¹)ᵀ
  let V : Matrix ι ι ℝ := Pᵀ
  have hUV : U * V = 1 := by
    dsimp [U, V]
    rw [transpose_nonsing_inv, nonsing_inv_mul (Pᵀ) hPT_det]
  have hVU : V * U = 1 := by
    dsimp [U, V]
    rw [transpose_nonsing_inv, mul_nonsing_inv (Pᵀ) hPT_det]
  have hU_unit : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have hV_unit : IsUnit V := ⟨⟨V, U, hVU, hUV⟩, rfl⟩
  have hsim : (P * Pᵀ)⁻¹ * K = U * (P⁻¹ * K * (P⁻¹)ᵀ) * V := by
    have hinv : (P * Pᵀ)⁻¹ = (P⁻¹)ᵀ * P⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [transpose_nonsing_inv]
      calc ((Pᵀ)⁻¹ * P⁻¹) * (P * Pᵀ)
          = (Pᵀ)⁻¹ * (P⁻¹ * P) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = (Pᵀ)⁻¹ * Pᵀ := by rw [nonsing_inv_mul P hP_det, Matrix.mul_one]
        _ = 1 := nonsing_inv_mul (Pᵀ) hPT_det
    rw [hinv]
    calc (P⁻¹)ᵀ * P⁻¹ * K
        = U * (P⁻¹ * K) * 1 := by simp only [U, Matrix.mul_assoc, Matrix.mul_one]
      _ = U * (P⁻¹ * K) * (U * V) := by rw [hUV]
      _ = U * (P⁻¹ * K * (P⁻¹)ᵀ) * V := by simp only [U, Matrix.mul_assoc]
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rw [hsim]
  have hconj : μ • (1 : Matrix ι ι ℝ) - U * (P⁻¹ * K * (P⁻¹)ᵀ) * V =
      U * (μ • 1 - P⁻¹ * K * (P⁻¹)ᵀ) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUV]
  rw [hconj]
  constructor <;> intro h hunit
  · apply h
    exact (hU_unit.mul hunit).mul hV_unit
  · apply h
    have hback : μ • (1 : Matrix ι ι ℝ) - P⁻¹ * K * (P⁻¹)ᵀ =
        V * (U * (μ • 1 - P⁻¹ * K * (P⁻¹)ᵀ) * V) * U := by
      calc μ • (1 : Matrix ι ι ℝ) - P⁻¹ * K * (P⁻¹)ᵀ
          = (V * U) * (μ • 1 - P⁻¹ * K * (P⁻¹)ᵀ) * (V * U) := by
            rw [hVU, Matrix.one_mul, Matrix.mul_one]
        _ = V * (U * (μ • 1 - P⁻¹ * K * (P⁻¹)ᵀ) * V) * U := by
            simp only [Matrix.mul_assoc]
    rw [hback]
    exact (hV_unit.mul hunit).mul hU_unit

private lemma roots_charpoly_diagonal_neg_one_one (n m : ℕ) :
    (Matrix.diagonal
        (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ)))).charpoly.roots =
      n • {(-1 : ℝ)} + m • {(1 : ℝ)} := by
  rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_fin]
  have h1 : (X - C (-1 : ℝ)) ^ n ≠ 0 := pow_ne_zero n (X_sub_C_ne_zero (-1 : ℝ))
  have h2 : (X - C (1 : ℝ)) ^ m ≠ 0 := pow_ne_zero m (X_sub_C_ne_zero (1 : ℝ))
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

/-- Complete spectral characterization of the factor-preconditioned saddle-point matrix:
both $P_K^{-1} K P_K^{-\top}$ and $(P_K P_K^\top)^{-1} K$ have spectrum contained in $\{-1, 1\}$,
with $-1$ present whenever $0 < n$, $1$ present whenever $0 < m$, and characteristic polynomial
root multiplicities `n` at `-1` and `m` at `1`. -/
theorem spectrum_factorPrecond_saddleMatrix {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ)
    {L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} {d : Fin n ⊕ Fin m → ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hd : ∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i))
    (hfac : L * Matrix.diagonal d * Lᵀ = saddleMatrix Q A ρ δ) :
    let P := factorPrecond L d
    let K := saddleMatrix Q A ρ δ
    (∀ lam ∈ spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ), lam = -1 ∨ lam = 1) ∧
    (0 < n → (-1 : ℝ) ∈ spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ)) ∧
    (0 < m → (1 : ℝ) ∈ spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ)) ∧
    Multiset.count (-1 : ℝ) (P⁻¹ * K * (P⁻¹)ᵀ).charpoly.roots = n ∧
    Multiset.count (1 : ℝ) (P⁻¹ * K * (P⁻¹)ᵀ).charpoly.roots = m ∧
    ((P * Pᵀ)⁻¹ * K).charpoly = (P⁻¹ * K * (P⁻¹)ᵀ).charpoly ∧
    spectrum ℝ ((P * Pᵀ)⁻¹ * K) = spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ) := by
  intro P K
  have hne : ∀ i, d i ≠ 0 := by
    intro i
    rcases hd i with ⟨_, _, hi⟩ | ⟨_, _, hi⟩
    · exact hi.ne
    · exact hi.ne'
  have hP_unit : IsUnit P := isUnit_factorPrecond hL hdiag hne
  have hpre : P⁻¹ * K * (P⁻¹)ᵀ =
      Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) :=
    precond_saddleMatrix_eq_sign A ρ δ hL hdiag hd hfac
  have hspec : spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ) =
      Set.range (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) := by
    rw [hpre, spectrum_diagonal]
  have hroots : (P⁻¹ * K * (P⁻¹)ᵀ).charpoly.roots = n • {(-1 : ℝ)} + m • {(1 : ℝ)} := by
    rw [hpre, roots_charpoly_diagonal_neg_one_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, charpoly_mul_transpose_inv_mul hP_unit,
      spectrum_mul_transpose_inv_mul hP_unit⟩
  · intro lam hlam
    rw [hspec] at hlam
    rcases hlam with ⟨a | b, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hn
    rw [hspec]
    exact ⟨Sum.inl ⟨0, hn⟩, rfl⟩
  · intro hm
    rw [hspec]
    exact ⟨Sum.inr ⟨0, hm⟩, rfl⟩
  · rw [hroots, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
      Multiset.count_singleton_self, Multiset.count_singleton]
    norm_num
  · rw [hroots, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
      Multiset.count_singleton, Multiset.count_singleton_self]
    norm_num

/-- Hermitian eigenvalue and left-preconditioned eigenvector characterization of
$P_K^{-1} K P_K^{-\top}$ and $(P_K P_K^\top)^{-1} K$: every spectral-theorem eigenvalue of
$P_K^{-1} K P_K^{-\top}$ and every eigenvector eigenvalue of $(P_K P_K^\top)^{-1} K$ is `-1` or
`1`. -/
theorem eigenvalues_factorPrecond_saddleMatrix {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ)
    {L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} {d : Fin n ⊕ Fin m → ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hd : ∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i))
    (hfac : L * Matrix.diagonal d * Lᵀ = saddleMatrix Q A ρ δ) :
    let P := factorPrecond L d
    let K := saddleMatrix Q A ρ δ
    ∃ hH : (P⁻¹ * K * (P⁻¹)ᵀ).IsHermitian,
      (∀ i, hH.eigenvalues i = -1 ∨ hH.eigenvalues i = 1) ∧
      (∀ lam : ℝ, (∃ v : Fin n ⊕ Fin m → ℝ, v ≠ 0 ∧ ((P * Pᵀ)⁻¹ * K) *ᵥ v = lam • v) →
        lam = -1 ∨ lam = 1) := by
  intro P K
  have hpre : P⁻¹ * K * (P⁻¹)ᵀ =
      Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) :=
    precond_saddleMatrix_eq_sign A ρ δ hL hdiag hd hfac
  have hH : (P⁻¹ * K * (P⁻¹)ᵀ).IsHermitian := by
    rw [hpre, isHermitian_iff_isSymm]
    exact isSymm_diagonal _
  have hspec := spectrum_factorPrecond_saddleMatrix A ρ δ hL hdiag hd hfac
  refine ⟨hH, fun i ↦ ?_, fun lam ⟨v, hv0, hv⟩ ↦ ?_⟩
  · have hmem : hH.eigenvalues i ∈ spectrum ℝ (P⁻¹ * K * (P⁻¹)ᵀ) := by
      rw [hH.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩
    exact hspec.1 _ hmem
  · have hmem : lam ∈ spectrum ℝ ((P * Pᵀ)⁻¹ * K) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hv⟩
    rw [hspec.2.2.2.2.2.2] at hmem
    exact hspec.1 _ hmem

/-! ### 3. Sparsified Saddle-Point Matrix $\widehat{K}$ and Preconditioner $\widehat{P}_K$ -/

/-- Sparsified constraint matrix $\widehat{A}$ obtained by zeroing out the first `kc` permuted
columns (index set $\mathcal{N}$) and keeping the trailing `n - kc` columns (index set
$\mathcal{B}$). -/
def sparsifiedConstraint {n m kc : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) : Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ)
    (permReducedConstraint A Pc hkc)).submatrix id (finSplitEquiv hkc).symm *
    (Pc.permMatrix ℝ)ᵀ

/-- Definitional unfolding of `sparsifiedConstraint`. -/
theorem sparsifiedConstraint_def {n m kc : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    sparsifiedConstraint A Pc hkc =
      (Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ)
        (permReducedConstraint A Pc hkc)).submatrix id (finSplitEquiv hkc).symm *
        (Pc.permMatrix ℝ)ᵀ := by
  rfl

/-- Multiplication by `Pc.permMatrix ℝ` recovers the block-column form `[0, A^{(:,B)}]` in split
coordinates. -/
theorem sparsifiedConstraint_mul_permMatrix_submatrix {n m kc : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    (sparsifiedConstraint A Pc hkc * Pc.permMatrix ℝ).submatrix id (finSplitEquiv hkc) =
      Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) (permReducedConstraint A Pc hkc) := by
  rw [sparsifiedConstraint_def, Matrix.mul_assoc, permMatrix_transpose_mul_self, Matrix.mul_one]
  ext i (a | b) <;> simp

/-- `sparsifiedConstraint A Pc hkc * Pc.permMatrix ℝ` vanishes on the dropped `Sum.inl`
columns. -/
@[simp]
theorem sparsifiedConstraint_mul_permMatrix_inl {n m kc : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (i : Fin m) (a : Fin kc) :
    (sparsifiedConstraint A Pc hkc * Pc.permMatrix ℝ) i (finSplitEquiv hkc (Sum.inl a)) = 0 := by
  have h := congrFun (congrFun (sparsifiedConstraint_mul_permMatrix_submatrix A Pc hkc) i)
    (Sum.inl a)
  simpa using h

/-- `sparsifiedConstraint A Pc hkc * Pc.permMatrix ℝ` agrees with `permReducedConstraint` on the
kept `Sum.inr` columns. -/
@[simp]
theorem sparsifiedConstraint_mul_permMatrix_inr {n m kc : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (i : Fin m) (b : Fin (n - kc)) :
    (sparsifiedConstraint A Pc hkc * Pc.permMatrix ℝ) i (finSplitEquiv hkc (Sum.inr b)) =
      permReducedConstraint A Pc hkc i b := by
  have h := congrFun (congrFun (sparsifiedConstraint_mul_permMatrix_submatrix A Pc hkc) i)
    (Sum.inr b)
  simpa using h

/-- When `kc = 0`, `sparsifiedConstraint` coincides with `A`. -/
@[simp]
theorem sparsifiedConstraint_kc_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) :
    sparsifiedConstraint A Pc (Nat.zero_le n) = A := by
  have hmul : sparsifiedConstraint A Pc (Nat.zero_le n) * Pc.permMatrix ℝ =
      A * Pc.permMatrix ℝ := by
    ext i j
    have hidx : ∃ b : Fin (n - 0), finSplitEquiv (Nat.zero_le n) (Sum.inr b) = j := by
      rcases h : (finSplitEquiv (Nat.zero_le n)).symm j with a | b
      · exact Fin.elim0 a
      · exact ⟨b, by rw [← h, Equiv.apply_symm_apply]⟩
    obtain ⟨b, rfl⟩ := hidx
    rw [sparsifiedConstraint_mul_permMatrix_inr, permReducedConstraint_def]
    rfl
  calc sparsifiedConstraint A Pc (Nat.zero_le n)
      = sparsifiedConstraint A Pc (Nat.zero_le n) *
          (Pc.permMatrix ℝ * (Pc.permMatrix ℝ)ᵀ) := by
          rw [permMatrix_mul_transpose_self, Matrix.mul_one]
    _ = (sparsifiedConstraint A Pc (Nat.zero_le n) * Pc.permMatrix ℝ) * (Pc.permMatrix ℝ)ᵀ := by
          rw [Matrix.mul_assoc]
    _ = (A * Pc.permMatrix ℝ) * (Pc.permMatrix ℝ)ᵀ := by rw [hmul]
    _ = A := by rw [Matrix.mul_assoc, permMatrix_mul_transpose_self, Matrix.mul_one]

/-- Sparsified regularized saddle-point matrix $\widehat{K}$ with `(1,1)` block
`-approxRegHessian Q Pc hkc true false ρ` (block-separable approximation with diagonal
$\mathcal{N}$ block and exact $\mathcal{B}$ block) and sparsified constraint block
`sparsifiedConstraint A Pc hkc`. -/
def sparsifiedSaddleMatrix {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (ρ δ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-(approxRegHessian Q Pc hkc true false ρ))
    (sparsifiedConstraint A Pc hkc)ᵀ (sparsifiedConstraint A Pc hkc) (δ • 1)

/-- Definitional unfolding of `sparsifiedSaddleMatrix`. -/
theorem sparsifiedSaddleMatrix_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (ρ δ : ℝ) :
    sparsifiedSaddleMatrix Q A Pc hkc ρ δ =
      Matrix.fromBlocks (-(approxRegHessian Q Pc hkc true false ρ))
        (sparsifiedConstraint A Pc hkc)ᵀ (sparsifiedConstraint A Pc hkc) (δ • 1) := by
  rfl

/-- `sparsifiedSaddleMatrix` equals `saddleMatrix` applied to the approximate Hessian and
sparsified constraint matrix. -/
theorem sparsifiedSaddleMatrix_eq_saddleMatrix {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (ρ δ : ℝ) :
    sparsifiedSaddleMatrix Q A Pc hkc ρ δ =
      saddleMatrix (approxHessian Q Pc hkc true false) (sparsifiedConstraint A Pc hkc) ρ δ := by
  rw [sparsifiedSaddleMatrix_def, saddleMatrix_def, regHessian_def, approxRegHessian_def]

/-- Symmetry of `sparsifiedSaddleMatrix` when `Q` is symmetric. -/
theorem isSymm_sparsifiedSaddleMatrix {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (ρ δ : ℝ) :
    (sparsifiedSaddleMatrix Q A Pc hkc ρ δ).IsSymm := by
  rw [sparsifiedSaddleMatrix_eq_saddleMatrix]
  exact isSymm_saddleMatrix (isSymm_approxHessian hQ Pc hkc true false)
    (sparsifiedConstraint A Pc hkc) ρ δ

/-- Nonsingularity (`IsUnit`) of `sparsifiedSaddleMatrix` for positive semidefinite `Q` and
`0 < ρ`, `0 < δ`. -/
theorem isUnit_sparsifiedSaddleMatrix {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    IsUnit (sparsifiedSaddleMatrix Q A Pc hkc ρ δ) := by
  rw [sparsifiedSaddleMatrix_eq_saddleMatrix]
  exact isUnit_saddleMatrix (posSemidef_approxHessian hQ Pc hkc true false)
    (sparsifiedConstraint A Pc hkc) hρ hδ

/-- Exact Schur-complement identification: the Schur complement of `sparsifiedSaddleMatrix` equals
the column-dropping normal equations preconditioner `permNormalPrecondColOnly` with
`diag2 = false`. -/
theorem sparsifiedNormalMatrix_eq_permNormalPrecondColOnly {n m kc : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    sparsifiedConstraint A Pc hkc * approxInvHessian Q Pc hkc true false ρ *
        (sparsifiedConstraint A Pc hkc)ᵀ + δ • 1 =
      permNormalPrecondColOnly Q A Pc hkc false ρ δ := by
  rw [approxInvHessian_eq_perm_fromBlocks hQ Pc hkc true false hρ, sparsifiedConstraint_def,
    permNormalPrecondColOnly_def, permApproxInvHessianBlock2_def]
  let e₀ : Fin n ≃ Fin kc ⊕ Fin (n - kc) := (finSplitEquiv hkc).symm
  let B := permReducedConstraint A Pc hkc
  let G1 := (approxHessianBlock1 Q Pc hkc true + ρ • 1)⁻¹
  let G2 := (approxHessianBlock2 Q Pc hkc false + ρ • 1)⁻¹
  let A0 := (Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) B).submatrix id e₀
  let G0 := (Matrix.fromBlocks G1 0 0 G2).submatrix e₀ e₀
  have hP_mid : (A0 * (Pc.permMatrix ℝ)ᵀ) *
      (Pc.permMatrix ℝ * G0 * (Pc.permMatrix ℝ)ᵀ) * (A0 * (Pc.permMatrix ℝ)ᵀ)ᵀ =
      A0 * G0 * A0ᵀ := by
    rw [transpose_mul, transpose_transpose]
    calc (A0 * (Pc.permMatrix ℝ)ᵀ) * (Pc.permMatrix ℝ * G0 * (Pc.permMatrix ℝ)ᵀ) *
          (Pc.permMatrix ℝ * A0ᵀ)
        = A0 * ((Pc.permMatrix ℝ)ᵀ * Pc.permMatrix ℝ) * G0 *
            ((Pc.permMatrix ℝ)ᵀ * Pc.permMatrix ℝ) * A0ᵀ := by simp only [Matrix.mul_assoc]
      _ = A0 * G0 * A0ᵀ := by
          rw [permMatrix_transpose_mul_self, Matrix.mul_one, Matrix.mul_one]
  have hAG_block : Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) B *
      Matrix.fromBlocks G1 0 0 G2 = Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) (B * G2) := by
    ext i (a | b)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hAG : A0 * G0 =
      (Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) (B * G2)).submatrix id e₀ := by
    dsimp [A0, G0]
    rw [submatrix_mul_equiv _ _ id e₀ e₀, hAG_block]
  have hAGA : A0 * G0 * A0ᵀ = B * G2 * Bᵀ := by
    rw [hAG]
    dsimp [A0]
    rw [transpose_submatrix, submatrix_mul_equiv _ _ id e₀ id]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  change (A0 * (Pc.permMatrix ℝ)ᵀ) * (Pc.permMatrix ℝ * G0 * (Pc.permMatrix ℝ)ᵀ) *
      (A0 * (Pc.permMatrix ℝ)ᵀ)ᵀ + δ • 1 = B * G2 * Bᵀ + δ • 1
  rw [hP_mid, hAGA]

/-- Block decoupling of `sparsifiedSaddleMatrix` in permuted split coordinates: solving
$\widehat{K} (\Delta x, \Delta y) = (\xi_1, \xi_2)$ reduces to a diagonal solve on $\mathcal{N}$
and a reduced saddle-point solve `ldlPrecondSaddle` on $(\mathcal{B}, \mathrm{dual})$. -/
theorem sparsifiedSaddleMatrix_mulVec_eq_iff {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (ρ δ : ℝ)
    (dx ξ₁ : Fin n → ℝ) (dy ξ₂ : Fin m → ℝ) :
    sparsifiedSaddleMatrix Q A Pc hkc ρ δ *ᵥ Sum.elim dx dy = Sum.elim ξ₁ ξ₂ ↔
      -(approxHessianBlock1 Q Pc hkc true + ρ • 1) *ᵥ
          (((Pc.permMatrix ℝ)ᵀ *ᵥ dx) ∘ finSplitEquiv hkc ∘ Sum.inl) =
          (((Pc.permMatrix ℝ)ᵀ *ᵥ ξ₁) ∘ finSplitEquiv hkc ∘ Sum.inl) ∧
        ldlPrecondSaddle Q A Pc hkc false ρ δ *ᵥ
          Sum.elim (((Pc.permMatrix ℝ)ᵀ *ᵥ dx) ∘ finSplitEquiv hkc ∘ Sum.inr) dy =
          Sum.elim (((Pc.permMatrix ℝ)ᵀ *ᵥ ξ₁) ∘ finSplitEquiv hkc ∘ Sum.inr) ξ₂ := by
  let e := finSplitEquiv hkc
  let F1 := approxHessianBlock1 Q Pc hkc true + ρ • 1
  let F2 := approxHessianBlock2 Q Pc hkc false + ρ • 1
  let B := permReducedConstraint A Pc hkc
  let w : Fin kc ⊕ Fin (n - kc) → ℝ := ((Pc.permMatrix ℝ)ᵀ *ᵥ dx) ∘ e
  let r : Fin kc ⊕ Fin (n - kc) → ℝ := ((Pc.permMatrix ℝ)ᵀ *ᵥ ξ₁) ∘ e
  have hF_eq : approxRegHessian Q Pc hkc true false ρ =
      Pc.permMatrix ℝ * (Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *
        (Pc.permMatrix ℝ)ᵀ := by
    rw [approxRegHessian_def, approxHessian_def]
    have h1 : (Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm =
        (Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc true) 0 0
          (approxHessianBlock2 Q Pc hkc false)).submatrix e.symm e.symm + ρ • 1 := by
      ext i j
      have hij : i = j ↔ e.symm i = e.symm j := e.symm.injective.eq_iff.symm
      rcases h1i : e.symm i with a | b <;> rcases h1j : e.symm j with a' | b' <;>
        simp [F1, F2, h1i, h1j, hij, Matrix.one_apply]
    rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      permMatrix_mul_transpose_self]
  have h1_perm : (Pc.permMatrix ℝ)ᵀ *ᵥ
      (-(approxRegHessian Q Pc hkc true false ρ) *ᵥ dx + (sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy) =
      (-((Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *ᵥ ((Pc.permMatrix ℝ)ᵀ *ᵥ dx))) +
        ((Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) B).submatrix id e.symm)ᵀ *ᵥ dy := by
    rw [mulVec_add, neg_mulVec, mulVec_neg, hF_eq]
    have hP1 : (Pc.permMatrix ℝ)ᵀ *ᵥ
        ((Pc.permMatrix ℝ * (Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *
          (Pc.permMatrix ℝ)ᵀ) *ᵥ dx) =
        (Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *ᵥ ((Pc.permMatrix ℝ)ᵀ *ᵥ dx) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, permMatrix_transpose_mul_self,
        Matrix.one_mul, mulVec_mulVec]
    have hP2 : (Pc.permMatrix ℝ)ᵀ *ᵥ ((sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy) =
        ((Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) B).submatrix id e.symm)ᵀ *ᵥ dy := by
      rw [mulVec_mulVec, sparsifiedConstraint_def, transpose_mul, transpose_transpose,
        ← Matrix.mul_assoc, permMatrix_transpose_mul_self, Matrix.one_mul]
    rw [hP1, hP2]
  have h1_split : (-(approxRegHessian Q Pc hkc true false ρ) *ᵥ dx +
        (sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy = ξ₁) ↔
      (-F1 *ᵥ (w ∘ Sum.inl) = r ∘ Sum.inl) ∧
        (-F2 *ᵥ (w ∘ Sum.inr) + Bᵀ *ᵥ dy = r ∘ Sum.inr) := by
    have hperm_iff : -(approxRegHessian Q Pc hkc true false ρ) *ᵥ dx +
          (sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy = ξ₁ ↔
        ((Pc.permMatrix ℝ)ᵀ *ᵥ (-(approxRegHessian Q Pc hkc true false ρ) *ᵥ dx +
            (sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy)) ∘ e = r := by
      constructor
      · intro h; rw [h]
      · intro h
        have h' : (Pc.permMatrix ℝ)ᵀ *ᵥ (-(approxRegHessian Q Pc hkc true false ρ) *ᵥ dx +
              (sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy) = (Pc.permMatrix ℝ)ᵀ *ᵥ ξ₁ := by
          ext i
          have hi := congrFun h (e.symm i)
          simpa [r] using hi
        have h'' := congrArg (Pc.permMatrix ℝ *ᵥ ·) h'
        rwa [mulVec_mulVec, mulVec_mulVec, permMatrix_mul_transpose_self, one_mulVec,
          one_mulVec] at h''
    rw [hperm_iff, h1_perm]
    have hlhs : ((-((Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *ᵥ
          ((Pc.permMatrix ℝ)ᵀ *ᵥ dx))) +
        ((Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) B).submatrix id e.symm)ᵀ *ᵥ dy) ∘ e =
        Sum.elim (-F1 *ᵥ (w ∘ Sum.inl)) (-F2 *ᵥ (w ∘ Sum.inr) + Bᵀ *ᵥ dy) := by
      have hw1 : (Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *ᵥ
          ((Pc.permMatrix ℝ)ᵀ *ᵥ dx) =
          ((Matrix.fromBlocks F1 0 0 F2) *ᵥ w) ∘ e.symm := by
        rw [submatrix_mulVec_equiv]; rfl
      have hwe : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (a | b) <;> rfl
      have hw1' : ((Matrix.fromBlocks F1 0 0 F2).submatrix e.symm e.symm *ᵥ
            ((Pc.permMatrix ℝ)ᵀ *ᵥ dx)) ∘ e =
          Sum.elim (F1 *ᵥ (w ∘ Sum.inl)) (F2 *ᵥ (w ∘ Sum.inr)) := by
        rw [hw1]
        ext (a | b)
        · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rw [hwe, fromBlocks_mulVec]
          simp
        · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          rw [hwe, fromBlocks_mulVec]
          simp
      have hw2 : (((Matrix.fromCols (0 : Matrix (Fin m) (Fin kc) ℝ) B).submatrix id e.symm)ᵀ *ᵥ
            dy) ∘ e = Sum.elim (0 : Fin kc → ℝ) (Bᵀ *ᵥ dy) := by
        ext (a | b) <;> simp [Matrix.mulVec, dotProduct]
      ext (a | b)
      · have ha1 := congrFun hw1' (Sum.inl a)
        have ha2 := congrFun hw2 (Sum.inl a)
        simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Sum.elim_inl,
          Pi.zero_apply] at ha1 ha2 ⊢
        rw [ha1, ha2, add_zero, neg_mulVec]
        rfl
      · have hb1 := congrFun hw1' (Sum.inr b)
        have hb2 := congrFun hw2 (Sum.inr b)
        simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Sum.elim_inr] at hb1 hb2 ⊢
        rw [hb1, hb2, neg_mulVec]
        rfl
    rw [hlhs]
    constructor
    · intro h
      exact ⟨by ext a; simpa using congrFun h (Sum.inl a),
        by ext b; simpa using congrFun h (Sum.inr b)⟩
    · rintro ⟨ha, hb⟩
      ext (a | b)
      · exact congrFun ha a
      · exact congrFun hb b
  have h2_split : sparsifiedConstraint A Pc hkc *ᵥ dx + (δ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
      dy = B *ᵥ (w ∘ Sum.inr) + (δ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ dy := by
    congr 1
    rw [sparsifiedConstraint_def, ← mulVec_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp (finSplitEquiv hkc), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    change (∑ a : Fin kc, (0 : ℝ) * w (Sum.inl a)) +
        ∑ b : Fin (n - kc), B i b * w (Sum.inr b) =
      ∑ b : Fin (n - kc), B i b * (w ∘ Sum.inr) b
    simp
  have htop : (sparsifiedSaddleMatrix Q A Pc hkc ρ δ *ᵥ Sum.elim dx dy = Sum.elim ξ₁ ξ₂) ↔
      (-(approxRegHessian Q Pc hkc true false ρ) *ᵥ dx +
          (sparsifiedConstraint A Pc hkc)ᵀ *ᵥ dy = ξ₁) ∧
        (sparsifiedConstraint A Pc hkc *ᵥ dx +
          (δ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ dy = ξ₂) := by
    rw [sparsifiedSaddleMatrix_def, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · intro h
      exact ⟨by ext i; simpa using congrFun h (Sum.inl i),
        by ext j; simpa using congrFun h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h2 j
  have hbot : (ldlPrecondSaddle Q A Pc hkc false ρ δ *ᵥ Sum.elim (w ∘ Sum.inr) dy =
        Sum.elim (r ∘ Sum.inr) ξ₂) ↔
      (-F2 *ᵥ (w ∘ Sum.inr) + Bᵀ *ᵥ dy = r ∘ Sum.inr) ∧
        (B *ᵥ (w ∘ Sum.inr) + (δ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ dy = ξ₂) := by
    rw [ldlPrecondSaddle_def, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · ext b
        have hb := congrFun h (Sum.inl b)
        simp only [Sum.elim_inl] at hb
        exact hb
      · ext j
        have hj := congrFun h (Sum.inr j)
        simp only [Sum.elim_inr] at hj
        exact hj
    · rintro ⟨h1, h2⟩
      ext (b | j)
      · exact congrFun h1 b
      · exact congrFun h2 j
  rw [htop, h1_split, h2_split, and_assoc]
  dsimp only [F1, F2, B, w, r, e] at hbot ⊢
  rw [← hbot]
  rfl

/-- Quasi-definite block $L D L^\top$ factorization of the sparsified saddle-point matrix
$\widehat{K}$: for positive semidefinite `Q` and `0 < ρ`, `0 < δ`, $\widehat{K}$ admits a
unit-lower-triangular $L D L^\top$ factorization with `n` negative and `m` positive diagonal
entries. -/
theorem sparsifiedSaddleMatrix_factorization {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (d : Fin n ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix Q A Pc hkc ρ δ := by
  rw [sparsifiedSaddleMatrix_eq_saddleMatrix]
  exact saddleMatrix_factorization (posSemidef_approxHessian hQ Pc hkc true false)
    (sparsifiedConstraint A Pc hkc) hρ hδ

/-- Spectral characterization of the sparsified factorization preconditioner $\widehat{P}_K =
\widehat{L} |\widehat{D}|^{1/2}$: both $\widehat{P}_K^{-1} \widehat{K} \widehat{P}_K^{-\top}$
and $(\widehat{P}_K \widehat{P}_K^\top)^{-1} \widehat{K}$ have spectrum in $\{-1, 1\}$, with
multiplicities `n` at `-1` and `m` at `1`. -/
theorem spectrum_sparsifiedFactorPrecond {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (ρ δ : ℝ)
    {L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} {d : Fin n ⊕ Fin m → ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hd : ∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i))
    (hfac : L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix Q A Pc hkc ρ δ) :
    let P := factorPrecond L d
    let Khat := sparsifiedSaddleMatrix Q A Pc hkc ρ δ
    (∀ lam ∈ spectrum ℝ (P⁻¹ * Khat * (P⁻¹)ᵀ), lam = -1 ∨ lam = 1) ∧
    (0 < n → (-1 : ℝ) ∈ spectrum ℝ (P⁻¹ * Khat * (P⁻¹)ᵀ)) ∧
    (0 < m → (1 : ℝ) ∈ spectrum ℝ (P⁻¹ * Khat * (P⁻¹)ᵀ)) ∧
    Multiset.count (-1 : ℝ) (P⁻¹ * Khat * (P⁻¹)ᵀ).charpoly.roots = n ∧
    Multiset.count (1 : ℝ) (P⁻¹ * Khat * (P⁻¹)ᵀ).charpoly.roots = m ∧
    ((P * Pᵀ)⁻¹ * Khat).charpoly = (P⁻¹ * Khat * (P⁻¹)ᵀ).charpoly ∧
    spectrum ℝ ((P * Pᵀ)⁻¹ * Khat) = spectrum ℝ (P⁻¹ * Khat * (P⁻¹)ᵀ) := by
  have hfac' : L * Matrix.diagonal d * Lᵀ =
      saddleMatrix (approxHessian Q Pc hkc true false) (sparsifiedConstraint A Pc hkc) ρ δ := by
    rwa [← sparsifiedSaddleMatrix_eq_saddleMatrix]
  simpa only [← sparsifiedSaddleMatrix_eq_saddleMatrix] using
    spectrum_factorPrecond_saddleMatrix (sparsifiedConstraint A Pc hkc) ρ δ hL hdiag hd hfac'

/-- Preconditioning the exact regularized saddle-point matrix `saddleMatrix Q A ρ δ` from left and
right by $\widehat{P}_K = L |D|^{1/2}$ from a factorization $L D L^\top = \widehat{K}$ of
`sparsifiedSaddleMatrix Q A Pc hkc ρ δ`: the MINRES inner-product preconditioner
$\widehat{P}_K \widehat{P}_K^\top$ is symmetric positive definite, $\widehat{P}_K^{-1} \widehat{K}
\widehat{P}_K^{-\top} = \mathrm{diag}(-I_n, I_m)$, and the symmetrically preconditioned exact
saddle-point matrix $\widehat{P}_K^{-1} K \widehat{P}_K^{-\top}$ is symmetric with characteristic
polynomial and spectrum equal to those of $(\widehat{P}_K \widehat{P}_K^\top)^{-1} K$. -/
theorem sparsifiedFactorPrecond_on_saddleMatrix {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Q.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (ρ δ : ℝ) {L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} {d : Fin n ⊕ Fin m → ℝ}
    (hL : (L.submatrix ofLex ofLex).IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hd : ∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i))
    (hfac : L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix Q A Pc hkc ρ δ) :
    let Phat := factorPrecond L d
    let Khat := sparsifiedSaddleMatrix Q A Pc hkc ρ δ
    let K := saddleMatrix Q A ρ δ
    (Phat * Phatᵀ).PosDef ∧
      Phat⁻¹ * Khat * (Phat⁻¹)ᵀ =
        Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) ∧
      (Phat⁻¹ * K * (Phat⁻¹)ᵀ).IsSymm ∧
      ((Phat * Phatᵀ)⁻¹ * K).charpoly = (Phat⁻¹ * K * (Phat⁻¹)ᵀ).charpoly ∧
      spectrum ℝ ((Phat * Phatᵀ)⁻¹ * K) = spectrum ℝ (Phat⁻¹ * K * (Phat⁻¹)ᵀ) := by
  intro Phat Khat K
  have hne : ∀ i, d i ≠ 0 := by
    intro i
    rcases hd i with ⟨_, _, hi⟩ | ⟨_, _, hi⟩
    · exact hi.ne
    · exact hi.ne'
  have hL_unit : IsUnit L := isUnit_of_isLowerTriangular_ofLex hL hdiag
  have hP_unit : IsUnit Phat := isUnit_factorPrecond_of_isUnit hL_unit hne
  have hfac' : L * Matrix.diagonal d * Lᵀ =
      saddleMatrix (approxHessian Q Pc hkc true false) (sparsifiedConstraint A Pc hkc) ρ δ := by
    rwa [← sparsifiedSaddleMatrix_eq_saddleMatrix]
  have hKhat_sign : Phat⁻¹ * Khat * (Phat⁻¹)ᵀ =
      Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) := by
    dsimp [Phat, Khat]
    rw [sparsifiedSaddleMatrix_eq_saddleMatrix]
    exact precond_saddleMatrix_eq_sign (sparsifiedConstraint A Pc hkc) ρ δ hL hdiag hd hfac'
  refine ⟨posDef_factorPrecond_mul_transpose hL_unit hne, hKhat_sign, ?_,
    charpoly_mul_transpose_inv_mul hP_unit, spectrum_mul_transpose_inv_mul hP_unit⟩
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_saddleMatrix hQ_symm A ρ δ).eq, Matrix.mul_assoc]

/-- When `Q` is diagonal and `kc = 0`, `sparsifiedSaddleMatrix` coincides with the exact
`saddleMatrix`. -/
theorem sparsifiedSaddleMatrix_eq_saddleMatrix_of_diagonal_kc_zero {n m : ℕ} (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (ρ δ : ℝ) :
    sparsifiedSaddleMatrix (Matrix.diagonal q) A Pc (Nat.zero_le n) ρ δ =
      saddleMatrix (Matrix.diagonal q) A ρ δ := by
  rw [sparsifiedSaddleMatrix_eq_saddleMatrix, approxHessian_eq_self_of_diagonal,
    sparsifiedConstraint_kc_zero]

/-! ### 4. Counterexample for Literal Unregularized Sparsified Display -/

/-- Literal unregularized `(1,1)`-block matrix
$\begin{bmatrix} -\widehat{Q} & \widehat{A}^\top \\ \widehat{A} & \delta I_m \end{bmatrix}$
omitting $+\rho I_n$ from the `(1,1)` block. -/
def unregSparsifiedSaddleMatrix {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (δ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-(approxHessian Q Pc hkc true false))
    (sparsifiedConstraint A Pc hkc)ᵀ (sparsifiedConstraint A Pc hkc) (δ • 1)

/-- Definitional unfolding of `unregSparsifiedSaddleMatrix`. -/
theorem unregSparsifiedSaddleMatrix_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (δ : ℝ) :
    unregSparsifiedSaddleMatrix Q A Pc hkc δ =
      Matrix.fromBlocks (-(approxHessian Q Pc hkc true false))
        (sparsifiedConstraint A Pc hkc)ᵀ (sparsifiedConstraint A Pc hkc) (δ • 1) := by
  rfl

/-- Non-degenerate counterexample (`m = 2 < n = 4`, `kc = 1`, non-diagonal `Q.PosSemidef` with
strict $(\mathcal{N}, \mathcal{B})$ diagonal ordering `0 < Q j j < Q 0 0` for all `j ≠ 0` and
`Q ≠ approxHessian Q 1 hkc true false`, `A.HasFullRowRank`, `Pc = 1`, `δ = 1`): the literal
unregularized matrix `unregSparsifiedSaddleMatrix Q A 1 hkc 1` is singular (`¬ IsUnit`) and
therefore admits no $1 \times 1$-pivot factorization `L * Matrix.diagonal d * Lᵀ` with invertible
`L` (in particular, unit-lower-triangular `L`) and nonzero diagonal `d` (nor invertible
`factorPrecond L d`) under **any** symmetric permutation `P`. -/
theorem not_exists_invertible_ldl_unregSparsifiedSaddle :
    let hkc : 1 ≤ 4 := by decide
    let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 4 else if i = 3 ∨ j = 3 then (if i = j then 1 else 0) else 1
    let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 3 then 0 else 1) else (if j = 0 ∨ j = 3 then 1 else 0)
    let K_unreg := unregSparsifiedSaddleMatrix Q A 1 hkc 1
    Q.PosSemidef ∧
      Q ≠ approxHessian Q 1 hkc true false ∧
      (∀ j : Fin 4, j ≠ 0 → 0 < Q j j ∧ Q j j < Q 0 0) ∧
      A.HasFullRowRank ∧
      ¬ IsUnit K_unreg ∧
      ∀ (P : Equiv.Perm (Fin 4 ⊕ Fin 2)) (L : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ)
        (d : Fin 4 ⊕ Fin 2 → ℝ),
        L * Matrix.diagonal d * Lᵀ = P.permMatrix ℝ * K_unreg * (P.permMatrix ℝ)ᵀ →
        ¬ (IsUnit L ∧ ∀ i, d i ≠ 0) ∧ ¬ IsUnit (factorPrecond L d) := by
  intro hkc Q A K_unreg
  have hQ_psd : Q.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · rw [star_trivial]
      have hid : v ⬝ᵥ (Q *ᵥ v) = 3 * v 0 ^ 2 + (v 0 + v 1 + v 2) ^ 2 + v 3 ^ 2 := by
        simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [hid]; positivity
  have he_inl0 : (finSplitEquiv hkc).symm 0 = Sum.inl 0 :=
    (finSplitEquiv hkc).injective (by rw [Equiv.apply_symm_apply, finSplitEquiv_def]; decide)
  have he_inr0 : (finSplitEquiv hkc).symm 1 = Sum.inr 0 :=
    (finSplitEquiv hkc).injective (by rw [Equiv.apply_symm_apply, finSplitEquiv_def]; decide)
  have hQ_ne : Q ≠ approxHessian Q 1 hkc true false := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    rw [approxHessian_def] at h01
    simp [permMatrix_one, Matrix.submatrix_apply, he_inl0, he_inr0, Q] at h01
  have hQ_ord : ∀ j : Fin 4, j ≠ 0 → 0 < Q j j ∧ Q j j < Q 0 0 := by
    intro j hj; fin_cases j <;> simp [Q] at hj ⊢
  have hA_full : A.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_injective.mpr fun y₁ y₂ hy ↦ by
      have h2 := congrFun hy 2; have h3 := congrFun hy 3
      simp only [Matrix.mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, A, Matrix.of_apply]
        at h2 h3
      norm_num at h2 h3
      ext i; fin_cases i <;> [exact h2; exact h3]
  have hK_not_unit : ¬ IsUnit K_unreg := fun hunit ↦ by
    let u : Fin 4 → ℝ := Sum.elim (0 : Fin 1 → ℝ) ![1, -1, 0] ∘ (finSplitEquiv hkc).symm
    let w : Fin 4 ⊕ Fin 2 → ℝ := Sum.elim u 0
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (finSplitEquiv hkc (Sum.inr 0)))
      simp [w, u] at h1
    have hue : u ∘ (finSplitEquiv hkc).symm.symm = Sum.elim (0 : Fin 1 → ℝ) ![1, -1, 0] := by
      ext x; simp [u]
    have hinr : finSplitEquiv hkc (Sum.inr 0) = 1 ∧ finSplitEquiv hkc (Sum.inr 1) = 2 ∧
        finSplitEquiv hkc (Sum.inr 2) = 3 := by
      rw [finSplitEquiv_def]; decide
    have hQhat_u : approxHessian Q 1 hkc true false *ᵥ u = 0 := by
      rw [approxHessian_def, permMatrix_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
        submatrix_mulVec_equiv, hue, fromBlocks_mulVec]
      have hB2 : approxHessianBlock2 Q 1 hkc false *ᵥ ![1, -1, 0] = 0 := by
        ext b; fin_cases b <;>
          simp [approxHessianBlock2_def, hessianBlock2_def, permMatrix_one, Matrix.mulVec,
            dotProduct, Fin.sum_univ_three, hinr.1, hinr.2.1, hinr.2.2, Q]
      simp [hB2]
    have hAhat_u : sparsifiedConstraint A 1 hkc *ᵥ u = 0 := by
      rw [sparsifiedConstraint_def, permMatrix_one, transpose_one, Matrix.mul_one,
        submatrix_mulVec_equiv, hue]
      have hB : permReducedConstraint A 1 hkc *ᵥ ![1, -1, 0] = 0 := by
        ext i; fin_cases i <;>
          simp [permReducedConstraint_def, permMatrix_one, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three, hinr.1, hinr.2.1, hinr.2.2, A]
      ext i
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hB i
    have hKw : K_unreg *ᵥ w = 0 := by
      dsimp [K_unreg, w]
      rw [unregSparsifiedSaddleMatrix_def, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, hQhat_u, hAhat_u,
        mulVec_zero, neg_zero, add_zero]
      ext (a | b) <;> simp
    exact hw_ne ((mulVec_injective_iff_isUnit.mpr hunit) (by simpa using hKw))
  refine ⟨hQ_psd, hQ_ne, hQ_ord, hA_full, hK_not_unit, fun P L d hfac ↦ ?_⟩
  have hPK_not_unit : ¬ IsUnit (P.permMatrix ℝ * K_unreg * (P.permMatrix ℝ)ᵀ) := fun hPK ↦ by
    apply hK_not_unit
    have hback : K_unreg = (P.permMatrix ℝ)ᵀ *
        (P.permMatrix ℝ * K_unreg * (P.permMatrix ℝ)ᵀ) * P.permMatrix ℝ := by
      calc K_unreg = ((P.permMatrix ℝ)ᵀ * P.permMatrix ℝ) * K_unreg *
            ((P.permMatrix ℝ)ᵀ * P.permMatrix ℝ) := by
            rw [permMatrix_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
        _ = (P.permMatrix ℝ)ᵀ * (P.permMatrix ℝ * K_unreg * (P.permMatrix ℝ)ᵀ) *
            P.permMatrix ℝ := by simp only [Matrix.mul_assoc]
    rw [hback]
    have hPT_unit : IsUnit (P.permMatrix ℝ)ᵀ := by
      rw [transpose_permMatrix]; exact isUnit_permMatrix P⁻¹
    exact (hPT_unit.mul hPK).mul (isUnit_permMatrix P)
  refine ⟨fun ⟨hL, hd⟩ ↦ hPK_not_unit ?_, fun hP_unit ↦ ?_⟩
  · rw [← hfac]
    have hD : IsUnit (Matrix.diagonal d) := (isUnit_iff_isUnit_det _).mpr <| by
      rw [det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i).isUnit
    have hLT : IsUnit Lᵀ :=
      (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact (isUnit_iff_isUnit_det L).mp hL)
    exact (hL.mul hD).mul hLT
  · have hdet_prod : (factorPrecond L d).det = L.det * ∏ i, Real.sqrt |d i| := by
      rw [factorPrecond_def, det_mul, det_diagonal]
    have hdet_ne : (factorPrecond L d).det ≠ 0 :=
      IsUnit.ne_zero ((isUnit_iff_isUnit_det _).mp hP_unit)
    rw [hdet_prod] at hdet_ne
    have hL_unit : IsUnit L :=
      (isUnit_iff_isUnit_det L).mpr (left_ne_zero_of_mul hdet_ne).isUnit
    have hd_ne : ∀ i, d i ≠ 0 := fun i hi ↦ by
      apply right_ne_zero_of_mul hdet_ne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hD : IsUnit (Matrix.diagonal d) := (isUnit_iff_isUnit_det _).mpr <| by
      rw [det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i).isUnit
    have hLT : IsUnit Lᵀ := (isUnit_iff_isUnit_det _).mpr
      (by rw [det_transpose]; exact (isUnit_iff_isUnit_det L).mp hL_unit)
    exact hPK_not_unit (hfac ▸ (hL_unit.mul hD).mul hLT)

end Papers.arxiv_2107_06822
