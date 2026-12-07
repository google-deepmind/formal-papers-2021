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

public import Papers.arxiv_2107_06822.NormalEquations

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

/-!
# Normal Equations Preconditioner Construction (Section 2.1)

This module formalizes the scaled constraint matrix, block decomposition, and Cholesky-based
preconditioner $P_{NE,(k_c, k_r)}$ from Section 2.1 of Jacek Gondzio, Spyridon Pougkakiotis, and
John W. Pearson, *"General-purpose preconditioning for regularized interior point methods"*
(`arXiv:2107.06822v2`), under standard Lean axioms.

## Main declarations

- Scaled constraint matrix and block decompositions: `scaledConstraint`, `scaledBlock11`,
  `scaledBlock12`, `scaledBlock21`, `scaledBlock22`, `permNormalBlock11`, `permNormalBlock21`,
  `permNormalBlock22`, `droppedNormalBlock22`, `scaledConstraint_mul_transpose_add_smul_one`,
  `perm_approxNormalMatrix_submatrix_eq_fromBlocks`.
- Cholesky-based normal equations preconditioner: `permNormalPrecond`, `normalPrecond`,
  `posDef_permNormalBlock11`, `posDef_droppedNormalBlock22`, `posDef_permNormalPrecond`,
  `posDef_normalPrecond`, `smul_one_le_permNormalPrecond`, `smul_one_le_normalPrecond`,
  `permNormalPrecond_le_add_sigmax_sq`, `normalPrecond_le_add_opNorm_sq_div_smul_one`,
  `permNormalPrecond_kc_zero`, `permNormalPrecond_kr_zero`, `permNormalPrecond_zero_zero`.

## Source correspondence

- `` (``, Eq. 2.3): `scaledConstraint`, `permNormalPrecond`, `normalPrecond`,
  `permNormalPrecond_kc_zero`, `permNormalPrecond_kr_zero`, `permNormalPrecond_zero_zero`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_06822

/-! ### 1. Scaled Constraint Matrix and Block Decomposition -/

/-- Scaled constraint matrix
$B = \mathscr{P}_r A \widehat{G}^{1/2} \mathscr{P}_c$. -/
noncomputable def scaledConstraint {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) * Pc.permMatrix ℝ

/-- Definitional unfolding of `scaledConstraint`. -/
theorem scaledConstraint_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) :
    scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ =
      Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
        Pc.permMatrix ℝ := by
  rfl

/-- Gram identity $B B^\top + \delta I_m = \mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$. -/
theorem scaledConstraint_mul_transpose_add_smul_one {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (δ : ℝ) :
    scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ *
        (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ)ᵀ + δ • 1 =
      Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ := by
  rw [scaledConstraint_def, approxNormalMatrix_def]
  have hGpd := posDef_approxInvHessian hQ Pc hkc diag1 diag2 hρ
  have hsqrt : CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
      (CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ))ᵀ =
      approxInvHessian Q Pc hkc diag1 diag2 ρ :=
    hGpd.posSemidef.sqrt_mul_transpose_sqrt
  have hBB :
      (Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
          Pc.permMatrix ℝ) *
        (Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
          Pc.permMatrix ℝ)ᵀ =
      Pr.permMatrix ℝ * (A * approxInvHessian Q Pc hkc diag1 diag2 ρ * Aᵀ) *
        (Pr.permMatrix ℝ)ᵀ := by
    simp only [transpose_mul]
    calc Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
          Pc.permMatrix ℝ * ((Pc.permMatrix ℝ)ᵀ *
          ((CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ))ᵀ *
            (Aᵀ * (Pr.permMatrix ℝ)ᵀ)))
        = Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
            (Pc.permMatrix ℝ * (Pc.permMatrix ℝ)ᵀ) *
            (CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ))ᵀ * Aᵀ *
            (Pr.permMatrix ℝ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Pr.permMatrix ℝ * (A *
            (CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
              (CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ))ᵀ) * Aᵀ) *
            (Pr.permMatrix ℝ)ᵀ := by
          rw [permMatrix_mul_transpose_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Pr.permMatrix ℝ * (A * approxInvHessian Q Pc hkc diag1 diag2 ρ * Aᵀ) *
            (Pr.permMatrix ℝ)ᵀ := by rw [hsqrt]
  rw [hBB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    permMatrix_mul_transpose_self]

/-- Leading $k_r \times k_c$ block $B_{11}$ of $B$. -/
noncomputable def scaledBlock11 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin kr) (Fin kc) ℝ :=
  (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
    (finSplitEquiv hkr ∘ Sum.inl) (finSplitEquiv hkc ∘ Sum.inl)

/-- Definitional unfolding of `scaledBlock11`. -/
theorem scaledBlock11_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ =
      (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
        (finSplitEquiv hkr ∘ Sum.inl) (finSplitEquiv hkc ∘ Sum.inl) := by
  rfl

/-- Top-right $k_r \times (n - k_c)$ block $B_{12}$ of $B$. -/
noncomputable def scaledBlock12 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin kr) (Fin (n - kc)) ℝ :=
  (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
    (finSplitEquiv hkr ∘ Sum.inl) (finSplitEquiv hkc ∘ Sum.inr)

/-- Definitional unfolding of `scaledBlock12`. -/
theorem scaledBlock12_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ =
      (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
        (finSplitEquiv hkr ∘ Sum.inl) (finSplitEquiv hkc ∘ Sum.inr) := by
  rfl

/-- Bottom-left $(m - k_r) \times k_c$ block $B_{21}$ of $B$. -/
noncomputable def scaledBlock21 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin (m - kr)) (Fin kc) ℝ :=
  (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
    (finSplitEquiv hkr ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inl)

/-- Definitional unfolding of `scaledBlock21`. -/
theorem scaledBlock21_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ =
      (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
        (finSplitEquiv hkr ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inl) := by
  rfl

/-- Bottom-right $(m - k_r) \times (n - k_c)$ block $B_{22}$ of $B$. -/
noncomputable def scaledBlock22 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin (m - kr)) (Fin (n - kc)) ℝ :=
  (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
    (finSplitEquiv hkr ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inr)

/-- Definitional unfolding of `scaledBlock22`. -/
theorem scaledBlock22_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ =
      (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
        (finSplitEquiv hkr ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inr) := by
  rfl

/-- Block $(1,1)$ of $\mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$,
$\widehat{M}_{11} = B_{11} B_{11}^\top + B_{12} B_{12}^\top + \delta I_{k_r}$. -/
noncomputable def permNormalBlock11 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin kr) (Fin kr) ℝ :=
  scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
    scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
    δ • 1

/-- Definitional unfolding of `permNormalBlock11`. -/
theorem permNormalBlock11_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
        scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
        δ • 1 := by
  rfl

/-- Block $(2,1)$ of $\mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$,
$\widehat{M}_{21} = B_{21} B_{11}^\top + B_{22} B_{12}^\top$. -/
noncomputable def permNormalBlock21 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin (m - kr)) (Fin kr) ℝ :=
  scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
    scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ

/-- Definitional unfolding of `permNormalBlock21`. -/
theorem permNormalBlock21_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ =
      scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
        scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ := by
  rfl

/-- Block $(2,2)$ of $\mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$,
$\widehat{M}_{22} = B_{21} B_{21}^\top + B_{22} B_{22}^\top + \delta I_{m - k_r}$. -/
noncomputable def permNormalBlock22 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin (m - kr)) (Fin (m - kr)) ℝ :=
  scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
    scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
    δ • 1

/-- Definitional unfolding of `permNormalBlock22`. -/
theorem permNormalBlock22_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
        scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ +
        δ • 1 := by
  rfl

/-- Dropped trailing block $\widetilde{M}_{22} = \widehat{M}_{22} - B_{21} B_{21}^\top$. -/
noncomputable def droppedNormalBlock22 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin (m - kr)) (Fin (m - kr)) ℝ :=
  permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ -
    scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ

/-- Definitional unfolding of `droppedNormalBlock22`. -/
theorem droppedNormalBlock22_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ -
        scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ := by
  rfl

/-- Algebraic simplification $\widetilde{M}_{22} = B_{22} B_{22}^\top + \delta I_{m - k_r}$. -/
theorem droppedNormalBlock22_eq {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ + δ • 1 := by
  rw [droppedNormalBlock22_def, permNormalBlock22_def]
  abel

private lemma scaledConstraint_submatrix_eq_fromBlocks {n m kc kr : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) :
    (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ).submatrix
        (finSplitEquiv hkr) (finSplitEquiv hkc) =
      Matrix.fromBlocks
        (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)
        (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)
        (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)
        (scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ) := by
  ext (i | i) (j | j) <;> rfl

/-- Block decomposition of $\mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$ along
`finSplitEquiv hkr`. -/
theorem perm_approxNormalMatrix_submatrix_eq_fromBlocks {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
          (Pr.permMatrix ℝ)ᵀ).submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) =
      Matrix.fromBlocks
        (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)
        (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ
        (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)
        (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) := by
  rw [← scaledConstraint_mul_transpose_add_smul_one hQ A Pc Pr hkc diag1 diag2 hρ δ]
  set B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
  have hadd : (B * Bᵀ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix
      (finSplitEquiv hkr) (finSplitEquiv hkr) =
      (B * Bᵀ).submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) + δ • 1 := by
    ext x y
    simp [Matrix.one_apply]
  rw [hadd]
  have hmul : (B * Bᵀ).submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) =
      B.submatrix (finSplitEquiv hkr) (finSplitEquiv hkc) *
        (B.submatrix (finSplitEquiv hkr) (finSplitEquiv hkc))ᵀ := by
    rw [transpose_submatrix]
    exact submatrix_mul B Bᵀ (finSplitEquiv hkr) (finSplitEquiv hkc) (finSplitEquiv hkr)
      (finSplitEquiv hkc).bijective
  rw [hmul, scaledConstraint_submatrix_eq_fromBlocks, fromBlocks_transpose, fromBlocks_multiply]
  rw [permNormalBlock11_def, permNormalBlock21_def, permNormalBlock22_def]
  ext (i | i) (j | j)
  · simp [Matrix.one_apply, add_assoc]
  · simp [transpose_add, transpose_mul]
  · simp
  · simp [Matrix.one_apply, add_assoc]

/-! ### 2. Cholesky-Based Preconditioner $P_{NE,(k_c, k_r)}$ and Loewner Bounds -/

/-- Cholesky-based normal equations preconditioner $P_{NE,(k_c, k_r)}$ in permuted row coordinates,
defined as the block-diagonal matrix $\mathrm{diag}(\widehat{M}_{11}, \widetilde{M}_{22})$
mapped onto `Fin m` via `(finSplitEquiv hkr).symm`. -/
noncomputable def permNormalPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.fromBlocks
    (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
    (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)).submatrix
      (finSplitEquiv hkr).symm (finSplitEquiv hkr).symm

/-- Definitional unfolding of `permNormalPrecond`. -/
theorem permNormalPrecond_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      (Matrix.fromBlocks
        (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
        (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)).submatrix
          (finSplitEquiv hkr).symm (finSplitEquiv hkr).symm := by
  rfl

/-- Preconditioner in original row coordinates of $\widehat{M}$:
$\mathscr{P}_r^\top P_{NE,(k_c, k_r)} \mathscr{P}_r$. -/
noncomputable def normalPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Pr.permMatrix ℝ)ᵀ * permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ * Pr.permMatrix ℝ

/-- Definitional unfolding of `normalPrecond`. -/
theorem normalPrecond_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      (Pr.permMatrix ℝ)ᵀ * permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *
        Pr.permMatrix ℝ := by
  rfl

/-- When `Pr = 1`, `normalPrecond` coincides with `permNormalPrecond`. -/
@[simp]
theorem normalPrecond_one {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) (ρ δ : ℝ) :
    normalPrecond Q A Pc 1 hkc hkr diag1 diag2 ρ δ =
      permNormalPrecond Q A Pc 1 hkc hkr diag1 diag2 ρ δ := by
  rw [normalPrecond_def, permMatrix_one, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- When `Pr = Equiv.refl _`, `normalPrecond` coincides with `permNormalPrecond`. -/
@[simp]
theorem normalPrecond_refl {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) (ρ δ : ℝ) :
    normalPrecond Q A Pc (Equiv.refl _) hkc hkr diag1 diag2 ρ δ =
      permNormalPrecond Q A Pc (Equiv.refl _) hkc hkr diag1 diag2 ρ δ := by
  rw [normalPrecond_def, permMatrix_refl, transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma posDef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
      hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq]
  · rw [star_trivial]
    have hzd : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hzd, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
      simpa [dotProduct, star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have h2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
      simpa [dotProduct, star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
    change 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr))
    by_cases hl : z ∘ Sum.inl = 0
    · have hr : z ∘ Sum.inr ≠ 0 := fun hr0 ↦
        hz (by ext (i | j) <;> [exact congrFun hl i; exact congrFun hr0 j])
      have h2p : 0 < (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
        simpa [dotProduct, star_trivial] using hB.dotProduct_mulVec_pos hr
      linarith
    · have h1p : 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
        simpa [dotProduct, star_trivial] using hA.dotProduct_mulVec_pos hl
      linarith

/-- Positive definiteness of $\widehat{M}_{11}$ for `0 < δ`. -/
theorem posDef_permNormalBlock11 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).PosDef := by
  rw [permNormalBlock11_def, add_comm]
  refine (PosDef.one.smul hδ).add_posSemidef ?_
  have h1 : (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ)
  have h2 : (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ *
      (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ)
  exact h1.add h2

/-- Positive definiteness of $\widetilde{M}_{22}$ for `0 < δ`. -/
theorem posDef_droppedNormalBlock22 {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).PosDef := by
  rw [droppedNormalBlock22_eq, add_comm]
  refine (PosDef.one.smul hδ).add_posSemidef ?_
  simpa [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ)

/-- Positive definiteness of `permNormalPrecond` for `0 < δ`. -/
theorem posDef_permNormalPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).PosDef := by
  rw [permNormalPrecond_def]
  exact (posDef_fromBlocks_zero
    (posDef_permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ hδ)
    (posDef_droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ hδ)).submatrix
      (finSplitEquiv hkr).symm.injective

/-- Positive definiteness of `normalPrecond` for `0 < δ`. -/
theorem posDef_normalPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).PosDef := by
  rw [normalPrecond_def]
  exact (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ
    hδ).transpose_mul_mul_of_orthogonal (permMatrix_transpose_mul_self Pr)

/-- Loewner lower bound $\delta I_m \preceq P_{NE,(k_c, k_r)}$. -/
theorem smul_one_le_permNormalPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
      permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [isHermitian_iff_isSymm]
    refine IsSymm.sub ?_ (isSymm_one.smul δ)
    rw [permNormalPrecond_def, IsSymm, transpose_submatrix, fromBlocks_transpose, transpose_zero,
      transpose_zero]
    have h1 : (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
      rw [permNormalBlock11_def]
      refine IsSymm.add (IsSymm.add ?_ ?_) (isSymm_one.smul δ) <;>
        simp [IsSymm, transpose_mul]
    have h2 : (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
      rw [droppedNormalBlock22_eq]
      exact IsSymm.add (by simp [IsSymm, transpose_mul]) (isSymm_one.smul δ)
    rw [h1.eq, h2.eq]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, permNormalPrecond_def]
    let w := v ∘ finSplitEquiv hkr
    have hw_sub : (Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
          (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)).submatrix
          (finSplitEquiv hkr).symm (finSplitEquiv hkr).symm *ᵥ v =
        ((Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
          (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)) *ᵥ w) ∘
          (finSplitEquiv hkr).symm := by
      rw [submatrix_mulVec_equiv]
      simp [w]
    rw [hw_sub]
    have hdot_eq : v ⬝ᵥ (((Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)
        0 0 (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)) *ᵥ w) ∘
        (finSplitEquiv hkr).symm) =
        w ⬝ᵥ (Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
          (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) *ᵥ w) :=
      dotProduct_comp_equiv_symm v _ (finSplitEquiv hkr)
    have hdot_v : v ⬝ᵥ ((δ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) = δ * (w ⬝ᵥ w) := by
      have hwv : w ⬝ᵥ w = v ⬝ᵥ v :=
        comp_equiv_dotProduct_comp_equiv v v (finSplitEquiv hkr)
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hwv]
    rw [hdot_eq, hdot_v]
    let w₁ : Fin kr → ℝ := w ∘ Sum.inl
    let w₂ : Fin (m - kr) → ℝ := w ∘ Sum.inr
    have hw_elim : w = Sum.elim w₁ w₂ := by ext (i | j) <;> rfl
    rw [hw_elim, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    have h1 : δ * (∑ i, w₁ i * w₁ i) ≤
        ∑ i, w₁ i * (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₁) i := by
      set B11 := scaledBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ
      set B12 := scaledBlock12 Q A Pc Pr hkc hkr diag1 diag2 ρ
      rw [permNormalBlock11_def, add_mulVec, add_mulVec, smul_mulVec, one_mulVec]
      have hgram1 : 0 ≤ w₁ ⬝ᵥ ((B11 * B11ᵀ) *ᵥ w₁) := by
        simpa [star_trivial] using
          (posSemidef_self_mul_conjTranspose B11).dotProduct_mulVec_nonneg w₁
      have hgram2 : 0 ≤ w₁ ⬝ᵥ ((B12 * B12ᵀ) *ᵥ w₁) := by
        simpa [star_trivial] using
          (posSemidef_self_mul_conjTranspose B12).dotProduct_mulVec_nonneg w₁
      have hsum : w₁ ⬝ᵥ ((B11 * B11ᵀ) *ᵥ w₁ + (B12 * B12ᵀ) *ᵥ w₁ + δ • w₁) =
          w₁ ⬝ᵥ ((B11 * B11ᵀ) *ᵥ w₁) + w₁ ⬝ᵥ ((B12 * B12ᵀ) *ᵥ w₁) + δ * (w₁ ⬝ᵥ w₁) := by
        rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      change δ * (w₁ ⬝ᵥ w₁) ≤ w₁ ⬝ᵥ ((B11 * B11ᵀ) *ᵥ w₁ + (B12 * B12ᵀ) *ᵥ w₁ + δ • w₁)
      linarith
    have h2 : δ * (∑ j, w₂ j * w₂ j) ≤
        ∑ j, w₂ j * (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₂) j := by
      set B22 := scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ
      rw [droppedNormalBlock22_eq, add_mulVec, smul_mulVec, one_mulVec]
      have hgram : 0 ≤ w₂ ⬝ᵥ ((B22 * B22ᵀ) *ᵥ w₂) := by
        simpa [star_trivial] using
          (posSemidef_self_mul_conjTranspose B22).dotProduct_mulVec_nonneg w₂
      have hsum : w₂ ⬝ᵥ ((B22 * B22ᵀ) *ᵥ w₂ + δ • w₂) =
          w₂ ⬝ᵥ ((B22 * B22ᵀ) *ᵥ w₂) + δ * (w₂ ⬝ᵥ w₂) := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      change δ * (w₂ ⬝ᵥ w₂) ≤ w₂ ⬝ᵥ ((B22 * B22ᵀ) *ᵥ w₂ + δ • w₂)
      linarith
    rw [mul_add]
    exact add_le_add h1 h2

/-- Loewner lower bound $\delta I_m \preceq P_{NE,\mathrm{orig}}$ in original row coordinates. -/
theorem smul_one_le_normalPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ := by
  rw [Matrix.le_iff]
  have hsub := Matrix.le_iff.mp (smul_one_le_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)
  have hconj : (Pr.permMatrix ℝ)ᵀ * (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ - δ • 1) *
      Pr.permMatrix ℝ = normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ - δ • 1 := by
    rw [normalPrecond_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, permMatrix_transpose_mul_self]
  rw [← hconj]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hsub.conjTranspose_mul_mul_same (Pr.permMatrix ℝ)

/-- Loewner upper bound $P_{NE,(k_c, k_r)} \preceq (\delta + \sigma_{\max}(B)^2) I_m$. -/
theorem permNormalPrecond_le_add_sigmax_sq {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ ≤
      (δ + (toEuclideanLin (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ)).singularValues 0 ^ 2) •
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
  set B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
  have hB_norm : (toEuclideanLin B).singularValues 0 = ‖B‖ :=
    (l2_opNorm_eq_singularValues_zero B).symm
  have hB_quad : ∀ z : Fin m → ℝ, z ⬝ᵥ ((B * Bᵀ) *ᵥ z) ≤ ‖B‖ ^ 2 * (z ⬝ᵥ z) := by
    intro z
    have hBT_norm : ‖Bᵀ‖ = ‖B‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B
    have hdot : z ⬝ᵥ ((B * Bᵀ) *ᵥ z) = (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have hle : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Bᵀ *ᵥ z)‖ ≤
        ‖B‖ * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm z‖ := by
      rw [← hBT_norm]
      simpa using Bᵀ.l2_opNorm_mulVec ((WithLp.equiv 2 (Fin m → ℝ)).symm z)
    have hsq : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Bᵀ *ᵥ z)‖ ^ 2 ≤
        ‖B‖ ^ 2 * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm z‖ ^ 2 := by
      calc ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Bᵀ *ᵥ z)‖ ^ 2
          ≤ (‖B‖ * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖B‖ ^ 2 * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm z‖ ^ 2 := by ring
    have hz1 : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Bᵀ *ᵥ z)‖ ^ 2 = (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hz2 : ‖(WithLp.equiv 2 (Fin m → ℝ)).symm z‖ ^ 2 = z ⬝ᵥ z := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rwa [hdot, ← hz1, ← hz2]
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [isHermitian_iff_isSymm]
    refine IsSymm.sub (isSymm_one.smul _) ?_
    rw [permNormalPrecond_def, IsSymm, transpose_submatrix, fromBlocks_transpose, transpose_zero,
      transpose_zero]
    have h1 : (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
      rw [permNormalBlock11_def]
      refine IsSymm.add (IsSymm.add ?_ ?_) (isSymm_one.smul δ) <;>
        simp [IsSymm, transpose_mul]
    have h2 : (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
      rw [droppedNormalBlock22_eq]
      exact IsSymm.add (by simp [IsSymm, transpose_mul]) (isSymm_one.smul δ)
    rw [h1.eq, h2.eq]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hB_norm]
    let w := v ∘ finSplitEquiv hkr
    let w₁ : Fin kr → ℝ := w ∘ Sum.inl
    let w₂ : Fin (m - kr) → ℝ := w ∘ Sum.inr
    have hw_elim : w = Sum.elim w₁ w₂ := by ext (i | j) <;> rfl
    have hdot_v : v ⬝ᵥ (permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ v) =
        w₁ ⬝ᵥ (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₁) +
          w₂ ⬝ᵥ (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₂) := by
      rw [permNormalPrecond_def, submatrix_mulVec_equiv]
      have hcmp : v ⬝ᵥ ((Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)
          0 0 (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) *ᵥ w) ∘
          (finSplitEquiv hkr).symm) =
          w ⬝ᵥ (Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
            (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) *ᵥ w) :=
        dotProduct_comp_equiv_symm v _ (finSplitEquiv hkr)
      rw [Equiv.symm_symm]
      change v ⬝ᵥ ((Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
          (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) *ᵥ w) ∘
          (finSplitEquiv hkr).symm) = _
      rw [hcmp, hw_elim, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    have hw_norm : v ⬝ᵥ v = w₁ ⬝ᵥ w₁ + w₂ ⬝ᵥ w₂ := by
      have hwv : v ⬝ᵥ v = w ⬝ᵥ w := (comp_equiv_dotProduct_comp_equiv v v (finSplitEquiv hkr)).symm
      rw [hwv, hw_elim]
      simp [dotProduct, Fintype.sum_sum_type]
    let u₁ : Fin m → ℝ := Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘ (finSplitEquiv hkr).symm
    let u₂ : Fin m → ℝ := Sum.elim (0 : Fin kr → ℝ) w₂ ∘ (finSplitEquiv hkr).symm
    have hu₁_norm : u₁ ⬝ᵥ u₁ = w₁ ⬝ᵥ w₁ := by
      rw [comp_equiv_dotProduct_comp_equiv]
      simp [dotProduct, Fintype.sum_sum_type]
    have hu₂_norm : u₂ ⬝ᵥ u₂ = w₂ ⬝ᵥ w₂ := by
      rw [comp_equiv_dotProduct_comp_equiv]
      simp [dotProduct, Fintype.sum_sum_type]
    have hS_sub : (B * Bᵀ + δ • 1).submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) =
        Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ)
          (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ
          (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)
          (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) := by
      rw [scaledConstraint_mul_transpose_add_smul_one hQ A Pc Pr hkc diag1 diag2 hρ δ]
      exact perm_approxNormalMatrix_submatrix_eq_fromBlocks hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
    have hquad₁ : w₁ ⬝ᵥ (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₁) =
        u₁ ⬝ᵥ ((B * Bᵀ) *ᵥ u₁) + δ * (w₁ ⬝ᵥ w₁) := by
      have hquad := congrArg (fun M ↦ Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
          (M *ᵥ Sum.elim w₁ (0 : Fin (m - kr) → ℝ))) hS_sub
      rw [fromBlocks_mulVec] at hquad
      have hR : Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
          Sum.elim
            (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘ Sum.inl) +
              (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ *ᵥ
                (Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘ Sum.inr))
            (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *ᵥ
                (Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘ Sum.inl) +
              permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘ Sum.inr)) =
          w₁ ⬝ᵥ (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₁) := by
        simp [dotProduct, Fintype.sum_sum_type]
      have hL : Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
          ((B * Bᵀ + δ • 1).submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ
            Sum.elim w₁ (0 : Fin (m - kr) → ℝ)) =
          u₁ ⬝ᵥ ((B * Bᵀ) *ᵥ u₁) + δ * (w₁ ⬝ᵥ w₁) := by
        rw [submatrix_mulVec_equiv]
        have heq_sum : Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ⬝ᵥ
            (((B * Bᵀ + δ • 1) *ᵥ (Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘
              (finSplitEquiv hkr).symm)) ∘ finSplitEquiv hkr) =
            u₁ ⬝ᵥ ((B * Bᵀ + δ • 1) *ᵥ u₁) := by
          have := dotProduct_comp_equiv_symm (Sum.elim w₁ (0 : Fin (m - kr) → ℝ))
            ((B * Bᵀ + δ • 1) *ᵥ u₁) (finSplitEquiv hkr).symm
          simp [u₁]
        change Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ⬝ᵥ (((B * Bᵀ + δ • 1) *ᵥ
          (Sum.elim w₁ (0 : Fin (m - kr) → ℝ) ∘ (finSplitEquiv hkr).symm)) ∘
          finSplitEquiv hkr) = _
        rw [heq_sum, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
          smul_eq_mul, hu₁_norm]
      rw [hL, hR] at hquad
      exact hquad.symm
    have hquad₂ : w₂ ⬝ᵥ (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₂) ≤
        u₂ ⬝ᵥ ((B * Bᵀ) *ᵥ u₂) + δ * (w₂ ⬝ᵥ w₂) := by
      have hquad := congrArg (fun M ↦ Sum.elim (0 : Fin kr → ℝ) w₂ ⬝ᵥ
          (M *ᵥ Sum.elim (0 : Fin kr → ℝ) w₂)) hS_sub
      rw [fromBlocks_mulVec] at hquad
      have hR : Sum.elim (0 : Fin kr → ℝ) w₂ ⬝ᵥ
          Sum.elim
            (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) w₂ ∘ Sum.inl) +
              (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) w₂ ∘ Sum.inr))
            (permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) w₂ ∘ Sum.inl) +
              permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ
                (Sum.elim (0 : Fin kr → ℝ) w₂ ∘ Sum.inr)) =
          w₂ ⬝ᵥ (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₂) := by
        simp [dotProduct, Fintype.sum_sum_type]
      have hL : Sum.elim (0 : Fin kr → ℝ) w₂ ⬝ᵥ
          ((B * Bᵀ + δ • 1).submatrix (finSplitEquiv hkr) (finSplitEquiv hkr) *ᵥ
            Sum.elim (0 : Fin kr → ℝ) w₂) =
          u₂ ⬝ᵥ ((B * Bᵀ) *ᵥ u₂) + δ * (w₂ ⬝ᵥ w₂) := by
        rw [submatrix_mulVec_equiv]
        have heq_sum : Sum.elim (0 : Fin kr → ℝ) w₂ ⬝ᵥ
            (((B * Bᵀ + δ • 1) *ᵥ (Sum.elim (0 : Fin kr → ℝ) w₂ ∘
              (finSplitEquiv hkr).symm)) ∘ finSplitEquiv hkr) =
            u₂ ⬝ᵥ ((B * Bᵀ + δ • 1) *ᵥ u₂) := by
          have := dotProduct_comp_equiv_symm (Sum.elim (0 : Fin kr → ℝ) w₂)
            ((B * Bᵀ + δ • 1) *ᵥ u₂) (finSplitEquiv hkr).symm
          simp [u₂]
        change Sum.elim (0 : Fin kr → ℝ) w₂ ⬝ᵥ (((B * Bᵀ + δ • 1) *ᵥ
          (Sum.elim (0 : Fin kr → ℝ) w₂ ∘ (finSplitEquiv hkr).symm)) ∘
          finSplitEquiv hkr) = _
        rw [heq_sum, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
          smul_eq_mul, hu₂_norm]
      have hB21_nn : 0 ≤ w₂ ⬝ᵥ ((scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
          (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ) *ᵥ w₂) := by
        simpa [star_trivial] using
          (posSemidef_self_mul_conjTranspose
            (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)).dotProduct_mulVec_nonneg w₂
      have hdiff : w₂ ⬝ᵥ (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₂) =
          w₂ ⬝ᵥ (permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ *ᵥ w₂) -
            w₂ ⬝ᵥ ((scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ *
              (scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ)ᵀ) *ᵥ w₂) := by
        rw [droppedNormalBlock22_def, sub_mulVec, dotProduct_sub]
      rw [hL, hR] at hquad
      linarith
    have hb1 := hB_quad u₁
    have hb2 := hB_quad u₂
    rw [hu₁_norm] at hb1
    rw [hu₂_norm] at hb2
    rw [hdot_v, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hw_norm]
    nlinarith

/-- Loewner upper bound $P_{NE,\mathrm{orig}} \preceq (\delta + \|A\|_2^2 / \rho) I_m$
used in the spectral analysis of the augmented system preconditioner. -/
theorem normalPrecond_le_add_opNorm_sq_div_smul_one {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ ≤
      (δ + ‖A‖ ^ 2 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hB_le :
      (toEuclideanLin (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ)).singularValues 0 ^ 2 ≤
        ‖A‖ ^ 2 / ρ := by
    rw [← l2_opNorm_eq_singularValues_zero (scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ),
      scaledConstraint_def]
    have hPr_le : ‖Pr.permMatrix ℝ‖ ≤ 1 := permMatrix_l2_opNorm_le Pr
    have hPc_le : ‖Pc.permMatrix ℝ‖ ≤ 1 := permMatrix_l2_opNorm_le Pc
    have hGpd := posDef_approxInvHessian hQ Pc hkc diag1 diag2 hρ
    have hG_le :
        approxInvHessian Q Pc hkc diag1 diag2 ρ ≤ (ρ⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hF_ge :
          ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ approxRegHessian Q Pc hkc diag1 diag2 ρ := by
        rw [approxRegHessian_def, Matrix.le_iff]
        simpa [add_sub_cancel_right] using posSemidef_approxHessian hQ Pc hkc diag1 diag2
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [isHermitian_iff_isSymm]
        exact (isSymm_one.smul ρ⁻¹).sub hGpd.isHermitian.isSymm
      · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul]
        have hF_pd := posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ
        by_cases hne : n = 0
        · subst hne
          have hx0 : x = 0 := by ext ⟨i, hi⟩; omega
          simp [hx0]
        · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
          have hmin_ge : ρ ≤ hF_pd.isHermitian.isSymm.minEigenvalue := by
            refine hF_pd.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
            have hc := (Matrix.le_iff.mp hF_ge).dotProduct_mulVec_nonneg c
            rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
              dotProduct_smul, smul_eq_mul] at hc
            exact hc
          have hGmax : hGpd.isHermitian.isSymm.maxEigenvalue ≤ ρ⁻¹ := by
            have hGmax' : hF_pd.inv.isHermitian.isSymm.maxEigenvalue ≤ ρ⁻¹ := by
              rw [hF_pd.maxEigenvalue_inv]
              exact inv_anti₀ hρ hmin_ge
            simpa only [approxInvHessian_def] using hGmax'
          calc x ⬝ᵥ (approxInvHessian Q Pc hkc diag1 diag2 ρ *ᵥ x)
              ≤ hGpd.isHermitian.isSymm.maxEigenvalue * (x ⬝ᵥ x) :=
                hGpd.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
            _ ≤ ρ⁻¹ * (x ⬝ᵥ x) := by
                gcongr
                simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hsqrt_norm_sq : ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ ^ 2 ≤ ρ⁻¹ := by
      have hsq_pos : (CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hnorm_sq : ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ ^ 2 =
          ‖approxInvHessian Q Pc hkc diag1 diag2 ρ‖ := by
        have h1 := l2_opNorm_conjTranspose_mul_self
          (CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ))
        rw [hsq_pos.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hGpd.posSemidef.nonneg] at h1
        linarith [sq (‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖)]
      rw [hnorm_sq]
      change ‖(approxInvHessian Q Pc hkc diag1 diag2 ρ).toEuclideanLin.toContinuousLinearMap‖ ≤ ρ⁻¹
      rw [← hGpd.posSemidef.maxEigenvalue_eq_l2_opNorm]
      change hGpd.isHermitian.isSymm.maxEigenvalue ≤ ρ⁻¹
      by_cases hne : Nonempty (Fin n)
      · refine hGpd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
        have hc := (Matrix.le_iff.mp hG_le).dotProduct_mulVec_nonneg c
        rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul] at hc
        exact hc
      · have _ : IsEmpty (Fin n) := not_nonempty_iff.mp hne
        have : hGpd.isHermitian.isSymm.maxEigenvalue = 0 := by
          rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
        rw [this]
        exact inv_nonneg.mpr hρ.le
    have hBnorm_le : ‖Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
        Pc.permMatrix ℝ‖ ≤ 1 * ‖A‖ * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ * 1 := by
      calc ‖Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
              Pc.permMatrix ℝ‖
          ≤ ‖Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ *
              ‖Pc.permMatrix ℝ‖ := l2_opNorm_mul _ _
        _ ≤ (‖Pr.permMatrix ℝ * A‖ * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖) *
              ‖Pc.permMatrix ℝ‖ := by
            gcongr; exact l2_opNorm_mul _ _
        _ ≤ ((‖Pr.permMatrix ℝ‖ * ‖A‖) * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖) *
              ‖Pc.permMatrix ℝ‖ := by
            gcongr; exact l2_opNorm_mul _ _
        _ ≤ 1 * ‖A‖ * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ * 1 := by
            gcongr
    have hBnorm_le' : ‖Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
        Pc.permMatrix ℝ‖ ≤ ‖A‖ * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ := by
      linarith
    calc ‖Pr.permMatrix ℝ * A * CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ) *
            Pc.permMatrix ℝ‖ ^ 2
        ≤ (‖A‖ * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hBnorm_le' 2
      _ = ‖A‖ ^ 2 * ‖CFC.sqrt (approxInvHessian Q Pc hkc diag1 diag2 ρ)‖ ^ 2 := by ring
      _ ≤ ‖A‖ ^ 2 * ρ⁻¹ := by gcongr
      _ = ‖A‖ ^ 2 / ρ := div_eq_mul_inv _ _
  have h1 := permNormalPrecond_le_add_sigmax_sq hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
  have h2 : permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ ≤
      (δ + ‖A‖ ^ 2 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine h1.trans ?_
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [isHermitian_iff_isSymm]
      exact (isSymm_one.smul _).sub (isSymm_one.smul _)
    · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, smul_mulVec,
        one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
      gcongr
  rw [normalPrecond_def, Matrix.le_iff]
  have hsub := Matrix.le_iff.mp h2
  have hconj : (Pr.permMatrix ℝ)ᵀ * ((δ + ‖A‖ ^ 2 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ) * Pr.permMatrix ℝ =
      (δ + ‖A‖ ^ 2 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ := by
    rw [normalPrecond_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, permMatrix_transpose_mul_self]
  change ((δ + ‖A‖ ^ 2 / ρ) • 1 - normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).PosSemidef
  rw [← hconj]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hsub.conjTranspose_mul_mul_same (Pr.permMatrix ℝ)

/-- Reduction of `permNormalPrecond` when `kc = 0`:
$P_{NE,(0, k_r)}$ equals the block diagonal $\mathrm{diag}(\widehat{M}_{11}, \widehat{M}_{22})$. -/
theorem permNormalPrecond_kc_zero {n m kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    permNormalPrecond Q A Pc Pr (Nat.zero_le n) hkr diag1 diag2 ρ δ =
      (Matrix.fromBlocks
        (permNormalBlock11 Q A Pc Pr (Nat.zero_le n) hkr diag1 diag2 ρ δ) 0 0
        (permNormalBlock22 Q A Pc Pr (Nat.zero_le n) hkr diag1 diag2 ρ δ)).submatrix
          (finSplitEquiv hkr).symm (finSplitEquiv hkr).symm := by
  have hb21 : scaledBlock21 Q A Pc Pr (Nat.zero_le n) hkr diag1 diag2 ρ = 0 := by
    ext i j
    exact Fin.elim0 j
  rw [permNormalPrecond_def, droppedNormalBlock22_def, hb21, Matrix.zero_mul, sub_zero]

/-- Reduction of `permNormalPrecond` when `kr = 0`:
$P_{NE,(k_c, 0)}$ equals $\widetilde{M}_{22}$ up to `finCongr (Nat.sub_zero m)`. -/
theorem permNormalPrecond_kr_zero {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    permNormalPrecond Q A Pc Pr hkc (Nat.zero_le m) diag1 diag2 ρ δ =
      (droppedNormalBlock22 Q A Pc Pr hkc (Nat.zero_le m) diag1 diag2 ρ δ).submatrix
        (finCongr (Nat.sub_zero m).symm) (finCongr (Nat.sub_zero m).symm) := by
  ext i j
  rw [permNormalPrecond_def, Matrix.submatrix_apply, Matrix.submatrix_apply]
  have hsymm : ∀ x : Fin m,
      (finSplitEquiv (Nat.zero_le m)).symm x = Sum.inr (finCongr (Nat.sub_zero m).symm x) := by
    intro x
    apply (finSplitEquiv (Nat.zero_le m)).injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finSplitEquiv_def]
  rw [hsymm i, hsymm j]
  rfl

/-- Reduction of `permNormalPrecond` when `kc = 0` and `kr = 0`:
$P_{NE,(0, 0)} = \mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$. -/
theorem permNormalPrecond_zero_zero {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    permNormalPrecond Q A Pc Pr (Nat.zero_le n) (Nat.zero_le m) diag1 diag2 ρ δ =
      Pr.permMatrix ℝ * approxNormalMatrix Q A Pc (Nat.zero_le n) diag1 diag2 ρ δ *
        (Pr.permMatrix ℝ)ᵀ := by
  have hS := perm_approxNormalMatrix_submatrix_eq_fromBlocks hQ A Pc Pr (Nat.zero_le n)
    (Nat.zero_le m) diag1 diag2 hρ δ
  rw [permNormalPrecond_kc_zero]
  have h1 := congrArg (fun M ↦ M.submatrix (finSplitEquiv (Nat.zero_le m)).symm
      (finSplitEquiv (Nat.zero_le m)).symm) hS
  have hleft : ((Pr.permMatrix ℝ * approxNormalMatrix Q A Pc (Nat.zero_le n) diag1 diag2 ρ δ *
      (Pr.permMatrix ℝ)ᵀ).submatrix (finSplitEquiv (Nat.zero_le m))
        (finSplitEquiv (Nat.zero_le m))).submatrix
      (finSplitEquiv (Nat.zero_le m)).symm (finSplitEquiv (Nat.zero_le m)).symm =
      Pr.permMatrix ℝ * approxNormalMatrix Q A Pc (Nat.zero_le n) diag1 diag2 ρ δ *
        (Pr.permMatrix ℝ)ᵀ := by
    ext i j; simp
  rw [hleft] at h1
  rw [h1]
  ext i j
  simp only [Matrix.submatrix_apply]
  rcases h1i : (finSplitEquiv (Nat.zero_le m)).symm i with i₁ | i₂
  · exact Fin.elim0 i₁
  · rcases h1j : (finSplitEquiv (Nat.zero_le m)).symm j with j₁ | j₂
    · exact Fin.elim0 j₁
    · rfl

end Papers.arxiv_2107_06822
