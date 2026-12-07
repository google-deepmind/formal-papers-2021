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

public import Papers.arxiv_2107_06822.BlockDiagPrecond
public import Papers.arxiv_2107_06822.FactorPrecond
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Linear Programming Interior-Point Normal Equations and Splittings (Section 4.1)

This module formalizes Section 4.1 of Jacek Gondzio, Spyridon Pougkakiotis, and John W. Pearson,
*"General-purpose preconditioning for regularized interior point methods"* (`arXiv:2107.06822v2`),
together with a joint LP interior-point witness and counterexamples for the two typographical
discrepancies on line 520, under standard Lean axioms.

## Main declarations

- **Section 4.1 (LP normal equations & spectral bounds)**: `lpBarrierDiag`, `lpHessian`,
  `lpInvWeight`, `lpNormalMatrixInvWeight_eq`, `regNormalMatrix_lpHessian_eq`,
  `approxNormalMatrix_lpHessian_eq_regNormalMatrix`, `lpBarrierParam`,
  `lpBarrierParam_eq_dotProduct_div`, `lpBarrierParam_pos`,
  `lpBarrierParam_univ_eq_compSlackGap_div`, `lpBarrierParam_of_isCentralPathPoint`,
  `lpColDropPrecond`, `lpColDropPrecond_eq_permNormalPrecond`, `lpColDropPrecond_eq_normalPrecond`,
  `lpColDropPrecond_ldl_solve_eq`, `lpDroppedMaxWeight`, `spectral_bound_lpColDropPrecond`,
  `lpInvWeight_le_div_of_mem`, `spectral_bound_lpColDropPrecond_uniform`,
  `spectral_bound_lpColDropPrecond_kc_zero`.
- **Section 4.1 ($I_m + U + V$ splitting & L520 counterexamples)**:
  `permNormalPrecond_inv_mul_rank_le`, `normalPrecond_inv_mul_rank_le`,
  `lp_precond_one_add_lowRank_add_smallNorm`, `not_rank_le_two_kc_add_kr_of_normalPrecond`,
  `not_exists_lowRank_add_unscaled_deltaN_of_lp`.
- **Intended-domain LP witness**: `exists_lp_ipm_witness`.

## Source correspondence

- ``, ``,
  `` (Eq. 4.1): `lpBarrierDiag`, `lpHessian`,
  `lpNormalMatrixInvWeight_eq`, `lpBarrierParam`, `lpColDropPrecond`,
  `spectral_bound_lpColDropPrecond`, `spectral_bound_lpColDropPrecond_uniform`,
  `lp_precond_one_add_lowRank_add_smallNorm`.

## Formalization Notes

- In Section 4.1 (L520), the prose first states `2 k_r + k_c` outliers and then swaps indices to
  write `rank(U) ≤ 2 k_c + k_r`. The sharp bound is `2 k_r + k_c` (`normalPrecond_inv_mul_rank_le`),
  falsifying the literal `2 k_c + k_r` bound on a strictly positive LP interior iterate at
  `m = 2, n = 2, kc = 0, kr = 1` (`not_rank_le_two_kc_add_kr_of_normalPrecond`).
- On L520, $P^{-1} M = I_m + U + V$ has $V = P^{-1} \Delta_{\mathcal{N}}$ rather than literal
  $\Delta_{\mathcal{N}}$ (`lp_precond_one_add_lowRank_add_smallNorm`), falsifying the unscaled
  formula on a strictly positive LP interior iterate at `m = 2, n = 4, kN = 2, kc = 0, kr = 0`
  (`not_exists_lowRank_add_unscaled_deltaN_of_lp`).
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_06822

private lemma val_finSplitEquiv_inl {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (finSplitEquiv hk (Sum.inl i)).val = i.val := by
  rw [finSplitEquiv_def]; simp [finSumFinEquiv_apply_left]

private lemma val_finSplitEquiv_inr {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) :
    (finSplitEquiv hk (Sum.inr j)).val = k + j.val := by
  rw [finSplitEquiv_def]; simp [finSumFinEquiv_apply_right]

/-! ### 1. Linear Programming Normal Equations and Spectral Bound (Section 4.1) -/

/-- Diagonal primal-dual barrier Hessian entries for linear programming:
$d_i = z_i / x_i$ for $i \in \mathcal{I}$ and $0$ for free variables $i \notin \mathcal{I}$. -/
noncomputable def lpBarrierDiag {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ inI then z i / x i else 0

/-- Definitional unfolding of `lpBarrierDiag`. -/
theorem lpBarrierDiag_def {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) :
    lpBarrierDiag inI x z = fun i ↦ if i ∈ inI then z i / x i else 0 := by rfl

/-- Evaluation of `lpBarrierDiag` on an inequality-constrained index `i ∈ inI`. -/
@[simp]
theorem lpBarrierDiag_mem {n : ℕ} {inI : Finset (Fin n)} (x z : Fin n → ℝ) {i : Fin n}
    (hi : i ∈ inI) : lpBarrierDiag inI x z i = z i / x i := by simp [lpBarrierDiag_def, hi]

/-- Evaluation of `lpBarrierDiag` on a free-variable index `i ∉ inI`. -/
@[simp]
theorem lpBarrierDiag_notMem {n : ℕ} {inI : Finset (Fin n)} (x z : Fin n → ℝ) {i : Fin n}
    (hi : i ∉ inI) : lpBarrierDiag inI x z i = 0 := by simp [lpBarrierDiag_def, hi]

/-- Nonnegativity of `lpBarrierDiag` under `0 < x i` and `0 ≤ z i` on `inI`. -/
theorem lpBarrierDiag_nonneg {n : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (i : Fin n) : 0 ≤ lpBarrierDiag inI x z i := by
  by_cases hi : i ∈ inI
  · rw [lpBarrierDiag_mem x z hi]; exact div_nonneg (hx i hi).2 (hx i hi).1.le
  · rw [lpBarrierDiag_notMem x z hi]

/-- Diagonal LP barrier Hessian
$Q = \mathrm{diag}(z^{\mathcal{I}} / x^{\mathcal{I}}, 0_{\mathcal{F}})$. -/
noncomputable def lpHessian {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (lpBarrierDiag inI x z)

/-- Definitional unfolding of `lpHessian`. -/
theorem lpHessian_def {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) :
    lpHessian inI x z = Matrix.diagonal (lpBarrierDiag inI x z) := by rfl

/-- Symmetry of `lpHessian`. -/
theorem isSymm_lpHessian {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) :
    (lpHessian inI x z).IsSymm := by rw [lpHessian_def]; exact isSymm_diagonal _

/-- Positive semidefiniteness of `lpHessian` when `0 < x i` and `0 ≤ z i` on `inI`. -/
theorem posSemidef_lpHessian {n : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) : (lpHessian inI x z).PosSemidef := by
  rw [lpHessian_def]; exact PosSemidef.diagonal (lpBarrierDiag_nonneg hx)

/-- Diagonal weight $G^{(i,i)}$ of the regularized LP normal equations:
$1 / (\rho + z_i / x_i)$ for $i \in \mathcal{I}$ and $1 / \rho$ for $i \notin \mathcal{I}$. -/
noncomputable def lpInvWeight {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) (ρ : ℝ) :
    Fin n → ℝ :=
  fun i ↦ if i ∈ inI then 1 / (ρ + z i / x i) else 1 / ρ

/-- Definitional unfolding of `lpInvWeight`. -/
theorem lpInvWeight_def {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) (ρ : ℝ) :
    lpInvWeight inI x z ρ = fun i ↦ if i ∈ inI then 1 / (ρ + z i / x i) else 1 / ρ := by rfl

/-- Positivity of `lpInvWeight` when `0 < ρ` and `∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i`. -/
theorem lpInvWeight_pos {n : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) {ρ : ℝ} (hρ : 0 < ρ) (i : Fin n) :
    0 < lpInvWeight inI x z ρ i := by
  rw [lpInvWeight_def]; dsimp only
  split_ifs with hi
  · exact one_div_pos.mpr (add_pos_of_pos_of_nonneg hρ (div_nonneg (hx i hi).2 (hx i hi).1.le))
  · exact one_div_pos.mpr hρ

/-- Explicit diagonal formula for `invRegHessian (lpHessian inI x z) ρ`. -/
theorem lpNormalMatrixInvWeight_eq {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ)
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) {ρ : ℝ} (hρ : 0 < ρ) :
    invRegHessian (lpHessian inI x z) ρ =
      Matrix.diagonal fun i ↦ if i ∈ inI then 1 / (ρ + z i / x i) else 1 / ρ := by
  rw [invRegHessian_def, regHessian_def, lpHessian_def]
  have hsum : Matrix.diagonal (lpBarrierDiag inI x z) + ρ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun i ↦ lpBarrierDiag inI x z i + ρ := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  rw [hsum]
  apply Matrix.inv_eq_left_inv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ inI
    · have hpos : ρ + z i / x i ≠ 0 :=
        (add_pos_of_pos_of_nonneg hρ (div_nonneg (hx i hi).2 (hx i hi).1.le)).ne'
      simp only [diagonal_apply_eq, lpBarrierDiag_mem x z hi, hi, ↓reduceIte, one_div,
        Matrix.one_apply_eq]
      rw [add_comm (z i / x i) ρ]
      exact inv_mul_cancel₀ hpos
    · simp only [diagonal_apply_eq, lpBarrierDiag_notMem x z hi, hi, ↓reduceIte, one_div,
        zero_add, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ hρ.ne'
  · simp [hij]

/-- Explicit LP regularized normal equations matrix $M = A G A^\top + \delta I_m$. -/
theorem regNormalMatrix_lpHessian_eq {n m : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ)
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (δ : ℝ) :
    regNormalMatrix (lpHessian inI x z) A ρ δ =
      A * Matrix.diagonal (fun i ↦ if i ∈ inI then 1 / (ρ + z i / x i) else 1 / ρ) * Aᵀ +
        δ • 1 := by
  rw [regNormalMatrix_def, lpNormalMatrixInvWeight_eq inI x z hx hρ]

/-- In the LP case, `approxNormalMatrix` coincides with `regNormalMatrix` since `lpHessian` is
diagonal. -/
theorem approxNormalMatrix_lpHessian_eq_regNormalMatrix {n m kc : ℕ} (inI : Finset (Fin n))
    (x z : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) (ρ δ : ℝ) :
    approxNormalMatrix (lpHessian inI x z) A Pc hkc diag1 diag2 ρ δ =
      regNormalMatrix (lpHessian inI x z) A ρ δ := by
  rw [lpHessian_def]
  exact approxNormalMatrix_eq_regNormalMatrix_of_diagonal (lpBarrierDiag inI x z) A Pc hkc diag1
    diag2 ρ δ

/-- IPM barrier parameter $\mu = (x^{\mathcal{I}})^\top z^{\mathcal{I}} / n$. -/
noncomputable def lpBarrierParam {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) : ℝ :=
  (∑ i ∈ inI, x i * z i) / n

/-- Definitional unfolding of `lpBarrierParam`. -/
theorem lpBarrierParam_def {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) :
    lpBarrierParam inI x z = (∑ i ∈ inI, x i * z i) / n := by rfl

/-- Dot-product formula for `lpBarrierParam` when `∀ i ∉ inI, z i = 0`. -/
theorem lpBarrierParam_eq_dotProduct_div {n : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hz : ∀ i ∉ inI, z i = 0) : lpBarrierParam inI x z = (x ⬝ᵥ z) / n := by
  rw [lpBarrierParam_def, dotProduct]
  congr 1
  exact Finset.sum_subset (Finset.subset_univ inI) fun i _ hi ↦ by simp [hz i hi]

/-- Positivity of `lpBarrierParam` for `0 < n`, nonempty `inI`, and `0 < x i`, `0 < z i`. -/
theorem lpBarrierParam_pos {n : ℕ} (hn : 0 < n) {inI : Finset (Fin n)} (hI : inI.Nonempty)
    {x z : Fin n → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 < z i) : 0 < lpBarrierParam inI x z := by
  rw [lpBarrierParam_def]
  exact div_pos (Finset.sum_pos (fun i hi ↦ mul_pos (hx i hi).1 (hx i hi).2) hI)
    (Nat.cast_pos.mpr hn)

/-- When `inI = Finset.univ`, `lpBarrierParam` equals `LinearProgramming.compSlackGap x z / n`. -/
theorem lpBarrierParam_univ_eq_compSlackGap_div {n : ℕ} (x z : Fin n → ℝ) :
    lpBarrierParam Finset.univ x z = LinearProgramming.compSlackGap x z / n := by
  rw [lpBarrierParam_def, LinearProgramming.compSlackGap_eq_sum]

/-- On a standard-form central-path point (`inI = Finset.univ`), `lpBarrierParam` equals `μ`. -/
theorem lpBarrierParam_of_isCentralPathPoint {n m : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x z : Fin n → ℝ) (y : Fin m → ℝ) (μ : ℝ)
    (hcp : LinearProgramming.IsCentralPathPoint A b c μ x y z) :
    lpBarrierParam Finset.univ x z = μ := by
  rw [lpBarrierParam_def]
  have hsum : ∑ i : Fin n, x i * z i = (n : ℝ) * μ := by simp [hcp.compSlack]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Column-dropping LP normal equations preconditioner $P_{NE,(|\mathcal{N}|, 0)}$
formed with exact diagonal block scaling. -/
noncomputable def lpColDropPrecond {n m kc : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (ρ δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  permNormalPrecondColOnly (lpHessian inI x z) A Pc hkc true ρ δ

/-- Definitional unfolding of `lpColDropPrecond`. -/
theorem lpColDropPrecond_def {n m kc : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (ρ δ : ℝ) :
    lpColDropPrecond inI x z A Pc hkc ρ δ =
      permNormalPrecondColOnly (lpHessian inI x z) A Pc hkc true ρ δ := by rfl

/-- Positive definiteness of `lpColDropPrecond` for `0 < ρ`, `0 < δ`, and valid LP iterates. -/
theorem posDef_lpColDropPrecond {n m kc : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (lpColDropPrecond inI x z A Pc hkc ρ δ).PosDef := by
  rw [lpColDropPrecond_def]
  exact posDef_permNormalPrecondColOnly (posSemidef_lpHessian hx) A Pc hkc true hρ hδ

private lemma permNormalPrecondColOnly_diagonal_eq {n m kc : ℕ} (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag2 : Bool) (ρ δ : ℝ) :
    permNormalPrecondColOnly (Matrix.diagonal q) A Pc hkc diag2 ρ δ =
      permNormalPrecondColOnly (Matrix.diagonal q) A Pc hkc true ρ δ := by
  have hdiag : hessianBlock2 (Matrix.diagonal q) Pc hkc =
      Matrix.diagonal (q ∘ Pc.symm ∘ finSplitEquiv hkc ∘ Sum.inr) := by
    rw [hessianBlock2_def, permMatrix_transpose_mul_mul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Pc.symm (finSplitEquiv hkc (Sum.inr i)) ≠
          Pc.symm (finSplitEquiv hkc (Sum.inr j)) := fun h ↦
        hij (Sum.inr.inj ((finSplitEquiv hkc).injective (Pc.symm.injective h)))
      simp [hij, hne, Matrix.diagonal]
  rw [permNormalPrecondColOnly_def, permNormalPrecondColOnly_def,
    permApproxInvHessianBlock2_def, permApproxInvHessianBlock2_def,
    approxHessianBlock2_def, approxHessianBlock2_def, hdiag,
    blockDiagChoice_diagonal, blockDiagChoice_diagonal]

/-- Identification of `lpColDropPrecond` with `permNormalPrecond` (`Pr = 1`, `kr = 0`). -/
theorem lpColDropPrecond_eq_permNormalPrecond {n m kc : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    lpColDropPrecond inI x z A Pc hkc ρ δ =
      permNormalPrecond (lpHessian inI x z) A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ δ := by
  rw [lpColDropPrecond_def,
    permNormalPrecond_kr_zero_eq_permNormalPrecondColOnly (posSemidef_lpHessian hx) A Pc hkc diag1
      diag2 hρ δ,
    lpHessian_def, (permNormalPrecondColOnly_diagonal_eq _ A Pc hkc diag2 ρ δ).symm]

/-- Identification of `lpColDropPrecond` with `normalPrecond` (`Pr = 1`, `kr = 0`). -/
theorem lpColDropPrecond_eq_normalPrecond {n m kc : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    lpColDropPrecond inI x z A Pc hkc ρ δ =
      normalPrecond (lpHessian inI x z) A Pc 1 hkc (Nat.zero_le m) diag1 diag2 ρ δ := by
  rw [normalPrecond_one]
  exact lpColDropPrecond_eq_permNormalPrecond hx A Pc hkc diag1 diag2 hρ δ

/-- Equivalence between solving `ldlPrecondSaddle` and inverting `lpColDropPrecond`. -/
theorem lpColDropPrecond_ldl_solve_eq {n m kc : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (w₁ : Fin (n - kc) → ℝ) (w₂ y : Fin m → ℝ) :
    ldlPrecondSaddle (lpHessian inI x z) A Pc hkc true ρ δ *ᵥ Sum.elim w₁ w₂ =
        Sum.elim (0 : Fin (n - kc) → ℝ) y ↔
      w₂ = (lpColDropPrecond inI x z A Pc hkc ρ δ)⁻¹ *ᵥ y ∧
        w₁ = permApproxInvHessianBlock2 (lpHessian inI x z) Pc hkc true ρ *ᵥ
          ((permReducedConstraint A Pc hkc)ᵀ *ᵥ w₂) := by
  rw [lpColDropPrecond_def]
  exact ldlPrecondSaddle_solve_eq (posSemidef_lpHessian hx) A Pc hkc true hρ hδ w₁ w₂ y

/-- Maximum diagonal weight of $G = (Q + \rho I_n)^{-1}$ over the `kc` dropped columns
$j_a = \mathscr{P}_c^{-1}(\mathrm{finSplitEquiv}(h_{k_c})(\mathrm{inl}\,a))$ (`0 < kc`). -/
noncomputable def lpDroppedMaxWeight {n kc : ℕ} (hkc_pos : 0 < kc) (hkc : kc ≤ n)
    (inI : Finset (Fin n)) (x z : Fin n → ℝ) (Pc : Equiv.Perm (Fin n)) (ρ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hkc_pos⟩, Finset.mem_univ _⟩ fun a : Fin kc ↦
    lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl a)))

/-- Definitional unfolding of `lpDroppedMaxWeight`. -/
theorem lpDroppedMaxWeight_def {n kc : ℕ} (hkc_pos : 0 < kc) (hkc : kc ≤ n)
    (inI : Finset (Fin n)) (x z : Fin n → ℝ) (Pc : Equiv.Perm (Fin n)) (ρ : ℝ) :
    lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ =
      Finset.univ.sup' ⟨⟨0, hkc_pos⟩, Finset.mem_univ _⟩ fun a : Fin kc ↦
        lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl a))) := by rfl

private lemma cfc_sqrt_diagonal_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  refine (CFC.sqrt_eq_iff _ _ (PosSemidef.diagonal hd).nonneg
    (PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)).nonneg).mpr ?_
  rw [diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (hd i)

private lemma weighted_subcols_quadratic_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (idx : Fin k → Fin n) (hidx : Function.Injective idx) (w : Fin k → ℝ)
    {wMax : ℝ} (hw_le : ∀ a, w a ≤ wMax) (hwMax_nn : 0 ≤ wMax) (v : Fin m → ℝ) :
    ∑ a : Fin k, w a * ((Aᵀ *ᵥ v) (idx a)) ^ 2 ≤
      wMax * (toEuclideanLin A).singularValues 0 ^ 2 * (v ⬝ᵥ v) := by
  have hterm : ∑ a : Fin k, w a * ((Aᵀ *ᵥ v) (idx a)) ^ 2 ≤
      wMax * ∑ a : Fin k, ((Aᵀ *ᵥ v) (idx a)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hw_le a) (sq_nonneg _)
  have hsub : ∑ a : Fin k, ((Aᵀ *ᵥ v) (idx a)) ^ 2 ≤ ∑ j : Fin n, ((Aᵀ *ᵥ v) j) ^ 2 := by
    have himg : ∑ a : Fin k, ((Aᵀ *ᵥ v) (idx a)) ^ 2 =
        ∑ j ∈ Finset.univ.image idx, ((Aᵀ *ᵥ v) j) ^ 2 :=
      (Finset.sum_image (f := fun j ↦ ((Aᵀ *ᵥ v) j) ^ 2) fun a _ b _ hab ↦ hidx hab).symm
    rw [himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
  have hAT_norm : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A
  have hnorm_v : ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hnorm_ATv : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Aᵀ *ᵥ v)‖ ^ 2 =
      ∑ j : Fin n, ((Aᵀ *ᵥ v) j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  have hle_op : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Aᵀ *ᵥ v)‖ ≤
      ‖A‖ * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖ := by
    rw [← hAT_norm]; simpa using Aᵀ.l2_opNorm_mulVec ((WithLp.equiv 2 (Fin m → ℝ)).symm v)
  have hsq_op : ∑ j : Fin n, ((Aᵀ *ᵥ v) j) ^ 2 ≤
      (toEuclideanLin A).singularValues 0 ^ 2 * (v ⬝ᵥ v) := by
    rw [← hnorm_ATv, ← hnorm_v, ← l2_opNorm_eq_singularValues_zero A]
    calc ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (Aᵀ *ᵥ v)‖ ^ 2
        ≤ (‖A‖ * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle_op 2
      _ = ‖A‖ ^ 2 * ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖ ^ 2 := by ring
  calc ∑ a : Fin k, w a * ((Aᵀ *ᵥ v) (idx a)) ^ 2
      ≤ wMax * ∑ a : Fin k, ((Aᵀ *ᵥ v) (idx a)) ^ 2 := hterm
    _ ≤ wMax * ∑ j : Fin n, ((Aᵀ *ᵥ v) j) ^ 2 := mul_le_mul_of_nonneg_left hsub hwMax_nn
    _ ≤ wMax * ((toEuclideanLin A).singularValues 0 ^ 2 * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left hsq_op hwMax_nn
    _ = wMax * (toEuclideanLin A).singularValues 0 ^ 2 * (v ⬝ᵥ v) := by ring

/-- **LP Normal Equations Spectral Bound**:
For `0 < kc ≤ n`, `0 < m`, `0 < ρ`, `0 < δ`, and valid LP barrier iterates, every eigenvalue `lam`
of `lpColDropPrecond⁻¹ * regNormalMatrix (lpHessian inI x z) A ρ δ` (and of `symmNormalPrecondOrig`)
lies in $[1, 1 + (g_{\max} / \delta) \sigma_{\max}(A)^2]$. -/
theorem spectral_bound_lpColDropPrecond {n m kc : ℕ} (hkc_pos : 0 < kc) (hkc : kc ≤ n)
    (hm : 0 < m) {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let P := lpColDropPrecond inI x z A Pc hkc ρ δ
    let M := regNormalMatrix (lpHessian inI x z) A ρ δ
    let gMaxN := lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ
    let hM :=
      (posDef_symmNormalPrecondOrig (posSemidef_lpHessian hx) A Pc 1 hkc (Nat.zero_le m) true
        true hρ hδ).isHermitian
    (∀ lam ∈ spectrum ℝ (P⁻¹ * M),
        1 ≤ lam ∧ lam ≤ 1 + (gMaxN / δ) * (toEuclideanLin A).singularValues 0 ^ 2) ∧
      (∀ i : Fin m,
        1 ≤ hM.eigenvalues i ∧
          hM.eigenvalues i ≤ 1 + (gMaxN / δ) * (toEuclideanLin A).singularValues 0 ^ 2) ∧
      1 ≤ hM.isSymm.minEigenvalue ∧
      hM.isSymm.maxEigenvalue ≤ 1 + (gMaxN / δ) * (toEuclideanLin A).singularValues 0 ^ 2 := by
  intro P M gMaxN hM
  have hn : 0 < n := lt_of_lt_of_le hkc_pos hkc
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have _ : Nonempty (Fin (m - 0)) := ⟨⟨0, by omega⟩⟩
  have hQ := posSemidef_lpHessian hx
  have hne_bounds := (spectral_analysis_saddleBlockPrecond hn hm hQ A Pc 1 hkc (Nat.zero_le m) true
    true hρ hδ).2.1.2.1 hkc_pos rfl
  set B21 := scaledBlock21 (lpHessian inI x z) A Pc 1 hkc (Nat.zero_le m) true true ρ
  set B22 := scaledBlock22 (lpHessian inI x z) A Pc 1 hkc (Nat.zero_le m) true true ρ
  have hB21_psd : (B21 * B21ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B21
  have hB22_psd : (B22 * B22ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B22
  have hg_nn : ∀ i : Fin n, 0 ≤ lpInvWeight inI x z ρ i := fun i ↦ (lpInvWeight_pos hx hρ i).le
  have hgMax_nn : 0 ≤ gMaxN := (hg_nn _).trans (Finset.le_sup' (f := fun a : Fin kc ↦
    lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl a))))
    (Finset.mem_univ ⟨0, hkc_pos⟩))
  have hB21_entry : ∀ (b : Fin (m - 0)) (a : Fin kc),
      B21 b a = A (finCongr (Nat.sub_zero m) b) (Pc.symm (finSplitEquiv hkc (Sum.inl a))) *
        Real.sqrt (lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl a)))) := by
    intro b a
    have hG_eq : approxInvHessian (lpHessian inI x z) Pc hkc true true ρ =
        Matrix.diagonal (lpInvWeight inI x z ρ) := by
      rw [approxInvHessian_def, approxRegHessian_def, lpHessian_def,
        approxHessian_eq_self_of_diagonal, ← lpHessian_def, ← regHessian_def, ← invRegHessian_def,
        lpNormalMatrixInvWeight_eq inI x z hx hρ, lpInvWeight_def]
    have hrow : finSplitEquiv (Nat.zero_le m) (Sum.inr b) = finCongr (Nat.sub_zero m) b :=
      Fin.ext (by rw [val_finSplitEquiv_inr, zero_add]; rfl)
    dsimp only [B21]
    rw [scaledBlock21_def, Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
      scaledConstraint_def, permMatrix_one, Matrix.one_mul, hG_eq,
      cfc_sqrt_diagonal_of_nonneg hg_nn, hrow]
    change (A * Matrix.diagonal (fun i ↦ Real.sqrt (lpInvWeight inI x z ρ i)) *
        Pc.permMatrix ℝ) (finCongr (Nat.sub_zero m) b) (finSplitEquiv hkc (Sum.inl a)) = _
    rw [show Pc.permMatrix ℝ = (Equiv.toPEquiv Pc).toMatrix from rfl, PEquiv.mul_toMatrix_apply,
      ← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply]
    simp [Matrix.mul_diagonal]
  have hB21_max_le : hB21_psd.isHermitian.isSymm.maxEigenvalue ≤
      gMaxN * (toEuclideanLin A).singularValues 0 ^ 2 := by
    refine hB21_psd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun u ↦ ?_
    let v : Fin m → ℝ := u ∘ finCongr (Nat.sub_zero m).symm
    have hdot_u : u ⬝ᵥ u = v ⬝ᵥ v := by
      simp [v]
    have hquad_eq : u ⬝ᵥ ((B21 * B21ᵀ) *ᵥ u) =
        ∑ a : Fin kc, lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl a))) *
          ((Aᵀ *ᵥ v) (Pc.symm (finSplitEquiv hkc (Sum.inl a)))) ^ 2 := by
      have h1 : u ⬝ᵥ ((B21 * B21ᵀ) *ᵥ u) = (B21ᵀ *ᵥ u) ⬝ᵥ (B21ᵀ *ᵥ u) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [h1, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hcol : (B21ᵀ *ᵥ u) a =
          Real.sqrt (lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl a)))) *
            (Aᵀ *ᵥ v) (Pc.symm (finSplitEquiv hkc (Sum.inl a))) := by
        simp only [Matrix.mulVec, dotProduct, transpose_apply]
        have hsum_v : ∑ b : Fin (m - 0),
            A (finCongr (Nat.sub_zero m) b) (Pc.symm (finSplitEquiv hkc (Sum.inl a))) * u b =
            ∑ i : Fin m, A i (Pc.symm (finSplitEquiv hkc (Sum.inl a))) * v i := by
          rw [← Equiv.sum_comp (finCongr (Nat.sub_zero m))]; rfl
        rw [← hsum_v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hB21_entry b a]; ring
      rw [hcol, ← sq, mul_pow, Real.sq_sqrt (hg_nn _)]
    have hidx : Function.Injective (fun a : Fin kc ↦ Pc.symm (finSplitEquiv hkc (Sum.inl a))) :=
      Pc.symm.injective.comp ((finSplitEquiv hkc).injective.comp Sum.inl_injective)
    rw [hquad_eq, hdot_u]
    exact weighted_subcols_quadratic_le A _ hidx _ (fun a ↦ Finset.le_sup'
      (f := fun b : Fin kc ↦ lpInvWeight inI x z ρ (Pc.symm (finSplitEquiv hkc (Sum.inl b))))
      (Finset.mem_univ a)) hgMax_nn v
  have hratio_le : normalSpectralUpperRatio (lpHessian inI x z) A Pc 1 hkc (Nat.zero_le m)
      true true ρ δ ≤ (gMaxN / δ) * (toEuclideanLin A).singularValues 0 ^ 2 := by
    rw [normalSpectralUpperRatio_def]
    calc hB21_psd.isHermitian.isSymm.maxEigenvalue /
          (δ + hB22_psd.isHermitian.isSymm.minEigenvalue)
        ≤ hB21_psd.isHermitian.isSymm.maxEigenvalue / δ :=
          div_le_div_of_nonneg_left hB21_psd.maxEigenvalue_nonneg hδ
            (by linarith [hB22_psd.minEigenvalue_nonneg])
      _ ≤ (gMaxN * (toEuclideanLin A).singularValues 0 ^ 2) / δ :=
          div_le_div_of_nonneg_right hB21_max_le hδ.le
      _ = (gMaxN / δ) * (toEuclideanLin A).singularValues 0 ^ 2 := by ring
  have hmin_ge : 1 ≤ hM.isSymm.minEigenvalue := hne_bounds.1.1
  have hmax_le : hM.isSymm.maxEigenvalue ≤
      1 + (gMaxN / δ) * (toEuclideanLin A).singularValues 0 ^ 2 := by
    linarith [hne_bounds.2.2, hratio_le]
  refine ⟨fun lam hlam ↦ ?_, fun i ↦ ?_, hmin_ge, hmax_le⟩
  · have hlam' : lam ∈ spectrum ℝ
        ((normalPrecond (lpHessian inI x z) A Pc 1 hkc (Nat.zero_le m) true true ρ δ)⁻¹ *
          approxNormalMatrix (lpHessian inI x z) A Pc hkc true true ρ δ) := by
      rwa [← lpColDropPrecond_eq_normalPrecond hx A Pc hkc true true hρ δ,
        approxNormalMatrix_lpHessian_eq_regNormalMatrix]
    have hsub := (spectrum_normalPrecond_subset hQ A Pc 1 hkc (Nat.zero_le m) true true hρ hδ
      hlam').2.2.1 hkc_pos rfl
    exact ⟨hsub.1, by linarith [hsub.2, hratio_le]⟩
  · have hlo : hM.isSymm.minEigenvalue ≤ hM.eigenvalues i := by
      rw [IsSymm.minEigenvalue_def]
      exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    have hhi : hM.eigenvalues i ≤ hM.isSymm.maxEigenvalue := by
      rw [IsSymm.maxEigenvalue_def]
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    exact ⟨hmin_ge.trans hlo, hhi.trans hmax_le⟩

/-- Upper bound $G^{(i,i)} = 1 / (\rho + z_i / x_i) \le x_i / z_i$ for any constrained index
$i \in \mathcal{I}$ with $0 < x_i$, $0 < z_i$, and $0 \le \rho$. -/
theorem lpInvWeight_le_div_of_mem {n : ℕ} {inI : Finset (Fin n)} {x z : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ inI) (hx : 0 < x i) (hz : 0 < z i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    lpInvWeight inI x z ρ i ≤ x i / z i := by
  rw [lpInvWeight_def]; dsimp only
  simp only [hi, ↓reduceIte]
  have hzx : 0 < z i / x i := div_pos hz hx
  calc 1 / (ρ + z i / x i) ≤ 1 / (z i / x i) :=
        one_div_le_one_div_of_le hzx (by linarith)
    _ = x i / z i := one_div_div (z i) (x i)

/-- **Uniform $\mu$-Independent LP Spectral Bound**:
when every dropped column index $j_a \in \mathcal{I}$ belongs to the non-basic regime
$0 < z_{j_a}$ and $x_{j_a} / z_{j_a} \le C_{\mathcal{N}} \mu$, and dual regularization satisfies
$c_\delta \mu \le \delta$ (`0 < c_δ`, `0 < μ`), the preconditioned spectrum of
`lpColDropPrecond⁻¹ * regNormalMatrix (lpHessian inI x z) A ρ δ` is bounded in the
$\mu$-independent interval $[1, 1 + (C_{\mathcal{N}} / c_\delta) \sigma_{\max}(A)^2]$. -/
theorem spectral_bound_lpColDropPrecond_uniform {n m kc : ℕ} (hkc_pos : 0 < kc) (hkc : kc ≤ n)
    (hm : 0 < m) {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    {ρ δ μ C_N c_δ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hC_N : 0 ≤ C_N) (hc_δ : 0 < c_δ)
    (hδ_ge : c_δ * μ ≤ δ)
    (hN : ∀ a : Fin kc,
      let j := Pc.symm (finSplitEquiv hkc (Sum.inl a))
      j ∈ inI ∧ 0 < z j ∧ x j / z j ≤ C_N * μ) :
    let P := lpColDropPrecond inI x z A Pc hkc ρ δ
    let M := regNormalMatrix (lpHessian inI x z) A ρ δ
    let hM :=
      (posDef_symmNormalPrecondOrig (posSemidef_lpHessian hx) A Pc 1 hkc (Nat.zero_le m) true
        true hρ (lt_of_lt_of_le (mul_pos hc_δ hμ) hδ_ge)).isHermitian
    lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ ≤ C_N * μ ∧
      (∀ lam ∈ spectrum ℝ (P⁻¹ * M),
        1 ≤ lam ∧ lam ≤ 1 + (C_N / c_δ) * (toEuclideanLin A).singularValues 0 ^ 2) ∧
      1 ≤ hM.isSymm.minEigenvalue ∧
      hM.isSymm.maxEigenvalue ≤ 1 + (C_N / c_δ) * (toEuclideanLin A).singularValues 0 ^ 2 := by
  intro P M hM
  have hδ : 0 < δ := lt_of_lt_of_le (mul_pos hc_δ hμ) hδ_ge
  have hg_le : lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ ≤ C_N * μ := by
    rw [lpDroppedMaxWeight_def]
    refine Finset.sup'_le _ _ fun a _ ↦ ?_
    obtain ⟨hj_inI, hz_pos, hxj_le⟩ := hN a
    exact (lpInvWeight_le_div_of_mem hj_inI (hx _ hj_inI).1 hz_pos hρ.le).trans hxj_le
  have hratio : lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ / δ ≤ C_N / c_δ := by
    calc lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ / δ
        ≤ (C_N * μ) / δ := div_le_div_of_nonneg_right hg_le hδ.le
      _ ≤ (C_N * μ) / (c_δ * μ) :=
          div_le_div_of_nonneg_left (mul_nonneg hC_N hμ.le) (mul_pos hc_δ hμ) hδ_ge
      _ = C_N / c_δ := mul_div_mul_right C_N c_δ hμ.ne'
  have hmul : (lpDroppedMaxWeight hkc_pos hkc inI x z Pc ρ / δ) *
        (toEuclideanLin A).singularValues 0 ^ 2 ≤
      (C_N / c_δ) * (toEuclideanLin A).singularValues 0 ^ 2 :=
    mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  obtain ⟨hspec, _, hmin, hmax⟩ :=
    spectral_bound_lpColDropPrecond hkc_pos hkc hm hx A Pc hρ hδ
  refine ⟨hg_le, fun lam hlam ↦ ?_, hmin, by linarith⟩
  obtain ⟨h1, h2⟩ := hspec lam hlam
  exact ⟨h1, by linarith⟩

/-- Edge case `kc = 0` of the LP spectral bound: `lpColDropPrecond = M` and all eigenvalues are `1`.
-/
theorem spectral_bound_lpColDropPrecond_kc_zero {n m : ℕ} {inI : Finset (Fin n)}
    {x z : Fin n → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let P := lpColDropPrecond inI x z A Pc (Nat.zero_le n) ρ δ
    let M := regNormalMatrix (lpHessian inI x z) A ρ δ
    let hM :=
      (posDef_symmNormalPrecondOrig (posSemidef_lpHessian hx) A Pc 1 (Nat.zero_le n)
        (Nat.zero_le m) true true hρ hδ).isHermitian
    P = M ∧
      (∀ lam ∈ spectrum ℝ (P⁻¹ * M), lam = 1) ∧
      (∀ i : Fin m, hM.eigenvalues i = 1) ∧
      (0 < m → hM.isSymm.minEigenvalue = 1 ∧ hM.isSymm.maxEigenvalue = 1) := by
  intro P M hM
  have hQ := posSemidef_lpHessian hx
  have hP_eq : P = M := by
    dsimp [P, M]
    rw [lpColDropPrecond_eq_permNormalPrecond hx A Pc (Nat.zero_le n) true true hρ δ,
      permNormalPrecond_zero_zero hQ A Pc 1 true true hρ δ, permMatrix_one, transpose_one,
      Matrix.one_mul, Matrix.mul_one, approxNormalMatrix_lpHessian_eq_regNormalMatrix]
  have hinv : P⁻¹ * M = 1 := by
    rw [hP_eq]
    exact nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp (posDef_regNormalMatrix hQ A hρ hδ).isUnit)
  have hsym_eq : symmNormalPrecondOrig (lpHessian inI x z) A Pc 1 (Nat.zero_le n)
      (Nat.zero_le m) true true ρ hδ = 1 := by
    rw [symmNormalPrecondOrig_def, approxNormalMatrix_lpHessian_eq_regNormalMatrix]
    have hPeq : normalPrecond (lpHessian inI x z) A Pc 1 (Nat.zero_le n) (Nat.zero_le m)
        true true ρ δ = regNormalMatrix (lpHessian inI x z) A ρ δ :=
      (lpColDropPrecond_eq_normalPrecond hx A Pc (Nat.zero_le n) true true hρ δ).symm.trans
        hP_eq
    have hP_pd := posDef_normalPrecond (lpHessian inI x z) A Pc 1 (Nat.zero_le n) (Nat.zero_le m)
      true true ρ hδ
    rw [← hPeq]
    exact hP_pd.invSqrt_mul_self_mul_invSqrt
  have heig : ∀ i : Fin m, hM.eigenvalues i = 1 := fun i ↦ by
    have hspec : hM.eigenvalues i ∈ spectrum ℝ (symmNormalPrecondOrig (lpHessian inI x z) A Pc 1
        (Nat.zero_le n) (Nat.zero_le m) true true ρ hδ) := by
      rw [hM.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have hspec' : hM.eigenvalues i ∈ spectrum ℝ (1 : Matrix (Fin m) (Fin m) ℝ) :=
      (congrArg (fun M' : Matrix (Fin m) (Fin m) ℝ ↦ hM.eigenvalues i ∈ spectrum ℝ M')
        hsym_eq).mp hspec
    rw [← Matrix.diagonal_one, spectrum_diagonal] at hspec'
    obtain ⟨_, hi⟩ := hspec'
    exact hi.symm
  refine ⟨hP_eq, fun lam hlam ↦ ?_, heig, fun hm ↦ ?_⟩
  · rw [hinv, ← Matrix.diagonal_one, spectrum_diagonal] at hlam
    obtain ⟨_, rfl⟩ := hlam; rfl
  · have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨v₁, hv₁, hmin_eig⟩ := hM.isSymm.exists_unit_eigenvector_minEigenvalue
    obtain ⟨v₂, hv₂, hmax_eig⟩ := hM.isSymm.exists_unit_eigenvector_maxEigenvalue
    have h1 : hM.isSymm.minEigenvalue ∈ spectrum ℝ (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [← hsym_eq]
      exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨v₁, fun h0 ↦ by simp [h0] at hv₁, hmin_eig⟩
    have h2 : hM.isSymm.maxEigenvalue ∈ spectrum ℝ (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [← hsym_eq]
      exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨v₂, fun h0 ↦ by simp [h0] at hv₂, hmax_eig⟩
    rw [← Matrix.diagonal_one, spectrum_diagonal] at h1 h2
    obtain ⟨_, h1'⟩ := h1
    obtain ⟨_, h2'⟩ := h2
    exact ⟨h1'.symm, h2'.symm⟩

/-! ### 2. $I_m + U + V$ Decomposition and Low-Rank Bound Counterexample (Section 4.1) -/

private lemma rank_permApproxNormal_sub_permPrecond_le {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ -
        permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).rank ≤ 2 * kr + kc := by
  let e := finSplitEquiv hkr
  set S := Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ
  set P := permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  set M21 := permNormalBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
  set B21 := scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
  have hS_sub := perm_approxNormalMatrix_submatrix_eq_fromBlocks hQ A Pc Pr hkc hkr diag1 diag2 hρ δ
  have hP_sub : P.submatrix e e =
      Matrix.fromBlocks (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) 0 0
        (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ) := by
    rw [show P = permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ from rfl,
      permNormalPrecond_def]
    ext (i | i) (j | j) <;> simp [e]
  have hD_sub : (S - P).submatrix e e = Matrix.fromBlocks 0 M21ᵀ M21 (B21 * B21ᵀ) := by
    have hsub : (S - P).submatrix e e = S.submatrix e e - P.submatrix e e := rfl
    rw [hsub, hS_sub, hP_sub]
    ext (i | i) (j | j)
    · simp
    · simp; rfl
    · simp; rfl
    · change permNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ i j -
          droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ i j = (B21 * B21ᵀ) i j
      rw [droppedNormalBlock22_def]; simp [B21]
  let Ufac : Matrix (Fin kr ⊕ Fin (m - kr)) ((Fin kr ⊕ Fin kr) ⊕ Fin kc) ℝ :=
    Matrix.fromRows
      (Matrix.fromCols (Matrix.fromCols (1 : Matrix (Fin kr) (Fin kr) ℝ) 0) 0)
      (Matrix.fromCols (Matrix.fromCols 0 M21) B21)
  let Vfac : Matrix ((Fin kr ⊕ Fin kr) ⊕ Fin kc) (Fin kr ⊕ Fin (m - kr)) ℝ :=
    Matrix.fromRows
      (Matrix.fromRows (Matrix.fromCols 0 M21ᵀ)
        (Matrix.fromCols (1 : Matrix (Fin kr) (Fin kr) ℝ) 0))
      (Matrix.fromCols 0 B21ᵀ)
  have hfac : Matrix.fromBlocks (0 : Matrix (Fin kr) (Fin kr) ℝ) M21ᵀ M21 (B21 * B21ᵀ) =
      Ufac * Vfac := by
    ext (i | i) (j | j) <;>
      simp [Ufac, Vfac, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [← (S - P).rank_submatrix e e, hD_sub, hfac]
  exact (rank_mul_le_left Ufac Vfac).trans ((rank_le_card_width Ufac).trans (by simp; omega))

/-- Exact low-rank perturbation identity in permuted row coordinates:
$P_{NE,(k_c,k_r)}^{-1} (\mathscr{P}_r \widehat{M} \mathscr{P}_r^\top) = I_m + U$ with
$\mathrm{rank}(U) \le 2 k_r + k_c$. -/
theorem permNormalPrecond_inv_mul_rank_le {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let P := permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    let S := Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * (Pr.permMatrix ℝ)ᵀ
    let U := P⁻¹ * (S - P)
    P⁻¹ * S = 1 + U ∧ U.rank ≤ 2 * kr + kc := by
  intro P S U
  have hP_det : IsUnit P.det :=
    (isUnit_iff_isUnit_det _).mp
      (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).isUnit
  refine ⟨by dsimp [U]; rw [Matrix.mul_sub, nonsing_inv_mul P hP_det]; abel, ?_⟩
  exact (rank_mul_le_right _ _).trans
    (rank_permApproxNormal_sub_permPrecond_le hQ A Pc Pr hkc hkr diag1 diag2 hρ δ)

/-- Exact low-rank perturbation identity in original row coordinates:
$P_{NE,\mathrm{orig}}^{-1} \widehat{M} = I_m + U$ with $\mathrm{rank}(U) \le 2 k_r + k_c$. -/
theorem normalPrecond_inv_mul_rank_le {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let P := normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    let Mhat := approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ
    let U := P⁻¹ * (Mhat - P)
    P⁻¹ * Mhat = 1 + U ∧ U.rank ≤ 2 * kr + kc := by
  intro P Mhat U
  have hP_det : IsUnit P.det :=
    (isUnit_iff_isUnit_det _).mp (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).isUnit
  have hdiff : Mhat - P = (Pr.permMatrix ℝ)ᵀ *
      (Pr.permMatrix ℝ * Mhat * (Pr.permMatrix ℝ)ᵀ -
        permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ) * Pr.permMatrix ℝ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← normalPrecond_def]
    congr 1; symm
    calc (Pr.permMatrix ℝ)ᵀ * (Pr.permMatrix ℝ * Mhat * (Pr.permMatrix ℝ)ᵀ) * Pr.permMatrix ℝ
        = ((Pr.permMatrix ℝ)ᵀ * Pr.permMatrix ℝ) * Mhat *
            ((Pr.permMatrix ℝ)ᵀ * Pr.permMatrix ℝ) := by simp only [Matrix.mul_assoc]
      _ = Mhat := by rw [permMatrix_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  refine ⟨by dsimp [U]; rw [Matrix.mul_sub, nonsing_inv_mul P hP_det]; abel, ?_⟩
  dsimp [U]; rw [hdiff]
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans
      (rank_permApproxNormal_sub_permPrecond_le hQ A Pc Pr hkc hkr diag1 diag2 hρ δ)))

private lemma l2_opNorm_inv_le_of_smul_one_le {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef) {δ : ℝ} (hδ : 0 < δ) (hle : δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P) :
    ‖P⁻¹‖ ≤ δ⁻¹ := by
  change ‖(P⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ δ⁻¹
  rw [← hP.inv.posSemidef.maxEigenvalue_eq_l2_opNorm]
  by_cases hm0 : m = 0
  · subst hm0
    have _ : IsEmpty (Fin 0) := inferInstance
    rw [show hP.inv.isHermitian.isSymm.maxEigenvalue = 0 from by
      rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]]
    exact inv_nonneg.mpr hδ.le
  · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
    rw [hP.maxEigenvalue_inv]
    refine inv_anti₀ hδ (hP.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ ?_)
    have hv := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul] at hv
    exact hv

private lemma mul_diagonal_mul_transpose_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (i₁ i₂ : Fin m) :
    (A * Matrix.diagonal d * Aᵀ) i₁ i₂ = ∑ k : Fin n, A i₁ k * d k * A i₂ k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, transpose_apply]

/-- **LP Two-Stage Dropping Decomposition $P^{-1} M = I_m + U + V$**:
splitting `Fin n` via `eN : Fin kN ⊕ Fin (n - kN) ≃ Fin n` into dropped non-basic variables
$\mathcal{N}$ (`kN`) and remaining variables $\mathcal{R}$ (`n - kN`), and further dropping `kc`
dense columns (`PcR`) and sparsifying `kr` dense rows (`Pr`) in `P`, gives
$M = M_{\mathcal{R}} + \Delta_{\mathcal{N}}$ and $P^{-1} M = I_m + U + V$ with
$\mathrm{rank}(U) \le 2 k_r + k_c$, $\|\Delta_{\mathcal{N}}\|_2 \le g_{\max,\mathcal{N}} \|A\|_2^2$,
and $\|V\|_2 \le (g_{\max,\mathcal{N}} / \delta) \|A\|_2^2$. -/
theorem lp_precond_one_add_lowRank_add_smallNorm {n m kN kc kr : ℕ} (inI : Finset (Fin n))
    (x z : Fin n → ℝ) (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ)
    (eN : Fin kN ⊕ Fin (n - kN) ≃ Fin n) (PcR : Equiv.Perm (Fin (n - kN)))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n - kN) (hkr : kr ≤ m) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) :
    let inI_R : Finset (Fin (n - kN)) := Finset.univ.filter fun j ↦ eN (Sum.inr j) ∈ inI
    let Q_R := lpHessian inI_R (x ∘ eN ∘ Sum.inr) (z ∘ eN ∘ Sum.inr)
    let A_R : Matrix (Fin m) (Fin (n - kN)) ℝ := A.submatrix id (eN ∘ Sum.inr)
    let A_N : Matrix (Fin m) (Fin kN) ℝ := A.submatrix id (eN ∘ Sum.inl)
    let G_N : Matrix (Fin kN) (Fin kN) ℝ :=
      Matrix.diagonal fun a ↦ lpInvWeight inI x z ρ (eN (Sum.inl a))
    let M := regNormalMatrix (lpHessian inI x z) A ρ δ
    let M_R := regNormalMatrix Q_R A_R ρ δ
    let Δ_N := A_N * G_N * A_Nᵀ
    let P := normalPrecond Q_R A_R PcR Pr hkc hkr true true ρ δ
    let U := P⁻¹ * (M_R - P)
    let V := P⁻¹ * Δ_N
    M = M_R + Δ_N ∧
      P⁻¹ * M = 1 + U + V ∧
      U.rank ≤ 2 * kr + kc ∧
      (kN = 0 → Δ_N = 0 ∧ V = 0) ∧
      (∀ hkN : 0 < kN,
        let gMaxN := Finset.univ.sup' ⟨⟨0, hkN⟩, Finset.mem_univ _⟩
          fun a : Fin kN ↦ lpInvWeight inI x z ρ (eN (Sum.inl a))
        ‖Δ_N‖ ≤ gMaxN * ‖A‖ ^ 2 ∧ ‖V‖ ≤ (gMaxN / δ) * ‖A‖ ^ 2) := by
  intro inI_R Q_R A_R A_N G_N M M_R Δ_N P U V
  have hx_R : ∀ j ∈ inI_R, 0 < (x ∘ eN ∘ Sum.inr) j ∧ 0 ≤ (z ∘ eN ∘ Sum.inr) j := fun j hj ↦
    hx (eN (Sum.inr j)) (Finset.mem_filter.mp hj).2
  have hQR_psd : Q_R.PosSemidef := posSemidef_lpHessian hx_R
  have hM_split : M = M_R + Δ_N := by
    dsimp [M, M_R, Δ_N]
    rw [regNormalMatrix_lpHessian_eq inI x z hx A hρ δ,
      regNormalMatrix_lpHessian_eq inI_R _ _ hx_R A_R hρ δ]
    have hsplit : A * Matrix.diagonal (fun i ↦ if i ∈ inI then 1 / (ρ + z i / x i) else 1 / ρ) *
        Aᵀ =
        A_R * Matrix.diagonal (fun j ↦ if j ∈ inI_R then 1 / (ρ + z (eN (Sum.inr j)) /
          x (eN (Sum.inr j))) else 1 / ρ) * A_Rᵀ + A_N * G_N * A_Nᵀ := by
      ext i₁ i₂
      simp only [Matrix.add_apply]
      rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply]
      dsimp only [G_N]
      rw [mul_diagonal_mul_transpose_apply]
      simp only [A_R, A_N, Matrix.submatrix_apply, id_eq, Function.comp_apply, lpInvWeight_def]
      rw [← Equiv.sum_comp eN, Fintype.sum_sum_type, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : j ∈ inI_R ↔ eN (Sum.inr j) ∈ inI := by simp [inI_R]
      simp only [hmem]
    dsimp only [Function.comp_apply] at hsplit ⊢
    rw [hsplit]; abel
  have hMR_approx : approxNormalMatrix Q_R A_R PcR hkc true true ρ δ = M_R :=
    approxNormalMatrix_lpHessian_eq_regNormalMatrix inI_R _ _ A_R PcR hkc true true ρ δ
  obtain ⟨hPU, hU_rank⟩ :=
    normalPrecond_inv_mul_rank_le hQR_psd A_R PcR Pr hkc hkr true true hρ hδ
  rw [hMR_approx] at hPU hU_rank
  have hPM_eq : P⁻¹ * M = 1 + U + V := by
    calc P⁻¹ * M = P⁻¹ * (M_R + Δ_N) := by rw [hM_split]
      _ = P⁻¹ * M_R + P⁻¹ * Δ_N := Matrix.mul_add P⁻¹ M_R Δ_N
      _ = 1 + U + V := by rw [hPU]
  refine ⟨hM_split, hPM_eq, hU_rank, fun hk0 ↦ ?_, fun hkN ↦ ?_⟩
  · have hΔ0 : Δ_N = 0 := by subst hk0; ext i j; simp [Δ_N, A_N, G_N]
    exact ⟨hΔ0, by simp [V, hΔ0]⟩
  · intro gMaxN
    have hg_nn : ∀ i : Fin n, 0 ≤ lpInvWeight inI x z ρ i := fun i ↦ (lpInvWeight_pos hx hρ i).le
    have hgMax_nn : 0 ≤ gMaxN := (hg_nn _).trans (Finset.le_sup' (f := fun a : Fin kN ↦
      lpInvWeight inI x z ρ (eN (Sum.inl a))) (Finset.mem_univ ⟨0, hkN⟩))
    have hΔ_psd : Δ_N.PosSemidef := by
      dsimp [Δ_N]
      exact posSemidef_mul_posSemidef_mul_transpose
        (PosSemidef.diagonal fun a ↦ hg_nn (eN (Sum.inl a))) A_N
    have hΔ_norm : ‖Δ_N‖ ≤ gMaxN * ‖A‖ ^ 2 := by
      change ‖Δ_N.toEuclideanLin.toContinuousLinearMap‖ ≤ gMaxN * ‖A‖ ^ 2
      rw [← hΔ_psd.maxEigenvalue_eq_l2_opNorm]
      by_cases hm0 : m = 0
      · subst hm0
        have _ : IsEmpty (Fin 0) := inferInstance
        rw [show hΔ_psd.isHermitian.isSymm.maxEigenvalue = 0 from by
          rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]]
        exact mul_nonneg hgMax_nn (sq_nonneg _)
      · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
        refine hΔ_psd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
        have hquad : v ⬝ᵥ (Δ_N *ᵥ v) = ∑ a : Fin kN,
            lpInvWeight inI x z ρ (eN (Sum.inl a)) * ((Aᵀ *ᵥ v) (eN (Sum.inl a))) ^ 2 := by
          have h1 : v ⬝ᵥ (Δ_N *ᵥ v) = (A_Nᵀ *ᵥ v) ⬝ᵥ (G_N *ᵥ (A_Nᵀ *ᵥ v)) := by
            calc v ⬝ᵥ ((A_N * G_N * A_Nᵀ) *ᵥ v)
                = v ⬝ᵥ (A_N *ᵥ ((G_N * A_Nᵀ) *ᵥ v)) := by
                  simp only [mulVec_mulVec, Matrix.mul_assoc]
              _ = (A_Nᵀ *ᵥ v) ⬝ᵥ (G_N *ᵥ (A_Nᵀ *ᵥ v)) := by
                  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
          rw [h1, dotProduct]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hAT : (A_Nᵀ *ᵥ v) a = (Aᵀ *ᵥ v) (eN (Sum.inl a)) := by
            simp [A_N, Matrix.mulVec, dotProduct]
          rw [mulVec_diagonal, hAT]; ring
        have hle := weighted_subcols_quadratic_le A (fun a ↦ eN (Sum.inl a))
          (eN.injective.comp Sum.inl_injective) _ (fun a ↦ Finset.le_sup' (f := fun b : Fin kN ↦
            lpInvWeight inI x z ρ (eN (Sum.inl b))) (Finset.mem_univ a)) hgMax_nn v
        rw [l2_opNorm_eq_singularValues_zero A]
        exact hquad.trans_le hle
    have hPinv_norm : ‖P⁻¹‖ ≤ δ⁻¹ :=
      l2_opNorm_inv_le_of_smul_one_le (posDef_normalPrecond Q_R A_R PcR Pr hkc hkr true true ρ hδ)
        hδ (smul_one_le_normalPrecond Q_R A_R PcR Pr hkc hkr true true ρ δ)
    have hV_norm : ‖V‖ ≤ (gMaxN / δ) * ‖A‖ ^ 2 := by
      calc ‖P⁻¹ * Δ_N‖ ≤ ‖P⁻¹‖ * ‖Δ_N‖ := l2_opNorm_mul P⁻¹ Δ_N
        _ ≤ δ⁻¹ * (gMaxN * ‖A‖ ^ 2) :=
            mul_le_mul hPinv_norm hΔ_norm (norm_nonneg _) (inv_nonneg.mpr hδ.le)
        _ = (gMaxN / δ) * ‖A‖ ^ 2 := by ring
    exact ⟨hΔ_norm, hV_norm⟩

/-- **Counterexample to the swapped rank bound `rank U ≤ 2 * kc + kr` on LP interior iterates**:
at `m = 2`, `n = 2` (`m ≤ n`), `inI = Finset.univ`, strictly positive LP interior iterate
`x = (1, 1)`, `z = (1, 1)` (`Q = lpHessian Finset.univ x z`), full-row-rank `A = [[1, 0], [1, 1]]`,
`Pc = 1`, `Pr = 1`, `kc = 0`, `kr = 1`, `ρ = 1`, `δ = 1`, the perturbation $U = P^{-1} M - I_2$
satisfies `U.rank = 2 > 2 * 0 + 1` while satisfying the sharp bound `U.rank ≤ 2 * 1 + 0 = 2`. -/
theorem not_rank_le_two_kc_add_kr_of_normalPrecond :
    let inI : Finset (Fin 2) := Finset.univ
    let x : Fin 2 → ℝ := fun _ ↦ 1
    let z : Fin 2 → ℝ := fun _ ↦ 1
    let Q := lpHessian inI x z
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 ∨ i = 1 then 1 else 0
    let P := normalPrecond Q A (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 2))
      (Nat.zero_le 2) (by decide : 1 ≤ 2) true true 1 1
    let M := regNormalMatrix Q A 1 1
    let U := P⁻¹ * (M - P)
    (∀ i ∈ inI, 0 < x i ∧ 0 < z i) ∧ A.HasFullRowRank ∧ P⁻¹ * M = 1 + U ∧ U = P⁻¹ * M - 1 ∧
      U.rank = 2 ∧ ¬ U.rank ≤ 2 * 0 + 1 ∧ U.rank ≤ 2 * 1 + 0 := by
  intro inI x z Q A P M U
  have hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i := fun _ _ ↦ ⟨zero_lt_one, zero_le_one⟩
  have hA_full : A.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_injective.mpr fun y₁ y₂ hy ↦ by
      have h0 := congrFun hy 0; have h1 := congrFun hy 1
      simp only [Matrix.mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, A, Matrix.of_apply]
        at h0 h1
      norm_num at h0 h1
      ext i; fin_cases i <;> [change y₁ 0 = y₂ 0; change y₁ 1 = y₂ 1] <;> linarith
  have hM_eq : M = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (3 / 2 : ℝ) else 2) else 1 / 2 := by
    dsimp [M, Q]
    rw [regNormalMatrix_lpHessian_eq inI x z hx A zero_lt_one 1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, x, z, inI, Matrix.mul_apply, Matrix.diagonal] <;> norm_num
  have hMhat : approxNormalMatrix Q A 1 (Nat.zero_le 2) true true 1 1 = M :=
    approxNormalMatrix_lpHessian_eq_regNormalMatrix inI x z A 1 (Nat.zero_le 2) true true 1 1
  have hP_eq : P = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (3 / 2 : ℝ) else 2) else 0 := by
    have hs0 : (finSplitEquiv (by decide : 1 ≤ 2)).symm 0 = Sum.inl 0 := by
      rw [finSplitEquiv_def]; decide
    have hs1 : (finSplitEquiv (by decide : 1 ≤ 2)).symm 1 = Sum.inr 0 := by
      rw [finSplitEquiv_def]; decide
    have hblk := perm_approxNormalMatrix_submatrix_eq_fromBlocks (posSemidef_lpHessian hx) A
      (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 2)) (Nat.zero_le 2) (by decide : 1 ≤ 2)
      true true zero_lt_one 1
    dsimp [Q] at hMhat
    simp only [permMatrix_one, transpose_one, Matrix.one_mul, Matrix.mul_one, hMhat] at hblk
    have hb11 : permNormalBlock11 Q A 1 1 (Nat.zero_le 2) (by decide : 1 ≤ 2) true true 1 1 0 0 =
        3 / 2 := by
      have h := (congrFun (congrFun hblk (Sum.inl 0)) (Sum.inl 0)).symm
      rw [fromBlocks_apply₁₁, Matrix.submatrix_apply,
        show finSplitEquiv (by decide : 1 ≤ 2) (Sum.inl 0) = 0 from
          Fin.ext (by rw [val_finSplitEquiv_inl]; rfl), hM_eq] at h
      simpa using h
    have hb22 : permNormalBlock22 Q A 1 1 (Nat.zero_le 2) (by decide : 1 ≤ 2) true true 1 1 0 0 =
        2 := by
      have h := (congrFun (congrFun hblk (Sum.inr 0)) (Sum.inr 0)).symm
      rw [fromBlocks_apply₂₂, Matrix.submatrix_apply,
        show finSplitEquiv (by decide : 1 ≤ 2) (Sum.inr 0) = 1 from
          Fin.ext (by rw [val_finSplitEquiv_inr]; rfl), hM_eq] at h
      simpa using h
    dsimp [P]; rw [normalPrecond_one, permNormalPrecond_kc_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hs0, hs1, hb11, hb22]
  have hPinv : P⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (2 / 3 : ℝ) else 1 / 2) else 0 := by
    rw [hP_eq]; apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hU_eq : U = Matrix.of fun i j : Fin 2 ↦
      if i = j then 0 else (if i = 0 then (1 / 3 : ℝ) else 1 / 4) := by
    dsimp [U]; rw [hPinv, hM_eq, hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hU_inv : U * (Matrix.of fun i j : Fin 2 ↦
      if i = j then 0 else (if i = 0 then (4 : ℝ) else 3)) = 1 := by
    rw [hU_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hU_rank : U.rank = 2 := by
    refine le_antisymm ((rank_le_card_width U).trans (by simp)) ?_
    have h1 := rank_mul_le_left U
      (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (if i = 0 then (4 : ℝ) else 3))
    rwa [hU_inv, rank_one, Fintype.card_fin] at h1
  have hU_sub : U = P⁻¹ * M - 1 := by
    have hP_mul : P⁻¹ * P = 1 := by
      rw [hPinv, hP_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    dsimp [U]; rw [Matrix.mul_sub, hP_mul]
  exact ⟨fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩, hA_full, by rw [hU_sub]; abel, hU_sub, hU_rank,
    by omega, by omega⟩

/-- **Counterexample to omitting the left factor $P^{-1}$ in $V = P^{-1} \Delta_{\mathcal{N}}$**:
at `m = 2 < n = 4`, `kN = 2`, `kc = 0`, `kr = 0`, strictly positive LP interior iterate
`x = 1`, `z = 1`, full-row-rank `A = [I_2, I_2]`, `ρ = 1`, `δ = 1`, writing literal
$\Delta_{\mathcal{N}} = A^{(:,\mathcal{N})} G^{(\mathcal{N},\mathcal{N})}
(A^{(:,\mathcal{N})})^\top$ in place of $P^{-1} \Delta_{\mathcal{N}}$ forces
$P^{-1} M - I_2 - \Delta_{\mathcal{N}}$ to have full rank `2`, so no matrix `U` with `U.rank < 2`
(in particular, `U.rank ≤ 2 * 0 + 0`) satisfies `P⁻¹ * M = 1 + U + Δ_N`. -/
theorem not_exists_lowRank_add_unscaled_deltaN_of_lp :
    let inI : Finset (Fin 4) := Finset.univ
    let x : Fin 4 → ℝ := fun _ ↦ 1
    let z : Fin 4 → ℝ := fun _ ↦ 1
    let eN : Fin 2 ⊕ Fin (4 - 2) ≃ Fin 4 := finSplitEquiv (by decide : 2 ≤ 4)
    let A : Matrix (Fin 2) (Fin 4) ℝ :=
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).submatrix id eN.symm
    let inI_R : Finset (Fin (4 - 2)) := Finset.univ.filter fun j ↦ eN (Sum.inr j) ∈ inI
    let Q_R := lpHessian inI_R (x ∘ eN ∘ Sum.inr) (z ∘ eN ∘ Sum.inr)
    let A_R := A.submatrix id (eN ∘ Sum.inr)
    let A_N := A.submatrix id (eN ∘ Sum.inl)
    let G_N := Matrix.diagonal fun a : Fin 2 ↦ lpInvWeight inI x z 1 (eN (Sum.inl a))
    let M := regNormalMatrix (lpHessian inI x z) A 1 1
    let Δ_N := A_N * G_N * A_Nᵀ
    let P := normalPrecond Q_R A_R 1 1 (Nat.zero_le _) (Nat.zero_le 2) true true 1 1
    (∀ i ∈ inI, 0 < x i ∧ 0 < z i) ∧ A.HasFullRowRank ∧ (P⁻¹ * M - 1 - Δ_N).rank = 2 ∧
      ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U.rank ≤ 2 * 0 + 0 ∧ P⁻¹ * M = 1 + U + Δ_N := by
  intro inI x z eN A inI_R Q_R A_R A_N G_N M Δ_N P
  have hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i := fun _ _ ↦ ⟨zero_lt_one, zero_le_one⟩
  have hx_R : ∀ j ∈ inI_R, 0 < (x ∘ eN ∘ Sum.inr) j ∧ 0 ≤ (z ∘ eN ∘ Sum.inr) j :=
    fun _ _ ↦ ⟨zero_lt_one, zero_le_one⟩
  have hAN : A_N = 1 := by ext i j; simp [A_N, A]
  have hAR : A_R = 1 := by ext i j; simp [A_R, A]
  have hA_full : A.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_injective.mpr fun y₁ y₂ hy ↦ by
      ext i
      simpa [A, Matrix.mulVec, dotProduct, Matrix.one_apply] using congrFun hy (eN (Sum.inl i))
  have hGN : G_N = (1 / 2 : ℝ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [G_N, lpInvWeight_def, x, z, inI, h]; norm_num
  have hΔ : Δ_N = (1 / 2 : ℝ) • 1 := by
    dsimp [Δ_N]; rw [hAN, hGN, Matrix.one_mul, transpose_one, Matrix.mul_one]
  have hMR : regNormalMatrix Q_R A_R 1 1 = (3 / 2 : ℝ) • 1 := by
    rw [regNormalMatrix_lpHessian_eq inI_R _ _ hx_R A_R zero_lt_one 1, hAR, Matrix.one_mul,
      transpose_one, Matrix.mul_one]
    ext i j; by_cases h : i = j <;> simp [inI_R, inI, x, z, h, Matrix.diagonal]; norm_num
  have hP : P = (3 / 2 : ℝ) • 1 := by
    have h1 := (lpColDropPrecond_eq_normalPrecond hx_R A_R 1 (Nat.zero_le _) true true
      zero_lt_one 1).symm
    exact h1.trans ((spectral_bound_lpColDropPrecond_kc_zero hx_R A_R 1 zero_lt_one
      zero_lt_one).1.trans hMR)
  have hPinv : P⁻¹ = (2 / 3 : ℝ) • 1 := by
    rw [hP]; apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hM : M = (2 : ℝ) • 1 := by
    have hsplit : M = regNormalMatrix Q_R A_R 1 1 + Δ_N :=
      (lp_precond_one_add_lowRank_add_smallNorm inI x z hx A eN 1 1 (Nat.zero_le _)
        (Nat.zero_le 2) zero_lt_one zero_lt_one).1
    rw [hsplit, hMR, hΔ, ← add_smul]; norm_num
  have hdiff : P⁻¹ * M - 1 - Δ_N = (-1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hPinv, hM, hΔ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j; by_cases h : i = j <;> simp [h]; norm_num
  have hrank : (P⁻¹ * M - 1 - Δ_N).rank = 2 := by
    refine le_antisymm ((rank_le_card_width _).trans (by simp)) ?_
    have hmul : (P⁻¹ * M - 1 - Δ_N) * ((-6 : ℝ) • 1) = 1 := by
      rw [hdiff, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have h1 := rank_mul_le_left (P⁻¹ * M - 1 - Δ_N) ((-6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    rwa [hmul, rank_one, Fintype.card_fin] at h1
  refine ⟨fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩, hA_full, hrank, ?_⟩
  rintro ⟨U, hU_le, hU_eq⟩
  have hU_diff : U = P⁻¹ * M - 1 - Δ_N := by rw [hU_eq]; abel
  rw [← hU_diff] at hrank
  omega

/-! ### 3. Intended-Domain LP Interior-Point Witness -/

/-- Concrete LP IPM intended-domain witness (`n = 3, m = 2`, `inI = {0, 1}`, free index `2`,
`kN = 1, kc = 1, kr = 1`, `U ≠ 0`, `V ≠ 0`) jointly satisfying LP barrier positivity,
`spectral_bound_lpColDropPrecond`, and `lp_precond_one_add_lowRank_add_smallNorm`. -/
theorem exists_lp_ipm_witness :
    ∃ (inI : Finset (Fin 3)) (x z : Fin 3 → ℝ) (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i)
      (A : Matrix (Fin 2) (Fin 3) ℝ) (eN : Fin 1 ⊕ Fin 2 ≃ Fin 3)
      (PcR : Equiv.Perm (Fin 2)) (Pr : Equiv.Perm (Fin 2)),
      inI = {0, 1} ∧
      (2 : Fin 3) ∉ inI ∧
      A.HasFullRowRank ∧
      0 < lpBarrierParam inI x z ∧
      (∀ lam ∈ spectrum ℝ ((lpColDropPrecond inI x z A 1 (by decide : 1 ≤ 3) 1 1)⁻¹ *
          regNormalMatrix (lpHessian inI x z) A 1 1),
        1 ≤ lam ∧
        lam ≤ 1 + (lpDroppedMaxWeight zero_lt_one (by decide : 1 ≤ 3) inI x z 1 1 / 1) *
          (toEuclideanLin A).singularValues 0 ^ 2) ∧
      (let inI_R := Finset.univ.filter fun j ↦ eN (Sum.inr j) ∈ inI
       let Q_R := lpHessian inI_R (x ∘ eN ∘ Sum.inr) (z ∘ eN ∘ Sum.inr)
       let A_R := A.submatrix id (eN ∘ Sum.inr)
       let A_N := A.submatrix id (eN ∘ Sum.inl)
       let G_N := Matrix.diagonal fun a ↦ lpInvWeight inI x z 1 (eN (Sum.inl a))
       let M := regNormalMatrix (lpHessian inI x z) A 1 1
       let M_R := regNormalMatrix Q_R A_R 1 1
       let Δ_N := A_N * G_N * A_Nᵀ
       let P := normalPrecond Q_R A_R PcR Pr (by decide : 1 ≤ 3 - 1) (by decide : 1 ≤ 2)
         true true 1 1
       let U := P⁻¹ * (M_R - P)
       let V := P⁻¹ * Δ_N
       let gMaxN := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
         fun a : Fin 1 ↦ lpInvWeight inI x z 1 (eN (Sum.inl a))
       M = M_R + Δ_N ∧ P⁻¹ * M = 1 + U + V ∧ U ≠ 0 ∧ V ≠ 0 ∧
         U.rank ≤ 2 * 1 + 1 ∧ ‖Δ_N‖ ≤ gMaxN * ‖A‖ ^ 2 ∧ ‖V‖ ≤ (gMaxN / 1) * ‖A‖ ^ 2) := by
  let inI : Finset (Fin 3) := {0, 1}
  let x : Fin 3 → ℝ := ![1 / 10, 2, 1]
  let z : Fin 3 → ℝ := ![10, 1 / 5, 0]
  have hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i := by
    intro i hi
    simp only [inI, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [x, z]
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 2 then (2 : ℝ) else 1
  let eN : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSplitEquiv (by decide : 1 ≤ 3)
  let PcR : Equiv.Perm (Fin 2) := 1
  let Pr : Equiv.Perm (Fin 2) := 1
  have hA_full : A.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_injective.mpr fun y₁ y₂ hy ↦ by
      have h1 := congrFun hy 1; have h2 := congrFun hy 2
      simp only [Matrix.mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, A, Matrix.of_apply]
        at h1 h2
      norm_num at h1 h2
      ext i; fin_cases i <;> [change y₁ 0 = y₂ 0; change y₁ 1 = y₂ 1] <;> linarith
  have hmu : 0 < lpBarrierParam inI x z :=
    lpBarrierParam_pos (by decide) ⟨0, by simp [inI]⟩ fun i hi ↦ by
      simp only [inI, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [x, z]
  have hspec := (spectral_bound_lpColDropPrecond zero_lt_one (by decide : 1 ≤ 3) (by decide : 0 < 2)
    hx A 1 zero_lt_one zero_lt_one).1
  have hdec := lp_precond_one_add_lowRank_add_smallNorm inI x z hx A eN PcR Pr
    (by decide : 1 ≤ 3 - 1) (by decide : 1 ≤ 2) zero_lt_one zero_lt_one
  refine ⟨inI, x, z, hx, A, eN, PcR, Pr, rfl, by decide, hA_full, hmu, hspec, ?_⟩
  dsimp only
  set inI_R := Finset.univ.filter fun j ↦ eN (Sum.inr j) ∈ inI
  set Q_R := lpHessian inI_R (x ∘ eN ∘ Sum.inr) (z ∘ eN ∘ Sum.inr)
  set A_R := A.submatrix id (eN ∘ Sum.inr)
  set A_N := A.submatrix id (eN ∘ Sum.inl)
  set G_N := Matrix.diagonal fun a ↦ lpInvWeight inI x z 1 (eN (Sum.inl a))
  set M_R := regNormalMatrix Q_R A_R 1 1
  set Δ_N := A_N * G_N * A_Nᵀ
  set P := normalPrecond Q_R A_R PcR Pr (by decide : 1 ≤ 3 - 1) (by decide : 1 ≤ 2) true true 1 1
  have hx_R : ∀ j ∈ inI_R, 0 < (x ∘ eN ∘ Sum.inr) j ∧ 0 ≤ (z ∘ eN ∘ Sum.inr) j := fun j hj ↦
    hx (eN (Sum.inr j)) (Finset.mem_filter.mp hj).2
  have hP_unit : IsUnit P.det := (isUnit_iff_isUnit_det _).mp
    (posDef_normalPrecond Q_R A_R PcR Pr (by decide : 1 ≤ 3 - 1) (by decide : 1 ≤ 2)
      true true 1 zero_lt_one).isUnit
  have hΔ_ne : Δ_N ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    have h0m : eN (Sum.inl (0 : Fin 1)) = 0 :=
      Fin.ext (by rw [val_finSplitEquiv_inl]; rfl)
    dsimp only [Δ_N, G_N] at h00
    rw [mul_diagonal_mul_transpose_apply, Fin.sum_univ_one] at h00
    simp only [A_N, Matrix.submatrix_apply, id_eq, Function.comp_apply, h0m,
      Matrix.zero_apply] at h00
    have hA00 : A 0 0 = 1 := by simp [A]
    rw [hA00] at h00
    linarith [lpInvWeight_pos hx zero_lt_one 0]
  have hV_ne : P⁻¹ * Δ_N ≠ 0 := fun h0 ↦ hΔ_ne <| by
    have h1 := congrArg (P * ·) h0
    rwa [← Matrix.mul_assoc, mul_nonsing_inv P hP_unit, Matrix.one_mul, Matrix.mul_zero] at h1
  have hMR_sub_P_ne : M_R - P ≠ 0 := fun h0 ↦ by
    have h10 := congrFun (congrFun h0 1) 0
    have h1s : (finSplitEquiv (by decide : 1 ≤ 2)).symm 1 = Sum.inr 0 := by
      rw [finSplitEquiv_def]; decide
    have h0s : (finSplitEquiv (by decide : 1 ≤ 2)).symm 0 = Sum.inl 0 := by
      rw [finSplitEquiv_def]; decide
    have hP_10 : P 1 0 = 0 := by
      dsimp [P]; rw [normalPrecond_one, permNormalPrecond_def, Matrix.submatrix_apply, h1s, h0s]
      rfl
    have he1 : eN (Sum.inr 0) = 1 := Fin.ext (by rw [val_finSplitEquiv_inr]; rfl)
    have he2 : eN (Sum.inr 1) = 2 := Fin.ext (by rw [val_finSplitEquiv_inr]; rfl)
    have hMR_10 : M_R 1 0 =
        lpInvWeight inI x z 1 1 * A 1 1 * A 0 1 + lpInvWeight inI x z 1 2 * A 1 2 * A 0 2 := by
      dsimp [M_R]
      rw [regNormalMatrix_lpHessian_eq inI_R _ _ hx_R A_R zero_lt_one 1, Matrix.add_apply,
        mul_diagonal_mul_transpose_apply, Fin.sum_univ_two]
      have h0in : (0 : Fin 2) ∈ inI_R := by simp [inI_R, he1, inI]
      have h1not : (1 : Fin 2) ∉ inI_R := by simp [inI_R, he2, inI]
      simp only [A_R, Matrix.submatrix_apply, id_eq, Function.comp_apply, he1, he2, h0in, h1not,
        ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, show (1 : Fin 2) ≠ 0 by decide,
        smul_eq_mul, mul_zero, add_zero, lpInvWeight_def, show (1 : Fin 3) ∈ inI by simp [inI],
        show (2 : Fin 3) ∉ inI by decide]
      ring
    have hA_vals : A 1 1 = 1 ∧ A 0 1 = 1 ∧ A 1 2 = 2 ∧ A 0 2 = 1 := by simp [A]
    simp only [Matrix.sub_apply, Matrix.zero_apply] at h10
    rw [hP_10, sub_zero, hMR_10, hA_vals.1, hA_vals.2.1, hA_vals.2.2.1, hA_vals.2.2.2] at h10
    linarith [lpInvWeight_pos hx zero_lt_one 1, lpInvWeight_pos hx zero_lt_one 2]
  have hU_ne : P⁻¹ * (M_R - P) ≠ 0 := fun h0 ↦ hMR_sub_P_ne <| by
    have h1 := congrArg (P * ·) h0
    rwa [← Matrix.mul_assoc, mul_nonsing_inv P hP_unit, Matrix.one_mul, Matrix.mul_zero] at h1
  have hpos := hdec.2.2.2.2 zero_lt_one
  exact ⟨hdec.1, hdec.2.1, hU_ne, hV_ne, hdec.2.2.1, hpos.1, hpos.2⟩

end Papers.arxiv_2107_06822
