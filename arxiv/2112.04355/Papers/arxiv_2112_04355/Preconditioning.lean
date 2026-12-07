module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Claudia Soares, Pedro
   Lourenço, Rodrigo Ventura, "COSMIC: fast closed-form identification from large-scale data for
   LTV systems", arXiv:2112.04355 (v1), https://arxiv.org/abs/2112.04355. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04355.BlockTridiagonalLU

/-!
# Block-Diagonal Preconditioning and Block Coordinate Descent for COSMIC

This module formalizes the general `Fin N` block-tridiagonal $LU$ sweep, sufficient-statistics
factorization of the COSMIC estimator, block-diagonal preconditioning and its exact telescopic
solution invariance, and the block coordinate descent benchmark algorithm (single-block update
carrier, closed-form coordinate minimizer, block-gradient residual identity, single-block quadratic
expansion, strict descent, incremental three-block gradient maintenance, stopping criterion, and
global fixed-point equivalence with the closed-form COSMIC estimator) under standard Lean axioms.

## Main declarations

- **General block-tridiagonal solver and sufficient-statistics factorization**:
  `generalTridiagLambda`, `generalTridiagY`, `generalTridiagBlock`, `generalTridiagAlg`,
  `unstackBlocks_generalTridiagAlg`, `cosmicLambda_eq_generalTridiagLambda`,
  `cosmicY_eq_generalTridiagY`, `cosmicBlock_eq_generalTridiagBlock`,
  `cosmicAlg_eq_generalTridiagAlg`, `cosmicAlg_congr_sufficientStats`.
- **Block-diagonal preconditioning and telescopic invariance**:
  `precondDiagBlock`, `precondSubBlock`, `precondSupBlock`, `precondStepRHS`, `precondLambda`,
  `precondY`, `precondBlock`, `precondAlg`, `precondLambda_eq_inv_diag_mul_cosmicLambda`,
  `isUnit_precondLambda`, `precondY_eq_cosmicY`, `precondBlock_eq_cosmicBlock`,
  `precondAlg_eq_cosmicAlg`, `systemMat_mul_precondAlg`, `costGrad_precondAlg_eq_zero`,
  `isMinOn_costWithSum_univ_iff_eq_precondAlg`.
- **Block coordinate descent update and block-gradient residual**:
  `replaceBlock`, `unstackBlocks_replaceBlock_same`, `unstackBlocks_replaceBlock_of_ne`,
  `replaceBlock_unstackBlocks`, `replaceBlock_eq_add_singleBlock`, `bcdBlockUpdate`,
  `bcdBlockUpdate_zero`, `bcdBlockUpdate_last`, `bcdBlockUpdate_interior`,
  `unstackBlocks_systemMat_mul`, `cosmicDiagBlock_mul_sub_eq_unstackBlocks_costGrad`,
  `cosmicDiagBlock_mul_bcdBlockUpdate_sub_eq_neg_unstackBlocks_costGrad`,
  `bcdBlockUpdate_sub_eq_neg_inv_mul_grad`.
- **Coordinate quadratic expansion, optimality, strict descent, and incremental gradients**:
  `costWithSum_replaceBlock`, `unstackBlocks_costGrad_replaceBlock_bcdBlockUpdate_same`,
  `costWithSum_replaceBlock_eq_bcdBlockUpdate_add`, `costWithSum_replaceBlock_bcdBlockUpdate_eq`,
  `isMinOn_costWithSum_replaceBlock_iff`, `costWithSum_replaceBlock_bcdBlockUpdate_lt`,
  `stepGradFidelity_replaceBlock`, `unstackBlocks_gradSmoothness_replaceBlock`,
  `unstackBlocks_gradSmoothness_replaceBlock_of_nonadjacent`,
  `unstackBlocks_costGrad_replaceBlock_of_nonadjacent`, `costGrad_norm_sq_eq_zero_iff`,
  `forall_bcdBlockUpdate_eq_iff_eq_cosmicAlg`, `sbcd_pseudocode_transpose_counterexample`.

## Source correspondence

In `autosam.tex`:
- Section 3.1,  (lines 728–737): `generalTridiagLambda`, `generalTridiagY`,
  `generalTridiagBlock`, `generalTridiagAlg`, `cosmicAlg_eq_generalTridiagAlg`,
  `cosmicAlg_congr_sufficientStats`, `precondDiagBlock`, `precondSubBlock`, `precondSupBlock`,
  `precondStepRHS`, `precondLambda`, `precondY`, `precondBlock`, `precondAlg`,
  `precondLambda_eq_inv_diag_mul_cosmicLambda`, `isUnit_precondLambda`, `precondY_eq_cosmicY`,
  `precondBlock_eq_cosmicBlock`, `precondAlg_eq_cosmicAlg`, `systemMat_mul_precondAlg`,
  `costGrad_precondAlg_eq_zero`, `isMinOn_costWithSum_univ_iff_eq_precondAlg`.
- Section 3.3,  (lines 772–852): `replaceBlock`, `bcdBlockUpdate`,
  `bcdBlockUpdate_zero`, `bcdBlockUpdate_last`, `bcdBlockUpdate_interior`,
  `cosmicDiagBlock_mul_sub_eq_unstackBlocks_costGrad`, `bcdBlockUpdate_sub_eq_neg_inv_mul_grad`,
  `costWithSum_replaceBlock`, `isMinOn_costWithSum_replaceBlock_iff`,
  `costWithSum_replaceBlock_bcdBlockUpdate_eq`, `costWithSum_replaceBlock_bcdBlockUpdate_lt`,
  `stepGradFidelity_replaceBlock`, `unstackBlocks_gradSmoothness_replaceBlock`,
  `costGrad_norm_sq_eq_zero_iff`, `forall_bcdBlockUpdate_eq_iff_eq_cosmicAlg`, and
  `sbcd_pseudocode_transpose_counterexample`.

## Formalization Notes

In `autosam.tex` (arXiv:2112.04355v2), the pseudocode of
 contains three typographical notations relative to  and lines
786–795:
1. Line 796 writes `\vect{D}^T(k)(\vect{D}(k)^T \vect{C}_0(k) - \vect{X'}^T(k))` instead of
   `\vect{D}^T(k)(\vect{D}(k) \vect{C}_0(k) - \vect{X'}^T(k))` (line 521).
   When `L ≠ p + q`, `\vect{D}(k)^T \vect{C}_0(k)` multiplies a `(p + q) × L` matrix by a
   `(p + q) × p` matrix and is dimensionally non-conformable; even when `L = p + q`, the transposed
   expression disagrees with `stepGradFidelity` on noiseless LTV trajectories
   (`sbcd_pseudocode_transpose_counterexample`).
2. Lines 811, 813, and 815 write `\vect{\Theta}_{ii}^{-1}` for the inverse diagonal Hessian block,
   whereas lines 786–791 define the `(p + q) × (p + q)` blocks `\vect{S}_{ii}` (`cosmicDiagBlock`)
   and line 795 defines `\vect{\Theta}_k = \vect{D}^T(k)\vect{X'}^T(k)` (`stepRHS`) of shape
   `(p + q) × p` (non-square whenever `q > 0`). `bcdBlockUpdate` uses
   `(cosmicDiagBlock D lam i)⁻¹`.
3. Line 823 writes
   `\vect{\nabla} h_{t+1}(i) \gets \vect{\nabla} h_t + \vect{D}^T(i)\vect{D}(i)\vect{\delta}(i)`,
   omitting the step index `(i)` on `\vect{\nabla} h_t(i)`; `stepGradFidelity_replaceBlock`
   formalizes the blockwise update.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2112_04355

/-! ### 1. General Block-Tridiagonal Solver and Sufficient-Statistics Factorization -/

section GeneralBlockTridiagonalSolver

variable {N L p q : ℕ}

private lemma precond_fin_reverse_induction {P : Fin N → Prop}
    (hlast : ∀ hN : 0 < N, P ⟨N - 1, by omega⟩)
    (hstep : ∀ k : Fin N, (hk : k.1 + 1 < N) → P ⟨k.1 + 1, hk⟩ → P k) :
    ∀ k : Fin N, P k := by
  intro k
  have hk_lt := k.isLt
  generalize hd : N - 1 - k.1 = d
  induction d generalizing k with
  | zero =>
    have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt
    have hk : k = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk]; exact hlast hN
  | succ d ih =>
    have hk : k.1 + 1 < N := by omega
    exact hstep k hk (ih ⟨k.1 + 1, hk⟩ (by omega) (by dsimp; omega))

/-- General forward Schur-complement pivot sequence on `Fin N`. -/
def generalTridiagLambda {α : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (k : Fin N) : Matrix α α ℝ :=
  Nat.rec (if h0 : 0 < N then S_diag ⟨0, h0⟩ else 0)
    (fun j ih ↦ if hj : j + 1 < N then
      S_diag ⟨j + 1, hj⟩ - S_sub ⟨j, by omega⟩ * ih⁻¹ * S_sup ⟨j, by omega⟩ else 0) k.1

/-- Definitional unfolding of `generalTridiagLambda`. -/
theorem generalTridiagLambda_def {α : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ) (k : Fin N) :
    generalTridiagLambda S_diag S_sub S_sup k =
      Nat.rec (if h0 : 0 < N then S_diag ⟨0, h0⟩ else 0)
        (fun j ih ↦ if hj : j + 1 < N then
          S_diag ⟨j + 1, hj⟩ - S_sub ⟨j, by omega⟩ * ih⁻¹ * S_sup ⟨j, by omega⟩ else 0) k.1 := rfl

/-- Initial pivot `generalTridiagLambda S_diag S_sub S_sup 0 = S_diag 0`. -/
theorem generalTridiagLambda_zero {α : Type*} [Fintype α] [DecidableEq α]
    (h0 : 0 < N) (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ) :
    generalTridiagLambda S_diag S_sub S_sup ⟨0, h0⟩ = S_diag ⟨0, h0⟩ := by
  rw [generalTridiagLambda_def]; simp only [h0, ↓reduceDIte]; rfl

/-- Inductive Schur-complement recurrence for `generalTridiagLambda`. -/
theorem generalTridiagLambda_succ {α : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (j : ℕ) (hj : j + 1 < N) :
    generalTridiagLambda S_diag S_sub S_sup ⟨j + 1, hj⟩ =
      S_diag ⟨j + 1, hj⟩ - S_sub ⟨j, by omega⟩ *
        (generalTridiagLambda S_diag S_sub S_sup ⟨j, by omega⟩)⁻¹ * S_sup ⟨j, by omega⟩ := by
  rw [generalTridiagLambda_def]; dsimp only; simp only [hj, ↓reduceDIte]; rfl

/-- General forward-sweep intermediate matrix `Y_k` on `Fin N`. -/
def generalTridiagY {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) (k : Fin N) : Matrix α β ℝ :=
  Nat.rec
    (if h0 : 0 < N then (generalTridiagLambda S_diag S_sub S_sup ⟨0, h0⟩)⁻¹ * Θ ⟨0, h0⟩ else 0)
    (fun j ih ↦ if hj : j + 1 < N then
      (generalTridiagLambda S_diag S_sub S_sup ⟨j + 1, hj⟩)⁻¹ *
        (Θ ⟨j + 1, hj⟩ - S_sub ⟨j, by omega⟩ * ih) else 0) k.1

/-- Definitional unfolding of `generalTridiagY`. -/
theorem generalTridiagY_def {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) (k : Fin N) :
    generalTridiagY S_diag S_sub S_sup Θ k =
      Nat.rec
        (if h0 : 0 < N then (generalTridiagLambda S_diag S_sub S_sup ⟨0, h0⟩)⁻¹ * Θ ⟨0, h0⟩ else 0)
        (fun j ih ↦ if hj : j + 1 < N then
          (generalTridiagLambda S_diag S_sub S_sup ⟨j + 1, hj⟩)⁻¹ *
            (Θ ⟨j + 1, hj⟩ - S_sub ⟨j, by omega⟩ * ih) else 0) k.1 := rfl

/-- Initial forward-sweep step `generalTridiagY S_diag S_sub S_sup Θ 0 = Λ_0⁻¹ * Θ_0`. -/
theorem generalTridiagY_zero {α β : Type*} [Fintype α] [DecidableEq α]
    (h0 : 0 < N) (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) :
    generalTridiagY S_diag S_sub S_sup Θ ⟨0, h0⟩ =
      (generalTridiagLambda S_diag S_sub S_sup ⟨0, h0⟩)⁻¹ * Θ ⟨0, h0⟩ := by
  rw [generalTridiagY_def]; simp only [h0, ↓reduceDIte]; rfl

/-- Inductive forward-sweep recurrence for `generalTridiagY`. -/
theorem generalTridiagY_succ {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) (j : ℕ) (hj : j + 1 < N) :
    generalTridiagY S_diag S_sub S_sup Θ ⟨j + 1, hj⟩ =
      (generalTridiagLambda S_diag S_sub S_sup ⟨j + 1, hj⟩)⁻¹ *
        (Θ ⟨j + 1, hj⟩ -
          S_sub ⟨j, by omega⟩ * generalTridiagY S_diag S_sub S_sup Θ ⟨j, by omega⟩) := by
  rw [generalTridiagY_def]; dsimp only; simp only [hj, ↓reduceDIte]; rfl

/-- General backward-substitution solution block on `Fin N`. -/
def generalTridiagBlock {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) (k : Fin N) : Matrix α β ℝ :=
  Nat.rec (if h0 : 0 < N then generalTridiagY S_diag S_sub S_sup Θ ⟨N - 1, by omega⟩ else 0)
    (fun d ih ↦ if hd : d + 1 < N then
      generalTridiagY S_diag S_sub S_sup Θ ⟨N - 1 - (d + 1), by omega⟩ -
        (generalTridiagLambda S_diag S_sub S_sup ⟨N - 1 - (d + 1), by omega⟩)⁻¹ *
          (S_sup ⟨N - 1 - (d + 1), by omega⟩ * ih) else 0) (N - 1 - k.1)

/-- Definitional unfolding of `generalTridiagBlock`. -/
theorem generalTridiagBlock_def {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) (k : Fin N) :
    generalTridiagBlock S_diag S_sub S_sup Θ k =
      Nat.rec (if h0 : 0 < N then generalTridiagY S_diag S_sub S_sup Θ ⟨N - 1, by omega⟩ else 0)
        (fun d ih ↦ if hd : d + 1 < N then
          generalTridiagY S_diag S_sub S_sup Θ ⟨N - 1 - (d + 1), by omega⟩ -
            (generalTridiagLambda S_diag S_sub S_sup ⟨N - 1 - (d + 1), by omega⟩)⁻¹ *
              (S_sup ⟨N - 1 - (d + 1), by omega⟩ * ih) else 0) (N - 1 - k.1) := rfl

/-- Terminal backward initialization
`generalTridiagBlock ... (N - 1) = generalTridiagY ... (N - 1)`. -/
theorem generalTridiagBlock_last {α β : Type*} [Fintype α] [DecidableEq α]
    (hN : 0 < N) (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) :
    generalTridiagBlock S_diag S_sub S_sup Θ ⟨N - 1, by omega⟩ =
      generalTridiagY S_diag S_sub S_sup Θ ⟨N - 1, by omega⟩ := by
  have hsub : N - 1 - (⟨N - 1, by omega⟩ : Fin N).1 = 0 := by change N - 1 - (N - 1) = 0; omega
  rw [generalTridiagBlock_def, hsub]; simp only [hN, ↓reduceDIte]; rfl

/-- Backward-substitution recurrence step for `generalTridiagBlock` when `k.1 + 1 < N`. -/
theorem generalTridiagBlock_step {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) {k : Fin N} (hk : k.1 + 1 < N) :
    generalTridiagBlock S_diag S_sub S_sup Θ k =
      generalTridiagY S_diag S_sub S_sup Θ k -
        (generalTridiagLambda S_diag S_sub S_sup k)⁻¹ *
          (S_sup ⟨k.1, by omega⟩ * generalTridiagBlock S_diag S_sub S_sup Θ ⟨k.1 + 1, hk⟩) := by
  let d : ℕ := N - 1 - (k.1 + 1)
  have hd : N - 1 - k.1 = d + 1 := by dsimp [d]; omega
  have hd1 : d + 1 < N := by dsimp [d]; omega
  have heq : (⟨N - 1 - (d + 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp [d]; omega)
  have heq_sub : (⟨N - 1 - (d + 1), by omega⟩ : Fin (N - 1)) = ⟨k.1, by omega⟩ :=
    Fin.ext (by dsimp [d]; omega)
  rw [generalTridiagBlock_def, hd]; dsimp only
  simp only [hd1, ↓reduceDIte, heq, heq_sub]; rfl

/-- Complete vertically stacked output of the general block-tridiagonal $LU$ solver. -/
def generalTridiagAlg {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) : Matrix (Fin N × α) β ℝ :=
  stackBlocks (generalTridiagBlock S_diag S_sub S_sup Θ)

/-- Definitional unfolding of `generalTridiagAlg`. -/
theorem generalTridiagAlg_def {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) :
    generalTridiagAlg S_diag S_sub S_sup Θ =
      stackBlocks (generalTridiagBlock S_diag S_sub S_sup Θ) := rfl

/-- Unstacking `generalTridiagAlg` at step `k` recovers `generalTridiagBlock`. -/
@[simp, grind =]
lemma unstackBlocks_generalTridiagAlg {α β : Type*} [Fintype α] [DecidableEq α]
    (S_diag : Fin N → Matrix α α ℝ) (S_sub S_sup : Fin (N - 1) → Matrix α α ℝ)
    (Θ : Fin N → Matrix α β ℝ) (k : Fin N) :
    unstackBlocks (generalTridiagAlg S_diag S_sub S_sup Θ) k =
      generalTridiagBlock S_diag S_sub S_sup Θ k :=
  unstackBlocks_stackBlocks _ k

/-- Specialization of `generalTridiagLambda` to the COSMIC blocks equals `cosmicLambda`. -/
theorem cosmicLambda_eq_generalTridiagLambda
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicLambda D lam k =
      generalTridiagLambda (cosmicDiagBlock D lam)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) k := by
  obtain ⟨j, hj⟩ := k
  induction j with
  | zero => rw [cosmicLambda_zero hj, generalTridiagLambda_zero hj]
  | succ j ih =>
    rw [cosmicLambda_succ, generalTridiagLambda_succ, ← ih (by omega),
      ← cosmicOmega_def, cosmicOmega_eq_smul_inv]

/-- Specialization of `generalTridiagY` to the COSMIC blocks equals `cosmicY`. -/
theorem cosmicY_eq_generalTridiagY
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicY D Xnext lam k =
      generalTridiagY (cosmicDiagBlock D lam)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) (stepRHS D Xnext) k := by
  obtain ⟨j, hj⟩ := k
  induction j with
  | zero => rw [cosmicY_zero, generalTridiagY_zero, cosmicLambda_eq_generalTridiagLambda]
  | succ j ih =>
    rw [cosmicY_succ, generalTridiagY_succ, cosmicLambda_eq_generalTridiagLambda, ← ih (by omega),
      cosmicOffDiagBlock_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, sub_neg_eq_add]

/-- Specialization of `generalTridiagBlock` to the COSMIC blocks equals `cosmicBlock`. -/
theorem cosmicBlock_eq_generalTridiagBlock
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicBlock D Xnext lam k =
      generalTridiagBlock (cosmicDiagBlock D lam)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) (stepRHS D Xnext) k := by
  refine precond_fin_reverse_induction (P := fun x ↦ cosmicBlock D Xnext lam x =
      generalTridiagBlock (cosmicDiagBlock D lam)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) (stepRHS D Xnext) x) ?_ ?_ k
  · intro hN; rw [cosmicBlock_last hN, generalTridiagBlock_last hN, cosmicY_eq_generalTridiagY]
  · intro m hm ih
    rw [cosmicBlock_step D Xnext lam hm, generalTridiagBlock_step _ _ _ _ hm,
      cosmicY_eq_generalTridiagY, cosmicLambda_eq_generalTridiagLambda, ← ih,
      cosmicOffDiagBlock_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_smul, sub_neg_eq_add]

/-- Specialization of `generalTridiagAlg` to the COSMIC blocks equals `cosmicAlg`; in particular,
`cosmicAlg D Xnext lam` depends on `(D, Xnext)` solely through
`(cosmicDiagBlock D lam, stepRHS D Xnext)`. -/
theorem cosmicAlg_eq_generalTridiagAlg
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    cosmicAlg D Xnext lam =
      generalTridiagAlg (cosmicDiagBlock D lam)
        (cosmicOffDiagBlock lam) (cosmicOffDiagBlock lam) (stepRHS D Xnext) := by
  rw [cosmicAlg_def, generalTridiagAlg_def]
  congr 1; funext k; exact cosmicBlock_eq_generalTridiagBlock D Xnext lam k

/-- Sufficient-statistics invariance of `cosmicAlg` across two datasets of arbitrary trajectory
counts `L₁` and `L₂` sharing `D(k)ᵀ D(k)` and `stepRHS`. -/
theorem cosmicAlg_congr_sufficientStats {L₁ L₂ : ℕ}
    (D₁ : Fin N → Matrix (Fin L₁) (Fin p ⊕ Fin q) ℝ)
    (Xnext₁ : Fin N → Matrix (Fin p) (Fin L₁) ℝ)
    (D₂ : Fin N → Matrix (Fin L₂) (Fin p ⊕ Fin q) ℝ)
    (Xnext₂ : Fin N → Matrix (Fin p) (Fin L₂) ℝ) (lam : Fin (N - 1) → ℝ)
    (hGram : ∀ k : Fin N, (D₁ k)ᵀ * D₁ k = (D₂ k)ᵀ * D₂ k)
    (hRHS : ∀ k : Fin N, stepRHS D₁ Xnext₁ k = stepRHS D₂ Xnext₂ k) :
    cosmicAlg D₁ Xnext₁ lam = cosmicAlg D₂ Xnext₂ lam := by
  have hdiag : cosmicDiagBlock D₁ lam = cosmicDiagBlock D₂ lam := by
    funext k; rw [cosmicDiagBlock_def, cosmicDiagBlock_def, hGram k]
  rw [cosmicAlg_eq_generalTridiagAlg, cosmicAlg_eq_generalTridiagAlg, hdiag, funext hRHS]

end GeneralBlockTridiagonalSolver

/-! ### 2. Block-Diagonal Preconditioning and Telescopic Invariance -/

section BlockDiagonalPreconditioning

variable {N L p q : ℕ}

/-- Block-diagonal preconditioned diagonal blocks `S^{PC}_{kk} = I`. -/
def precondDiagBlock (N p q : ℕ) : Fin N → Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := fun _ ↦ 1

/-- Definitional unfolding of `precondDiagBlock`. -/
theorem precondDiagBlock_def (N p q : ℕ) :
    precondDiagBlock N p q =
      (fun _ : Fin N ↦ (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)) := rfl

/-- Block-diagonal preconditioned subdiagonal blocks `S^{PC}_{r+1,r} = S_{r+1,r+1}⁻¹ S_{r+1,r}`. -/
def precondSubBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (cosmicDiagBlock D lam ⟨r.1 + 1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r

/-- Definitional unfolding of `precondSubBlock`. -/
theorem precondSubBlock_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    precondSubBlock D lam r =
      (cosmicDiagBlock D lam ⟨r.1 + 1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r := rfl

/-- Block-diagonal preconditioned superdiagonal blocks `S^{PC}_{r,r+1} = S_{rr}⁻¹ S_{r,r+1}`. -/
def precondSupBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (cosmicDiagBlock D lam ⟨r.1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r

/-- Definitional unfolding of `precondSupBlock`. -/
theorem precondSupBlock_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    precondSupBlock D lam r =
      (cosmicDiagBlock D lam ⟨r.1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r := rfl

/-- Block-diagonal preconditioned right-hand side blocks `Θ^{PC}_k = S_{kk}⁻¹ Θ_k`. -/
def precondStepRHS (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  (cosmicDiagBlock D lam k)⁻¹ * stepRHS D Xnext k

/-- Definitional unfolding of `precondStepRHS`. -/
theorem precondStepRHS_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    precondStepRHS D Xnext lam k = (cosmicDiagBlock D lam k)⁻¹ * stepRHS D Xnext k := rfl

/-- Preconditioned Schur-complement pivots `Λ^{PC}_k`. -/
def precondLambda (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  generalTridiagLambda (precondDiagBlock N p q) (precondSubBlock D lam) (precondSupBlock D lam) k

/-- Definitional unfolding of `precondLambda`. -/
theorem precondLambda_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    precondLambda D lam k =
      generalTridiagLambda (precondDiagBlock N p q)
        (precondSubBlock D lam) (precondSupBlock D lam) k := rfl

/-- Preconditioned forward-sweep blocks `Y^{PC}_k`. -/
def precondY (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  generalTridiagY (precondDiagBlock N p q)
    (precondSubBlock D lam) (precondSupBlock D lam) (precondStepRHS D Xnext lam) k

/-- Definitional unfolding of `precondY`. -/
theorem precondY_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    precondY D Xnext lam k =
      generalTridiagY (precondDiagBlock N p q)
        (precondSubBlock D lam) (precondSupBlock D lam) (precondStepRHS D Xnext lam) k := rfl

/-- Preconditioned backward-pass parameter blocks `C^{PC}(k)`. -/
def precondBlock (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  generalTridiagBlock (precondDiagBlock N p q)
    (precondSubBlock D lam) (precondSupBlock D lam) (precondStepRHS D Xnext lam) k

/-- Definitional unfolding of `precondBlock`. -/
theorem precondBlock_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    precondBlock D Xnext lam k =
      generalTridiagBlock (precondDiagBlock N p q)
        (precondSubBlock D lam) (precondSupBlock D lam) (precondStepRHS D Xnext lam) k := rfl

/-- Complete stacked output of the block-diagonally preconditioned COSMIC solver. -/
def precondAlg (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
  generalTridiagAlg (precondDiagBlock N p q)
    (precondSubBlock D lam) (precondSupBlock D lam) (precondStepRHS D Xnext lam)

/-- Definitional unfolding of `precondAlg`. -/
theorem precondAlg_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    precondAlg D Xnext lam =
      generalTridiagAlg (precondDiagBlock N p q)
        (precondSubBlock D lam) (precondSupBlock D lam) (precondStepRHS D Xnext lam) := rfl

private lemma inv_inv_mul_eq_inv_mul {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    (A⁻¹ * B)⁻¹ = B⁻¹ * A := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    (A⁻¹ * B) * (B⁻¹ * A) = A⁻¹ * ((B * B⁻¹) * A) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), Matrix.one_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)]

/-- Telescopic pivot scaling under block-diagonal preconditioning:
`precondLambda D lam k = (cosmicDiagBlock D lam k)⁻¹ * cosmicLambda D lam k`. -/
theorem precondLambda_eq_inv_diag_mul_cosmicLambda
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hunit : IsUnit (systemMat D lam)) (k : Fin N) :
    precondLambda D lam k = (cosmicDiagBlock D lam k)⁻¹ * cosmicLambda D lam k := by
  have hS := isUnit_cosmicDiagBlock_of_isUnit_systemMat D hlam hunit
  have hL := (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mpr hunit
  obtain ⟨j, hj⟩ := k
  induction j with
  | zero =>
    rw [precondLambda_def, generalTridiagLambda_zero hj, precondDiagBlock_def, cosmicLambda_zero hj,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hS ⟨0, hj⟩))]
  | succ j ih =>
    have hj' : j < N := by omega
    have hSj1 : IsUnit (cosmicDiagBlock D lam ⟨j + 1, hj⟩).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS ⟨j + 1, hj⟩)
    have hSj : IsUnit (cosmicDiagBlock D lam ⟨j, hj'⟩).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS ⟨j, hj'⟩)
    have hinv : (precondLambda D lam ⟨j, hj'⟩)⁻¹ =
        (cosmicLambda D lam ⟨j, hj'⟩)⁻¹ * cosmicDiagBlock D lam ⟨j, hj'⟩ := by
      rw [ih hj']; exact inv_inv_mul_eq_inv_mul (hS ⟨j, hj'⟩) (hL ⟨j, hj'⟩)
    rw [precondLambda_def, generalTridiagLambda_succ, precondDiagBlock_def,
      precondSubBlock_def, precondSupBlock_def]
    change 1 - ((cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ * cosmicOffDiagBlock lam ⟨j, by omega⟩) *
        (precondLambda D lam ⟨j, hj'⟩)⁻¹ *
        ((cosmicDiagBlock D lam ⟨j, hj'⟩)⁻¹ * cosmicOffDiagBlock lam ⟨j, by omega⟩) =
      (cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ * cosmicLambda D lam ⟨j + 1, hj⟩
    have hr : (⟨j + 1, hj⟩ : Fin N) = ⟨(⟨j, by omega⟩ : Fin (N - 1)).1 + 1, by omega⟩ := rfl
    rw [hinv, hr, cosmicLambda_succ_eq_sub_cosmicOmega]
    calc
      1 - ((cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ * cosmicOffDiagBlock lam ⟨j, by omega⟩) *
            ((cosmicLambda D lam ⟨j, hj'⟩)⁻¹ * cosmicDiagBlock D lam ⟨j, hj'⟩) *
            ((cosmicDiagBlock D lam ⟨j, hj'⟩)⁻¹ * cosmicOffDiagBlock lam ⟨j, by omega⟩)
        = (cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ * cosmicDiagBlock D lam ⟨j + 1, hj⟩ -
            (cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ *
              (cosmicOffDiagBlock lam ⟨j, by omega⟩ * (cosmicLambda D lam ⟨j, hj'⟩)⁻¹ *
                (cosmicDiagBlock D lam ⟨j, hj'⟩ * (cosmicDiagBlock D lam ⟨j, hj'⟩)⁻¹) *
                cosmicOffDiagBlock lam ⟨j, by omega⟩) := by
          rw [Matrix.nonsing_inv_mul _ hSj1]; simp only [Matrix.mul_assoc]
      _ = (cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ *
            (cosmicDiagBlock D lam ⟨j + 1, hj⟩ - cosmicOmega D lam ⟨j, by omega⟩) := by
          rw [Matrix.mul_nonsing_inv _ hSj, Matrix.mul_one, cosmicOmega_def, Matrix.mul_sub]

/-- Invertibility of every preconditioned pivot `precondLambda D lam k`. -/
theorem isUnit_precondLambda
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hunit : IsUnit (systemMat D lam)) (k : Fin N) :
    IsUnit (precondLambda D lam k) := by
  rw [precondLambda_eq_inv_diag_mul_cosmicLambda D hlam hunit k]
  have hS := isUnit_cosmicDiagBlock_of_isUnit_systemMat D hlam hunit k
  have hL := (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mpr hunit k
  have hSinv : IsUnit (cosmicDiagBlock D lam k)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hS).ringInverse
  exact hSinv.mul hL

/-- Telescopic invariance of the forward pass: `precondY D Xnext lam k = cosmicY D Xnext lam k`. -/
theorem precondY_eq_cosmicY
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) (k : Fin N) :
    precondY D Xnext lam k = cosmicY D Xnext lam k := by
  have hS := isUnit_cosmicDiagBlock_of_isUnit_systemMat D hlam hunit
  have hL := (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mpr hunit
  obtain ⟨j, hj⟩ := k
  induction j with
  | zero =>
    have hS0 : IsUnit (cosmicDiagBlock D lam ⟨0, hj⟩).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS ⟨0, hj⟩)
    have hinv : (precondLambda D lam ⟨0, hj⟩)⁻¹ =
        (cosmicLambda D lam ⟨0, hj⟩)⁻¹ * cosmicDiagBlock D lam ⟨0, hj⟩ := by
      rw [precondLambda_eq_inv_diag_mul_cosmicLambda D hlam hunit ⟨0, hj⟩]
      exact inv_inv_mul_eq_inv_mul (hS ⟨0, hj⟩) (hL ⟨0, hj⟩)
    rw [precondY_def, generalTridiagY_zero hj, ← precondLambda_def, hinv, precondStepRHS_def,
      ← Matrix.mul_assoc, Matrix.mul_assoc (cosmicLambda D lam ⟨0, hj⟩)⁻¹,
      Matrix.mul_nonsing_inv _ hS0, Matrix.mul_one, cosmicY_zero]
  | succ j ih =>
    have hj' : j < N := by omega
    have hSj1 : IsUnit (cosmicDiagBlock D lam ⟨j + 1, hj⟩).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS ⟨j + 1, hj⟩)
    have hinv : (precondLambda D lam ⟨j + 1, hj⟩)⁻¹ =
        (cosmicLambda D lam ⟨j + 1, hj⟩)⁻¹ * cosmicDiagBlock D lam ⟨j + 1, hj⟩ := by
      rw [precondLambda_eq_inv_diag_mul_cosmicLambda D hlam hunit ⟨j + 1, hj⟩]
      exact inv_inv_mul_eq_inv_mul (hS ⟨j + 1, hj⟩) (hL ⟨j + 1, hj⟩)
    rw [precondY_def, generalTridiagY_succ, ← precondLambda_def, hinv, precondStepRHS_def,
      precondSubBlock_def]
    change (cosmicLambda D lam ⟨j + 1, hj⟩)⁻¹ * cosmicDiagBlock D lam ⟨j + 1, hj⟩ *
        ((cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ * stepRHS D Xnext ⟨j + 1, hj⟩ -
          ((cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹ * cosmicOffDiagBlock lam ⟨j, by omega⟩) *
            precondY D Xnext lam ⟨j, hj'⟩) =
      cosmicY D Xnext lam ⟨j + 1, hj⟩
    rw [ih hj']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sub (cosmicDiagBlock D lam ⟨j + 1, hj⟩)⁻¹,
      ← Matrix.mul_assoc (cosmicDiagBlock D lam ⟨j + 1, hj⟩), Matrix.mul_nonsing_inv _ hSj1,
      Matrix.one_mul, cosmicY_succ, cosmicOffDiagBlock_def, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.one_mul, sub_neg_eq_add]

/-- Telescopic invariance of the backward pass: `precondBlock = cosmicBlock`. -/
theorem precondBlock_eq_cosmicBlock
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) (k : Fin N) :
    precondBlock D Xnext lam k = cosmicBlock D Xnext lam k := by
  have hS := isUnit_cosmicDiagBlock_of_isUnit_systemMat D hlam hunit
  have hL := (isUnit_systemMat_iff_forall_isUnit_cosmicLambda D hlam).mpr hunit
  refine precond_fin_reverse_induction (P := fun x ↦
      precondBlock D Xnext lam x = cosmicBlock D Xnext lam x) ?_ ?_ k
  · intro hN
    rw [precondBlock_def, generalTridiagBlock_last hN, ← precondY_def,
      precondY_eq_cosmicY D Xnext hlam hunit, cosmicBlock_last hN]
  · intro m hm ih
    have hSm : IsUnit (cosmicDiagBlock D lam m).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS m)
    have hinv : (precondLambda D lam m)⁻¹ =
        (cosmicLambda D lam m)⁻¹ * cosmicDiagBlock D lam m := by
      rw [precondLambda_eq_inv_diag_mul_cosmicLambda D hlam hunit m]
      exact inv_inv_mul_eq_inv_mul (hS m) (hL m)
    rw [precondBlock_def, generalTridiagBlock_step _ _ _ _ hm, ← precondY_def, ← precondLambda_def,
      ← precondBlock_def, precondY_eq_cosmicY D Xnext hlam hunit m, ih, hinv, precondSupBlock_def]
    have hm_eq : (⟨(⟨m.1, by omega⟩ : Fin (N - 1)).1, by omega⟩ : Fin N) = m := Fin.ext rfl
    rw [hm_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cosmicDiagBlock D lam m), Matrix.mul_nonsing_inv _ hSm, Matrix.one_mul,
      cosmicBlock_step D Xnext lam hm, cosmicOffDiagBlock_def, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul, sub_neg_eq_add]

/-- Telescopic preconditioning invariance: `precondAlg D Xnext lam = cosmicAlg D Xnext lam`. -/
theorem precondAlg_eq_cosmicAlg
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    precondAlg D Xnext lam = cosmicAlg D Xnext lam := by
  rw [precondAlg_def, generalTridiagAlg_def, cosmicAlg_def]
  congr 1; funext k; exact precondBlock_eq_cosmicBlock D Xnext hlam hunit k

/-- The preconditioned solver satisfies `systemMat D lam * precondAlg D Xnext lam = stackedRHS`. -/
theorem systemMat_mul_precondAlg
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    systemMat D lam * precondAlg D Xnext lam = stackedRHS D Xnext := by
  rw [precondAlg_eq_cosmicAlg D Xnext hlam hunit]
  exact systemMat_mul_cosmicAlg D Xnext hlam hunit

/-- Vanishing gradient `costGrad ... (precondAlg D Xnext lam) = 0`. -/
theorem costGrad_precondAlg_eq_zero
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam)) :
    costGrad (blockDataMat D) (stackedNextState Xnext) lam (precondAlg D Xnext lam) = 0 := by
  rw [precondAlg_eq_cosmicAlg D Xnext hlam hunit]
  exact costGrad_cosmicAlg_eq_zero D Xnext hlam hunit

/-- Global optimality characterization for the preconditioned solver `precondAlg`. -/
theorem isMinOn_costWithSum_univ_iff_eq_precondAlg
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r : Fin (N - 1), 0 < lam r) (hunit : IsUnit (systemMat D lam))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum (blockDataMat D) (stackedNextState Xnext) lam) Set.univ C ↔
      C = precondAlg D Xnext lam := by
  rw [precondAlg_eq_cosmicAlg D Xnext hlam hunit]
  exact isMinOn_costWithSum_univ_iff_eq_cosmicAlg D Xnext hlam hunit C

end BlockDiagonalPreconditioning

/-! ### 3. Block Update Carrier, Closed-Form Coordinate Update, and Block-Gradient Residual -/

section BlockUpdateAndResidual

variable {N L p q : ℕ}

/-- Single-block coordinate replacement in a vertically stacked matrix `C`: replaces block `i` with
`B` while keeping `unstackBlocks C k` unchanged for `k ≠ i`. -/
def replaceBlock {α β : Type*} (C : Matrix (Fin N × α) β ℝ) (i : Fin N)
    (B : Matrix α β ℝ) : Matrix (Fin N × α) β ℝ :=
  stackBlocks fun k ↦ if k = i then B else unstackBlocks C k

/-- Definitional unfolding of `replaceBlock`. -/
theorem replaceBlock_def {α β : Type*} (C : Matrix (Fin N × α) β ℝ) (i : Fin N)
    (B : Matrix α β ℝ) :
    replaceBlock C i B = stackBlocks fun k ↦ if k = i then B else unstackBlocks C k := rfl

/-- Unstacking `replaceBlock C i B` at the updated block `i` yields `B`. -/
@[simp, grind =]
theorem unstackBlocks_replaceBlock_same {α β : Type*} (C : Matrix (Fin N × α) β ℝ)
    (i : Fin N) (B : Matrix α β ℝ) :
    unstackBlocks (replaceBlock C i B) i = B := by
  rw [replaceBlock_def, unstackBlocks_stackBlocks]; simp only [↓reduceIte]

/-- Unstacking `replaceBlock C i B` at any block `k ≠ i` preserves `unstackBlocks C k`. -/
theorem unstackBlocks_replaceBlock_of_ne {α β : Type*} (C : Matrix (Fin N × α) β ℝ)
    {i k : Fin N} (hk : k ≠ i) (B : Matrix α β ℝ) :
    unstackBlocks (replaceBlock C i B) k = unstackBlocks C k := by
  rw [replaceBlock_def, unstackBlocks_stackBlocks]; simp only [hk, ↓reduceIte]

/-- Replacing block `i` of `C` with its own existing block `unstackBlocks C i` returns `C`. -/
@[simp, grind =]
theorem replaceBlock_unstackBlocks {α β : Type*} (C : Matrix (Fin N × α) β ℝ) (i : Fin N) :
    replaceBlock C i (unstackBlocks C i) = C := by
  ext ⟨k, z⟩ j; rw [replaceBlock_def, stackBlocks_apply]
  split_ifs with hk
  · subst hk; rfl
  · rfl

private lemma replaceBlock_replaceBlock_same {α β : Type*} (C : Matrix (Fin N × α) β ℝ)
    (i : Fin N) (B₁ B₂ : Matrix α β ℝ) :
    replaceBlock (replaceBlock C i B₁) i B₂ = replaceBlock C i B₂ := by
  ext ⟨k, z⟩ j; simp only [replaceBlock_def, stackBlocks_apply, unstackBlocks_stackBlocks]
  split_ifs <;> rfl

/-- Additive single-block perturbation decomposition of `replaceBlock C i B`. -/
theorem replaceBlock_eq_add_singleBlock {α β : Type*} (C : Matrix (Fin N × α) β ℝ)
    (i : Fin N) (B : Matrix α β ℝ) :
    replaceBlock C i B =
      C + stackBlocks fun k ↦ if k = i then B - unstackBlocks C i else 0 := by
  ext ⟨k, z⟩ j
  rw [replaceBlock_def, Matrix.add_apply, stackBlocks_apply, stackBlocks_apply]
  split_ifs with hk
  · subst hk; rw [Matrix.sub_apply, unstackBlocks_apply, add_sub_cancel]
  · simp [unstackBlocks_apply]

/-- Exact closed-form block-coordinate update minimizing the regularized least-squares objective
with respect to block `i` while holding all other blocks of `C` fixed. -/
def bcdBlockUpdate (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (i : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  (cosmicDiagBlock D lam i)⁻¹ *
    (stepRHS D Xnext i +
      (if hi0 : 0 < i.1 then
        lam ⟨i.1 - 1, by omega⟩ • unstackBlocks C ⟨i.1 - 1, by omega⟩ else 0) +
      (if hiN : i.1 + 1 < N then
        lam ⟨i.1, by omega⟩ • unstackBlocks C ⟨i.1 + 1, hiN⟩ else 0))

/-- Definitional unfolding of `bcdBlockUpdate`. -/
theorem bcdBlockUpdate_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (i : Fin N) :
    bcdBlockUpdate D Xnext lam C i =
      (cosmicDiagBlock D lam i)⁻¹ *
        (stepRHS D Xnext i +
          (if hi0 : 0 < i.1 then
            lam ⟨i.1 - 1, by omega⟩ • unstackBlocks C ⟨i.1 - 1, by omega⟩ else 0) +
          (if hiN : i.1 + 1 < N then
            lam ⟨i.1, by omega⟩ • unstackBlocks C ⟨i.1 + 1, hiN⟩ else 0)) := rfl

/-- Initial boundary block-coordinate update at `i = 0` when `2 ≤ N`:
`S_{00}⁻¹ (Θ_0 + λ_0 C(1))`. -/
theorem bcdBlockUpdate_zero (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    bcdBlockUpdate D Xnext lam C ⟨0, by omega⟩ =
      (cosmicDiagBlock D lam ⟨0, by omega⟩)⁻¹ *
        (stepRHS D Xnext ⟨0, by omega⟩ +
          lam ⟨0, by omega⟩ • unstackBlocks C ⟨1, by omega⟩) := by
  have h0 : ¬ 0 < (⟨0, by omega⟩ : Fin N).1 := by simp
  have h1 : (⟨0, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
  rw [bcdBlockUpdate_def]; simp only [h0, h1, ↓reduceDIte, add_zero]

/-- Terminal boundary block-coordinate update at `i = N - 1` when `2 ≤ N`:
`S_{N-1,N-1}⁻¹ (Θ_{N-1} + λ_{N-2} C(N - 2))`. -/
theorem bcdBlockUpdate_last (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    bcdBlockUpdate D Xnext lam C ⟨N - 1, by omega⟩ =
      (cosmicDiagBlock D lam ⟨N - 1, by omega⟩)⁻¹ *
        (stepRHS D Xnext ⟨N - 1, by omega⟩ +
          lam ⟨N - 2, by omega⟩ • unstackBlocks C ⟨N - 2, by omega⟩) := by
  have h0 : 0 < (⟨N - 1, by omega⟩ : Fin N).1 := by dsimp; omega
  have h1 : ¬ (⟨N - 1, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
  have heq_lam : (⟨(⟨N - 1, by omega⟩ : Fin N).1 - 1, by omega⟩ : Fin (N - 1)) =
      ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have heq_idx : (⟨(⟨N - 1, by omega⟩ : Fin N).1 - 1, by omega⟩ : Fin N) =
      ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [bcdBlockUpdate_def]; simp only [h0, h1, ↓reduceDIte, add_zero, heq_lam, heq_idx]

/-- Interior block-coordinate update for `0 < i.1` and `i.1 + 1 < N`:
`S_{ii}⁻¹ (Θ_i + λ_{i-1} C(i - 1) + λ_i C(i + 1))`. -/
theorem bcdBlockUpdate_interior
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    bcdBlockUpdate D Xnext lam C i =
      (cosmicDiagBlock D lam i)⁻¹ *
        (stepRHS D Xnext i +
          lam ⟨i.1 - 1, by omega⟩ • unstackBlocks C ⟨i.1 - 1, by omega⟩ +
          lam ⟨i.1, by omega⟩ • unstackBlocks C ⟨i.1 + 1, hiN⟩) := by
  rw [bcdBlockUpdate_def]; simp only [hi0, hiN, ↓reduceDIte]

/-- Block-row evaluation of `systemMat D lam * M` at step `i : Fin N` in terms of
`cosmicDiagBlock D lam i` and the adjacent blocks `i - 1` and `i + 1`. -/
theorem unstackBlocks_systemMat_mul {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (M : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) (i : Fin N) :
    unstackBlocks (systemMat D lam * M) i =
      cosmicDiagBlock D lam i * unstackBlocks M i -
        (if hi0 : 0 < i.1 then
          lam ⟨i.1 - 1, by omega⟩ • unstackBlocks M ⟨i.1 - 1, by omega⟩ else 0) -
        (if hiN : i.1 + 1 < N then
          lam ⟨i.1, by omega⟩ • unstackBlocks M ⟨i.1 + 1, hiN⟩ else 0) := by
  ext z j
  rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin N,
      (∑ w : Fin p ⊕ Fin q, systemMat D lam (i, z) (k, w) * M (k, w) j) =
        (if k = i then (cosmicDiagBlock D lam i * unstackBlocks M i) z j else 0) +
        (if hsub : k.1 + 1 = i.1 then
          -(lam ⟨k.1, by have := i.isLt; omega⟩ * M (k, z) j) else 0) +
        (if hsup : i.1 + 1 = k.1 then
          -(lam ⟨i.1, by have := k.isLt; omega⟩ * M (k, z) j) else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk
      have h1 : ¬ k.1 + 1 = k.1 := by omega
      simp only [↓reduceIte, h1, ↓reduceDIte, add_zero, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [systemMat_apply_same, unstackBlocks_apply]
    · by_cases hsub : k.1 + 1 = i.1
      · have hsup : ¬ i.1 + 1 = k.1 := by omega
        simp only [hk, ↓reduceIte, hsub, hsup, ↓reduceDIte, zero_add, add_zero]
        have hsys : ∀ w, systemMat D lam (i, z) (k, w) =
            cosmicOffDiagBlock lam ⟨k.1, by have := i.isLt; omega⟩ z w := fun w ↦ by
          have h1 : (i, z) = (⟨k.1 + 1, by have := i.isLt; omega⟩, z) :=
            Prod.ext (Fin.ext hsub.symm) rfl
          rw [h1]
          exact systemMat_apply_succ_left D lam ⟨k.1, by have := i.isLt; omega⟩ z w
        simp_rw [hsys]; rw [Finset.sum_eq_single z]
        · simp only [cosmicOffDiagBlock_apply, ↓reduceIte, neg_mul]
        · intro w _ hw; rw [cosmicOffDiagBlock_apply]; split_ifs with hzw
          · exact absurd hzw.symm hw
          · ring
        · intro hz; exact absurd (Finset.mem_univ z) hz
      · by_cases hsup : i.1 + 1 = k.1
        · simp only [hk, ↓reduceIte, hsub, hsup, ↓reduceDIte, zero_add]
          have hsys : ∀ w, systemMat D lam (i, z) (k, w) =
              cosmicOffDiagBlock lam ⟨i.1, by have := k.isLt; omega⟩ z w := fun w ↦ by
            have h2 : (k, w) = (⟨i.1 + 1, by have := k.isLt; omega⟩, w) :=
              Prod.ext (Fin.ext hsup.symm) rfl
            rw [h2]
            exact systemMat_apply_succ_right D lam ⟨i.1, by have := k.isLt; omega⟩ z w
          simp_rw [hsys]; rw [Finset.sum_eq_single z]
          · simp only [cosmicOffDiagBlock_apply, ↓reduceIte, neg_mul]
          · intro w _ hw; rw [cosmicOffDiagBlock_apply]; split_ifs with hzw
            · exact absurd hzw.symm hw
            · ring
          · intro hz; exact absurd (Finset.mem_univ z) hz
        · simp only [hk, ↓reduceIte, hsub, hsup, ↓reduceDIte, add_zero]
          exact Finset.sum_eq_zero fun w _ ↦ by
            rw [systemMat_apply_eq_zero D lam (Ne.symm hk) hsub hsup, zero_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ x : Fin N,
      if x = i then (cosmicDiagBlock D lam i * unstackBlocks M i) z j else 0) =
      (cosmicDiagBlock D lam i * unstackBlocks M i) z j := by simp
  have hsub_sum : (∑ x : Fin N, if h : x.1 + 1 = i.1 then
      -(lam ⟨x.1, by have := i.isLt; omega⟩ * M (x, z) j) else 0) =
      -((if hi0 : 0 < i.1 then
        lam ⟨i.1 - 1, by omega⟩ • unstackBlocks M ⟨i.1 - 1, by omega⟩ else 0) z j) := by
    by_cases hi0 : 0 < i.1
    · simp only [hi0, ↓reduceDIte, Matrix.smul_apply, unstackBlocks_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have hcond : (⟨i.1 - 1, by omega⟩ : Fin N).1 + 1 = i.1 := by dsimp; omega
        simp only [hcond, ↓reduceDIte]
      · intro k _ hk; split_ifs with h
        · exact absurd (Fin.ext (by dsimp; omega)) hk
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hi0, ↓reduceDIte, Matrix.zero_apply, neg_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [omega; rfl]
  have hsup_sum : (∑ x : Fin N, if h : i.1 + 1 = x.1 then
      -(lam ⟨i.1, by have := x.isLt; omega⟩ * M (x, z) j) else 0) =
      -((if hiN : i.1 + 1 < N then
        lam ⟨i.1, by omega⟩ • unstackBlocks M ⟨i.1 + 1, hiN⟩ else 0) z j) := by
    by_cases hiN : i.1 + 1 < N
    · simp only [hiN, ↓reduceDIte, Matrix.smul_apply, unstackBlocks_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨i.1 + 1, hiN⟩]
      · simp
      · intro k _ hk; split_ifs with h
        · exact absurd (Fin.ext h.symm) hk
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hiN, ↓reduceDIte, Matrix.zero_apply, neg_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_lt := k.isLt; split_ifs <;> [omega; rfl]
  rw [hdiag, hsub_sum, hsup_sum, Matrix.sub_apply, Matrix.sub_apply]; ring

/-- Exact block-gradient residual identity at coordinate block `i`:
`S_{ii} C(i) - (Θ_i + λ_{i-1} C(i - 1) + λ_i C(i + 1))` equals the `i`-th block of `costGrad`. -/
theorem cosmicDiagBlock_mul_sub_eq_unstackBlocks_costGrad
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (i : Fin N) :
    cosmicDiagBlock D lam i * unstackBlocks C i -
        (stepRHS D Xnext i +
          (if hi0 : 0 < i.1 then
            lam ⟨i.1 - 1, by omega⟩ • unstackBlocks C ⟨i.1 - 1, by omega⟩ else 0) +
          (if hiN : i.1 + 1 < N then
            lam ⟨i.1, by omega⟩ • unstackBlocks C ⟨i.1 + 1, hiN⟩ else 0)) =
      unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i := by
  rw [costGrad_eq_normalMat_mul_sub, ← systemMat_eq_normalMat,
    transpose_blockDataMat_mul_stackedNextState, unstackBlocks_sub, unstackBlocks_systemMat_mul,
    unstackBlocks_stackedRHS]
  abel

/-- Negated form of the block-gradient residual identity when `IsUnit (cosmicDiagBlock D lam i)`:
`S_{ii} (bcdBlockUpdate ... i - C(i)) = -unstackBlocks (costGrad ... C) i`. -/
theorem cosmicDiagBlock_mul_bcdBlockUpdate_sub_eq_neg_unstackBlocks_costGrad
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) {i : Fin N}
    (hS : IsUnit (cosmicDiagBlock D lam i)) :
    cosmicDiagBlock D lam i * (bcdBlockUpdate D Xnext lam C i - unstackBlocks C i) =
      -unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i := by
  have hdet : IsUnit (cosmicDiagBlock D lam i).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  rw [Matrix.mul_sub, bcdBlockUpdate_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul, ← cosmicDiagBlock_mul_sub_eq_unstackBlocks_costGrad, neg_sub]

/-- Preconditioned steepest-coordinate-step representation of the block update: when
`IsUnit (cosmicDiagBlock D lam i)`, `bcdBlockUpdate ... i - C(i)` equals
`-(cosmicDiagBlock D lam i)⁻¹ * unstackBlocks (costGrad ... C) i`. -/
theorem bcdBlockUpdate_sub_eq_neg_inv_mul_grad
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) {i : Fin N}
    (hS : IsUnit (cosmicDiagBlock D lam i)) :
    bcdBlockUpdate D Xnext lam C i - unstackBlocks C i =
      -(cosmicDiagBlock D lam i)⁻¹ *
        unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i := by
  have hdet : IsUnit (cosmicDiagBlock D lam i).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  rw [Matrix.neg_mul, ← Matrix.mul_neg,
    ← cosmicDiagBlock_mul_bcdBlockUpdate_sub_eq_neg_unstackBlocks_costGrad D Xnext lam C hS,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

end BlockUpdateAndResidual

/-! ### 4. Single-Block Quadratic Expansion, Coordinate Optimality, and Strict Descent -/

section CoordinateOptimalityAndDescent

variable {N L p q : ℕ}

private lemma frobenius_real_inner_eq_trace_transpose_mul {α β : Type*}
    [Fintype α] [Fintype β] (A B : Matrix α β ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_inner_singleBlock_right {α β : Type*} [Fintype α] [Fintype β]
    (G : Matrix (Fin N × α) β ℝ) (i : Fin N) (δ : Matrix α β ℝ) :
    ⟪G, stackBlocks fun k ↦ if k = i then δ else 0⟫_ℝ = ⟪unstackBlocks G i, δ⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [stackBlocks_apply, unstackBlocks_apply]
  · intro k _ hk; simp [stackBlocks_apply, hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma transpose_singleBlock_mul_systemMat_mul_singleBlock {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (i : Fin N) (δ : Matrix (Fin p ⊕ Fin q) β ℝ) :
    (stackBlocks fun k : Fin N ↦ if k = i then δ else 0)ᵀ * systemMat D lam *
        (stackBlocks fun k : Fin N ↦ if k = i then δ else 0) =
      δᵀ * cosmicDiagBlock D lam i * δ := by
  let Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ := stackBlocks fun k ↦ if k = i then δ else 0
  ext r s
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hΔ : Δᵀ r (i, z) = δᵀ r z := by simp [Δ, Matrix.transpose_apply, stackBlocks_apply]
    have hsys : (systemMat D lam * Δ) (i, z) s = (cosmicDiagBlock D lam i * δ) z s := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i, Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun w _ ↦ by simp [Δ, systemMat_apply_same, stackBlocks_apply]
      · intro k _ hk; simp [Δ, stackBlocks_apply, hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hΔ, hsys]
  · intro k _ hk; simp [Matrix.transpose_apply, stackBlocks_apply, hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact single-block quadratic expansion of `costWithSum` under `replaceBlock C i B` when
`∀ r, 0 ≤ lam r`. -/
theorem costWithSum_replaceBlock
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 ≤ lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (i : Fin N) (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    costWithSum (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i B) =
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam C +
        ⟪unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i,
          B - unstackBlocks C i⟫_ℝ +
        (1 / 2 : ℝ) *
          ((B - unstackBlocks C i)ᵀ * cosmicDiagBlock D lam i *
            (B - unstackBlocks C i)).trace := by
  rw [replaceBlock_eq_add_singleBlock, costWithSum_add _ _ hlam,
    frobenius_inner_singleBlock_right, ← systemMat_eq_normalMat,
    transpose_singleBlock_mul_systemMat_mul_singleBlock]

/-- After updating block `i` to `bcdBlockUpdate D Xnext lam C i` (with
`IsUnit (cosmicDiagBlock D lam i)`), the `i`-th block of `costGrad` vanishes identically. -/
theorem unstackBlocks_costGrad_replaceBlock_bcdBlockUpdate_same
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) {i : Fin N}
    (hS : IsUnit (cosmicDiagBlock D lam i)) :
    unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam
        (replaceBlock C i (bcdBlockUpdate D Xnext lam C i))) i = 0 := by
  have hdet : IsUnit (cosmicDiagBlock D lam i).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  rw [← cosmicDiagBlock_mul_sub_eq_unstackBlocks_costGrad, unstackBlocks_replaceBlock_same]
  have hprev : (if hi0 : 0 < i.1 then
      lam ⟨i.1 - 1, by omega⟩ •
        unstackBlocks (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) ⟨i.1 - 1, by omega⟩
      else 0) =
    (if hi0 : 0 < i.1 then
      lam ⟨i.1 - 1, by omega⟩ • unstackBlocks C ⟨i.1 - 1, by omega⟩ else 0) := by
    split_ifs with hi0
    · rw [unstackBlocks_replaceBlock_of_ne C (fun h ↦ by have := Fin.mk.inj h; omega)]
    · rfl
  have hnext : (if hiN : i.1 + 1 < N then
      lam ⟨i.1, by omega⟩ •
        unstackBlocks (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) ⟨i.1 + 1, hiN⟩
      else 0) =
    (if hiN : i.1 + 1 < N then
      lam ⟨i.1, by omega⟩ • unstackBlocks C ⟨i.1 + 1, hiN⟩ else 0) := by
    split_ifs with hiN
    · rw [unstackBlocks_replaceBlock_of_ne C (fun h ↦ by have := Fin.mk.inj h; omega)]
    · rfl
  rw [hprev, hnext, bcdBlockUpdate_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul, sub_self]

private lemma trace_posSemidef_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {S : Matrix α α ℝ} (hS : S.PosSemidef) (M : Matrix α β ℝ) :
    0 ≤ (Mᵀ * S * M).trace := by
  rw [trace_transpose_mul_mul_eq_sum_dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ by simpa using hS.dotProduct_mulVec_nonneg (fun z ↦ M z j)

private lemma trace_posDef_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    {S : Matrix α α ℝ} (hS : S.PosDef) (M : Matrix α β ℝ) :
    (Mᵀ * S * M).trace = 0 ↔ M = 0 := by
  rw [trace_transpose_mul_mul_eq_sum_dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      simpa using hS.posSemidef.dotProduct_mulVec_nonneg (fun z ↦ M z j)]
  refine ⟨fun h ↦ ?_, fun h j _ ↦ by simp [h]⟩
  ext z j; by_contra hne
  have hv : (fun w ↦ M w j) ≠ 0 := fun h0 ↦ hne (congr_fun h0 z)
  have hpos : 0 < dotProduct (fun w ↦ M w j) (S *ᵥ fun w ↦ M w j) := by
    simpa using hS.dotProduct_mulVec_pos hv
  linarith [h j (Finset.mem_univ j)]

private lemma trace_posDef_pos_of_ne_zero {α β : Type*} [Fintype α] [Fintype β]
    {S : Matrix α α ℝ} (hS : S.PosDef) {M : Matrix α β ℝ} (hM : M ≠ 0) :
    0 < (Mᵀ * S * M).trace :=
  lt_of_le_of_ne (trace_posSemidef_nonneg hS.posSemidef M)
    fun h0 ↦ hM ((trace_posDef_eq_zero_iff hS M).mp h0.symm)

/-- Completed-square decomposition of `costWithSum (replaceBlock C i B)` around the coordinate
minimizer `bcdBlockUpdate D Xnext lam C i` when `2 ≤ N` and `∀ r, 0 < lam r`. -/
theorem costWithSum_replaceBlock_eq_bcdBlockUpdate_add (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (i : Fin N) (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    costWithSum (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i B) =
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam
          (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) +
        (1 / 2 : ℝ) *
          ((B - bcdBlockUpdate D Xnext lam C i)ᵀ * cosmicDiagBlock D lam i *
            (B - bcdBlockUpdate D Xnext lam C i)).trace := by
  have hnn : ∀ r : Fin (N - 1), 0 ≤ lam r := fun r ↦ le_of_lt (hlam r)
  have hS : IsUnit (cosmicDiagBlock D lam i) := (posDef_cosmicDiagBlock hN D hlam i).isUnit
  have hrep := (replaceBlock_replaceBlock_same C i (bcdBlockUpdate D Xnext lam C i) B).symm
  rw [hrep, costWithSum_replaceBlock D Xnext hnn _ i B,
    unstackBlocks_costGrad_replaceBlock_bcdBlockUpdate_same D Xnext lam C hS,
    inner_zero_left, add_zero, unstackBlocks_replaceBlock_same]

/-- Exact closed-form single-coordinate objective reduction achieved by `bcdBlockUpdate` when
`2 ≤ N` and `∀ r, 0 < lam r`. -/
theorem costWithSum_replaceBlock_bcdBlockUpdate_eq (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (i : Fin N) :
    costWithSum (blockDataMat D) (stackedNextState Xnext) lam
        (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) =
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam C -
        (1 / 2 : ℝ) *
          ((unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i)ᵀ *
            (cosmicDiagBlock D lam i)⁻¹ *
            unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i).trace := by
  have hS : IsUnit (cosmicDiagBlock D lam i) := (posDef_cosmicDiagBlock hN D hlam i).isUnit
  have hdet : IsUnit (cosmicDiagBlock D lam i).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hSinv_symm : ((cosmicDiagBlock D lam i)⁻¹)ᵀ = (cosmicDiagBlock D lam i)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_cosmicDiagBlock D lam i).eq]
  let G := unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i
  have hdecomp := costWithSum_replaceBlock_eq_bcdBlockUpdate_add hN D Xnext hlam C i
    (unstackBlocks C i)
  rw [replaceBlock_unstackBlocks] at hdecomp
  have hdiff : unstackBlocks C i - bcdBlockUpdate D Xnext lam C i =
      (cosmicDiagBlock D lam i)⁻¹ * G := by
    rw [← neg_sub, bcdBlockUpdate_sub_eq_neg_inv_mul_grad D Xnext lam C hS,
      Matrix.neg_mul, neg_neg]
  have hquad : (((cosmicDiagBlock D lam i)⁻¹ * G)ᵀ * cosmicDiagBlock D lam i *
      ((cosmicDiagBlock D lam i)⁻¹ * G)) = Gᵀ * (cosmicDiagBlock D lam i)⁻¹ * G := by
    calc
      (((cosmicDiagBlock D lam i)⁻¹ * G)ᵀ * cosmicDiagBlock D lam i *
          ((cosmicDiagBlock D lam i)⁻¹ * G))
        = Gᵀ * (((cosmicDiagBlock D lam i)⁻¹ * cosmicDiagBlock D lam i) *
            ((cosmicDiagBlock D lam i)⁻¹ * G)) := by
          rw [Matrix.transpose_mul, hSinv_symm]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * (cosmicDiagBlock D lam i)⁻¹ * G := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [hdiff, hquad] at hdecomp
  change costWithSum (blockDataMat D) (stackedNextState Xnext) lam
        (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) =
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam C -
        (1 / 2 : ℝ) * (Gᵀ * (cosmicDiagBlock D lam i)⁻¹ * G).trace
  linarith

/-- Coordinate global optimality characterization: when `2 ≤ N` and `∀ r, 0 < lam r`, a candidate
block `B` globally minimizes `M ↦ costWithSum ... (replaceBlock C i M)` on `Set.univ` if and only
if `B = bcdBlockUpdate D Xnext lam C i`. -/
theorem isMinOn_costWithSum_replaceBlock_iff (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (i : Fin N) (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    IsMinOn
        (fun M ↦ costWithSum (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i M))
        Set.univ B ↔
      B = bcdBlockUpdate D Xnext lam C i := by
  have hpd := posDef_cosmicDiagBlock hN D hlam i
  refine ⟨fun hmin ↦ ?_, fun hB M _ ↦ ?_⟩
  · have hle : costWithSum (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i B) ≤
        costWithSum (blockDataMat D) (stackedNextState Xnext) lam
          (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) :=
      hmin (Set.mem_univ _)
    rw [costWithSum_replaceBlock_eq_bcdBlockUpdate_add hN D Xnext hlam C i B] at hle
    have hnn := trace_posSemidef_nonneg hpd.posSemidef (B - bcdBlockUpdate D Xnext lam C i)
    have htr0 : ((B - bcdBlockUpdate D Xnext lam C i)ᵀ * cosmicDiagBlock D lam i *
        (B - bcdBlockUpdate D Xnext lam C i)).trace = 0 := by linarith
    exact sub_eq_zero.mp ((trace_posDef_eq_zero_iff hpd _).mp htr0)
  · change costWithSum (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i B) ≤
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i M)
    rw [hB, costWithSum_replaceBlock_eq_bcdBlockUpdate_add hN D Xnext hlam C i M]
    linarith [trace_posSemidef_nonneg hpd.posSemidef (M - bcdBlockUpdate D Xnext lam C i)]

/-- Strict descent of `costWithSum` under `bcdBlockUpdate` whenever `2 ≤ N`, `∀ r, 0 < lam r`, and
the `i`-th block of `costGrad` is nonzero. -/
theorem costWithSum_replaceBlock_bcdBlockUpdate_lt (hN : 2 ≤ N)
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) {i : Fin N}
    (hgrad : unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i ≠ 0) :
    costWithSum (blockDataMat D) (stackedNextState Xnext) lam
        (replaceBlock C i (bcdBlockUpdate D Xnext lam C i)) <
      costWithSum (blockDataMat D) (stackedNextState Xnext) lam C := by
  have hpd := posDef_cosmicDiagBlock hN D hlam i
  have hdecomp := costWithSum_replaceBlock_eq_bcdBlockUpdate_add hN D Xnext hlam C i
    (unstackBlocks C i)
  rw [replaceBlock_unstackBlocks] at hdecomp
  have hne : unstackBlocks C i - bcdBlockUpdate D Xnext lam C i ≠ 0 := by
    intro h0
    have hdiff : bcdBlockUpdate D Xnext lam C i - unstackBlocks C i = 0 := by
      rw [← neg_sub, h0, neg_zero]
    have hres :=
      cosmicDiagBlock_mul_bcdBlockUpdate_sub_eq_neg_unstackBlocks_costGrad D Xnext lam C hpd.isUnit
    rw [hdiff, Matrix.mul_zero, eq_comm, neg_eq_zero] at hres
    exact hgrad hres
  linarith [trace_posDef_pos_of_ne_zero hpd hne]

end CoordinateOptimalityAndDescent

/-! ### 5. Incremental Gradient Maintenance, Stopping Criterion, Fixed Points, and Errata Witness -/

section IncrementalGradientAndFixedPoints

variable {N L p q : ℕ}

/-- Incremental update formula for the stepwise data-fidelity gradient `stepGradFidelity` after
replacing block `i` of `C` with `B`. -/
theorem stepGradFidelity_replaceBlock
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (i : Fin N) (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) (k : Fin N) :
    stepGradFidelity D Xnext (replaceBlock C i B) k =
      if k = i then
        stepGradFidelity D Xnext C i + (D i)ᵀ * D i * (B - unstackBlocks C i)
      else stepGradFidelity D Xnext C k := by
  split_ifs with hk
  · subst hk
    rw [stepGradFidelity_def, stepGradFidelity_def, unstackBlocks_replaceBlock_same]
    have hsplit : D k * B - (Xnext k)ᵀ =
        (D k * unstackBlocks C k - (Xnext k)ᵀ) + D k * (B - unstackBlocks C k) := by
      rw [Matrix.mul_sub]; abel
    rw [hsplit, Matrix.mul_add, Matrix.mul_assoc]
  · rw [stepGradFidelity_def, stepGradFidelity_def, unstackBlocks_replaceBlock_of_ne C hk]

/-- Incremental update formula for every block `k` of the temporal-smoothness gradient
`gradSmoothness lam` when block `i` of `C` is replaced by `B`: only blocks `i - 1`, `i`, and
`i + 1` change. -/
theorem unstackBlocks_gradSmoothness_replaceBlock
    (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (i : Fin N) (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) (k : Fin N) :
    unstackBlocks (gradSmoothness lam (replaceBlock C i B)) k =
      unstackBlocks (gradSmoothness lam C) k +
        if k = i then
          ((if hi0 : 0 < i.1 then lam ⟨i.1 - 1, by omega⟩ else 0) +
            (if hiN : i.1 + 1 < N then lam ⟨i.1, by omega⟩ else 0)) •
              (B - unstackBlocks C i)
        else if hpred : k.1 + 1 = i.1 then
          -(lam ⟨k.1, by have := i.isLt; omega⟩ • (B - unstackBlocks C i))
        else if hsucc : i.1 + 1 = k.1 then
          -(lam ⟨i.1, by have := k.isLt; omega⟩ • (B - unstackBlocks C i))
        else 0 := by
  let δ := B - unstackBlocks C i
  let Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
    stackBlocks fun m ↦ if m = i then δ else 0
  let D0 : Fin N → Matrix (Fin 0) (Fin p ⊕ Fin q) ℝ := 0
  have hsys0 : systemMat D0 lam = (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q := by
    rw [systemMat_def]
    have hbd0 : (blockDataMat D0)ᵀ * blockDataMat D0 = 0 := by
      ext a b; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun ⟨_, ℓ⟩ _ ↦ Fin.elim0 ℓ
    rw [hbd0, zero_add]
  have hdiag0 : ∀ m : Fin N, cosmicDiagBlock D0 lam m =
      ((if hm1 : 0 < m.1 then lam ⟨m.1 - 1, by omega⟩ else 0) +
        (if hm2 : m.1 + 1 < N then lam ⟨m.1, by omega⟩ else 0)) • 1 := by
    intro m; rw [cosmicDiagBlock_def]
    have hm0 : (D0 m)ᵀ * D0 m = 0 := by
      ext a b; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun ℓ _ ↦ Fin.elim0 ℓ
    rw [hm0, zero_add]
  have hlin : gradSmoothness lam (replaceBlock C i B) =
      gradSmoothness lam C + systemMat D0 lam * Δ := by
    rw [replaceBlock_eq_add_singleBlock, gradSmoothness_def, gradSmoothness_def, hsys0,
      Matrix.mul_add]
  rw [hlin, unstackBlocks_add]; congr 1
  rw [unstackBlocks_systemMat_mul D0 lam Δ k, hdiag0 k]
  simp only [Δ, unstackBlocks_stackBlocks, Matrix.smul_mul, Matrix.one_mul]
  by_cases hk : k = i
  · subst hk
    have h1 : (if h : 0 < k.1 then
        lam ⟨k.1 - 1, by omega⟩ • (if (⟨k.1 - 1, by omega⟩ : Fin N) = k then δ else 0) else 0) =
        0 := by
      split_ifs with h hEq
      · exact absurd hEq (fun he ↦ by have := Fin.mk.inj he; omega)
      · exact smul_zero _
      · rfl
    have h2 : (if h : k.1 + 1 < N then
        lam ⟨k.1, by omega⟩ • (if (⟨k.1 + 1, h⟩ : Fin N) = k then δ else 0) else 0) = 0 := by
      split_ifs with h hEq
      · exact absurd hEq (fun he ↦ by have := Fin.mk.inj he; omega)
      · exact smul_zero _
      · rfl
    rw [h1, h2, sub_zero, sub_zero]; simp only [↓reduceIte]; rfl
  · by_cases hpred : k.1 + 1 = i.1
    · have h1 : (if h : 0 < k.1 then
          lam ⟨k.1 - 1, by omega⟩ • (if (⟨k.1 - 1, by omega⟩ : Fin N) = i then δ else 0) else 0) =
          0 := by
        split_ifs with h hEq
        · exact absurd hEq (fun he ↦ by have := Fin.mk.inj he; omega)
        · exact smul_zero _
        · rfl
      have h2 : (if h : k.1 + 1 < N then
          lam ⟨k.1, by omega⟩ • (if (⟨k.1 + 1, h⟩ : Fin N) = i then δ else 0) else 0) =
          lam ⟨k.1, by have := i.isLt; omega⟩ • δ := by
        split_ifs with h hEq
        · rfl
        · exact absurd (Fin.ext hpred) hEq
        · have := i.isLt; omega
      rw [h1, h2]; simp only [hk, ↓reduceIte, hpred, ↓reduceDIte, smul_zero, sub_zero, zero_sub]
      rfl
    · by_cases hsucc : i.1 + 1 = k.1
      · have h1 : (if h : 0 < k.1 then
            lam ⟨k.1 - 1, by omega⟩ • (if (⟨k.1 - 1, by omega⟩ : Fin N) = i then δ else 0) else 0) =
            lam ⟨i.1, by have := k.isLt; omega⟩ • δ := by
          split_ifs with h hEq
          · congr 2; exact Fin.ext (by dsimp; omega)
          · exact absurd (Fin.ext (by change k.1 - 1 = i.1; omega)) hEq
          · omega
        have h2 : (if h : k.1 + 1 < N then
            lam ⟨k.1, by omega⟩ • (if (⟨k.1 + 1, h⟩ : Fin N) = i then δ else 0) else 0) = 0 := by
          split_ifs with h hEq
          · exact absurd hEq (fun he ↦ by have := Fin.mk.inj he; omega)
          · exact smul_zero _
          · rfl
        rw [h1, h2]
        simp only [hk, ↓reduceIte, hpred, hsucc, ↓reduceDIte, smul_zero, zero_sub, sub_zero]
        rfl
      · have h1 : (if h : 0 < k.1 then
            lam ⟨k.1 - 1, by omega⟩ • (if (⟨k.1 - 1, by omega⟩ : Fin N) = i then δ else 0) else 0) =
            0 := by
          split_ifs with h hEq
          · exact absurd (by have := Fin.mk.inj hEq; omega) hsucc
          · exact smul_zero _
          · rfl
        have h2 : (if h : k.1 + 1 < N then
            lam ⟨k.1, by omega⟩ • (if (⟨k.1 + 1, h⟩ : Fin N) = i then δ else 0) else 0) = 0 := by
          split_ifs with h hEq
          · exact absurd (Fin.mk.inj hEq) hpred
          · exact smul_zero _
          · rfl
        rw [h1, h2]; simp only [hk, ↓reduceIte, hpred, hsucc, ↓reduceDIte, smul_zero, sub_zero]

/-- Exact invariance of `unstackBlocks (gradSmoothness lam ...)` outside `{i - 1, i, i + 1}`. -/
theorem unstackBlocks_gradSmoothness_replaceBlock_of_nonadjacent
    (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    {i k : Fin N} (hk : k ≠ i) (hpred : k.1 + 1 ≠ i.1) (hsucc : i.1 + 1 ≠ k.1)
    (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    unstackBlocks (gradSmoothness lam (replaceBlock C i B)) k =
      unstackBlocks (gradSmoothness lam C) k := by
  rw [unstackBlocks_gradSmoothness_replaceBlock]
  simp only [hk, ↓reduceIte, hpred, hsucc, ↓reduceDIte, add_zero]

/-- Exact invariance of the total gradient `costGrad` outside the three-block neighborhood
`{i - 1, i, i + 1}` under a single-block update `replaceBlock C i B`. -/
theorem unstackBlocks_costGrad_replaceBlock_of_nonadjacent
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    {i k : Fin N} (hk : k ≠ i) (hpred : k.1 + 1 ≠ i.1) (hsucc : i.1 + 1 ≠ k.1)
    (B : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam (replaceBlock C i B)) k =
      unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) k := by
  rw [unstackBlocks_costGrad, unstackBlocks_costGrad, stepGradFidelity_replaceBlock,
    unstackBlocks_gradSmoothness_replaceBlock_of_nonadjacent lam C hk hpred hsucc B]
  simp only [hk, ↓reduceIte]

/-- Stopping-criterion equivalence: the squared Frobenius norm of `costGrad V X' lam C` vanishes if
and only if `costGrad V X' lam C = 0`. -/
theorem costGrad_norm_sq_eq_zero_iff
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    ‖costGrad V X' lam C‖ ^ 2 = 0 ↔ costGrad V X' lam C = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero]

/-- Global fixed-point equivalence between block coordinate descent and the closed-form COSMIC
estimator: under `∀ r, 0 < lam r` and `IsUnit (systemMat D lam)`, every coordinate block of `C` is
a fixed point of `bcdBlockUpdate` if and only if `C = cosmicAlg D Xnext lam`. -/
theorem forall_bcdBlockUpdate_eq_iff_eq_cosmicAlg
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hunit : IsUnit (systemMat D lam))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    (∀ i : Fin N, bcdBlockUpdate D Xnext lam C i = unstackBlocks C i) ↔
      C = cosmicAlg D Xnext lam := by
  have hS := isUnit_cosmicDiagBlock_of_isUnit_systemMat D hlam hunit
  have hstep_iff : (∀ i : Fin N, bcdBlockUpdate D Xnext lam C i = unstackBlocks C i) ↔
      costGrad (blockDataMat D) (stackedNextState Xnext) lam C = 0 := by
    refine ⟨fun hfix ↦ ?_, fun hgrad i ↦ ?_⟩
    · ext ⟨i, z⟩ j
      change unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i z j = 0
      have hres :=
        cosmicDiagBlock_mul_bcdBlockUpdate_sub_eq_neg_unstackBlocks_costGrad D Xnext lam C (hS i)
      rw [hfix i, sub_self, Matrix.mul_zero, eq_comm, neg_eq_zero] at hres
      rw [hres, Matrix.zero_apply]
    · have hstep := bcdBlockUpdate_sub_eq_neg_inv_mul_grad D Xnext lam C (hS i)
      have hgi : unstackBlocks (costGrad (blockDataMat D) (stackedNextState Xnext) lam C) i = 0 :=
        by rw [hgrad]; rfl
      rw [hgi, Matrix.mul_zero] at hstep
      exact sub_eq_zero.mp hstep
  have hnn : ∀ r : Fin (N - 1), 0 ≤ lam r := fun r ↦ le_of_lt (hlam r)
  rw [hstep_iff, ← isMinOn_costWithSum_univ_iff_costGrad_eq_zero _ _ hnn C,
    isMinOn_costWithSum_univ_iff_eq_cosmicAlg D Xnext hlam hunit C]

/-- Genuine noiseless `N = 2, L = 2, p = 1, q = 1` LTV dataset witnessing both the non-squareness
of `stepRHS` (`2 × 1`, whereas every `cosmicDiagBlock` is `2 × 2` positive definite) and that even
when `L = p + q = 2` makes `D(0)ᵀ C_0(0)` square-conformable under
`(@finSumFinEquiv 1 1).symm : Fin 2 ≃ Fin 1 ⊕ Fin 1`, the transposed expression
`D(0)ᵀ (D(0)ᵀ C_0(0) - X'(0)ᵀ)` disagrees with `stepGradFidelity` at the ground-truth parameters. -/
theorem sbcd_pseudocode_transpose_counterexample :
    ∃ (A B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (x : Fin 2 → Fin 3 → Fin 1 → ℝ) (u : Fin 2 → Fin 2 → Fin 1 → ℝ),
      let D := stepDataMat x u
      let Xnext := nextStateDataMat x
      let C₀ := stackBlocks (paramBlock A B)
      let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (@finSumFinEquiv 1 1).symm
      let D₀ : Matrix (Fin 2) (Fin 2) ℝ := (D 0).submatrix id e
      let C₀₀ : Matrix (Fin 2) (Fin 1) ℝ := (unstackBlocks C₀ 0).submatrix e id
      (∀ ℓ : Fin 2, IsLTVTrajectory A B (x ℓ) (u ℓ)) ∧
      IsUnit D₀ ∧
      (∀ i : Fin 2, (cosmicDiagBlock D (fun _ : Fin 1 ↦ (1 : ℝ)) i).PosDef) ∧
      Fintype.card (Fin 1 ⊕ Fin 1) ≠ Fintype.card (Fin 1) ∧
      stepGradFidelity D Xnext C₀ 0 = 0 ∧
      D₀ᵀ * (D₀ᵀ * C₀₀ - (Xnext 0)ᵀ) ≠ (stepGradFidelity D Xnext C₀ 0).submatrix e id := by
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let x₀ : Fin 2 → Fin 1 → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
  let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 0 ∨ k = 0 then 1 else 0
  let x : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A B (x₀ ℓ) (u ℓ)
  refine ⟨A, B, x, u, ?_⟩
  dsimp only
  let D := stepDataMat x u
  let Xnext := nextStateDataMat x
  let C₀ := stackBlocks (paramBlock A B)
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (@finSumFinEquiv 1 1).symm
  let D₀ : Matrix (Fin 2) (Fin 2) ℝ := (D 0).submatrix id e
  let C₀₀ : Matrix (Fin 2) (Fin 1) ℝ := (unstackBlocks C₀ 0).submatrix e id
  have htraj : ∀ ℓ : Fin 2, IsLTVTrajectory A B (x ℓ) (u ℓ) := fun ℓ ↦
    (isLTVTrajectory_iff_eq_ltvRollout A B (x ℓ) (u ℓ)).mpr (by simp [x])
  have he0 : e 0 = Sum.inl 0 := rfl
  have he1 : e 1 = Sum.inr 0 := rfl
  have hD0_00 : D₀ 0 0 = 1 := by simp [D₀, D, he0, x, x₀]
  have hD0_01 : D₀ 0 1 = 1 := by simp [D₀, D, he1, u]
  have hD0_10 : D₀ 1 0 = 0 := by simp [D₀, D, he0, x, x₀]
  have hD0_11 : D₀ 1 1 = 1 := by simp [D₀, D, he1, u]
  have hunitD0 : IsUnit D₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, hD0_00, hD0_01, hD0_10, hD0_11]
    norm_num
  have hpd : ∀ i : Fin 2, (cosmicDiagBlock D (fun _ : Fin 1 ↦ (1 : ℝ)) i).PosDef := fun i ↦
    posDef_cosmicDiagBlock (by decide) D (fun _ ↦ one_pos) i
  have hcard : Fintype.card (Fin 1 ⊕ Fin 1) ≠ Fintype.card (Fin 1) := by decide
  have hgrad0 : stepGradFidelity D Xnext C₀ 0 = 0 := by
    rw [stepGradFidelity_def]
    have hc : unstackBlocks C₀ 0 = paramBlock A B 0 := unstackBlocks_stackBlocks _ 0
    rw [hc, stepDataMat_mul_paramBlock_eq_transpose_nextStateDataMat htraj 0, sub_self,
      Matrix.mul_zero]
  have hmismatch :
      D₀ᵀ * (D₀ᵀ * C₀₀ - (Xnext 0)ᵀ) ≠ (stepGradFidelity D Xnext C₀ 0).submatrix e id := by
    intro heq
    have hval := congr_fun (congr_fun heq 0) 0
    rw [hgrad0] at hval
    have hC0 : C₀₀ 0 0 = 1 := by simp [C₀₀, C₀, he0, A]
    have hC1 : C₀₀ 1 0 = 1 := by simp [C₀₀, C₀, he1, B]
    have hX0 : Xnext 0 0 0 = 2 := by
      dsimp only [Xnext, x]
      rw [nextStateDataMat_apply, ltvRollout_succ]
      simp [x₀, u, A, B]; norm_num
    have hX1 : Xnext 0 0 1 = 1 := by
      dsimp only [Xnext, x]
      rw [nextStateDataMat_apply, ltvRollout_succ]
      simp [x₀, u, A, B]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.submatrix_apply, Matrix.zero_apply, hD0_00, hD0_01, hD0_10, hD0_11, hC0, hC1, hX0,
      hX1] at hval
    norm_num at hval
  exact ⟨htraj, hunitD0, hpd, hcard, hgrad0, hmismatch⟩

end IncrementalGradientAndFixedPoints

end Papers.arxiv_2112_04355
