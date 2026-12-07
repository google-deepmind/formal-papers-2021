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

public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Optimization.Control.StateRollout

/-!
# Regularized Least Squares Problem Statement, Normal Equations, and PSD Lemmas for LTV Systems

This module formalizes the problem formulation, quadratic least-squares geometry, unconstrained
convex optimality and normal equations, and positive-semidefinite matrix lemmas for discrete-time
linear time-variant (LTV) system identification under standard Lean axioms.

## Main declarations

- **Discrete-time LTV system and rollout**:
  `ltvStep`, `ltvStep_def`, `ltvStep_apply`, `IsLTVTrajectory`, `isLTVTrajectory_iff`,
  `ltvRollout`, `ltvRollout_def`, `ltvRollout_zero`, `ltvRollout_succ`,
  `isLTVTrajectory_iff_eq_ltvRollout`, `ltvRollout_eq_stateRollout`.
- **Multi-trajectory dataset and stacked matrices**:
  `jointSampleVec`, `stateDataMat`, `controlDataMat`, `nextStateDataMat`, `stepDataMat`,
  `stepDataMat_eq_fromCols`, `paramBlock`, `paramBlockLinearEquiv`, `stackBlocks`,
  `unstackBlocks`, `stackBlocksLinearEquiv`, `frobenius_norm_sq_stackBlocks`,
  `stackedNextState`, `blockDataMat`, `blockDataMat_mul_apply`,
  `stepDataMat_mul_paramBlock_eq_transpose_nextStateDataMat`,
  `blockDataMat_mul_stackBlocks_paramBlock_eq_stackedNextState`.
- **Regularized least-squares cost and first-difference matrix**:
  `diffMat`, `unstackBlocks_diffMat_mul`, `regWeightMat`, `regWeightSqrtMat`,
  `transpose_regWeightSqrtMat`, `regWeightSqrtMat_mul_self`,
  `transpose_regWeightSqrtMat_mul_diffMat_mul_self`, `costWithSum`, `costCompact`,
  `costWithSum_eq_costCompact`.
- **System matrix, gradient, Fréchet derivative, convexity, and normal equations**:
  `normalMat`, `systemMat`, `systemMat_eq_normalMat`, `isSymm_normalMat`,
  `isHermitian_normalMat`, `posSemidef_normalMat`, `stepRHS`, `stackedRHS`,
  `transpose_blockDataMat_mul_stackedNextState`, `costGrad`, `costGrad_eq_normalMat_mul_sub`,
  `trace_transpose_mul_normalMat_mul_eq_sum_dotProduct`, `costWithSum_add`, `frobeniusInnerCLM`,
  `hasFDerivAt_costWithSum`, `fderiv_costWithSum_eq_zero_iff_costGrad_eq_zero`,
  `convexOn_costWithSum`, `isMinOn_costWithSum_univ_iff_costGrad_eq_zero`,
  `isMinOn_costWithSum_univ_iff_normalMat_mul_eq`, `normalMat_mul_eq_iff_eq_inv_mul`,
  `existsUnique_isMinOn_costWithSum_univ_of_isUnit`.
- **Positive-semidefinite matrix lemmas**:
  `dotProduct_mulVec_eq_zero_iff_mulVec_eq_zero`,
  `dotProduct_mulVec_pos_of_posSemidef_of_mem_range`,
  `posDef_add_of_posSemidef_of_pos_on_ker`, `pos_on_ker_iff_posDef_add`,
  `lemma_a_add_b_literal_counterexample`.

## Source correspondence

In `autosam.tex`:
-  (lines 228–232) and multi-trajectory dataset definitions (lines 233–246):
  `ltvStep`, `IsLTVTrajectory`, `ltvRollout`, `jointSampleVec`, `stateDataMat`, `controlDataMat`,
  `nextStateDataMat`, `stepDataMat`, `paramBlock`, `paramBlockLinearEquiv`, `stackBlocks`,
  `unstackBlocks`, `stackBlocksLinearEquiv`, `stackedNextState`, `blockDataMat`, and noiseless
  consistency theorems.
-  (lines 250–257),  (lines 263–286), and
   /  (lines 288–294):
  `diffMat`, `regWeightMat`, `regWeightSqrtMat`, `costWithSum`, `costCompact`, and
  `costWithSum_eq_costCompact`.
- , , and system matrix `\mathcal{A}` (lines 295–307,
  435–438, and  line 556):
  `normalMat`, `systemMat`, `stepRHS`, `stackedRHS`, `costGrad`, `costWithSum_add`,
  `hasFDerivAt_costWithSum`, `fderiv_costWithSum_eq_zero_iff_costGrad_eq_zero`,
  `convexOn_costWithSum`, `isMinOn_costWithSum_univ_iff_costGrad_eq_zero`,
  `isMinOn_costWithSum_univ_iff_normalMat_mul_eq`, `normalMat_mul_eq_iff_eq_inv_mul`, and
  `existsUnique_isMinOn_costWithSum_univ_of_isUnit`.
-  (lines 319–325):
  `dotProduct_mulVec_eq_zero_iff_mulVec_eq_zero` and
  `dotProduct_mulVec_pos_of_posSemidef_of_mem_range`.
-  (lines 327–360):
  `posDef_add_of_posSemidef_of_pos_on_ker`, `pos_on_ker_iff_posDef_add`, and
  `lemma_a_add_b_literal_counterexample`.

## Formalization Notes

In `autosam.tex` (arXiv:2112.04355v2),  states
an unconditional equivalence between `(i)` `(A ⪰ 0, B ⪰ 0, and ∀ v ∈ Ker(B) \ {0}, vᵀ A v > 0)`
and `(ii)` `A + B ≻ 0`, noting in line 339 that `(ii) ⇒ (i)` uses that `A` and `B` are positive
semidefinite. Without ambient `A ⪰ 0` and `B ⪰ 0`, `(ii) ⇒ (i)(a)` does not hold: for symmetric
matrices `A = 2 • I` and `B = -I` on `ℝ²`, `A + B = I ≻ 0` whereas `B` is not positive
semidefinite (`lemma_a_add_b_literal_counterexample`). Both the unconditional sufficiency
`(i) ⇒ (ii)` (`posDef_add_of_posSemidef_of_pos_on_ker`) and the sharp equivalence under ambient
`A.PosSemidef` and `B.PosSemidef` (`pos_on_ker_iff_posDef_add`) are formalized below.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2112_04355

/-! ### 1. Discrete-Time LTV System and Rollout -/

section LTVSystem

variable {N p q : ℕ}

/-- One-step state transition `A *ᵥ x + B *ᵥ u` of a discrete-time linear system with state
dimension `p` and control dimension `q`. -/
def ltvStep (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin p → ℝ) (u : Fin q → ℝ) : Fin p → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Curried definitional unfolding of `ltvStep`. -/
theorem ltvStep_def (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    ltvStep A B = fun x u ↦ A *ᵥ x + B *ᵥ u :=
  rfl

/-- Evaluation of `ltvStep` at state `x` and control `u`. -/
@[simp, grind =]
lemma ltvStep_apply (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin p → ℝ) (u : Fin q → ℝ) :
    ltvStep A B x u = A *ᵥ x + B *ᵥ u :=
  rfl

/-- Predicate expressing that a finite-horizon state sequence `x : Fin (N + 1) → Fin p → ℝ` and
control sequence `u : Fin N → Fin q → ℝ` satisfy `x (k + 1) = A k *ᵥ x k + B k *ᵥ u k` for every
`k : Fin N`. -/
def IsLTVTrajectory (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x : Fin (N + 1) → Fin p → ℝ) (u : Fin N → Fin q → ℝ) : Prop :=
  ∀ k : Fin N, x k.succ = ltvStep (A k) (B k) (x k.castSucc) (u k)

/-- Unfolding equivalence for `IsLTVTrajectory`. -/
@[simp, grind =]
lemma isLTVTrajectory_iff (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x : Fin (N + 1) → Fin p → ℝ) (u : Fin N → Fin q → ℝ) :
    IsLTVTrajectory A B x u ↔
      ∀ k : Fin N, x k.succ = ltvStep (A k) (B k) (x k.castSucc) (u k) :=
  Iff.rfl

/-- Finite-horizon state rollout starting from initial state `x₀ : Fin p → ℝ` under time-varying
matrices `A` and `B` and control inputs `u`. -/
def ltvRollout (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x₀ : Fin p → ℝ) (u : Fin N → Fin q → ℝ) : Fin (N + 1) → Fin p → ℝ :=
  Fin.induction x₀ (fun k xk ↦ ltvStep (A k) (B k) xk (u k))

/-- Definitional `Fin.induction` characterization of `ltvRollout`. -/
theorem ltvRollout_def (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x₀ : Fin p → ℝ) (u : Fin N → Fin q → ℝ) :
    ltvRollout A B x₀ u = Fin.induction x₀ (fun k xk ↦ ltvStep (A k) (B k) xk (u k)) :=
  rfl

/-- Initial condition `ltvRollout A B x₀ u 0 = x₀`. -/
@[simp, grind =]
lemma ltvRollout_zero (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x₀ : Fin p → ℝ) (u : Fin N → Fin q → ℝ) :
    ltvRollout A B x₀ u 0 = x₀ := by
  simp [ltvRollout]

/-- One-step recurrence for `ltvRollout` at step `k.succ`. -/
@[simp, grind =]
lemma ltvRollout_succ (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x₀ : Fin p → ℝ) (u : Fin N → Fin q → ℝ) (k : Fin N) :
    ltvRollout A B x₀ u k.succ =
      ltvStep (A k) (B k) (ltvRollout A B x₀ u k.castSucc) (u k) := by
  simp [ltvRollout]

/-- A finite-horizon state trajectory satisfies `IsLTVTrajectory A B x u` if and only if it equals
the rollout from its initial state `x 0`. -/
theorem isLTVTrajectory_iff_eq_ltvRollout (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ)
    (x : Fin (N + 1) → Fin p → ℝ) (u : Fin N → Fin q → ℝ) :
    IsLTVTrajectory A B x u ↔ x = ltvRollout A B (x 0) u := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h k ↦ ?_⟩
  · refine Fin.induction rfl ?_ k
    intro i ih
    rw [h i, ih, ltvRollout_succ]
  · have hk1 := congr_fun h k.succ
    have hk0 := congr_fun h k.castSucc
    rw [hk1, ltvRollout_succ, ← hk0]

/-- Bridge between finite-horizon `ltvRollout` on `Fin (N + 1)` and infinite-horizon
`Dynamics.stateRollout` along restricted infinite sequences `A : ℕ → Matrix (Fin p) (Fin p) ℝ`,
`B : ℕ → Matrix (Fin p) (Fin q) ℝ`, and `u : ℕ → Fin q → ℝ`. -/
theorem ltvRollout_eq_stateRollout (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (B : ℕ → Matrix (Fin p) (Fin q) ℝ)
    (x₀ : Fin p → ℝ) (u : ℕ → Fin q → ℝ) (k : Fin (N + 1)) :
    ltvRollout (fun i : Fin N ↦ A i.1) (fun i : Fin N ↦ B i.1) x₀ (fun i : Fin N ↦ u i.1) k =
      Dynamics.stateRollout (fun t xk uk ↦ ltvStep (A t) (B t) xk uk) x₀ u k.1 := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro i ih
    rw [ltvRollout_succ, ih, Fin.val_succ, Dynamics.stateRollout_succ, Fin.val_castSucc]

end LTVSystem

/-! ### 2. Multi-Trajectory Dataset and Stacked Matrices -/

section DatasetAndStacking

variable {N L p q : ℕ}

/-- Joint `(p + q)`-dimensional state-control sample vector `[x_ℓ(k); u_ℓ(k)]` for trajectory `ℓ`
at time step `k`, indexed by `Fin p ⊕ Fin q`. -/
def jointSampleVec (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (ℓ : Fin L) (k : Fin N) : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (x ℓ k.castSucc) (u ℓ k)

/-- Definitional unfolding of `jointSampleVec`. -/
theorem jointSampleVec_def (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) (k : Fin N) :
    jointSampleVec x u ℓ k = Sum.elim (x ℓ k.castSucc) (u ℓ k) :=
  rfl

/-- State component of `jointSampleVec`. -/
@[simp, grind =]
lemma jointSampleVec_inl (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) (k : Fin N) (r : Fin p) :
    jointSampleVec x u ℓ k (Sum.inl r) = x ℓ k.castSucc r :=
  rfl

/-- Control component of `jointSampleVec`. -/
@[simp, grind =]
lemma jointSampleVec_inr (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) (k : Fin N) (s : Fin q) :
    jointSampleVec x u ℓ k (Sum.inr s) = u ℓ k s :=
  rfl

/-- State measurement matrix `X(k) ∈ ℝ^{p × L}` collecting the `L` trajectory states at step `k`
as columns. -/
def stateDataMat (x : Fin L → Fin (N + 1) → Fin p → ℝ) (k : Fin (N + 1)) :
    Matrix (Fin p) (Fin L) ℝ :=
  Matrix.of fun r ℓ ↦ x ℓ k r

/-- Definitional unfolding of `stateDataMat`. -/
theorem stateDataMat_def (x : Fin L → Fin (N + 1) → Fin p → ℝ) (k : Fin (N + 1)) :
    stateDataMat x k = Matrix.of fun r ℓ ↦ x ℓ k r :=
  rfl

/-- Entrywise evaluation of `stateDataMat`. -/
@[simp, grind =]
lemma stateDataMat_apply (x : Fin L → Fin (N + 1) → Fin p → ℝ) (k : Fin (N + 1))
    (r : Fin p) (ℓ : Fin L) :
    stateDataMat x k r ℓ = x ℓ k r :=
  rfl

/-- Control data matrix `U(k) ∈ ℝ^{q × L}` collecting the `L` trajectory inputs at step `k`
as columns. -/
def controlDataMat (u : Fin L → Fin N → Fin q → ℝ) (k : Fin N) :
    Matrix (Fin q) (Fin L) ℝ :=
  Matrix.of fun s ℓ ↦ u ℓ k s

/-- Definitional unfolding of `controlDataMat`. -/
theorem controlDataMat_def (u : Fin L → Fin N → Fin q → ℝ) (k : Fin N) :
    controlDataMat u k = Matrix.of fun s ℓ ↦ u ℓ k s :=
  rfl

/-- Entrywise evaluation of `controlDataMat`. -/
@[simp, grind =]
lemma controlDataMat_apply (u : Fin L → Fin N → Fin q → ℝ) (k : Fin N)
    (s : Fin q) (ℓ : Fin L) :
    controlDataMat u k s ℓ = u ℓ k s :=
  rfl

/-- Next-state measurement matrix `X'(k) = X(k + 1) ∈ ℝ^{p × L}` at step `k`. -/
def nextStateDataMat (x : Fin L → Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    Matrix (Fin p) (Fin L) ℝ :=
  stateDataMat x k.succ

/-- Definitional unfolding of `nextStateDataMat`. -/
theorem nextStateDataMat_def (x : Fin L → Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    nextStateDataMat x k = stateDataMat x k.succ :=
  rfl

/-- Entrywise evaluation of `nextStateDataMat`. -/
@[simp, grind =]
lemma nextStateDataMat_apply (x : Fin L → Fin (N + 1) → Fin p → ℝ) (k : Fin N)
    (r : Fin p) (ℓ : Fin L) :
    nextStateDataMat x k r ℓ = x ℓ k.succ r :=
  rfl

/-- Single-instant regressor matrix `D(k) = [X(k)ᵀ  U(k)ᵀ] ∈ ℝ^{L × (p + q)}` whose `ℓ`-th row is
`jointSampleVec x u ℓ k`. -/
def stepDataMat (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (k : Fin N) : Matrix (Fin L) (Fin p ⊕ Fin q) ℝ :=
  Matrix.of fun ℓ z ↦ jointSampleVec x u ℓ k z

/-- Definitional unfolding of `stepDataMat`. -/
theorem stepDataMat_def (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (k : Fin N) :
    stepDataMat x u k = Matrix.of fun ℓ z ↦ jointSampleVec x u ℓ k z :=
  rfl

/-- Entrywise evaluation of `stepDataMat`. -/
@[simp, grind =]
lemma stepDataMat_apply (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (k : Fin N) (ℓ : Fin L) (z : Fin p ⊕ Fin q) :
    stepDataMat x u k ℓ z = jointSampleVec x u ℓ k z :=
  rfl

/-- Block-column characterization `D(k) = [X(k)ᵀ  U(k)ᵀ]` via `Matrix.fromCols`. -/
theorem stepDataMat_eq_fromCols (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (k : Fin N) :
    stepDataMat x u k = Matrix.fromCols (stateDataMat x k.castSucc)ᵀ (controlDataMat u k)ᵀ := by
  ext ℓ (r | s) <;> rfl

/-- Single-instant optimization parameter block `C(k) = [A(k)ᵀ; B(k)ᵀ] ∈ ℝ^{(p + q) × p}`. -/
def paramBlock (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  Matrix.fromRows (A k)ᵀ (B k)ᵀ

/-- Definitional unfolding of `paramBlock`. -/
theorem paramBlock_def (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ) (k : Fin N) :
    paramBlock A B k = Matrix.fromRows (A k)ᵀ (B k)ᵀ :=
  rfl

/-- Top (`A(k)ᵀ`) block entry of `paramBlock`. -/
@[simp, grind =]
lemma paramBlock_apply_inl (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ) (k : Fin N) (r j : Fin p) :
    paramBlock A B k (Sum.inl r) j = A k j r :=
  rfl

/-- Bottom (`B(k)ᵀ`) block entry of `paramBlock`. -/
@[simp, grind =]
lemma paramBlock_apply_inr (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ) (k : Fin N) (s : Fin q) (j : Fin p) :
    paramBlock A B k (Sum.inr s) j = B k j s :=
  rfl

/-- Linear equivalence `(A, B) ↦ Matrix.fromRows Aᵀ Bᵀ` identifying pairs of system matrices
`(A, B) ∈ ℝ^{p × p} × ℝ^{p × q}` with parameter blocks `C ∈ ℝ^{(p + q) × p}` and recovering
`(A, B)` as `((toRows₁ C)ᵀ, (toRows₂ C)ᵀ)`. -/
def paramBlockLinearEquiv :
    (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin q) ℝ) ≃ₗ[ℝ]
      Matrix (Fin p ⊕ Fin q) (Fin p) ℝ where
  toFun AB := Matrix.fromRows AB.1ᵀ AB.2ᵀ
  invFun C := ((Matrix.toRows₁ C)ᵀ, (Matrix.toRows₂ C)ᵀ)
  left_inv AB := by ext <;> rfl
  right_inv C := by
    ext (r | s) j <;> rfl
  map_add' AB₁ AB₂ := by
    ext (r | s) j <;> rfl
  map_smul' c AB := by
    ext (r | s) j <;> rfl

/-- Forward evaluation of `paramBlockLinearEquiv`. -/
@[simp, grind =]
lemma paramBlockLinearEquiv_apply
    (AB : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin q) ℝ) :
    paramBlockLinearEquiv AB = Matrix.fromRows AB.1ᵀ AB.2ᵀ :=
  rfl

/-- Inverse evaluation of `paramBlockLinearEquiv`, recovering `(A, B)` from `C`. -/
@[simp, grind =]
lemma paramBlockLinearEquiv_symm_apply (C : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    paramBlockLinearEquiv.symm C = ((Matrix.toRows₁ C)ᵀ, (Matrix.toRows₂ C)ᵀ) :=
  rfl

/-- Relation between `paramBlock` and `paramBlockLinearEquiv` at step `k`. -/
theorem paramBlock_eq_paramBlockLinearEquiv (A : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B : Fin N → Matrix (Fin p) (Fin q) ℝ) (k : Fin N) :
    paramBlock A B k = paramBlockLinearEquiv (A k, B k) :=
  rfl

/-- Vertical block stacking `C = [C(k)]_{k=0}^{N-1} ∈ ℝ^{N(p + q) × p}` of a family of matrices
indexed by `Fin N`. -/
def stackBlocks {α β : Type*} (C : Fin N → Matrix α β ℝ) :
    Matrix (Fin N × α) β ℝ :=
  Matrix.of fun ki j ↦ C ki.1 ki.2 j

/-- Definitional unfolding of `stackBlocks`. -/
theorem stackBlocks_def {α β : Type*} (C : Fin N → Matrix α β ℝ) :
    stackBlocks C = Matrix.of fun ki j ↦ C ki.1 ki.2 j :=
  rfl

/-- Entrywise evaluation of `stackBlocks`. -/
@[simp, grind =]
lemma stackBlocks_apply {α β : Type*} (C : Fin N → Matrix α β ℝ)
    (ki : Fin N × α) (j : β) :
    stackBlocks C ki j = C ki.1 ki.2 j :=
  rfl

/-- Extraction of the `k`-th block `C(k)` from a vertically stacked matrix
`M : Matrix (Fin N × α) β ℝ`. -/
def unstackBlocks {α β : Type*} (M : Matrix (Fin N × α) β ℝ) (k : Fin N) :
    Matrix α β ℝ :=
  Matrix.of fun i j ↦ M (k, i) j

/-- Definitional unfolding of `unstackBlocks`. -/
theorem unstackBlocks_def {α β : Type*} (M : Matrix (Fin N × α) β ℝ) (k : Fin N) :
    unstackBlocks M k = Matrix.of fun i j ↦ M (k, i) j :=
  rfl

/-- Entrywise evaluation of `unstackBlocks`. -/
@[simp, grind =]
lemma unstackBlocks_apply {α β : Type*} (M : Matrix (Fin N × α) β ℝ)
    (k : Fin N) (i : α) (j : β) :
    unstackBlocks M k i j = M (k, i) j :=
  rfl

/-- Unstacking `stackBlocks C` at index `k` recovers `C k`. -/
@[simp, grind =]
lemma unstackBlocks_stackBlocks {α β : Type*} (C : Fin N → Matrix α β ℝ) (k : Fin N) :
    unstackBlocks (stackBlocks C) k = C k :=
  rfl

/-- Restacking `unstackBlocks M` recovers `M`. -/
@[simp, grind =]
lemma stackBlocks_unstackBlocks {α β : Type*} (M : Matrix (Fin N × α) β ℝ) :
    stackBlocks (unstackBlocks M) = M := by
  ext ⟨k, i⟩ j
  rfl

/-- Linear equivalence packaging `stackBlocks` and `unstackBlocks` on parameter blocks
`Fin N → Matrix (Fin p ⊕ Fin q) (Fin p) ℝ`. -/
def stackBlocksLinearEquiv :
    (Fin N → Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) ≃ₗ[ℝ]
      Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ where
  toFun := stackBlocks
  invFun := unstackBlocks
  left_inv _ := rfl
  right_inv M := stackBlocks_unstackBlocks M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `stackBlocksLinearEquiv`. -/
@[simp, grind =]
lemma stackBlocksLinearEquiv_apply (C : Fin N → Matrix (Fin p ⊕ Fin q) (Fin p) ℝ) :
    stackBlocksLinearEquiv C = stackBlocks C :=
  rfl

/-- Inverse evaluation of `stackBlocksLinearEquiv`. -/
@[simp, grind =]
lemma stackBlocksLinearEquiv_symm_apply (M : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    stackBlocksLinearEquiv.symm M = unstackBlocks M :=
  rfl

private lemma real_frobenius_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- Squared Frobenius norm of `stackBlocks C` equals the sum of the squared Frobenius norms of
its constituent blocks. -/
theorem frobenius_norm_sq_stackBlocks {α β : Type*} [Fintype α] [Fintype β]
    (C : Fin N → Matrix α β ℝ) :
    ‖stackBlocks C‖ ^ 2 = ∑ k : Fin N, ‖C k‖ ^ 2 := by
  simp_rw [real_frobenius_norm_sq]
  rw [Fintype.sum_prod_type]
  rfl

/-- Squared Frobenius norm of a stacked matrix `M` equals the sum of the squared Frobenius norms
of `unstackBlocks M k`. -/
theorem frobenius_norm_sq_eq_sum_unstackBlocks {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (Fin N × α) β ℝ) :
    ‖M‖ ^ 2 = ∑ k : Fin N, ‖unstackBlocks M k‖ ^ 2 := by
  conv_lhs => rw [← stackBlocks_unstackBlocks M]
  exact frobenius_norm_sq_stackBlocks (unstackBlocks M)

/-- Vertically stacked next-state target matrix `X' = [(X'(k))ᵀ]_{k=0}^{N-1} ∈ ℝ^{NL × p}`. -/
def stackedNextState (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) :
    Matrix (Fin N × Fin L) (Fin p) ℝ :=
  Matrix.of fun kℓ r ↦ Xnext kℓ.1 r kℓ.2

/-- Definitional unfolding of `stackedNextState`. -/
theorem stackedNextState_def (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) :
    stackedNextState Xnext = Matrix.of fun kℓ r ↦ Xnext kℓ.1 r kℓ.2 :=
  rfl

/-- Entrywise evaluation of `stackedNextState`. -/
@[simp, grind =]
lemma stackedNextState_apply (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    (kℓ : Fin N × Fin L) (r : Fin p) :
    stackedNextState Xnext kℓ r = Xnext kℓ.1 r kℓ.2 :=
  rfl

/-- Relation `stackedNextState Xnext = stackBlocks (fun k ↦ (Xnext k)ᵀ)`. -/
theorem stackedNextState_eq_stackBlocks (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) :
    stackedNextState Xnext = stackBlocks (fun k ↦ (Xnext k)ᵀ) :=
  rfl

/-- Block-diagonal data matrix `V = \mathrm{diag}(D(k)) ∈ ℝ^{NL × N(p + q)}`. -/
def blockDataMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) :
    Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.of fun kℓ kz ↦ if kℓ.1 = kz.1 then D kℓ.1 kℓ.2 kz.2 else 0

/-- Definitional unfolding of `blockDataMat`. -/
theorem blockDataMat_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) :
    blockDataMat D = Matrix.of fun kℓ kz ↦ if kℓ.1 = kz.1 then D kℓ.1 kℓ.2 kz.2 else 0 :=
  rfl

/-- Entrywise evaluation of `blockDataMat`. -/
@[simp, grind =]
lemma blockDataMat_apply (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (kℓ : Fin N × Fin L) (kz : Fin N × (Fin p ⊕ Fin q)) :
    blockDataMat D kℓ kz = if kℓ.1 = kz.1 then D kℓ.1 kℓ.2 kz.2 else 0 :=
  rfl

/-- Diagonal block evaluation of `blockDataMat`. -/
@[grind =]
lemma blockDataMat_apply_same (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (k : Fin N) (ℓ : Fin L) (z : Fin p ⊕ Fin q) :
    blockDataMat D (k, ℓ) (k, z) = D k ℓ z := by
  simp

/-- Off-diagonal block evaluation of `blockDataMat`. -/
lemma blockDataMat_apply_of_ne (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {k k' : Fin N} (h : k ≠ k') (ℓ : Fin L) (z : Fin p ⊕ Fin q) :
    blockDataMat D (k, ℓ) (k', z) = 0 := by
  simp [h]

/-- Block-wise action of `blockDataMat D` on any matrix `C`: the `(k, ℓ), j` entry of
`blockDataMat D * C` equals `(D k * unstackBlocks C k) ℓ j`. -/
@[simp, grind =]
theorem blockDataMat_mul_apply {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) (k : Fin N) (ℓ : Fin L) (j : β) :
    (blockDataMat D * C) (k, ℓ) j = (D k * unstackBlocks C k) ℓ j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.mul_apply]
  · intro k' _ hk'
    simp [hk'.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Unstacking `blockDataMat D * C` at step `k` gives `D k * unstackBlocks C k`. -/
@[simp, grind =]
theorem unstackBlocks_blockDataMat_mul {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) (k : Fin N) :
    unstackBlocks (blockDataMat D * C) k = D k * unstackBlocks C k := by
  ext ℓ j
  exact blockDataMat_mul_apply D C k ℓ j

/-- Noiseless single-step consistency: if every trajectory `(x ℓ, u ℓ)` follows the LTV dynamics
`(A, B)`, then `D(k) C(k) = (X'(k))ᵀ` for every step `k`. -/
theorem stepDataMat_mul_paramBlock_eq_transpose_nextStateDataMat
    {A : Fin N → Matrix (Fin p) (Fin p) ℝ} {B : Fin N → Matrix (Fin p) (Fin q) ℝ}
    {x : Fin L → Fin (N + 1) → Fin p → ℝ} {u : Fin L → Fin N → Fin q → ℝ}
    (htraj : ∀ ℓ : Fin L, IsLTVTrajectory A B (x ℓ) (u ℓ)) (k : Fin N) :
    stepDataMat x u k * paramBlock A B k = (nextStateDataMat x k)ᵀ := by
  ext ℓ r
  have hℓ := congr_fun (htraj ℓ k) r
  rw [ltvStep_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct] at hℓ
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [stepDataMat_apply, jointSampleVec_inl, jointSampleVec_inr, paramBlock_apply_inl,
    paramBlock_apply_inr, transpose_apply, nextStateDataMat_apply, hℓ]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Noiseless full-horizon consistency: if every trajectory `(x ℓ, u ℓ)` follows the LTV dynamics
`(A, B)`, then `V * C = X'` where `V = blockDataMat (stepDataMat x u)`,
`C = stackBlocks (paramBlock A B)`, and `X' = stackedNextState (nextStateDataMat x)`. -/
theorem blockDataMat_mul_stackBlocks_paramBlock_eq_stackedNextState
    {A : Fin N → Matrix (Fin p) (Fin p) ℝ} {B : Fin N → Matrix (Fin p) (Fin q) ℝ}
    {x : Fin L → Fin (N + 1) → Fin p → ℝ} {u : Fin L → Fin N → Fin q → ℝ}
    (htraj : ∀ ℓ : Fin L, IsLTVTrajectory A B (x ℓ) (u ℓ)) :
    blockDataMat (stepDataMat x u) * stackBlocks (paramBlock A B) =
      stackedNextState (nextStateDataMat x) := by
  ext ⟨k, ℓ⟩ r
  rw [blockDataMat_mul_apply, unstackBlocks_stackBlocks,
    stepDataMat_mul_paramBlock_eq_transpose_nextStateDataMat htraj k,
    transpose_apply, stackedNextState_apply]

end DatasetAndStacking

/-! ### 3. Regularized Least Squares: Sum Form, Difference Matrix, and Compact Form -/

section RegularizedLeastSquares

variable {N L p q : ℕ}

/-- First-difference block bidiagonal matrix
`F : Matrix (Fin (N - 1) × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ` with `-I` on diagonal
block `(r, r)` and `+I` on superdiagonal block `(r, r + 1)`. -/
def diffMat (N p q : ℕ) :
    Matrix (Fin (N - 1) × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.of fun rz cz ↦
    if rz.2 = cz.2 then
      if cz.1.1 = rz.1.1 then -1
      else if cz.1.1 = rz.1.1 + 1 then 1
      else 0
    else 0

/-- Definitional unfolding of `diffMat`. -/
theorem diffMat_def (N p q : ℕ) :
    diffMat N p q = Matrix.of fun rz cz ↦
      if rz.2 = cz.2 then
        if cz.1.1 = rz.1.1 then -1
        else if cz.1.1 = rz.1.1 + 1 then 1
        else 0
      else 0 :=
  rfl

/-- Entrywise evaluation of `diffMat`. -/
@[simp, grind =]
lemma diffMat_apply (rz : Fin (N - 1) × (Fin p ⊕ Fin q)) (cz : Fin N × (Fin p ⊕ Fin q)) :
    diffMat N p q rz cz =
      if rz.2 = cz.2 then
        if cz.1.1 = rz.1.1 then -1
        else if cz.1.1 = rz.1.1 + 1 then 1
        else 0
      else 0 :=
  rfl

/-- Multiplying `diffMat N p q` by a stacked matrix `C` extracts the consecutive block difference
`C(r + 1) - C(r)` in block `r : Fin (N - 1)`. -/
@[simp, grind =]
theorem diffMat_mul_apply {β : Type*}
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ)
    (r : Fin (N - 1)) (z : Fin p ⊕ Fin q) (j : β) :
    (diffMat N p q * C) (r, z) j =
      C (⟨r.1 + 1, by omega⟩, z) j - C (⟨r.1, by omega⟩, z) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [diffMat_apply]
  have hsum : ∀ c : Fin N,
      (∑ z' : Fin p ⊕ Fin q,
        (if z = z' then
          if c.1 = r.1 then (-1 : ℝ) else if c.1 = r.1 + 1 then 1 else 0
        else 0) * C (c, z') j) =
      (if c.1 = r.1 then (-1 : ℝ) else if c.1 = r.1 + 1 then 1 else 0) * C (c, z) j := by
    intro c
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hz'
      simp [hz'.symm]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  simp_rw [hsum]
  let c₀ : Fin N := ⟨r.1, by omega⟩
  let c₁ : Fin N := ⟨r.1 + 1, by omega⟩
  have hc01 : c₀ ≠ c₁ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp [c₀, c₁] at hv
    omega
  rw [← Finset.sum_subset (s₁ := {c₀, c₁}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hc01]
    simp [c₀, c₁, sub_eq_add_neg, add_comm]
  · intro c _ hc
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hne0 : c.1 ≠ r.1 := fun h ↦ hc.1 (Fin.ext h)
    have hne1 : c.1 ≠ r.1 + 1 := fun h ↦ hc.2 (Fin.ext h)
    simp [hne0, hne1]

/-- Block-level formula for `diffMat N p q * C`: the `r`-th unstacked block equals
`unstackBlocks C ⟨r.1 + 1, _⟩ - unstackBlocks C ⟨r.1, _⟩`. -/
@[simp, grind =]
theorem unstackBlocks_diffMat_mul {β : Type*}
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) (r : Fin (N - 1)) :
    unstackBlocks (diffMat N p q * C) r =
      unstackBlocks C ⟨r.1 + 1, by omega⟩ - unstackBlocks C ⟨r.1, by omega⟩ := by
  ext z j
  simp

/-- Diagonal regularization weight matrix `Υ = \mathrm{diag}(λ_r I_{p+q})`. -/
def regWeightMat (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin (N - 1) × (Fin p ⊕ Fin q)) (Fin (N - 1) × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.diagonal fun rz ↦ lam rz.1

/-- Definitional unfolding of `regWeightMat`. -/
theorem regWeightMat_def (lam : Fin (N - 1) → ℝ) :
    regWeightMat (p := p) (q := q) lam = Matrix.diagonal fun rz ↦ lam rz.1 :=
  rfl

/-- Diagonal evaluation of `regWeightMat`. -/
@[simp, grind =]
lemma regWeightMat_apply_same (lam : Fin (N - 1) → ℝ)
    (rz : Fin (N - 1) × (Fin p ⊕ Fin q)) :
    regWeightMat lam rz rz = lam rz.1 := by
  simp [regWeightMat]

/-- Square-root regularization weight matrix `Υ^{1/2} = \mathrm{diag}(\sqrt{λ_r} I_{p+q})`. -/
def regWeightSqrtMat (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin (N - 1) × (Fin p ⊕ Fin q)) (Fin (N - 1) × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.diagonal fun rz ↦ Real.sqrt (lam rz.1)

/-- Definitional unfolding of `regWeightSqrtMat`. -/
theorem regWeightSqrtMat_def (lam : Fin (N - 1) → ℝ) :
    regWeightSqrtMat (p := p) (q := q) lam =
      Matrix.diagonal fun rz ↦ Real.sqrt (lam rz.1) :=
  rfl

/-- Diagonal evaluation of `regWeightSqrtMat`. -/
@[simp, grind =]
lemma regWeightSqrtMat_apply_same (lam : Fin (N - 1) → ℝ)
    (rz : Fin (N - 1) × (Fin p ⊕ Fin q)) :
    regWeightSqrtMat lam rz rz = Real.sqrt (lam rz.1) := by
  simp [regWeightSqrtMat]

/-- Action of `regWeightSqrtMat lam` on any compatible matrix `M`: scales block `r` by
`Real.sqrt (lam r)`. -/
@[simp, grind =]
theorem regWeightSqrtMat_mul_apply {β : Type*} (lam : Fin (N - 1) → ℝ)
    (M : Matrix (Fin (N - 1) × (Fin p ⊕ Fin q)) β ℝ)
    (r : Fin (N - 1)) (z : Fin p ⊕ Fin q) (j : β) :
    (regWeightSqrtMat (p := p) (q := q) lam * M) (r, z) j =
      Real.sqrt (lam r) * M (r, z) j := by
  simp [regWeightSqrtMat]

/-- Block-level action of `regWeightSqrtMat lam`: unstacking at `r` scales `unstackBlocks M r` by
`Real.sqrt (lam r)`. -/
@[simp, grind =]
theorem unstackBlocks_regWeightSqrtMat_mul {β : Type*} (lam : Fin (N - 1) → ℝ)
    (M : Matrix (Fin (N - 1) × (Fin p ⊕ Fin q)) β ℝ) (r : Fin (N - 1)) :
    unstackBlocks (regWeightSqrtMat (p := p) (q := q) lam * M) r =
      Real.sqrt (lam r) • unstackBlocks M r := by
  ext z j
  simp [smul_eq_mul]

/-- Symmetry of `regWeightMat`. -/
@[simp, grind =]
theorem transpose_regWeightMat (lam : Fin (N - 1) → ℝ) :
    (regWeightMat (p := p) (q := q) lam)ᵀ = regWeightMat lam := by
  simp [regWeightMat]

/-- Symmetry of `regWeightSqrtMat`. -/
@[simp, grind =]
theorem transpose_regWeightSqrtMat (lam : Fin (N - 1) → ℝ) :
    (regWeightSqrtMat (p := p) (q := q) lam)ᵀ = regWeightSqrtMat lam := by
  simp [regWeightSqrtMat]

/-- When all regularization weights `lam r` are nonnegative, `(Υ^{1/2})² = Υ`. -/
theorem regWeightSqrtMat_mul_self {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    regWeightSqrtMat (p := p) (q := q) lam * regWeightSqrtMat lam = regWeightMat lam := by
  rw [regWeightSqrtMat, regWeightMat, Matrix.diagonal_mul_diagonal]
  congr 1
  ext rz
  exact Real.mul_self_sqrt (hlam rz.1)

/-- Factorization `(Υ^{1/2} F)ᵀ (Υ^{1/2} F) = Fᵀ Υ F` for nonnegative regularization weights. -/
theorem transpose_regWeightSqrtMat_mul_diffMat_mul_self {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) :
    (regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q)ᵀ *
        (regWeightSqrtMat lam * diffMat N p q) =
      (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q := by
  rw [transpose_mul, transpose_regWeightSqrtMat, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diffMat N p q)ᵀ, regWeightSqrtMat_mul_self hlam]

/-- Regularized least-squares objective written in summation form:
`(1 / 2) ‖V C - X'‖_F^2 + (1 / 2) ∑_{r=0}^{N-2} ‖\sqrt{λ_r} (C(r + 1) - C(r))‖_F^2`. -/
def costWithSum (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖V * C - X'‖ ^ 2 +
    (1 / 2 : ℝ) * ∑ r : Fin (N - 1),
      ‖Real.sqrt (lam r) •
        (unstackBlocks C ⟨r.1 + 1, by omega⟩ - unstackBlocks C ⟨r.1, by omega⟩)‖ ^ 2

/-- Definitional unfolding of `costWithSum`. -/
theorem costWithSum_def (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costWithSum V X' lam C =
      (1 / 2 : ℝ) * ‖V * C - X'‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ r : Fin (N - 1),
          ‖Real.sqrt (lam r) •
            (unstackBlocks C ⟨r.1 + 1, by omega⟩ - unstackBlocks C ⟨r.1, by omega⟩)‖ ^ 2 :=
  rfl

/-- Regularized least-squares objective written in compact matrix form:
`(1 / 2) ‖V C - X'‖_F^2 + (1 / 2) ‖Υ^{1/2} F C‖_F^2`. -/
def costCompact (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖V * C - X'‖ ^ 2 +
    (1 / 2 : ℝ) * ‖regWeightSqrtMat lam * diffMat N p q * C‖ ^ 2

/-- Definitional unfolding of `costCompact`. -/
theorem costCompact_def (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costCompact V X' lam C =
      (1 / 2 : ℝ) * ‖V * C - X'‖ ^ 2 +
        (1 / 2 : ℝ) * ‖regWeightSqrtMat lam * diffMat N p q * C‖ ^ 2 :=
  rfl

/-- Exact unconditional equality between the summation-form RLS objective `costWithSum` and the
compact matrix-form objective `costCompact`. -/
theorem costWithSum_eq_costCompact
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costWithSum V X' lam C = costCompact V X' lam C := by
  rw [costWithSum_def, costCompact_def, Matrix.mul_assoc,
    frobenius_norm_sq_eq_sum_unstackBlocks (regWeightSqrtMat lam * (diffMat N p q * C))]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [unstackBlocks_regWeightSqrtMat_mul, unstackBlocks_diffMat_mul]

end RegularizedLeastSquares

/-! ### 4. System Matrix, Gradient, Fréchet Derivative, Convexity, and Normal Equations -/

section NormalEquationsAndOptimality

variable {N L p q : ℕ}

/-- General normal-equation matrix `Vᵀ V + Fᵀ Υ F ∈ ℝ^{N(p + q) × N(p + q)}`. -/
def normalMat (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  Vᵀ * V + (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q

/-- Definitional unfolding of `normalMat`. -/
theorem normalMat_def (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    normalMat V lam = Vᵀ * V + (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q :=
  rfl

/-- LTV regularized least-squares system matrix `\mathcal{A} = Vᵀ V + Fᵀ Υ F` specialized to
`V = blockDataMat D`. -/
def systemMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  (blockDataMat D)ᵀ * blockDataMat D + (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q

/-- Definitional unfolding of `systemMat`. -/
theorem systemMat_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    systemMat D lam =
      (blockDataMat D)ᵀ * blockDataMat D + (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q :=
  rfl

/-- Agreement between `systemMat D lam` and `normalMat (blockDataMat D) lam`. -/
@[simp, grind =]
theorem systemMat_eq_normalMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    systemMat D lam = normalMat (blockDataMat D) lam :=
  rfl

/-- Symmetry of `normalMat V lam`. -/
theorem isSymm_normalMat (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    (normalMat V lam).IsSymm := by
  rw [Matrix.IsSymm, normalMat_def, transpose_add, transpose_mul, transpose_transpose,
    transpose_mul, transpose_mul, transpose_transpose, transpose_regWeightMat, Matrix.mul_assoc]

/-- Hermitian property of the real matrix `normalMat V lam`. -/
theorem isHermitian_normalMat (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    (normalMat V lam).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalMat V lam)

/-- Positive semidefiniteness of `normalMat V lam` when `∀ r, 0 ≤ lam r`. -/
theorem posSemidef_normalMat (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    (normalMat V lam).PosSemidef := by
  rw [normalMat_def, ← transpose_regWeightSqrtMat_mul_diffMat_mul_self hlam]
  have h1 : (Vᴴ * V).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have h2 :
      ((regWeightSqrtMat lam * diffMat N p q)ᴴ *
        (regWeightSqrtMat lam * diffMat N p q)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (regWeightSqrtMat lam * diffMat N p q)
  simp only [conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact h1.add h2

/-- Positive semidefiniteness of `systemMat D lam` when `∀ r, 0 ≤ lam r`. -/
theorem posSemidef_systemMat (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    (systemMat D lam).PosSemidef :=
  posSemidef_normalMat (blockDataMat D) hlam

/-- Single-step normal-equation right-hand side `Θ_k = D(k)ᵀ (X'(k))ᵀ ∈ ℝ^{(p + q) × p}`. -/
def stepRHS (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  (D k)ᵀ * (Xnext k)ᵀ

/-- Definitional unfolding of `stepRHS`. -/
theorem stepRHS_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (k : Fin N) :
    stepRHS D Xnext k = (D k)ᵀ * (Xnext k)ᵀ :=
  rfl

/-- Vertically stacked normal-equation right-hand side `Θ = [Θ_k]_{k=0}^{N-1} ∈ ℝ^{N(p + q) × p}`.
-/
def stackedRHS (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
  stackBlocks (stepRHS D Xnext)

/-- Definitional unfolding of `stackedRHS`. -/
theorem stackedRHS_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) :
    stackedRHS D Xnext = stackBlocks (stepRHS D Xnext) :=
  rfl

/-- Unstacking `stackedRHS D Xnext` at `k` recovers `stepRHS D Xnext k`. -/
@[simp, grind =]
lemma unstackBlocks_stackedRHS (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (k : Fin N) :
    unstackBlocks (stackedRHS D Xnext) k = stepRHS D Xnext k :=
  rfl

/-- Identity `Vᵀ X' = Θ` for `V = blockDataMat D` and `X' = stackedNextState Xnext`. -/
theorem transpose_blockDataMat_mul_stackedNextState
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) :
    (blockDataMat D)ᵀ * stackedNextState Xnext = stackedRHS D Xnext := by
  ext ⟨k, z⟩ r
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [stackedRHS, stepRHS, Matrix.mul_apply]
  · intro k' _ hk'
    simp [hk']
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Matrix gradient `∇f(C) = Vᵀ (V C - X') + Fᵀ Υ F C` of the regularized least-squares cost. -/
def costGrad (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
  Vᵀ * (V * C - X') + (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C

/-- Definitional unfolding of `costGrad`. -/
theorem costGrad_def (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costGrad V X' lam C =
      Vᵀ * (V * C - X') + (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C :=
  rfl

/-- Algebraic rearrangement `costGrad V X' lam C = normalMat V lam * C - Vᵀ * X'`. -/
theorem costGrad_eq_normalMat_mul_sub
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costGrad V X' lam C = normalMat V lam * C - Vᵀ * X' := by
  rw [costGrad_def, normalMat_def, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc Vᵀ V C,
    sub_add_eq_add_sub]

private lemma frobenius_real_inner_eq_trace_transpose_mul {α β : Type*}
    [Fintype α] [Fintype β] (A B : Matrix α β ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_inner_mul_left_adjoint {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    ⟪X, M * Y⟫_ℝ = ⟪Mᵀ * X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_trace_transpose_mul, frobenius_real_inner_eq_trace_transpose_mul,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma frobenius_norm_sq_add {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * ⟪A, B⟫_ℝ + ‖B‖ ^ 2 := by
  rw [sq, norm_add_mul_self_real, ← sq, ← sq]

/-- Columnwise quadratic-form decomposition of `(Δᵀ * M * Δ).trace` for any square matrix `M`. -/
theorem trace_transpose_mul_mul_eq_sum_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α α ℝ) (Δ : Matrix α β ℝ) :
    (Δᵀ * M * Δ).trace =
      ∑ j : β, dotProduct (fun i ↦ Δ i j) (M *ᵥ fun i ↦ Δ i j) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Columnwise quadratic-form decomposition of `(Δᵀ * normalMat V lam * Δ).trace`. -/
theorem trace_transpose_mul_normalMat_mul_eq_sum_dotProduct
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ) (lam : Fin (N - 1) → ℝ)
    (Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    (Δᵀ * normalMat V lam * Δ).trace =
      ∑ j : Fin p, dotProduct (fun i ↦ Δ i j) (normalMat V lam *ᵥ fun i ↦ Δ i j) :=
  trace_transpose_mul_mul_eq_sum_dotProduct (normalMat V lam) Δ

private lemma trace_transpose_mul_normalMat_mul_eq_sum_norm_sq
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    (Δᵀ * normalMat V lam * Δ).trace =
      ‖V * Δ‖ ^ 2 + ‖regWeightSqrtMat lam * diffMat N p q * Δ‖ ^ 2 := by
  let W := regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q
  have hnorm1 : ‖V * Δ‖ ^ 2 = (Δᵀ * (Vᵀ * V) * Δ).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_trace_transpose_mul,
      transpose_mul]
    simp only [Matrix.mul_assoc]
  have hnorm2 : ‖regWeightSqrtMat lam * diffMat N p q * Δ‖ ^ 2 = (Δᵀ * (Wᵀ * W) * Δ).trace := by
    change ‖W * Δ‖ ^ 2 = (Δᵀ * (Wᵀ * W) * Δ).trace
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_trace_transpose_mul,
      transpose_mul]
    simp only [Matrix.mul_assoc]
  have hWW : Wᵀ * W = (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q :=
    transpose_regWeightSqrtMat_mul_diffMat_mul_self hlam
  rw [hnorm1, hnorm2, hWW, normalMat_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

/-- Exact second-order quadratic Taylor expansion of `costWithSum` around any matrix `C` when
`∀ r, 0 ≤ lam r`. -/
theorem costWithSum_add (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costWithSum V X' lam (C + Δ) =
      costWithSum V X' lam C + ⟪costGrad V X' lam C, Δ⟫_ℝ +
        (1 / 2 : ℝ) * (Δᵀ * normalMat V lam * Δ).trace := by
  let W := regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q
  rw [costWithSum_eq_costCompact, costWithSum_eq_costCompact, costCompact_def, costCompact_def]
  have h1 : V * (C + Δ) - X' = (V * C - X') + V * Δ := by
    rw [Matrix.mul_add, sub_add_eq_add_sub]
  have h2 : W * (C + Δ) = W * C + W * Δ := Matrix.mul_add W C Δ
  change (1 / 2 : ℝ) * ‖V * (C + Δ) - X'‖ ^ 2 + (1 / 2 : ℝ) * ‖W * (C + Δ)‖ ^ 2 =
    ((1 / 2 : ℝ) * ‖V * C - X'‖ ^ 2 + (1 / 2 : ℝ) * ‖W * C‖ ^ 2) +
      ⟪costGrad V X' lam C, Δ⟫_ℝ + (1 / 2 : ℝ) * (Δᵀ * normalMat V lam * Δ).trace
  rw [h1, h2, frobenius_norm_sq_add, frobenius_norm_sq_add]
  have hin1 : ⟪V * C - X', V * Δ⟫_ℝ = ⟪Vᵀ * (V * C - X'), Δ⟫_ℝ :=
    frobenius_inner_mul_left_adjoint V (V * C - X') Δ
  have hin2 : ⟪W * C, W * Δ⟫_ℝ =
      ⟪(diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q * C, Δ⟫_ℝ := by
    rw [frobenius_inner_mul_left_adjoint W (W * C) Δ, ← Matrix.mul_assoc,
      transpose_regWeightSqrtMat_mul_diffMat_mul_self hlam]
  have hgrad : ⟪costGrad V X' lam C, Δ⟫_ℝ =
      ⟪V * C - X', V * Δ⟫_ℝ + ⟪W * C, W * Δ⟫_ℝ := by
    rw [costGrad_def, inner_add_left, hin1, hin2]
  rw [hgrad, trace_transpose_mul_normalMat_mul_eq_sum_norm_sq V hlam Δ]
  change (1 / 2 : ℝ) * (‖V * C - X'‖ ^ 2 + 2 * ⟪V * C - X', V * Δ⟫_ℝ + ‖V * Δ‖ ^ 2) +
      (1 / 2 : ℝ) * (‖W * C‖ ^ 2 + 2 * ⟪W * C, W * Δ⟫_ℝ + ‖W * Δ‖ ^ 2) =
    (1 / 2 : ℝ) * ‖V * C - X'‖ ^ 2 + (1 / 2 : ℝ) * ‖W * C‖ ^ 2 +
      (⟪V * C - X', V * Δ⟫_ℝ + ⟪W * C, W * Δ⟫_ℝ) +
      (1 / 2 : ℝ) * (‖V * Δ‖ ^ 2 + ‖W * Δ‖ ^ 2)
  ring

private lemma frobenius_inner_smul_right_real {α β : Type*} [Fintype α] [Fintype β]
    (r : ℝ) (A B : Matrix α β ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Continuous linear functional `Δ ↦ ⟪G, Δ⟫_ℝ` on real matrices equipped with the Frobenius norm.
-/
def frobeniusInnerCLM {α β : Type*} [Fintype α] [Fintype β]
    (G : Matrix α β ℝ) : Matrix α β ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
      map_add' := fun A B ↦ inner_add_right G A B
      map_smul' := fun r A ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        exact frobenius_inner_smul_right_real r G A }
    ‖G‖
    fun Δ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm G Δ

/-- Evaluation of `frobeniusInnerCLM G` at `Δ`. -/
@[simp, grind =]
lemma frobeniusInnerCLM_apply {α β : Type*} [Fintype α] [Fintype β]
    (G Δ : Matrix α β ℝ) :
    frobeniusInnerCLM G Δ = ⟪G, Δ⟫_ℝ :=
  rfl

/-- Exact Fréchet derivative of `costWithSum V X' lam` at `C` under the Frobenius norm and inner
product: when `∀ r, 0 ≤ lam r`, the derivative is `frobeniusInnerCLM (costGrad V X' lam C)` sending
`Δ ↦ ⟪costGrad V X' lam C, Δ⟫_ℝ`. -/
theorem hasFDerivAt_costWithSum
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    HasFDerivAt (costWithSum V X' lam) (frobeniusInnerCLM (costGrad V X' lam C)) C := by
  let W := regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q
  have hiso :
      (fun M ↦ costWithSum V X' lam M - costWithSum V X' lam C -
          frobeniusInnerCLM (costGrad V X' lam C) (M - C)) =o[nhds C]
        (fun M ↦ M - C) := by
    have hquad : ∀ M : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
        costWithSum V X' lam M - costWithSum V X' lam C -
          frobeniusInnerCLM (costGrad V X' lam C) (M - C) =
        (1 / 2 : ℝ) * (‖V * (M - C)‖ ^ 2 + ‖W * (M - C)‖ ^ 2) := by
      intro M
      have hexp := costWithSum_add V X' hlam C (M - C)
      rw [add_sub_cancel] at hexp
      rw [hexp, frobeniusInnerCLM_apply,
        trace_transpose_mul_normalMat_mul_eq_sum_norm_sq V hlam (M - C)]
      change costWithSum V X' lam C + ⟪costGrad V X' lam C, M - C⟫_ℝ +
          (1 / 2 : ℝ) * (‖V * (M - C)‖ ^ 2 + ‖W * (M - C)‖ ^ 2) -
          costWithSum V X' lam C - ⟪costGrad V X' lam C, M - C⟫_ℝ =
        (1 / 2 : ℝ) * (‖V * (M - C)‖ ^ 2 + ‖W * (M - C)‖ ^ 2)
      ring
    simp_rw [hquad]
    have hBigO :
        (fun M : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ ↦
          (1 / 2 : ℝ) * (‖V * (M - C)‖ ^ 2 + ‖W * (M - C)‖ ^ 2)) =O[nhds C]
          (fun M ↦ ‖M - C‖ ^ 2) := by
      refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * (‖V‖ ^ 2 + ‖W‖ ^ 2)) ?_
      refine Filter.Eventually.of_forall fun M ↦ ?_
      have hVM : ‖V * (M - C)‖ ^ 2 ≤ ‖V‖ ^ 2 * ‖M - C‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul V (M - C)) 2
      have hWM : ‖W * (M - C)‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖M - C‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul W (M - C)) 2
      have hnonneg1 : 0 ≤ (1 / 2 : ℝ) * (‖V * (M - C)‖ ^ 2 + ‖W * (M - C)‖ ^ 2) := by positivity
      have hnonneg2 : 0 ≤ ‖M - C‖ ^ 2 := sq_nonneg ‖M - C‖
      rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2]
      nlinarith
    have hLittleO :
        (fun M ↦ ‖M - C‖ ^ 2) =o[nhds C] (fun M ↦ M - C) :=
      Asymptotics.isLittleO_pow_sub_sub C (by norm_num : 1 < 2)
    exact hBigO.trans_isLittleO hLittleO
  exact HasFDerivAt.of_isLittleO hiso

/-- Evaluation of `fderiv ℝ (costWithSum V X' lam) C` on a perturbation `Δ`. -/
theorem fderiv_costWithSum_apply
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    fderiv ℝ (costWithSum V X' lam) C Δ = ⟪costGrad V X' lam C, Δ⟫_ℝ := by
  rw [(hasFDerivAt_costWithSum V X' hlam C).fderiv, frobeniusInnerCLM_apply]

/-- Stationary-point characterization: for nonnegative regularization weights, the Fréchet
derivative `fderiv ℝ (costWithSum V X' lam) C` vanishes if and only if `costGrad V X' lam C = 0`. -/
theorem fderiv_costWithSum_eq_zero_iff_costGrad_eq_zero
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    fderiv ℝ (costWithSum V X' lam) C = 0 ↔ costGrad V X' lam C = 0 := by
  rw [(hasFDerivAt_costWithSum V X' hlam C).fderiv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hself : frobeniusInnerCLM (costGrad V X' lam C) (costGrad V X' lam C) = 0 := by
      rw [h, zero_apply]
    rw [frobeniusInnerCLM_apply] at hself
    exact inner_self_eq_zero.mp hself
  · ext Δ
    simp [h]

private lemma half_norm_sq_combo {α β : Type*} [Fintype α] [Fintype β]
    (X Y : Matrix α β ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (1 / 2 : ℝ) * ‖a • X + b • Y‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖X‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖Y‖ ^ 2) := by
  have hb' : b = 1 - a := by linarith
  have hin : ⟪a • X, b • Y⟫_ℝ = a * (b * ⟪X, Y⟫_ℝ) := by
    rw [Matrix.frobenius_inner_smul_left, conj_trivial, frobenius_inner_smul_right_real]
  have hexp1 : ‖a • X + b • Y‖ ^ 2 =
      a ^ 2 * ‖X‖ ^ 2 + 2 * a * b * ⟪X, Y⟫_ℝ + b ^ 2 * ‖Y‖ ^ 2 := by
    rw [sq, norm_add_mul_self_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, hin, ← sq, ← sq]
    ring
  have hexp2 : ‖X - Y‖ ^ 2 = ‖X‖ ^ 2 - 2 * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 := by
    rw [sq, norm_sub_mul_self_real, ← sq, ← sq]
  have hdiff :
      a * ((1 / 2 : ℝ) * ‖X‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖Y‖ ^ 2) -
        (1 / 2 : ℝ) * ‖a • X + b • Y‖ ^ 2 =
      (1 / 2 : ℝ) * (a * b * ‖X - Y‖ ^ 2) := by
    rw [hexp1, hexp2, hb']
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (a * b * ‖X - Y‖ ^ 2) := by positivity
  linarith

/-- Unconditional convexity of `costWithSum V X' lam` on `Set.univ` (in fact for arbitrary real
weights `lam`, since the regularizer is a sum of squared Frobenius norms). -/
theorem convexOn_costWithSum
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ) :
    ConvexOn ℝ Set.univ (costWithSum V X' lam) := by
  refine ⟨convex_univ, fun C₁ _ C₂ _ a b ha hb hab ↦ ?_⟩
  let W := regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q
  rw [costWithSum_eq_costCompact, costWithSum_eq_costCompact, costWithSum_eq_costCompact,
    costCompact_def, costCompact_def, costCompact_def]
  simp only [smul_eq_mul]
  have haff : V * (a • C₁ + b • C₂) - X' = a • (V * C₁ - X') + b • (V * C₂ - X') := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.sub_apply]
    simp only [smul_eq_mul]
    linear_combination X' i j * hab
  have hlin : W * (a • C₁ + b • C₂) = a • (W * C₁) + b • (W * C₂) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have h1 := half_norm_sq_combo (V * C₁ - X') (V * C₂ - X') ha hb hab
  have h2 := half_norm_sq_combo (W * C₁) (W * C₂) ha hb hab
  change (1 / 2 : ℝ) * ‖V * (a • C₁ + b • C₂) - X'‖ ^ 2 +
      (1 / 2 : ℝ) * ‖W * (a • C₁ + b • C₂)‖ ^ 2 ≤
    a * ((1 / 2 : ℝ) * ‖V * C₁ - X'‖ ^ 2 + (1 / 2 : ℝ) * ‖W * C₁‖ ^ 2) +
      b * ((1 / 2 : ℝ) * ‖V * C₂ - X'‖ ^ 2 + (1 / 2 : ℝ) * ‖W * C₂‖ ^ 2)
  rw [haff, hlin]
  linarith

/-- Global-minimizer characterization via the gradient: when `∀ r, 0 ≤ lam r`, a parameter matrix
`C` globally minimizes `costWithSum V X' lam` on `Set.univ` if and only if
`costGrad V X' lam C = 0`. -/
theorem isMinOn_costWithSum_univ_iff_costGrad_eq_zero
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum V X' lam) Set.univ C ↔ costGrad V X' lam C = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hgrad M _ ↦ ?_⟩
  · have hloc : IsLocalMin (costWithSum V X' lam) C := hmin.isLocalMin Filter.univ_mem
    exact (fderiv_costWithSum_eq_zero_iff_costGrad_eq_zero V X' hlam C).mp
      (@IsLocalMin.fderiv_eq_zero _ Matrix.frobeniusNormedAddCommGroup
        Matrix.frobeniusNormedSpace _ _ hloc)
  · change costWithSum V X' lam C ≤ costWithSum V X' lam M
    have hexp := costWithSum_add V X' hlam C (M - C)
    rw [add_sub_cancel, hgrad, inner_zero_left, add_zero] at hexp
    have htr : 0 ≤ ((M - C)ᵀ * normalMat V lam * (M - C)).trace := by
      rw [trace_transpose_mul_normalMat_mul_eq_sum_norm_sq V hlam (M - C)]
      positivity
    linarith

/-- Global-minimizer characterization via the normal equations: when `∀ r, 0 ≤ lam r`, `C` globally
minimizes `costWithSum V X' lam` on `Set.univ` if and only if `normalMat V lam * C = Vᵀ * X'`. -/
theorem isMinOn_costWithSum_univ_iff_normalMat_mul_eq
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum V X' lam) Set.univ C ↔ normalMat V lam * C = Vᵀ * X' := by
  rw [isMinOn_costWithSum_univ_iff_costGrad_eq_zero V X' hlam C,
    costGrad_eq_normalMat_mul_sub, sub_eq_zero]

/-- Closed-form inversion of the normal equations when `IsUnit (normalMat V lam)`. -/
theorem normalMat_mul_eq_iff_eq_inv_mul
    {V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ}
    {X' : Matrix (Fin N × Fin L) (Fin p) ℝ} {lam : Fin (N - 1) → ℝ}
    (hunit : IsUnit (normalMat V lam))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    normalMat V lam * C = Vᵀ * X' ↔ C = (normalMat V lam)⁻¹ * (Vᵀ * X') := by
  have hdet : IsUnit (normalMat V lam).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  · rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Explicit characterization of the unique global minimizer when `IsUnit (normalMat V lam)`. -/
theorem isMinOn_costWithSum_univ_iff_eq_inv_mul
    {V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ}
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (hunit : IsUnit (normalMat V lam))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum V X' lam) Set.univ C ↔
      C = (normalMat V lam)⁻¹ * (Vᵀ * X') := by
  rw [isMinOn_costWithSum_univ_iff_normalMat_mul_eq V X' hlam,
    normalMat_mul_eq_iff_eq_inv_mul hunit]

/-- Unique closed-form global minimizer `(normalMat V lam)⁻¹ * (Vᵀ * X')` of `costWithSum V X' lam`
when `∀ r, 0 ≤ lam r` and `IsUnit (normalMat V lam)`. -/
theorem existsUnique_isMinOn_costWithSum_univ_of_isUnit
    {V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ}
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (hunit : IsUnit (normalMat V lam)) :
    ∃! C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
      IsMinOn (costWithSum V X' lam) Set.univ C := by
  refine ⟨(normalMat V lam)⁻¹ * (Vᵀ * X'), ?_, fun C hC ↦ ?_⟩
  · exact (isMinOn_costWithSum_univ_iff_eq_inv_mul X' hlam hunit _).mpr rfl
  · exact (isMinOn_costWithSum_univ_iff_eq_inv_mul X' hlam hunit C).mp hC

end NormalEquationsAndOptimality

/-! ### 5. Positive-Semidefinite Matrix Lemmas -/

section PSDLemmas

/-- Null-quadratic characterization for real positive-semidefinite matrices: for `B.PosSemidef`,
`x ⬝ᵥ B *ᵥ x = 0` holds if and only if `B *ᵥ x = 0`. -/
theorem dotProduct_mulVec_eq_zero_iff_mulVec_eq_zero {m : Type*} [Fintype m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) {x : m → ℝ} :
    dotProduct x (B *ᵥ x) = 0 ↔ B *ᵥ x = 0 := by
  simpa using hB.dotProduct_mulVec_zero_iff (x := x)

/-- Strict positivity of the quadratic form of a positive-semidefinite matrix on nonzero vectors in
its range: if `B.PosSemidef`, `x ≠ 0`, and `x ∈ Set.range B.mulVec`, then `0 < x ⬝ᵥ B *ᵥ x`. -/
theorem dotProduct_mulVec_pos_of_posSemidef_of_mem_range {m : Type*} [Fintype m]
    {B : Matrix m m ℝ} {x : m → ℝ} (hB : B.PosSemidef) (hx0 : x ≠ 0)
    (hx : x ∈ Set.range B.mulVec) :
    0 < dotProduct x (B *ᵥ x) := by
  have hnonneg : 0 ≤ dotProduct x (B *ᵥ x) := by
    simpa using hB.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx0 ?_
  have hBx : B *ᵥ x = 0 :=
    (dotProduct_mulVec_eq_zero_iff_mulVec_eq_zero hB).mp hzero.symm
  obtain ⟨y, rfl⟩ := hx
  have hsymm : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have hdot0 : dotProduct (B *ᵥ y) (B *ᵥ y) = 0 := by
    calc
      dotProduct (B *ᵥ y) (B *ᵥ y)
        = (y ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ y) := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ y)) := (Matrix.dotProduct_mulVec y Bᵀ (B *ᵥ y)).symm
      _ = y ⬝ᵥ (B *ᵥ (B *ᵥ y)) := by rw [hsymm]
      _ = y ⬝ᵥ 0 := by rw [hBx]
      _ = 0 := dotProduct_zero y
  exact dotProduct_self_eq_zero.mp hdot0

/-- Unconditional sufficiency for positive definiteness of a sum of two positive-semidefinite
matrices: if `A.PosSemidef`, `B.PosSemidef`, and `0 < v ⬝ᵥ A *ᵥ v` for every nonzero vector `v` in
`Ker(B)`, then `(A + B).PosDef`. -/
theorem posDef_add_of_posSemidef_of_pos_on_ker {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : m → ℝ, B *ᵥ v = 0 → v ≠ 0 → 0 < dotProduct v (A *ᵥ v)) :
    (A + B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.add hB).isHermitian fun v hv ↦ ?_
  simp only [star_trivial, add_mulVec, dotProduct_add]
  have hAv : 0 ≤ dotProduct v (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_nonneg v
  have hBv : 0 ≤ dotProduct v (B *ᵥ v) := by simpa using hB.dotProduct_mulVec_nonneg v
  by_cases hBz : B *ᵥ v = 0
  · exact add_pos_of_pos_of_nonneg (hker v hBz hv) hBv
  · have hBv_pos : 0 < dotProduct v (B *ᵥ v) :=
      lt_of_le_of_ne hBv fun h0 ↦
        hBz ((dotProduct_mulVec_eq_zero_iff_mulVec_eq_zero hB).mp h0.symm)
    exact add_pos_of_nonneg_of_pos hAv hBv_pos

/-- Necessary and sufficient kernel positivity criterion for `(A + B).PosDef` under ambient
positive semidefiniteness `A.PosSemidef` and `B.PosSemidef`. -/
theorem pos_on_ker_iff_posDef_add {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∀ v : m → ℝ, B *ᵥ v = 0 → v ≠ 0 → 0 < dotProduct v (A *ᵥ v)) ↔ (A + B).PosDef := by
  refine ⟨posDef_add_of_posSemidef_of_pos_on_ker hA hB, fun hAB v hBv hv ↦ ?_⟩
  have hpos : 0 < dotProduct v ((A + B) *ᵥ v) := by
    simpa using hAB.dotProduct_mulVec_pos hv
  simpa [add_mulVec, dotProduct_add, hBv] using hpos

/-- Explicit symmetric `2 × 2` counterexample showing that `(A + B).PosDef` alone does not imply
`A.PosSemidef ∧ B.PosSemidef`: taking `A = (2 : ℝ) • 1` and `B = -(1 : Matrix (Fin 2) (Fin 2) ℝ)`
gives `A.IsSymm`, `B.IsSymm`, and `(A + B).PosDef`, while `B` is negative definite and hence not
positive semidefinite. -/
theorem lemma_a_add_b_literal_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    A.IsSymm ∧ B.IsSymm ∧ (A + B).PosDef ∧ ¬ (A.PosSemidef ∧ B.PosSemidef) := by
  dsimp only
  have hAsymm : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, transpose_one]
  have hBsymm : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, transpose_neg, transpose_one]
  have hsum : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + -(1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> norm_num
  have hposDef :
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + -(1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [hsum]
    exact Matrix.PosDef.one
  have hnotB : ¬ (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    intro hB
    have hd : (0 : ℝ) ≤ (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := hB.diag_nonneg
    have hval : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = -1 := by simp
    linarith
  exact ⟨hAsymm, hBsymm, hposDef, fun h ↦ hnotB h.2⟩

end PSDLemmas

end Papers.arxiv_2112_04355
