module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Felix Krahmer, Max
   Pfeffer, André Uschmajew, "Riemannian thresholding methods for row-sparse and low-rank matrix
   recovery", arXiv:2103.02356, https://arxiv.org/abs/2103.02356. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2103_02356.QuasiOptimalProj

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cost Function, Gradient, Adjoint, and IHT Algorithms (`arXiv:2103.02356v2`)

Formalizes the least-squares objective, Frobenius adjoint and Fréchet gradient, and Algorithms 1
and 2 (with constant and Armijo backtracking step sizes) of Eisenmann, Krahmer, Pfeffer, and
Uschmajew, *Riemannian thresholding methods for row-sparse and low-rank matrix recovery*
(`arXiv:2103.02356v2`).

## Main declarations

- `frobeniusEquiv`, `costFunc`, `measAdjoint`, `gradCostFunc`, `hasFDerivAt_costFunc`,
  `subAdjointCompCLM`, `subAdjointCompOpNorm`.
- `optimalUnprojectedStepSize`, `armijoBacktrackingCond`, `ihtStep`, `ihtSeq`,
  `ihtArmijoStepSize`, `ihtArmijoStep`, `ihtArmijoSeq`.
- `riemIhtStep`, `riemIht_retraction_rank_bound`, `riemIhtArmijoCond`, `riemIhtArmijoStepSize`,
  `riemIhtInit`, `riemIhtSeq`, `riemIhtArmijoSeq`.

## Source correspondence (`main.tex`, `arXiv:2103.02356v2`)

- Cost function & Algorithm 1 (`\label{eq: cost function IHT}`, `\label{alg: IHT quasi}`,
  lines 189–205, 306–334): `costFunc`, `measAdjoint`, `gradCostFunc`, `hasFDerivAt_costFunc`,
  `ihtStep`, `ihtSeq`, `optimalUnprojectedStepSize`, `armijoBacktrackingCond`, `ihtArmijoStep`,
  `ihtArmijoSeq`.
- Algorithm 2 & Remark 3.2 (`\label{alg: semi-riem IHT}`, `\label{eq: tangent space projector}`,
  `\label{eq:riemarm}`, `\label{rem:order}`, lines 417–466): `riemIhtStep`,
  `riemIhtArmijoCond`, `riemIhtArmijoStepSize`, `riemIhtInit`, `riemIhtSeq`,
  `riemIhtArmijoSeq`, `riemIht_retraction_rank_bound`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2103_02356

/-! ### 1. Cost Function, Gradient, Adjoint, and IHT Algorithms -/
section Algorithms

/-- Linear isometry equivalence `Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n)` for Frobenius
norms and inner products. -/
def frobeniusEquiv (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun X := WithLp.toLp 2 (Function.uncurry X)
  invFun v := Matrix.of (Function.curry v.ofLp)
  left_inv X := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' X Y := by ext ⟨i, j⟩; rfl
  map_smul' c X := by ext ⟨i, j⟩; rfl
  norm_map' X := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Function.uncurry]

@[simp, grind =]
theorem frobeniusEquiv_apply {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (i : m) (j : n) : frobeniusEquiv m n X (i, j) = X i j := rfl

@[simp, grind =]
theorem frobeniusEquiv_symm_apply {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace ℝ (m × n)) (i : m) (j : n) :
    (frobeniusEquiv m n).symm v i j = v (i, j) := rfl

theorem inner_frobeniusEquiv {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    ⟪frobeniusEquiv m n X, frobeniusEquiv m n Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Least-squares cost function `f(X) = (1 / 2) * ‖A X - y‖^2`. -/
def costFunc {m n p : Type*} [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖A X - y‖ ^ 2

theorem costFunc_def {m n p : Type*} [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    costFunc A y X = (1 / 2 : ℝ) * ‖A X - y‖ ^ 2 := rfl

/-- Frobenius adjoint `A^* : EuclideanSpace ℝ p →ₗ[ℝ] Matrix m n ℝ` of `A`. -/
def measAdjoint {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) : EuclideanSpace ℝ p →ₗ[ℝ] Matrix m n ℝ :=
  (frobeniusEquiv m n).symm.toLinearMap.comp
    (LinearMap.adjoint (A.comp (frobeniusEquiv m n).symm.toLinearMap))

theorem inner_measAdjoint_left {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (z : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    ⟪measAdjoint A z, X⟫_ℝ = ⟪z, A X⟫_ℝ := by
  rw [measAdjoint, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ← inner_frobeniusEquiv,
    LinearIsometryEquiv.apply_symm_apply, LinearMap.adjoint_inner_left]
  simp

theorem inner_measAdjoint_right {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (X : Matrix m n ℝ) (z : EuclideanSpace ℝ p) :
    ⟪X, measAdjoint A z⟫_ℝ = ⟪A X, z⟫_ℝ := by
  rw [real_inner_comm, inner_measAdjoint_left, real_inner_comm]

theorem measAdjoint_comp_self_symmetric {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (X Y : Matrix m n ℝ) :
    ⟪X, measAdjoint A (A Y)⟫_ℝ = ⟪measAdjoint A (A X), Y⟫_ℝ := by
  rw [inner_measAdjoint_right, inner_measAdjoint_left]

/-- Frobenius gradient `∇f(X) = A^*(A X - y)`. -/
def gradCostFunc {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    Matrix m n ℝ :=
  measAdjoint A (A X - y)

theorem gradCostFunc_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    gradCostFunc A y X = measAdjoint A (A X - y) := rfl

theorem inner_gradCostFunc {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X H : Matrix m n ℝ) :
    ⟪gradCostFunc A y X, H⟫_ℝ = ⟪A X - y, A H⟫_ℝ :=
  inner_measAdjoint_left A (A X - y) H

theorem gradCostFunc_eq_sub_of_measurement {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (Xstar X : Matrix m n ℝ) :
    gradCostFunc A (A Xstar) X = measAdjoint A (A (X - Xstar)) := by
  rw [gradCostFunc_def, A.map_sub]

/-- Continuous linear map `H ↦ ⟪G, H⟫_F` on `Matrix m n ℝ` (under Frobenius norm). -/
def frobeniusInnerCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusInnerProductSpace
  (LinearMap.mk₂ ℝ (fun A B ↦ ⟪A, B⟫_ℝ) (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun c _ _ ↦ Matrix.frobenius_inner_smul_left c _ _) (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun c A B ↦ by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    G).toContinuousLinearMap

@[simp, grind =]
theorem frobeniusInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n] (G H : Matrix m n ℝ) :
    frobeniusInnerCLM G H = ⟪G, H⟫_ℝ := rfl

/-- Fréchet differentiability of `costFunc A y` with derivative `H ↦ ⟪gradCostFunc A y X, H⟫_F`. -/
theorem hasFDerivAt_costFunc {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    HasFDerivAt (costFunc A y) (frobeniusInnerCLM (gradCostFunc A y X)) X := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusInnerProductSpace
  let L : Matrix m n ℝ →L[ℝ] EuclideanSpace ℝ p :=
    (A.comp (frobeniusEquiv m n).symm.toLinearMap).toContinuousLinearMap.comp
      (frobeniusEquiv m n).toContinuousLinearMap
  have hLA (Z : Matrix m n ℝ) : L Z = A Z := by
    simp [L, LinearMap.coe_toContinuousLinearMap']
  have hlin : HasFDerivAt (fun Z : Matrix m n ℝ ↦ L Z - y) L X :=
    (L.hasFDerivAt (x := X)).sub_const y
  have hsq : HasFDerivAt (fun Z : Matrix m n ℝ ↦ ‖L Z - y‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ (L X - y)).comp L)) X :=
    hlin.norm_sq
  have hhalf : HasFDerivAt (fun Z : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖L Z - y‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • ((innerSL ℝ (L X - y)).comp L))) X :=
    hsq.const_mul (1 / 2 : ℝ)
  have heq : (fun Z : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖L Z - y‖ ^ 2) = costFunc A y := by
    ext Z; simp [costFunc_def, hLA]
  rw [heq] at hhalf
  convert hhalf using 1
  ext H
  simp only [frobeniusInnerCLM_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, hLA]
  rw [inner_gradCostFunc]
  ring

/-- The linear operator `I - A^* A` conjugated onto `EuclideanSpace ℝ (m × n)` via
`frobeniusEquiv`. -/
def subAdjointCompCLM {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) :
    EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n) :=
  let T : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ := LinearMap.id - (measAdjoint A).comp A
  ((frobeniusEquiv m n).toLinearMap.comp
    (T.comp (frobeniusEquiv m n).symm.toLinearMap)).toContinuousLinearMap

/-- Operator norm `‖I - A^* A‖` on `(Matrix m n ℝ, ‖·‖_F)`. -/
@[simp, grind =]
theorem subAdjointCompCLM_apply {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    subAdjointCompCLM A (frobeniusEquiv m n X) =
      frobeniusEquiv m n (X - measAdjoint A (A X)) := by
  simp [subAdjointCompCLM]

/-- Operator norm `‖I - A^* A‖` on `(Matrix m n ℝ, ‖·‖_F)`. -/
def subAdjointCompOpNorm {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) : ℝ :=
  ‖subAdjointCompCLM A‖

theorem subAdjointCompOpNorm_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) :
    subAdjointCompOpNorm A = ‖subAdjointCompCLM A‖ := rfl

theorem subAdjointCompOpNorm_nonneg {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) : 0 ≤ subAdjointCompOpNorm A :=
  norm_nonneg (subAdjointCompCLM A)

theorem frobenius_norm_sub_measAdjoint_comp_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (Z : Matrix m n ℝ) :
    ‖Z - measAdjoint A (A Z)‖ ≤ subAdjointCompOpNorm A * ‖Z‖ := by
  have h1 : subAdjointCompCLM A (frobeniusEquiv m n Z) =
      frobeniusEquiv m n (Z - measAdjoint A (A Z)) := by
    simp [subAdjointCompCLM]
  have hle := (subAdjointCompCLM A).le_opNorm (frobeniusEquiv m n Z)
  rw [h1, (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map] at hle
  exact hle

/-- Optimal unprojected step size `α = ‖∇f(X)‖_F^2 / ‖A(∇f(X))‖^2`. -/
def optimalUnprojectedStepSize {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) : ℝ :=
  let G := gradCostFunc A y X
  if A G = 0 then 1 else ‖G‖ ^ 2 / ‖A G‖ ^ 2

/-- Armijo condition for Algorithm 1 (with `P_{k,s} = T_k ∘ H_s` or reversed `H_s ∘ T_k`). -/
def armijoBacktrackingCond {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) (r : ℕ) : Prop :=
  let G := gradCostFunc A y X
  costFunc A y X - costFunc A y (quasiProj k s (X - (β ^ r) • G)) ≥ γ * (β ^ r) * ‖G‖ ^ 2

/-- Algorithm 1 step with step size `α`: `P_{k,s}(X - α A^*(A X - y))`. -/
def ihtStep {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  quasiProj k s (X - α • gradCostFunc A y X)

theorem ihtStep_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℝ) (X : Matrix m n ℝ) :
    ihtStep k s A y α X = quasiProj k s (X - α • gradCostFunc A y X) := rfl

theorem ihtStep_mem_lowRankRowSparseSet {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℝ) (X : Matrix m n ℝ) :
    ihtStep k s A y α X ∈ lowRankRowSparseSet k s m n :=
  quasiProj_mem_lowRankRowSparseSet k s _

/-- Constant-step (`α = 1`) sequence of Algorithm 1 starting from `X₀`. -/
def ihtSeq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℕ → ℝ) (X₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => X₀
  | ℓ + 1 => ihtStep k s A y (α ℓ) (ihtSeq k s A y α X₀ ℓ)

@[simp, grind =]
theorem ihtSeq_zero {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℕ → ℝ) (X₀ : Matrix m n ℝ) : ihtSeq k s A y α X₀ 0 = X₀ := rfl

@[simp, grind =]
theorem ihtSeq_succ {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℕ → ℝ) (X₀ : Matrix m n ℝ) (ℓ : ℕ) :
    ihtSeq k s A y α X₀ (ℓ + 1) = ihtStep k s A y (α ℓ) (ihtSeq k s A y α X₀ ℓ) := rfl

theorem ihtSeq_succ_mem_lowRankRowSparseSet {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℕ → ℝ) (X₀ : Matrix m n ℝ) (ℓ : ℕ) :
    ihtSeq k s A y α X₀ (ℓ + 1) ∈ lowRankRowSparseSet k s m n :=
  ihtStep_mem_lowRankRowSparseSet k s A y (α ℓ) _

/-- Armijo step size for Algorithm 1 (resorting to `1` if the Armijo condition fails for all
`p`). -/
def ihtArmijoStepSize {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℕ, armijoBacktrackingCond k s A y β γ X r
    then β ^ Nat.find h else 1

/-- Algorithm 1 step using `ihtArmijoStepSize`. -/
def ihtArmijoStep {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  ihtStep k s A y (ihtArmijoStepSize k s A y β γ X) X

/-- Full sequence for Algorithm 1 with Armijo backtracking starting at `X₀ = 0`. -/
def ihtArmijoSeq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) : ℕ → Matrix m n ℝ
  | 0 => 0
  | ℓ + 1 => ihtArmijoStep k s A y β γ (ihtArmijoSeq k s A y β γ ℓ)

theorem ihtArmijoSeq_mem_lowRankRowSparseSet {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (β γ : ℝ) (ℓ : ℕ) :
    ihtArmijoSeq k s A y β γ ℓ ∈ lowRankRowSparseSet k s m n := by
  cases ℓ with
  | zero => exact ⟨by rw [ihtArmijoSeq]; simp, by rw [ihtArmijoSeq]; simp⟩
  | succ r => exact ihtStep_mem_lowRankRowSparseSet k s A y _ _

/-- Tangent-projected Riemannian IHT step (Algorithm 2):
`P_{k,s}(X - α P_{T_X M_k}(A^*(A X - y)))`. -/
def riemIhtStep {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  quasiProj k s (X - α • Matrix.lowRankTangentProj X (gradCostFunc A y X))

theorem riemIhtStep_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℝ) (X : Matrix m n ℝ) :
    riemIhtStep k s A y α X =
      quasiProj k s (X - α • Matrix.lowRankTangentProj X (gradCostFunc A y X)) := rfl

theorem riemIhtStep_mem_lowRankRowSparseSet {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℝ) (X : Matrix m n ℝ) :
    riemIhtStep k s A y α X ∈ lowRankRowSparseSet k s m n :=
  quasiProj_mem_lowRankRowSparseSet k s _

/-- Unprojected Riemannian update `X - α P_{T_X M_k}(∇f(X))` lies in `T_X M_k` and therefore has
rank at most `2 * X.rank` (Section 3.1, lines 446–450). -/
theorem riemIht_retraction_rank_bound {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℝ) (X : Matrix m n ℝ) :
    X - α • Matrix.lowRankTangentProj X (gradCostFunc A y X) ∈ Matrix.lowRankTangentSubspace X ∧
      (X - α • Matrix.lowRankTangentProj X (gradCostFunc A y X)).rank ≤ 2 * X.rank := by
  have hmem : X - α • Matrix.lowRankTangentProj X (gradCostFunc A y X) ∈
      Matrix.lowRankTangentSubspace X :=
    (Matrix.lowRankTangentSubspace X).sub_mem (Matrix.self_mem_lowRankTangentSubspace X)
      ((Matrix.lowRankTangentSubspace X).smul_mem α
        (Matrix.lowRankTangentProj_mem_lowRankTangentSubspace X _))
  exact ⟨hmem, Matrix.rank_le_two_mul_of_mem_lowRankTangentSubspace hmem⟩

/-- Armijo condition for Algorithm 2 (`\label{eq:riemarm}`). -/
def riemIhtArmijoCond {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (β γ : ℝ) (X : Matrix m n ℝ) (r : ℕ) : Prop :=
  let Pgrad := Matrix.lowRankTangentProj X (gradCostFunc A y X)
  costFunc A y X - costFunc A y (quasiProj k s (X - (β ^ r) • Pgrad)) ≥ γ * (β ^ r) * ‖Pgrad‖ ^ 2

/-- Armijo step size for Algorithm 2. -/
def riemIhtArmijoStepSize {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (β γ : ℝ) (X : Matrix m n ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℕ, riemIhtArmijoCond k s A y β γ X r then β ^ Nat.find h else 1

/-- Algorithm 2 initialization `X_1 = (T_k ∘ H_s)(α_0 A^* y)`. -/
def riemIhtInit {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α₀ : ℝ) :
    Matrix m n ℝ :=
  quasiProj k s (α₀ • measAdjoint A y)

/-- Constant/given-stepsize sequence of Algorithm 2 starting from `X₁` (`ℓ ≥ 1`). -/
def riemIhtSeq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℕ → ℝ) (X₁ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => 0
  | 1 => X₁
  | ℓ + 2 => riemIhtStep k s A y (α (ℓ + 1)) (riemIhtSeq k s A y α X₁ (ℓ + 1))

@[simp, grind =]
theorem riemIhtSeq_one {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℕ → ℝ) (X₁ : Matrix m n ℝ) :
    riemIhtSeq k s A y α X₁ 1 = X₁ := rfl

@[simp, grind =]
theorem riemIhtSeq_succ_of_one_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℕ → ℝ) (X₁ : Matrix m n ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    riemIhtSeq k s A y α X₁ (ℓ + 1) =
      riemIhtStep k s A y (α ℓ) (riemIhtSeq k s A y α X₁ ℓ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hℓ; rfl

/-- Full Armijo-backtracking sequence of Algorithm 2 initialized at `X₁ = riemIhtInit`. -/
def riemIhtArmijoSeq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (β γ : ℝ) : ℕ → Matrix m n ℝ
  | 0 => 0
  | 1 =>
    let α₀ := ihtArmijoStepSize k s A y β γ (0 : Matrix m n ℝ)
    riemIhtInit k s A y α₀
  | ℓ + 2 =>
    let X := riemIhtArmijoSeq k s A y β γ (ℓ + 1)
    let α := riemIhtArmijoStepSize k s A y β γ X
    riemIhtStep k s A y α X

end Algorithms


end Papers.arxiv_2103_02356

end
