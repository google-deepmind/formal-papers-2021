module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002 (v1), https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14002.SeparableVarPro
public import Papers.arxiv_2109_14002.KroneckerLayer
public import Papers.arxiv_2109_14002.ChallengesAndSGCV
public import Papers.arxiv_2109_14002.Autoencoder
public import PaperLib.NumericalAnalysis.LinearAlgebra.SampledTikhonov
public import PaperLib.Optimization.FirstOrder.Adam

import Mathlib.Data.Finset.Max

/-!
# Sampled Limited-Memory Training (`slimTrain`) for Separable Deep Neural Networks

Formalization of Section 3.2 (lines 340–400) and Algorithm 3.1 of Newman,
Chung, Chung, and Ruthotto (`arXiv:2109.14002v1`):
cached vs recomputed feature memory (Eq. (3.8) vs Chung et al. 2019), the nonlinear
`slimTik` subproblem, Algorithm 3.1 (`SlimTrainIterate`, continuous-interval and finite-grid
`sGCV` selection, SGD/Adam directions, rolling-cache scheduled `slimTrainEpoch`, inline-`sGCV`
adaptive `slimTrainSGCVEpoch`/`slimTrainGridSGCVEpoch`, multi-epoch `slimTrainSGCVMultiEpoch`,
and operator variant), `γ = 0` full-memory one-epoch exactness, and a `Fin 2` separation witness.

## Main declarations

- `Papers.arxiv_2109_14002.slimTrainCachedFeatureMemory`,
  `Papers.arxiv_2109_14002.slimTrainRecomputedFeatureMemory`,
  `Papers.arxiv_2109_14002.slimTrainCachedMemory`,
  `Papers.arxiv_2109_14002.slimTrainRecomputedMemory`,
  `Papers.arxiv_2109_14002.slimTrainCachedMemory_eq_recomputed_of_const`,
  `Papers.arxiv_2109_14002.slimTrainCachedMemory_zero_eq_recomputed`.
- `Papers.arxiv_2109_14002.slimTrainUnscaledTikObj`,
  `Papers.arxiv_2109_14002.isMinOn_slimTrainUnscaledTikObj_iff`,
  `Papers.arxiv_2109_14002.slimTrainMatrixWeightStep`,
  `Papers.arxiv_2109_14002.vecLinearEquiv_symm_sampledTikStep_batchKroneckerMatrix`.
- `Papers.arxiv_2109_14002.SlimTrainIterate`,
  `Papers.arxiv_2109_14002.slimTrainSelectRegOn`,
  `Papers.arxiv_2109_14002.slimTrainSelectRegIcc`,
  `Papers.arxiv_2109_14002.isMinOn_slimTrainSelectRegIcc_repairedKroneckerSGCVObj`,
  `Papers.arxiv_2109_14002.isMinOn_slimTrainSelectRegIcc_featureSGCVObj`,
  `Papers.arxiv_2109_14002.slimTrainSelectReg`,
  `Papers.arxiv_2109_14002.isMinOn_slimTrainSelectReg_repairedKroneckerSGCVObj`,
  `Papers.arxiv_2109_14002.isMinOn_slimTrainSelectReg_featureSGCVObj`,
  `Papers.arxiv_2109_14002.slimTrainSGDDirection`,
  `Papers.arxiv_2109_14002.slimTrainAdamDirection`, `Papers.arxiv_2109_14002.slimTrainStep`,
  `Papers.arxiv_2109_14002.slimTrainStep_selectRegIcc`,
  `Papers.arxiv_2109_14002.slimTrainStep_selectReg`,
  `Papers.arxiv_2109_14002.slimTrainEpoch`, `Papers.arxiv_2109_14002.slimTrainAdaptiveEpoch`,
  `Papers.arxiv_2109_14002.slimTrainSGCVEpoch`,
  `Papers.arxiv_2109_14002.slimTrainGridSGCVEpoch`,
  `Papers.arxiv_2109_14002.slimTrainSGCVMultiEpoch`,
  `Papers.arxiv_2109_14002.slimTrainOperatorStep`.
- `Papers.arxiv_2109_14002.isMinOn_slimTrainStep_weights_vec`,
  `Papers.arxiv_2109_14002.slimTrainEpoch_cumReg_of_zero`,
  `Papers.arxiv_2109_14002.slimTrainSGCVEpoch_step_spec`,
  `Papers.arxiv_2109_14002.slimTrainSGCVEpoch_zero_lr_full_memory_weights`,
  `Papers.arxiv_2109_14002.slimTrainEpoch_zero_lr_full_memory_weights`,
  `Papers.arxiv_2109_14002.exists_slimTrain_cached_ne_recomputed_fin_two`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex` Section 3.2
(Eq. (3.7), Algorithm 3.1, lines
340–400) and Section 3.3 (lines 407–410).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_14002

open Finset Matrix
open scoped Kronecker Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Cached vs Recomputed Feature Memory and Nonlinear `slimTik` Subproblem -/

section FeatureMemory
variable {K : ℕ} {Y Θ nTarget nOut batch : Type*}
  (r : ℕ) (F : Y → Θ → EuclideanSpace ℝ nOut) (y_p : Fin K → batch → Y)

/-- Cached feature memory matrix `[Z_{j-r}(θ_{j-r}) ⋯ Z_{j-1}(θ_{j-1})]`. -/
def slimTrainCachedFeatureMemory (θ_hist : Fin K → Θ) (j : Fin K) :
    Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ :=
  Matrix.of fun l ib ↦ batchFeatureMatrix F (y_p ib.1.1) (θ_hist ib.1.1) l ib.2
theorem slimTrainCachedFeatureMemory_def (θ_hist : Fin K → Θ) (j : Fin K) :
    slimTrainCachedFeatureMemory r F y_p θ_hist j =
      Matrix.of fun l ib ↦ batchFeatureMatrix F (y_p ib.1.1) (θ_hist ib.1.1) l ib.2 := by rfl
@[simp, grind =] theorem slimTrainCachedFeatureMemory_apply (θ_hist : Fin K → Θ) (j : Fin K)
    (l : nOut) (ib : ↑(NumericalAnalysis.slimTikWindow r j) × batch) :
    slimTrainCachedFeatureMemory r F y_p θ_hist j l ib =
      F (y_p ib.1.1 ib.2) (θ_hist ib.1.1) l := by simp [slimTrainCachedFeatureMemory]

/-- Recomputed feature memory matrix at `θ_curr` (Chung et al. 2019, lines 393–398). -/
def slimTrainRecomputedFeatureMemory (θ_curr : Θ) (j : Fin K) :
    Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ :=
  slimTrainCachedFeatureMemory r F y_p (fun _ ↦ θ_curr) j
theorem slimTrainRecomputedFeatureMemory_def (θ_curr : Θ) (j : Fin K) :
    slimTrainRecomputedFeatureMemory r F y_p θ_curr j =
      slimTrainCachedFeatureMemory r F y_p (fun _ ↦ θ_curr) j := by rfl
@[simp, grind =] theorem slimTrainRecomputedFeatureMemory_apply (θ_curr : Θ) (j : Fin K)
    (l : nOut) (ib : ↑(NumericalAnalysis.slimTikWindow r j) × batch) :
    slimTrainRecomputedFeatureMemory r F y_p θ_curr j l ib = F (y_p ib.1.1 ib.2) θ_curr l := by
  simp [slimTrainRecomputedFeatureMemory]

/-- Row-stacked Kronecker cached memory matrix `M_j`. -/
def slimTrainCachedMemory [DecidableEq nTarget] (θ_hist : Fin K → Θ) (j : Fin K) :
    Matrix ((↑(NumericalAnalysis.slimTikWindow r j) × batch) × nTarget) (nOut × nTarget) ℝ :=
  batchKroneckerMatrix (slimTrainCachedFeatureMemory r F y_p θ_hist j)
theorem slimTrainCachedMemory_def [DecidableEq nTarget] (θ_hist : Fin K → Θ) (j : Fin K) :
    slimTrainCachedMemory (nTarget := nTarget) r F y_p θ_hist j =
      batchKroneckerMatrix (slimTrainCachedFeatureMemory r F y_p θ_hist j) := by rfl

/-- Row-stacked Kronecker recomputed memory matrix (lines 393–398). -/
def slimTrainRecomputedMemory [DecidableEq nTarget] (θ_curr : Θ) (j : Fin K) :
    Matrix ((↑(NumericalAnalysis.slimTikWindow r j) × batch) × nTarget) (nOut × nTarget) ℝ :=
  batchKroneckerMatrix (slimTrainRecomputedFeatureMemory r F y_p θ_curr j)
theorem slimTrainRecomputedMemory_def [DecidableEq nTarget] (θ_curr : Θ) (j : Fin K) :
    slimTrainRecomputedMemory (nTarget := nTarget) r F y_p θ_curr j =
      batchKroneckerMatrix (slimTrainRecomputedFeatureMemory r F y_p θ_curr j) := by rfl
theorem slimTrainCachedFeatureMemory_eq_recomputed_of_const {θ_hist : Fin K → Θ} {θ_curr : Θ}
    {j : Fin K} (hconst : ∀ i ∈ NumericalAnalysis.slimTikWindow r j, θ_hist i = θ_curr) :
    slimTrainCachedFeatureMemory r F y_p θ_hist j =
      slimTrainRecomputedFeatureMemory r F y_p θ_curr j := by
  ext l ⟨⟨i, hi⟩, s⟩; simp [hconst i hi]

/-- **Stationary-`θ` Kronecker memory agreement** on
`NumericalAnalysis.slimTikWindow r j`. -/
theorem slimTrainCachedMemory_eq_recomputed_of_const [DecidableEq nTarget] {θ_hist : Fin K → Θ}
    {θ_curr : Θ} {j : Fin K}
    (hconst : ∀ i ∈ NumericalAnalysis.slimTikWindow r j, θ_hist i = θ_curr) :
    slimTrainCachedMemory (nTarget := nTarget) r F y_p θ_hist j =
      slimTrainRecomputedMemory (nTarget := nTarget) r F y_p θ_curr j := by
  rw [slimTrainCachedMemory_def, slimTrainRecomputedMemory_def,
    slimTrainCachedFeatureMemory_eq_recomputed_of_const r F y_p hconst]
theorem slimTrainCachedFeatureMemory_zero_eq_recomputed (θ_hist : Fin K → Θ) (θ_curr : Θ)
    (j : Fin K) : slimTrainCachedFeatureMemory 0 F y_p θ_hist j =
      slimTrainRecomputedFeatureMemory 0 F y_p θ_curr j :=
  slimTrainCachedFeatureMemory_eq_recomputed_of_const 0 F y_p fun _ hi ↦ by simp at hi

/-- **Memoryless `r = 0` Kronecker memory agreement** regardless of `θ_hist`. -/
theorem slimTrainCachedMemory_zero_eq_recomputed [DecidableEq nTarget] (θ_hist : Fin K → Θ)
    (θ_curr : Θ) (j : Fin K) : slimTrainCachedMemory (nTarget := nTarget) 0 F y_p θ_hist j =
      slimTrainRecomputedMemory (nTarget := nTarget) 0 F y_p θ_curr j := by
  rw [slimTrainCachedMemory_def, slimTrainRecomputedMemory_def,
    slimTrainCachedFeatureMemory_zero_eq_recomputed]
end FeatureMemory

section NonlinearSlimTikSubproblem
variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
  (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (w_prev : n → ℝ)

/-- Unscaled nonlinear `slimTik` objective (Eq. (3.7), lines 345–353). -/
def slimTrainUnscaledTikObj (Λ Λ_prev : ℝ) (w : n → ℝ) : ℝ :=
  2 * Matrix.sampledTikObj M A b w_prev Λ Λ_prev w
theorem slimTrainUnscaledTikObj_def (Λ Λ_prev : ℝ) (w : n → ℝ) :
    slimTrainUnscaledTikObj M A b w_prev Λ Λ_prev w =
      2 * Matrix.sampledTikObj M A b w_prev Λ Λ_prev w := by rfl

/-- Exact stacked squared-`ℓ²`-norm expansion matching Eq. (3.7). -/
theorem slimTrainUnscaledTikObj_eq_stacked_norm_sq (Λ Λ_prev : ℝ) (w : n → ℝ) :
    slimTrainUnscaledTikObj M A b w_prev Λ Λ_prev w =
      ‖WithLp.toLp 2 (M *ᵥ w - M *ᵥ w_prev)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ w - b)‖ ^ 2 +
        ‖WithLp.toLp 2 (Real.sqrt (Λ + Λ_prev) • w -
          (Λ_prev / Real.sqrt (Λ + Λ_prev)) • w_prev)‖ ^ 2 := by
  rw [slimTrainUnscaledTikObj_def, Matrix.sampledTikObj_def]; ring
theorem isLeast_slimTrainUnscaledTikObj [DecidableEq n] {Λ Λ_prev : ℝ} (hΛ : 0 < Λ + Λ_prev) :
    IsLeast (Set.range (slimTrainUnscaledTikObj M A b w_prev Λ Λ_prev))
      (slimTrainUnscaledTikObj M A b w_prev Λ Λ_prev
        (Matrix.sampledTikStep M A b w_prev Λ Λ_prev)) :=
  ⟨⟨Matrix.sampledTikStep M A b w_prev Λ Λ_prev, rfl⟩, fun _ ⟨u, hu⟩ ↦ by
    rw [← hu, slimTrainUnscaledTikObj_def, slimTrainUnscaledTikObj_def]
    exact mul_le_mul_of_nonneg_left (Matrix.sampledTikObj_sampledTikStep_le M A b w_prev hΛ u)
      (by norm_num)⟩

/-- **Unique global minimization (`IsMinOn ... Set.univ`)** for `0 < Λ + Λ_prev`. -/
theorem isMinOn_slimTrainUnscaledTikObj_iff [DecidableEq n] {Λ Λ_prev : ℝ} (hΛ : 0 < Λ + Λ_prev)
    {w : n → ℝ} : IsMinOn (slimTrainUnscaledTikObj M A b w_prev Λ Λ_prev) Set.univ w ↔
      w = Matrix.sampledTikStep M A b w_prev Λ Λ_prev := by
  rw [isMinOn_univ_iff, ← Matrix.sampledTikObj_le_forall_iff M A b w_prev hΛ]
  simp only [slimTrainUnscaledTikObj_def]
  exact ⟨fun h u ↦ by linarith [h u], fun h u ↦ by linarith [h u]⟩
end NonlinearSlimTikSubproblem

section MatrixWeightStep
variable {mem batch nTarget nOut : Type*} [Fintype mem] [Fintype batch]
  [Fintype nOut] [DecidableEq nOut] (Z_M : Matrix nOut mem ℝ) (Z_k : Matrix nOut batch ℝ)
  (C_k : Matrix nTarget batch ℝ) (W_prev : Matrix nTarget nOut ℝ) (Λ Λ_prev : ℝ)

/-- Dense matrix-level linear-weight update for `slimTrain`. -/
def slimTrainMatrixWeightStep : Matrix nTarget nOut ℝ :=
  W_prev - ((W_prev * Z_k - C_k) * Z_kᵀ + Λ • W_prev) *
    Matrix.sampledTikInvCurvature Z_Mᵀ Z_kᵀ Λ Λ_prev
theorem slimTrainMatrixWeightStep_def : slimTrainMatrixWeightStep Z_M Z_k C_k W_prev Λ Λ_prev =
    W_prev - ((W_prev * Z_k - C_k) * Z_kᵀ + Λ • W_prev) *
      Matrix.sampledTikInvCurvature Z_Mᵀ Z_kᵀ Λ Λ_prev := by rfl
theorem sampledTikStep_batchKroneckerMatrix_eq_vec [Fintype nTarget] [DecidableEq nTarget] :
    Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
        (batchTargetVec C_k) W_prev.vec Λ Λ_prev =
      (slimTrainMatrixWeightStep Z_M Z_k C_k W_prev Λ Λ_prev).vec := by
  rw [batchKroneckerMatrix_def, batchKroneckerMatrix_def, batchTargetVec_def,
    Matrix.sampledTikStep_kronecker_one_vec, slimTrainMatrixWeightStep_def]

/-- **Kronecker `mat` equivalence** (`mat(w_k(Λ_k))` in Algorithm 3.1 line 11). -/
theorem vecLinearEquiv_symm_sampledTikStep_batchKroneckerMatrix
    [Fintype nTarget] [DecidableEq nTarget] :
    (vecLinearEquiv ℝ nTarget nOut).symm (Matrix.sampledTikStep (batchKroneckerMatrix Z_M)
        (batchKroneckerMatrix Z_k) (batchTargetVec C_k) W_prev.vec Λ Λ_prev) =
      slimTrainMatrixWeightStep Z_M Z_k C_k W_prev Λ Λ_prev := by
  rw [sampledTikStep_batchKroneckerMatrix_eq_vec, vecLinearEquiv_symm_vec]
theorem slimTrainMatrixWeightStep_isEmpty_mem {mem' : Type*} [IsEmpty mem] [Fintype mem']
    [IsEmpty mem'] (Z_M' : Matrix nOut mem' ℝ) :
    slimTrainMatrixWeightStep Z_M Z_k C_k W_prev Λ Λ_prev =
      slimTrainMatrixWeightStep Z_M' Z_k C_k W_prev Λ Λ_prev := by
  have h1 : Z_M * Z_Mᵀ = 0 := by ext; simp [Matrix.mul_apply]
  have h2 : Z_M' * Z_M'ᵀ = 0 := by ext; simp [Matrix.mul_apply]
  simp only [slimTrainMatrixWeightStep_def, Matrix.sampledTikInvCurvature_def,
    Matrix.sampledTikNormal_def, transpose_transpose, h1, h2]
end MatrixWeightStep

/-! ### 2. Algorithm 3.1: `SlimTrainIterate`, Steps, and Operators -/

/-- Iterate triple `(θ_k, W_k, ∑_{i=1}^k Λ_i)` maintained by Algorithm 3.1 (`slimTrain`). -/
@[ext] structure SlimTrainIterate (nTarget nOut nTheta : Type*) where
  /-- Current nonlinear network weight vector `θ_k`. -/
  theta : EuclideanSpace ℝ nTheta
  /-- Current separable final-layer linear weight matrix `W_k`. -/
  weights : Matrix nTarget nOut ℝ
  /-- Cumulative linear regularization parameter `∑_{i=1}^k Λ_i`. -/
  cumReg : ℝ

section IterateInit
variable {nTarget nOut nTheta : Type*} (θ₀ : EuclideanSpace ℝ nTheta) (W₀ : Matrix nTarget nOut ℝ)
/-- Initial `SlimTrainIterate` `(θ₀, W₀, 0)` (Algorithm 3.1 line 3). -/
def SlimTrainIterate.init : SlimTrainIterate nTarget nOut nTheta := ⟨θ₀, W₀, 0⟩
theorem SlimTrainIterate.init_def : SlimTrainIterate.init θ₀ W₀ = ⟨θ₀, W₀, 0⟩ := by rfl
@[simp, grind =] theorem SlimTrainIterate.init_theta :
    (SlimTrainIterate.init θ₀ W₀).theta = θ₀ := by rfl
@[simp, grind =] theorem SlimTrainIterate.init_weights :
    (SlimTrainIterate.init θ₀ W₀).weights = W₀ := by rfl
@[simp, grind =] theorem SlimTrainIterate.init_cumReg :
    (SlimTrainIterate.init θ₀ W₀).cumReg = 0 := by rfl
end IterateInit

section RegSelector
variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
  (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (w_prev : n → ℝ) (Λ_prev : ℝ)

/-- General `sGCV` regularization selector (Eq. (3.4)) over any set `S : Set ℝ` admitting
a minimizer. -/
def slimTrainSelectRegOn (S : Set ℝ)
    (hmin : ∃ Λ ∈ S, IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) S Λ) : ℝ :=
  hmin.choose
theorem slimTrainSelectRegOn_def (S : Set ℝ)
    (hmin : ∃ Λ ∈ S, IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) S Λ) :
    slimTrainSelectRegOn M A b w_prev Λ_prev S hmin = hmin.choose := by rfl
theorem slimTrainSelectRegOn_mem (S : Set ℝ)
    (hmin : ∃ Λ ∈ S, IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) S Λ) :
    slimTrainSelectRegOn M A b w_prev Λ_prev S hmin ∈ S :=
  hmin.choose_spec.1
theorem isMinOn_slimTrainSelectRegOn (S : Set ℝ)
    (hmin : ∃ Λ ∈ S, IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) S Λ) :
    IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) S
      (slimTrainSelectRegOn M A b w_prev Λ_prev S hmin) :=
  hmin.choose_spec.2
theorem sGcvObj_slimTrainSelectRegOn_le (S : Set ℝ)
    (hmin : ∃ Λ ∈ S, IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) S Λ)
    {Λ : ℝ} (hΛ : Λ ∈ S) :
    Matrix.sGcvObj M A b w_prev (slimTrainSelectRegOn M A b w_prev Λ_prev S hmin) Λ_prev ≤
      Matrix.sGcvObj M A b w_prev Λ Λ_prev :=
  (isMinOn_slimTrainSelectRegOn M A b w_prev Λ_prev S hmin) hΛ

/-- Continuous compact-interval `sGCV` regularization selector (Eq. (3.4), Algorithm 3.1
line 10) over `Set.Icc Λ_min Λ_max`, via `exists_isMinOn_sGcvObj_Icc`. -/
def slimTrainSelectRegIcc [Nonempty q] (Λ_min Λ_max : ℝ) (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) : ℝ :=
  slimTrainSelectRegOn M A b w_prev Λ_prev (Set.Icc Λ_min Λ_max)
    (exists_isMinOn_sGcvObj_Icc M A b w_prev Λ_prev hle hpos).2
theorem slimTrainSelectRegIcc_def [Nonempty q] (Λ_min Λ_max : ℝ) (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) :
    slimTrainSelectRegIcc M A b w_prev Λ_prev Λ_min Λ_max hle hpos =
      slimTrainSelectRegOn M A b w_prev Λ_prev (Set.Icc Λ_min Λ_max)
        (exists_isMinOn_sGcvObj_Icc M A b w_prev Λ_prev hle hpos).2 := by rfl
theorem slimTrainSelectRegIcc_mem [Nonempty q] (Λ_min Λ_max : ℝ) (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) :
    slimTrainSelectRegIcc M A b w_prev Λ_prev Λ_min Λ_max hle hpos ∈ Set.Icc Λ_min Λ_max :=
  slimTrainSelectRegOn_mem M A b w_prev Λ_prev (Set.Icc Λ_min Λ_max) _
theorem isMinOn_slimTrainSelectRegIcc [Nonempty q] (Λ_min Λ_max : ℝ) (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) :
    IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) (Set.Icc Λ_min Λ_max)
      (slimTrainSelectRegIcc M A b w_prev Λ_prev Λ_min Λ_max hle hpos) :=
  isMinOn_slimTrainSelectRegOn M A b w_prev Λ_prev (Set.Icc Λ_min Λ_max) _
theorem slimTrainSelectRegIcc_pos [Nonempty q] {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) (hΛ_min : 0 < Λ_min) :
    0 < slimTrainSelectRegIcc M A b w_prev Λ_prev Λ_min Λ_max hle hpos :=
  lt_of_lt_of_le hΛ_min (slimTrainSelectRegIcc_mem M A b w_prev Λ_prev Λ_min Λ_max hle hpos).1
theorem slimTrainSelectRegIcc_add_pos [Nonempty q] {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) :
    0 < slimTrainSelectRegIcc M A b w_prev Λ_prev Λ_min Λ_max hle hpos + Λ_prev := by
  linarith [(slimTrainSelectRegIcc_mem M A b w_prev Λ_prev Λ_min Λ_max hle hpos).1]

variable (grid : Finset ℝ) (hgrid : grid.Nonempty)
/-- Adaptive `sGCV` regularization selector (Eq. (3.4), Algorithm 3.1 line 10) over `grid`. -/
def slimTrainSelectReg : ℝ :=
  (grid.exists_min_image (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) hgrid).choose
theorem slimTrainSelectReg_def :
    slimTrainSelectReg M A b w_prev Λ_prev grid hgrid =
      (grid.exists_min_image (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) hgrid).choose := by
  rfl
theorem slimTrainSelectReg_mem : slimTrainSelectReg M A b w_prev Λ_prev grid hgrid ∈ grid :=
  (grid.exists_min_image (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) hgrid).choose_spec.1
theorem sGcvObj_slimTrainSelectReg_le {Λ : ℝ} (hΛ : Λ ∈ grid) :
    Matrix.sGcvObj M A b w_prev (slimTrainSelectReg M A b w_prev Λ_prev grid hgrid) Λ_prev ≤
      Matrix.sGcvObj M A b w_prev Λ Λ_prev :=
  (grid.exists_min_image (fun Λ' ↦ Matrix.sGcvObj M A b w_prev Λ' Λ_prev) hgrid).choose_spec.2 Λ hΛ
theorem slimTrainSelectReg_pos (hpos : ∀ Λ ∈ grid, 0 < Λ) :
    0 < slimTrainSelectReg M A b w_prev Λ_prev grid hgrid :=
  hpos _ (slimTrainSelectReg_mem M A b w_prev Λ_prev grid hgrid)
end RegSelector

section KroneckerRegSelector
variable {nTarget nOut mem batch : Type*} [Fintype nTarget] [DecidableEq nTarget]
  [Fintype nOut] [DecidableEq nOut] [Fintype mem] [Fintype batch]
  (Z_M : Matrix nOut mem ℝ) (Z_k : Matrix nOut batch ℝ) (C_k : Matrix nTarget batch ℝ)
  (W_prev : Matrix nTarget nOut ℝ) (Λ_prev : ℝ)

/-- **Continuous-interval `sGCV` minimizer agreement (`repairedKroneckerSGCVObj`)**:
`slimTrainSelectRegIcc` minimizes `repairedKroneckerSGCVObj` over `Set.Icc Λ_min Λ_max`. -/
theorem isMinOn_slimTrainSelectRegIcc_repairedKroneckerSGCVObj [Nonempty batch] [Nonempty nTarget]
    {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max) (hpos : 0 < Λ_min + Λ_prev) :
    IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev)
      (Set.Icc Λ_min Λ_max)
      (slimTrainSelectRegIcc (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k) W_prev.vec Λ_prev
        Λ_min Λ_max hle hpos) :=
  isMinOn_iff.mpr fun Λ hΛ ↦ by
    simp_rw [repairedKroneckerSGCVObj_def]
    exact isMinOn_slimTrainSelectRegIcc (batchKroneckerMatrix Z_M)
      (batchKroneckerMatrix Z_k) (batchTargetVec C_k) W_prev.vec Λ_prev Λ_min Λ_max hle hpos hΛ

/-- **Continuous-interval `sGCV` minimizer agreement (`featureSGCVObj`)**:
`slimTrainSelectRegIcc` minimizes `featureSGCVObj` over `Set.Icc Λ_min Λ_max`. -/
theorem isMinOn_slimTrainSelectRegIcc_featureSGCVObj [Nonempty batch] [Nonempty nTarget]
    {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max) (hpos : 0 < Λ_min + Λ_prev) :
    IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev) (Set.Icc Λ_min Λ_max)
      (slimTrainSelectRegIcc (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k) W_prev.vec Λ_prev
        Λ_min Λ_max hle hpos) :=
  (isMinOn_repairedKroneckerSGCVObj_iff_featureSGCVObj Z_M Z_k C_k W_prev Λ_prev
    (Set.Icc Λ_min Λ_max) _).mp
    (isMinOn_slimTrainSelectRegIcc_repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ_prev hle hpos)

variable (grid : Finset ℝ) (hgrid : grid.Nonempty)

/-- **sGCV minimizer agreement (`repairedKroneckerSGCVObj`)**: `slimTrainSelectReg` on the
Kronecker mini-batch matrices minimizes `repairedKroneckerSGCVObj` over `grid`. -/
theorem isMinOn_slimTrainSelectReg_repairedKroneckerSGCVObj :
    IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev) (grid : Set ℝ)
      (slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k) W_prev.vec Λ_prev
        grid hgrid) :=
  isMinOn_iff.mpr fun Λ hΛ ↦ by
    simp_rw [repairedKroneckerSGCVObj_def]
    exact sGcvObj_slimTrainSelectReg_le (batchKroneckerMatrix Z_M)
      (batchKroneckerMatrix Z_k) (batchTargetVec C_k) W_prev.vec Λ_prev grid hgrid hΛ

/-- **sGCV minimizer agreement (`featureSGCVObj`)**: for nonempty targets, `slimTrainSelectReg`
on the Kronecker mini-batch matrices minimizes `featureSGCVObj` over `grid`. -/
theorem isMinOn_slimTrainSelectReg_featureSGCVObj [Nonempty nTarget] :
    IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev) (grid : Set ℝ)
      (slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k) W_prev.vec Λ_prev
        grid hgrid) :=
  (isMinOn_repairedKroneckerSGCVObj_iff_featureSGCVObj Z_M Z_k C_k W_prev Λ_prev
    (grid : Set ℝ) _).mp
    (isMinOn_slimTrainSelectReg_repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ_prev grid hgrid)
end KroneckerRegSelector

section Directions
variable {nTheta : Type*} (cfg : Optimization.AdamParams)
  (st : Optimization.AdamState nTheta) (g : EuclideanSpace ℝ nTheta)
/-- Negative partial `θ`-gradient direction rule `g ↦ -g` for SGD. -/
def slimTrainSGDDirection : EuclideanSpace ℝ nTheta := -g
theorem slimTrainSGDDirection_def : slimTrainSGDDirection g = -g := by rfl
@[simp, grind =] theorem slimTrainSGDDirection_apply (i : nTheta) :
    slimTrainSGDDirection g i = -g i := by rfl

/-- Preconditioned Adam direction rule via `Optimization.adamStep` (Algorithm 3.1 line 13). -/
def slimTrainAdamDirection : EuclideanSpace ℝ nTheta :=
  let st_next := Optimization.adamStep cfg st g.ofLp
  WithLp.toLp 2 fun i ↦ -(Optimization.adamFirstMomentHat cfg st_next i /
    (Real.sqrt (Optimization.adamSecondMomentHat cfg st_next i) + cfg.eps))
theorem slimTrainAdamDirection_def : slimTrainAdamDirection cfg st g =
    let st_next := Optimization.adamStep cfg st g.ofLp
    WithLp.toLp 2 fun i ↦ -(Optimization.adamFirstMomentHat cfg st_next i /
      (Real.sqrt (Optimization.adamSecondMomentHat cfg st_next i) + cfg.eps)) := by rfl
theorem varProSAUpdate_slimTrainAdamDirection :
    varProSAUpdate cfg.lr (WithLp.toLp 2 st.params) (slimTrainAdamDirection cfg st g) =
      WithLp.toLp 2 (Optimization.adamStep cfg st g.ofLp).params := by
  ext i; simp only [varProSAUpdate_def, slimTrainAdamDirection_def,
    Optimization.adamStep_params_eq_hat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
end Directions

private lemma transpose_batchKroneckerMatrix_cached_mul_self {K : ℕ}
    {Y Θ batch nTarget nOut : Type*} [Fintype batch] [Fintype nTarget] [DecidableEq nTarget]
    (F : Y → Θ → EuclideanSpace ℝ nOut) (r : ℕ) (y_p : Fin K → batch → Y) (θ₀ : Θ) (j : Fin K) :
    (batchKroneckerMatrix (nTarget := nTarget)
        (slimTrainCachedFeatureMemory r F y_p (fun _ ↦ θ₀) j))ᵀ *
      batchKroneckerMatrix (nTarget := nTarget)
        (slimTrainCachedFeatureMemory r F y_p (fun _ ↦ θ₀) j) =
      ∑ i ∈ NumericalAnalysis.slimTikWindow r j,
        (batchKroneckerMatrix (nTarget := nTarget) (batchFeatureMatrix F (y_p i) θ₀))ᵀ *
          batchKroneckerMatrix (nTarget := nTarget) (batchFeatureMatrix F (y_p i) θ₀) := by
  ext ⟨l₁, t₁⟩ ⟨l₂, t₂⟩; simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply,
    batchKroneckerMatrix_apply, slimTrainCachedFeatureMemory_apply, batchFeatureMatrix_apply,
    Fintype.sum_prod_type, Finset.univ_eq_attach]
  exact Finset.sum_attach (NumericalAnalysis.slimTikWindow r j) fun i ↦
    ∑ s : batch, ∑ t : nTarget,
      (if t = t₁ then (F (y_p i s) θ₀).ofLp l₁ else 0) *
        (if t = t₂ then (F (y_p i s) θ₀).ofLp l₂ else 0)

section StepAPI
variable {Y mem batch nTarget nOut nTheta nReg : Type*}
  [Fintype mem] [Fintype batch] [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
  [Fintype nTheta] [Fintype nReg] (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
  (y_k : batch → Y) (c_k : batch → EuclideanSpace ℝ nTarget) (Z_M : Matrix nOut mem ℝ)
  (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)

/-- Partial `θ`-gradient `[D_θ Φ_k(W, θ)]ᵀ` of `batchLSObj` (Algorithm 3.1 line 12). -/
def slimTrainBatchGradTheta (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    EuclideanSpace ℝ nTheta := gradient (fun τ ↦ batchLSObj y_k c_k F L α 0 W τ) θ
theorem slimTrainBatchGradTheta_def (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    slimTrainBatchGradTheta F y_k c_k L α W θ =
      gradient (fun τ ↦ batchLSObj y_k c_k F L α 0 W τ) θ := by rfl
theorem gradient_batchLSObj_eq_slimTrainBatchGradTheta (lam : ℝ) (W : Matrix nTarget nOut ℝ)
    (θ : EuclideanSpace ℝ nTheta) :
    gradient (fun τ ↦ batchLSObj y_k c_k F L α lam W τ) θ =
      slimTrainBatchGradTheta F y_k c_k L α W θ := by
  have hshift : (fun τ ↦ batchLSObj y_k c_k F L α lam W τ) =
      fun τ ↦ batchLSObj y_k c_k F L α 0 W τ + (lam / 2) * ‖W‖ ^ 2 := by
    ext τ; simp [batchLSObj_def]
  rw [hshift, slimTrainBatchGradTheta_def, gradient, gradient, fderiv_add_const]

section OpStep
variable {p : Type*} [Fintype p] [DecidableEq p] (K_op : (p → ℝ) →ₗ[ℝ] Matrix nTarget nOut ℝ)
  (Λ_k γ : ℝ) (dirFn : EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
  (θ_prev : EuclideanSpace ℝ nTheta) (w_prev : p → ℝ) (cumReg_prev : ℝ)
/-- Linear-operator / convolutional `slimTrain` iteration (Section 3.3 & Section 4.3). -/
def slimTrainOperatorStep : SlimTrainIterate nTarget nOut nTheta :=
  let W_next := K_op (Matrix.sampledTikStep (linearOpDesignMatrix K_op Z_M)
    (linearOpDesignMatrix K_op (batchFeatureMatrix F y_k θ_prev))
    (batchTargetVec (batchTargetMatrix c_k)) w_prev Λ_k cumReg_prev)
  { theta := varProSAUpdate γ θ_prev (dirFn (slimTrainBatchGradTheta F y_k c_k L α W_next θ_prev))
    weights := W_next, cumReg := cumReg_prev + Λ_k }
theorem slimTrainOperatorStep_def :
    slimTrainOperatorStep F y_k c_k Z_M L α K_op Λ_k γ dirFn θ_prev w_prev cumReg_prev =
      let W_next := K_op (Matrix.sampledTikStep (linearOpDesignMatrix K_op Z_M)
        (linearOpDesignMatrix K_op (batchFeatureMatrix F y_k θ_prev))
        (batchTargetVec (batchTargetMatrix c_k)) w_prev Λ_k cumReg_prev)
      { theta := varProSAUpdate γ θ_prev (dirFn (slimTrainBatchGradTheta F y_k c_k L α W_next
          θ_prev)), weights := W_next, cumReg := cumReg_prev + Λ_k } := by rfl
end OpStep

section DenseStep
variable (Λ_k γ : ℝ) (dirFn : EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
  (it : SlimTrainIterate nTarget nOut nTheta)
/-- Single `slimTrain` iteration (Algorithm 3.1 lines 7–15). -/
def slimTrainStep : SlimTrainIterate nTarget nOut nTheta :=
  let W_next := slimTrainMatrixWeightStep Z_M (batchFeatureMatrix F y_k it.theta)
    (batchTargetMatrix c_k) it.weights Λ_k it.cumReg
  { theta := varProSAUpdate γ it.theta (dirFn (slimTrainBatchGradTheta F y_k c_k L α W_next
      it.theta)), weights := W_next, cumReg := it.cumReg + Λ_k }
theorem slimTrainStep_def : slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it =
    let W_next := slimTrainMatrixWeightStep Z_M (batchFeatureMatrix F y_k it.theta)
      (batchTargetMatrix c_k) it.weights Λ_k it.cumReg
    { theta := varProSAUpdate γ it.theta (dirFn (slimTrainBatchGradTheta F y_k c_k L α W_next
        it.theta)), weights := W_next, cumReg := it.cumReg + Λ_k } := by rfl
@[simp, grind =] theorem slimTrainStep_weights :
    (slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it).weights =
      slimTrainMatrixWeightStep Z_M (batchFeatureMatrix F y_k it.theta)
        (batchTargetMatrix c_k) it.weights Λ_k it.cumReg := by rfl
@[simp, grind =] theorem slimTrainStep_cumReg :
    (slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it).cumReg = it.cumReg + Λ_k := by rfl
@[simp, grind =] theorem slimTrainStep_theta :
    (slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it).theta =
      varProSAUpdate γ it.theta (dirFn (slimTrainBatchGradTheta F y_k c_k L α
        (slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it).weights it.theta)) := by rfl

/-- **Dense-layer equivalence** between `slimTrainOperatorStep` and `slimTrainStep`. -/
theorem slimTrainOperatorStep_dense_eq_slimTrainStep [DecidableEq nTarget] :
    slimTrainOperatorStep F y_k c_k Z_M L α (vecLinearEquiv ℝ nTarget nOut).symm.toLinearMap
        Λ_k γ dirFn it.theta it.weights.vec it.cumReg =
      slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it := by
  ext <;> simp only [slimTrainOperatorStep_def, LinearEquiv.coe_coe,
    linearOpDesignMatrix_vecLinearEquiv_symm,
    vecLinearEquiv_symm_sampledTikStep_batchKroneckerMatrix,
    slimTrainStep_theta, slimTrainStep_weights, slimTrainStep_cumReg]
end DenseStep

/-- **Stepwise Linear-Subproblem Global Optimality** for `0 < Λ_k + it.cumReg`. -/
theorem isMinOn_slimTrainStep_weights_vec [DecidableEq nTarget] {Λ_k : ℝ} (γ : ℝ)
    (dirFn : EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it : SlimTrainIterate nTarget nOut nTheta) (hΛ : 0 < Λ_k + it.cumReg)
    {w : nOut × nTarget → ℝ} :
    IsMinOn (slimTrainUnscaledTikObj (batchKroneckerMatrix Z_M)
        (batchKroneckerMatrix (batchFeatureMatrix F y_k it.theta))
        (batchTargetVec (batchTargetMatrix c_k)) it.weights.vec Λ_k it.cumReg) Set.univ w ↔
      w = (slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it).weights.vec := by
  rw [isMinOn_slimTrainUnscaledTikObj_iff _ _ _ _ hΛ,
    sampledTikStep_batchKroneckerMatrix_eq_vec, slimTrainStep_weights]

/-- **Adaptive `sGCV` `slimTrain` Step** (Algorithm 3.1 lines 10–15): selecting `Λ_k` via
`slimTrainSelectReg` over a positive candidate `grid` yields simultaneous `sGCV` optimality for
both `repairedKroneckerSGCVObj` and `featureSGCVObj`, strict regularization progress
(`0 < Λ_k` and `it.cumReg < step.cumReg`), and unique global optimality of `step.weights.vec` for
`slimTrainUnscaledTikObj`. -/
theorem slimTrainStep_selectReg [DecidableEq nTarget] [Nonempty nTarget] (γ : ℝ)
    (dirFn : EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it : SlimTrainIterate nTarget nOut nTheta) (hit : 0 ≤ it.cumReg)
    (grid : Finset ℝ) (hgrid : grid.Nonempty) (hpos : ∀ Λ ∈ grid, 0 < Λ) :
    let Z_k := batchFeatureMatrix F y_k it.theta
    let C_k := batchTargetMatrix c_k
    let Λ_k := slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
      (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
      it.weights.vec it.cumReg grid hgrid
    let step := slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it
    Λ_k ∈ grid ∧ 0 < Λ_k ∧ it.cumReg < step.cumReg ∧
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (grid : Set ℝ) Λ_k ∧
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (grid : Set ℝ) Λ_k ∧
      ∀ w : nOut × nTarget → ℝ,
        IsMinOn (slimTrainUnscaledTikObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) it.weights.vec Λ_k it.cumReg) Set.univ w ↔ w = step.weights.vec := by
  intro Z_k C_k Λ_k step
  have hmem : Λ_k ∈ grid := slimTrainSelectReg_mem _ _ _ _ _ grid hgrid
  have hΛpos : 0 < Λ_k := hpos Λ_k hmem
  have hcum : it.cumReg < step.cumReg := by simp [step, slimTrainStep_cumReg, hΛpos]
  have hrep := isMinOn_slimTrainSelectReg_repairedKroneckerSGCVObj Z_M Z_k C_k it.weights
    it.cumReg grid hgrid
  have hfeat := isMinOn_slimTrainSelectReg_featureSGCVObj Z_M Z_k C_k it.weights
    it.cumReg grid hgrid
  refine ⟨hmem, hΛpos, hcum, hrep, hfeat, fun w ↦ ?_⟩
  exact isMinOn_slimTrainStep_weights_vec F y_k c_k Z_M L α γ dirFn it
    (add_pos_of_pos_of_nonneg hΛpos hit)

/-- **Continuous-Interval Adaptive `sGCV` `slimTrain` Step** (Algorithm 3.1 lines 10–15):
selecting `Λ_k` via `slimTrainSelectRegIcc` over `Set.Icc Λ_min Λ_max` yields simultaneous
`sGCV` optimality for both `repairedKroneckerSGCVObj` and `featureSGCVObj` over the entire
compact interval, strict regularization progress (`0 < Λ_k` and `it.cumReg < step.cumReg`), and
unique global optimality of `step.weights.vec` for `slimTrainUnscaledTikObj`. -/
theorem slimTrainStep_selectRegIcc [DecidableEq nTarget] [Nonempty batch] [Nonempty nTarget]
    (γ : ℝ) (dirFn : EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it : SlimTrainIterate nTarget nOut nTheta) (hit : 0 ≤ it.cumReg)
    (Λ_min Λ_max : ℝ) (hle : Λ_min ≤ Λ_max) (hΛ_min : 0 < Λ_min) :
    let Z_k := batchFeatureMatrix F y_k it.theta
    let C_k := batchTargetMatrix c_k
    let Λ_k := slimTrainSelectRegIcc (batchKroneckerMatrix (nTarget := nTarget) Z_M)
      (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
      it.weights.vec it.cumReg Λ_min Λ_max hle (add_pos_of_pos_of_nonneg hΛ_min hit)
    let step := slimTrainStep F y_k c_k Z_M L α Λ_k γ dirFn it
    Λ_k ∈ Set.Icc Λ_min Λ_max ∧ 0 < Λ_k ∧ it.cumReg < step.cumReg ∧
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (Set.Icc Λ_min Λ_max) Λ_k ∧
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (Set.Icc Λ_min Λ_max) Λ_k ∧
      ∀ w : nOut × nTarget → ℝ,
        IsMinOn (slimTrainUnscaledTikObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) it.weights.vec Λ_k it.cumReg) Set.univ w ↔ w = step.weights.vec := by
  intro Z_k C_k Λ_k step
  have hpos := add_pos_of_pos_of_nonneg hΛ_min hit
  have hmem : Λ_k ∈ Set.Icc Λ_min Λ_max :=
    slimTrainSelectRegIcc_mem _ _ _ _ _ Λ_min Λ_max hle hpos
  have hΛpos : 0 < Λ_k := slimTrainSelectRegIcc_pos _ _ _ _ _ hle hpos hΛ_min
  have hcum : it.cumReg < step.cumReg := by simp [step, slimTrainStep_cumReg, hΛpos]
  have hrep := isMinOn_slimTrainSelectRegIcc_repairedKroneckerSGCVObj Z_M Z_k C_k it.weights
    it.cumReg hle hpos
  have hfeat := isMinOn_slimTrainSelectRegIcc_featureSGCVObj Z_M Z_k C_k it.weights
    it.cumReg hle hpos
  refine ⟨hmem, hΛpos, hcum, hrep, hfeat, fun w ↦ ?_⟩
  exact isMinOn_slimTrainStep_weights_vec F y_k c_k Z_M L α γ dirFn it
    (add_pos_of_pos_of_nonneg hΛpos hit)
end StepAPI

/-! ### 3. Rolling-Cache Epoch, Cumulative Regularization, and `γ = 0` One-Epoch Exactness -/

section EpochAPI
variable {K : ℕ} {Y batch nTarget nOut nTheta nReg : Type*}
  [Fintype batch] [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
  [Fintype nTheta] [Fintype nReg]
  (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut) (r : ℕ)
  (y_p : Fin K → batch → Y) (c_p : Fin K → batch → EuclideanSpace ℝ nTarget)
  (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ) (Λ : Fin K → ℝ)

section GeneralLR
variable (γ : ℝ) (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
  (it₀ : SlimTrainIterate nTarget nOut nTheta)
private def slimTrainEpochAux :
    ℕ → SlimTrainIterate nTarget nOut nTheta × (Fin K → Matrix nOut batch ℝ)
  | 0 => (it₀, fun _ ↦ 0)
  | m + 1 =>
    let prev := slimTrainEpochAux m
    if hm : m < K then
      let j : Fin K := ⟨m, hm⟩
      (slimTrainStep F (y_p j) (c_p j)
          (Matrix.of fun l (ib : ↑(NumericalAnalysis.slimTikWindow r j) × batch) ↦
            prev.2 ib.1.1 l ib.2)
          L α (Λ j) γ (dirFn j) prev.1,
        Function.update prev.2 j (batchFeatureMatrix F (y_p j) prev.1.theta))
    else prev

/-- Scheduled-regularization `slimTrain` epoch trajectory maintaining a rolling feature cache
for a given parameter sequence `Λ : Fin K → ℝ` (see `slimTrainSGCVEpoch` and
`slimTrainGridSGCVEpoch` below for Algorithm 3.1 with inline `sGCV` selection). -/
def slimTrainEpoch (m : ℕ) : SlimTrainIterate nTarget nOut nTheta :=
  (slimTrainEpochAux F r y_p c_p L α Λ γ dirFn it₀ m).1
@[simp, grind =] theorem slimTrainEpoch_zero :
    slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ 0 = it₀ := by rfl
private lemma slimTrainEpochAux_cache_eq (m : ℕ) {i : Fin K} (hi : i.val < m) :
    (slimTrainEpochAux F r y_p c_p L α Λ γ dirFn it₀ m).2 i =
      batchFeatureMatrix F (y_p i) (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ i.val).theta := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < K
    · simp only [slimTrainEpochAux, hm, dite_true]
      by_cases him : i.val = m
      · subst him; simp [slimTrainEpoch]
      · rw [Function.update_of_ne (fun h ↦ him (congrArg Fin.val h))]; exact ih (by omega)
    · simp only [slimTrainEpochAux, hm, dite_false]; exact ih (by have := i.2; omega)

/-- Exact single-batch transition along `slimTrainEpoch` using `slimTrainCachedFeatureMemory`. -/
theorem slimTrainEpoch_step (j : Fin K) :
    slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ (j.val + 1) =
      slimTrainStep F (y_p j) (c_p j)
        (slimTrainCachedFeatureMemory r F y_p
          (fun i ↦ (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ i.val).theta) j)
        L α (Λ j) γ (dirFn j) (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ j.val) := by
  simp only [slimTrainEpoch, slimTrainEpochAux, j.2, dite_true]; congr 1; ext l ⟨⟨i, hi⟩, s⟩
  rw [of_apply, slimTrainEpochAux_cache_eq F r y_p c_p L α Λ γ dirFn it₀ j.val
      (NumericalAnalysis.mem_slimTikWindow.mp hi).1, slimTrainCachedFeatureMemory_apply,
    batchFeatureMatrix_apply]; rfl
theorem slimTrainEpoch_cumReg {m : ℕ} (hm : m ≤ K) :
    (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ m).cumReg =
      it₀.cumReg + ∑ i : Fin K with i.val < m, Λ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j : Fin K := ⟨m, Nat.lt_of_succ_le hm⟩
    have hfilt : (Finset.univ.filter fun i : Fin K ↦ i.val < m + 1) =
        insert j (Finset.univ.filter fun i : Fin K ↦ i.val < m) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]; omega
    change (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ (j.val + 1)).cumReg = _
    rw [slimTrainEpoch_step, slimTrainStep_cumReg, ih j.2.le, hfilt,
      Finset.sum_insert (by simp [j])]; ring

/-- **Inductive Cumulative Regularization Identity** and positivity for `it₀.cumReg = 0`. -/
theorem slimTrainEpoch_cumReg_of_zero (hit₀ : it₀.cumReg = 0) :
    (∀ m ≤ K, (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ m).cumReg =
      ∑ i : Fin K with i.val < m, Λ i) ∧
    ((∀ i : Fin K, 0 < Λ i) → ∀ j : Fin K,
      0 < Λ j + (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ j.val).cumReg) := by
  have hcum : ∀ m ≤ K, (slimTrainEpoch F r y_p c_p L α Λ γ dirFn it₀ m).cumReg =
      ∑ i : Fin K with i.val < m, Λ i := fun m hm ↦ by
    rw [slimTrainEpoch_cumReg F r y_p c_p L α Λ γ dirFn it₀ hm, hit₀, zero_add]
  exact ⟨hcum, fun hpos j ↦ hcum j.val j.2.le ▸
    add_pos_of_pos_of_nonneg (hpos j) (Finset.sum_nonneg fun i _ ↦ (hpos i).le)⟩
end GeneralLR

section ZeroLR
variable (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
  (it₀ : SlimTrainIterate nTarget nOut nTheta)
theorem slimTrainEpoch_zero_lr_theta (m : ℕ) :
    (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ m).theta = it₀.theta := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < K
    · change (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ ((⟨m, hm⟩ : Fin K).val + 1)).theta = _
      rw [slimTrainEpoch_step, slimTrainStep_theta, varProSAUpdate_zero_lr, ih]
    · rw [show slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ (m + 1) =
          slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ m by
        simp [slimTrainEpoch, slimTrainEpochAux, hm], ih]
theorem slimTrainEpoch_zero_lr_weights_vec_eq_slimTikTrajectory [DecidableEq nTarget]
    (hit₀ : it₀.cumReg = 0) (idx : Fin (K + 1)) :
    (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ idx.val).weights.vec =
      NumericalAnalysis.slimTikTrajectory
        (fun i ↦ batchKroneckerMatrix (batchFeatureMatrix F (y_p i) it₀.theta))
        (fun i ↦ batchTargetVec (batchTargetMatrix (c_p i))) r Λ it₀.weights.vec idx := by
  induction idx using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_castSucc] at ih
    have hθ_hist : (fun i : Fin K ↦
        (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ i.val).theta) = fun _ ↦ it₀.theta :=
      funext fun i ↦ slimTrainEpoch_zero_lr_theta F r y_p c_p L α Λ dirFn it₀ i.val
    have hcum_j : (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ j.val).cumReg =
        ∑ i : Fin K with i < j, Λ i :=
      (slimTrainEpoch_cumReg_of_zero F r y_p c_p L α Λ 0 dirFn it₀ hit₀).1 j.val j.2.le
    change (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ (j.val + 1)).weights.vec = _
    rw [slimTrainEpoch_step, slimTrainStep_weights, hθ_hist,
      slimTrainEpoch_zero_lr_theta F r y_p c_p L α Λ dirFn it₀ j.val, hcum_j,
      ← sampledTikStep_batchKroneckerMatrix_eq_vec, NumericalAnalysis.slimTikTrajectory_succ, ih,
      Matrix.sampledTikStep_def, Matrix.sampledTikInvCurvature_def, Matrix.sampledTikNormal_def,
      transpose_batchKroneckerMatrix_cached_mul_self, NumericalAnalysis.slimTikStepAt_def,
      NumericalAnalysis.slimTikInvCurvatureAt_def, NumericalAnalysis.slimTikNormalAt_def,
      add_comm (Λ j)]
end ZeroLR

/-- **Zero-Learning-Rate (`γ = 0`) Full-Memory (`K ≤ r + 1`) One-Epoch Exactness**: when `γ = 0`,
`it₀.cumReg = 0`, `K ≤ r + 1`, `0 < K`, and `∀ j, 0 < ∑ i ≤ j, Λ i`, the epoch-end linear weights
equal `(∑ i, C_i Z_i(θ₀)ᵀ) ((∑ i, Λ_i) • 1 + ∑ i, Z_i(θ₀) Z_i(θ₀)ᵀ)⁻¹` independent of `W₀`. -/
theorem slimTrainEpoch_zero_lr_full_memory_weights {r : ℕ}
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (hit₀ : it₀.cumReg = 0)
    (hr : K ≤ r + 1) (hK : 0 < K) (hpos : ∀ j : Fin K, 0 < ∑ i : Fin K with i ≤ j, Λ i) :
    let Z : Fin K → Matrix nOut batch ℝ := fun i ↦ batchFeatureMatrix F (y_p i) it₀.theta
    let C : Fin K → Matrix nTarget batch ℝ := fun i ↦ batchTargetMatrix (c_p i)
    (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ K).weights =
      (∑ i : Fin K, C i * (Z i)ᵀ) *
        ((∑ i : Fin K, Λ i) • (1 : Matrix nOut nOut ℝ) + ∑ i : Fin K, Z i * (Z i)ᵀ)⁻¹ := by
  classical
  intro Z C
  let A : Fin K → Matrix (batch × nTarget) (nOut × nTarget) ℝ := fun i ↦ batchKroneckerMatrix (Z i)
  let b : Fin K → batch × nTarget → ℝ := fun i ↦ batchTargetVec (C i)
  have htr (i : Fin K) : ((Z i)ᵀ ⊗ₖ (1 : Matrix nTarget nTarget ℝ))ᵀ =
      Z i ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by rw [← kroneckerMap_transpose]; simp
  have hvec : (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ K).weights.vec =
      (((∑ i : Fin K, Λ i) • (1 : Matrix (nOut × nTarget) (nOut × nTarget) ℝ) +
        ∑ i : Fin K, (A i)ᵀ * A i)⁻¹) *ᵥ (∑ i : Fin K, (A i)ᵀ *ᵥ b i) := by
    rw [slimTrainEpoch_zero_lr_weights_vec_eq_slimTikTrajectory F r y_p c_p L α Λ dirFn it₀ hit₀
        ⟨K, Nat.lt_succ_self K⟩,
      NumericalAnalysis.slimTikTrajectory_eq_sTikTrajectory_of_le A b hr Λ it₀.weights.vec,
      NumericalAnalysis.sTikTrajectory_last_eq_full_tikhonov A b Λ it₀.weights.vec hK hpos]
  let G : Matrix nOut nOut ℝ :=
    (∑ i : Fin K, Λ i) • (1 : Matrix nOut nOut ℝ) + ∑ i : Fin K, Z i * (Z i)ᵀ
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv]
    simp [G, transpose_add, transpose_smul, transpose_sum, transpose_mul]
  have hkron_sum : ((∑ i : Fin K, Λ i) • (1 : Matrix (nOut × nTarget) (nOut × nTarget) ℝ) +
      ∑ i : Fin K, (A i)ᵀ * A i) = G ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by
    have hAi (i : Fin K) : (A i)ᵀ * A i = (Z i * (Z i)ᵀ) ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by
      rw [show A i = (Z i)ᵀ ⊗ₖ 1 from batchKroneckerMatrix_def (Z i), htr i,
        ← mul_kronecker_mul, Matrix.mul_one]
    ext ⟨l₁, t₁⟩ ⟨l₂, t₂⟩
    by_cases ht : t₁ = t₂ <;> by_cases hl : l₁ = l₂ <;> simp [G, hAi, Matrix.sum_apply, ht, hl]
  let A₀ : Matrix (Σ _ : Fin K, batch) nOut ℝ :=
    NumericalAnalysis.blockStreamMatrix fun i ↦ (Z i)ᵀ
  have hG : Matrix.sampledTikNormal (0 : Matrix Empty nOut ℝ) A₀ (∑ i, Λ i) 0 = G := by
    simp [Matrix.sampledTikNormal_zero_mem, A₀,
      NumericalAnalysis.transpose_blockStreamMatrix_mul_self, G]
  have hinv_kron : (G ⊗ₖ (1 : Matrix nTarget nTarget ℝ))⁻¹ =
      G⁻¹ ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by
    have h := Matrix.sampledTikInvCurvature_kronecker_one (t := nTarget)
      (0 : Matrix Empty nOut ℝ) A₀ (∑ i, Λ i) 0
    rwa [Matrix.sampledTikInvCurvature_def, Matrix.sampledTikNormal_kronecker_one,
      Matrix.sampledTikInvCurvature_def, hG] at h
  have hrhs : (∑ i : Fin K, (A i)ᵀ *ᵥ b i) = (∑ i : Fin K, C i * (Z i)ᵀ).vec := by
    have hbi (i : Fin K) : (A i)ᵀ *ᵥ b i = (C i * (Z i)ᵀ).vec := by
      rw [show A i = (Z i)ᵀ ⊗ₖ 1 from batchKroneckerMatrix_def (Z i),
        show b i = (C i).vec from batchTargetVec_def (C i), htr i, kronecker_mulVec_vec,
        Matrix.one_mul]
    ext lt; simp [hbi, Matrix.vec, Matrix.sum_apply]
  have hvec2 : (slimTrainEpoch F r y_p c_p L α Λ 0 dirFn it₀ K).weights.vec =
      ((∑ i : Fin K, C i * (Z i)ᵀ) * G⁻¹).vec := by
    rw [hvec, hkron_sum, hinv_kron, hrhs, kronecker_mulVec_vec, Matrix.one_mul, hGinv_symm]
  ext r_idx l_idx; exact congrFun hvec2 (l_idx, r_idx)
end EpochAPI

section AdaptiveEpochAPI
variable {K : ℕ} {Y batch nTarget nOut nTheta nReg : Type*}
  [Fintype batch] [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
  [Fintype nTheta] [Fintype nReg]
  (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut) (r : ℕ)
  (y_p : Fin K → batch → Y) (c_p : Fin K → batch → EuclideanSpace ℝ nTarget)
  (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)

section AdaptiveGeneral
variable (regSel : ∀ j : Fin K,
    Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ →
    Matrix nOut batch ℝ → Matrix nTarget batch ℝ → Matrix nTarget nOut ℝ → ℝ → ℝ)
  (γ : ℝ) (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
  (it₀ : SlimTrainIterate nTarget nOut nTheta)

private def slimTrainAdaptiveEpochAux :
    ℕ → SlimTrainIterate nTarget nOut nTheta × (Fin K → Matrix nOut batch ℝ)
  | 0 => (it₀, fun _ ↦ 0)
  | m + 1 =>
    let prev := slimTrainAdaptiveEpochAux m
    if hm : m < K then
      let j : Fin K := ⟨m, hm⟩
      let Z_M : Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ :=
        Matrix.of fun l ib ↦ prev.2 ib.1.1 l ib.2
      let Z_k := batchFeatureMatrix F (y_p j) prev.1.theta
      let C_k := batchTargetMatrix (c_p j)
      let Λ_k := regSel j Z_M Z_k C_k prev.1.weights prev.1.cumReg
      (slimTrainStep F (y_p j) (c_p j) Z_M L α Λ_k γ (dirFn j) prev.1,
        Function.update prev.2 j Z_k)
    else prev

/-- Adaptive-regularization `slimTrain` epoch trajectory (Algorithm 3.1 lines 6–16) invoking
`regSel` inline at each mini-batch step while maintaining the rolling feature cache. -/
def slimTrainAdaptiveEpoch (m : ℕ) : SlimTrainIterate nTarget nOut nTheta :=
  (slimTrainAdaptiveEpochAux F r y_p c_p L α regSel γ dirFn it₀ m).1

@[simp, grind =] theorem slimTrainAdaptiveEpoch_zero :
    slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ 0 = it₀ := by rfl

/-- Endogenous regularization parameter `Λ_j` selected inline at step `j : Fin K` along
`slimTrainAdaptiveEpoch`. -/
def slimTrainAdaptiveSchedule (j : Fin K) : ℝ :=
  let it := slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ j.val
  let Z_M := slimTrainCachedFeatureMemory r F y_p
    (fun i ↦ (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ i.val).theta) j
  regSel j Z_M (batchFeatureMatrix F (y_p j) it.theta) (batchTargetMatrix (c_p j))
    it.weights it.cumReg

theorem slimTrainAdaptiveSchedule_def (j : Fin K) :
    slimTrainAdaptiveSchedule F r y_p c_p L α regSel γ dirFn it₀ j =
      let it := slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ j.val
      let Z_M := slimTrainCachedFeatureMemory r F y_p
        (fun i ↦ (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ i.val).theta) j
      regSel j Z_M (batchFeatureMatrix F (y_p j) it.theta) (batchTargetMatrix (c_p j))
        it.weights it.cumReg := by rfl

private lemma slimTrainAdaptiveEpochAux_cache_eq (m : ℕ) {i : Fin K} (hi : i.val < m) :
    (slimTrainAdaptiveEpochAux F r y_p c_p L α regSel γ dirFn it₀ m).2 i =
      batchFeatureMatrix F (y_p i)
        (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ i.val).theta := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < K
    · simp only [slimTrainAdaptiveEpochAux, hm, dite_true]
      by_cases him : i.val = m
      · subst him; simp [slimTrainAdaptiveEpoch]
      · rw [Function.update_of_ne (fun h ↦ him (congrArg Fin.val h))]; exact ih (by omega)
    · simp only [slimTrainAdaptiveEpochAux, hm, dite_false]; exact ih (by have := i.2; omega)

private lemma slimTrainAdaptiveEpochAux_mem_eq (j : Fin K) :
    Matrix.of (fun l (ib : ↑(NumericalAnalysis.slimTikWindow r j) × batch) ↦
        (slimTrainAdaptiveEpochAux F r y_p c_p L α regSel γ dirFn it₀ j.val).2 ib.1.1 l ib.2) =
      slimTrainCachedFeatureMemory r F y_p
        (fun i ↦ (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ i.val).theta) j := by
  ext l ⟨⟨i, hi⟩, s⟩
  rw [of_apply, slimTrainAdaptiveEpochAux_cache_eq F r y_p c_p L α regSel γ dirFn it₀ j.val
      (NumericalAnalysis.mem_slimTikWindow.mp hi).1, slimTrainCachedFeatureMemory_apply,
    batchFeatureMatrix_apply]

/-- Exact single-batch transition along `slimTrainAdaptiveEpoch` using
`slimTrainCachedFeatureMemory` and `slimTrainAdaptiveSchedule`. -/
theorem slimTrainAdaptiveEpoch_step (j : Fin K) :
    slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ (j.val + 1) =
      slimTrainStep F (y_p j) (c_p j)
        (slimTrainCachedFeatureMemory r F y_p
          (fun i ↦ (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ i.val).theta) j)
        L α (slimTrainAdaptiveSchedule F r y_p c_p L α regSel γ dirFn it₀ j) γ (dirFn j)
        (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ j.val) := by
  have hmem := slimTrainAdaptiveEpochAux_mem_eq F r y_p c_p L α regSel γ dirFn it₀ j
  change (slimTrainAdaptiveEpochAux F r y_p c_p L α regSel γ dirFn it₀ (j.val + 1)).1 = _
  rw [slimTrainAdaptiveEpochAux]
  simp only [j.2, dite_true]
  change slimTrainStep F (y_p j) (c_p j)
    (Matrix.of fun l (ib : ↑(NumericalAnalysis.slimTikWindow r j) × batch) ↦
      (slimTrainAdaptiveEpochAux F r y_p c_p L α regSel γ dirFn it₀ j.val).2 ib.1.1 l ib.2)
    L α _ γ (dirFn j) _ = _
  rw [hmem]
  rfl

private lemma slimTrainAdaptiveEpochAux_eq_slimTrainEpochAux (m : ℕ) :
    slimTrainAdaptiveEpochAux F r y_p c_p L α regSel γ dirFn it₀ m =
      slimTrainEpochAux F r y_p c_p L α
        (slimTrainAdaptiveSchedule F r y_p c_p L α regSel γ dirFn it₀) γ dirFn it₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < K
    · let j : Fin K := ⟨m, hm⟩
      have hmem := slimTrainAdaptiveEpochAux_mem_eq F r y_p c_p L α regSel γ dirFn it₀ j
      simp only [slimTrainAdaptiveEpochAux, slimTrainEpochAux, hm, dite_true]
      rw [← ih]
      change (slimTrainStep F (y_p j) (c_p j) _ L α _ γ (dirFn j) _, _) =
        (slimTrainStep F (y_p j) (c_p j) _ L α
          (slimTrainAdaptiveSchedule F r y_p c_p L α regSel γ dirFn it₀ j) γ (dirFn j) _, _)
      dsimp only [slimTrainAdaptiveSchedule]
      rw [hmem]
      rfl
    · simp only [slimTrainAdaptiveEpochAux, slimTrainEpochAux, hm, dite_false, ih]

/-- **Equivalence with Scheduled `slimTrainEpoch`**: `slimTrainAdaptiveEpoch` coincides at every
step with `slimTrainEpoch` evaluated at its endogenously generated schedule
`slimTrainAdaptiveSchedule`. -/
theorem slimTrainAdaptiveEpoch_eq_slimTrainEpoch (m : ℕ) :
    slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ m =
      slimTrainEpoch F r y_p c_p L α
        (slimTrainAdaptiveSchedule F r y_p c_p L α regSel γ dirFn it₀) γ dirFn it₀ m :=
  congrArg Prod.fst (slimTrainAdaptiveEpochAux_eq_slimTrainEpochAux F r y_p c_p L α regSel γ
    dirFn it₀ m)

theorem slimTrainAdaptiveEpoch_cumReg {m : ℕ} (hm : m ≤ K) :
    (slimTrainAdaptiveEpoch F r y_p c_p L α regSel γ dirFn it₀ m).cumReg =
      it₀.cumReg + ∑ i : Fin K with i.val < m,
        slimTrainAdaptiveSchedule F r y_p c_p L α regSel γ dirFn it₀ i := by
  rw [slimTrainAdaptiveEpoch_eq_slimTrainEpoch, slimTrainEpoch_cumReg _ _ _ _ _ _ _ _ _ _ hm]
end AdaptiveGeneral

section InlineSGCVEpoch
variable [DecidableEq nTarget]

/-- Inline continuous compact-interval `sGCV` step selector (Eq. (3.4), Algorithm 3.1
line 10) over `Set.Icc Λ_min Λ_max`. -/
def slimTrainSGCVStepSelector [Nonempty batch] [Nonempty nTarget] (Λ_min Λ_max : ℝ) (j : Fin K)
    (Z_M : Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ)
    (Z_k : Matrix nOut batch ℝ) (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ_prev : ℝ) : ℝ :=
  if h : Λ_min ≤ Λ_max ∧ 0 < Λ_min + Λ_prev then
    slimTrainSelectRegIcc (batchKroneckerMatrix (nTarget := nTarget) Z_M)
      (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
      W_prev.vec Λ_prev Λ_min Λ_max h.1 h.2
  else Λ_min

theorem slimTrainSGCVStepSelector_def [Nonempty batch] [Nonempty nTarget] (Λ_min Λ_max : ℝ)
    (j : Fin K) (Z_M : Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ)
    (Z_k : Matrix nOut batch ℝ) (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ_prev : ℝ) :
    slimTrainSGCVStepSelector r Λ_min Λ_max j Z_M Z_k C_k W_prev Λ_prev =
      if h : Λ_min ≤ Λ_max ∧ 0 < Λ_min + Λ_prev then
        slimTrainSelectRegIcc (batchKroneckerMatrix (nTarget := nTarget) Z_M)
          (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
          W_prev.vec Λ_prev Λ_min Λ_max h.1 h.2
      else Λ_min := by rfl

/-- Algorithm 3.1 (lines 6–16) full-epoch `slimTrain` trajectory with
inline continuous-interval `sGCV` regularization selection on `Set.Icc Λ_min Λ_max`. -/
def slimTrainSGCVEpoch [Nonempty batch] [Nonempty nTarget] (Λ_min Λ_max γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (m : ℕ) :
    SlimTrainIterate nTarget nOut nTheta :=
  slimTrainAdaptiveEpoch F r y_p c_p L α (slimTrainSGCVStepSelector r Λ_min Λ_max) γ dirFn it₀ m

theorem slimTrainSGCVEpoch_def [Nonempty batch] [Nonempty nTarget] (Λ_min Λ_max γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (m : ℕ) :
    slimTrainSGCVEpoch F r y_p c_p L α Λ_min Λ_max γ dirFn it₀ m =
      slimTrainAdaptiveEpoch F r y_p c_p L α
        (slimTrainSGCVStepSelector r Λ_min Λ_max) γ dirFn it₀ m := by rfl

@[simp, grind =] theorem slimTrainSGCVEpoch_zero [Nonempty batch] [Nonempty nTarget]
    (Λ_min Λ_max γ : ℝ) (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) :
    slimTrainSGCVEpoch F r y_p c_p L α Λ_min Λ_max γ dirFn it₀ 0 = it₀ := by rfl

/-- Endogenous `sGCV`-selected regularization parameter `Λ_j` at mini-batch `j : Fin K` along
`slimTrainSGCVEpoch`. -/
def slimTrainSGCVSchedule [Nonempty batch] [Nonempty nTarget] (Λ_min Λ_max γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (j : Fin K) : ℝ :=
  slimTrainAdaptiveSchedule F r y_p c_p L α (slimTrainSGCVStepSelector r Λ_min Λ_max) γ dirFn it₀ j

theorem slimTrainSGCVSchedule_def [Nonempty batch] [Nonempty nTarget] (Λ_min Λ_max γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (j : Fin K) :
    slimTrainSGCVSchedule F r y_p c_p L α Λ_min Λ_max γ dirFn it₀ j =
      slimTrainAdaptiveSchedule F r y_p c_p L α
        (slimTrainSGCVStepSelector r Λ_min Λ_max) γ dirFn it₀ j := by rfl

theorem slimTrainSGCVEpoch_eq_slimTrainEpoch [Nonempty batch] [Nonempty nTarget]
    (Λ_min Λ_max γ : ℝ) (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (m : ℕ) :
    slimTrainSGCVEpoch F r y_p c_p L α Λ_min Λ_max γ dirFn it₀ m =
      slimTrainEpoch F r y_p c_p L α
        (slimTrainSGCVSchedule F r y_p c_p L α Λ_min Λ_max γ dirFn it₀) γ dirFn it₀ m :=
  slimTrainAdaptiveEpoch_eq_slimTrainEpoch F r y_p c_p L α
    (slimTrainSGCVStepSelector r Λ_min Λ_max) γ dirFn it₀ m

private lemma slimTrainSGCVStepSelector_nonneg [Nonempty batch] [Nonempty nTarget]
    {Λ_min Λ_max : ℝ} (hΛ_min : 0 ≤ Λ_min) (j : Fin K)
    (Z_M : Matrix nOut (↑(NumericalAnalysis.slimTikWindow r j) × batch) ℝ)
    (Z_k : Matrix nOut batch ℝ) (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ_prev : ℝ) :
    0 ≤ slimTrainSGCVStepSelector r Λ_min Λ_max j Z_M Z_k C_k W_prev Λ_prev := by
  unfold slimTrainSGCVStepSelector
  split_ifs with h
  · exact hΛ_min.trans (slimTrainSelectRegIcc_mem _ _ _ _ _ Λ_min Λ_max h.1 h.2).1
  · exact hΛ_min

theorem slimTrainSGCVEpoch_cumReg_nonneg [Nonempty batch] [Nonempty nTarget]
    {Λ_min Λ_max : ℝ} (hΛ_min : 0 ≤ Λ_min) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    {it₀ : SlimTrainIterate nTarget nOut nTheta} (hit₀ : 0 ≤ it₀.cumReg) (m : ℕ) :
    0 ≤ (slimTrainSGCVEpoch F r y_p c_p L α Λ_min Λ_max γ dirFn it₀ m).cumReg := by
  induction m with
  | zero => simpa using hit₀
  | succ m ih =>
    by_cases hm : m < K
    · let j : Fin K := ⟨m, hm⟩
      change 0 ≤ (slimTrainAdaptiveEpoch F r y_p c_p L α
        (slimTrainSGCVStepSelector r Λ_min Λ_max) γ dirFn it₀ (j.val + 1)).cumReg
      rw [slimTrainAdaptiveEpoch_step, slimTrainStep_cumReg]
      exact add_nonneg ih (slimTrainSGCVStepSelector_nonneg r hΛ_min j _ _ _ _ _)
    · simpa [slimTrainSGCVEpoch, slimTrainAdaptiveEpoch, slimTrainAdaptiveEpochAux, hm] using ih

/-- **Algorithm 3.1 Inline-`sGCV` Stepwise Specification (`slimTrainSGCVEpoch`)**: for every
mini-batch `j : Fin K`, `slimTrainSGCVEpoch` computes the cached memory `Z_M`, selects `Λ_j`
inline as a continuous `Set.Icc Λ_min Λ_max` minimizer of both `repairedKroneckerSGCVObj` and
`featureSGCVObj`, strictly increases cumulative regularization, and updates `weights` to the
unique global minimizer of `slimTrainUnscaledTikObj`. -/
theorem slimTrainSGCVEpoch_step_spec [Nonempty batch] [Nonempty nTarget]
    {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max) (hΛ_min : 0 < Λ_min) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    {it₀ : SlimTrainIterate nTarget nOut nTheta} (hit₀ : 0 ≤ it₀.cumReg) (j : Fin K) :
    let ep := slimTrainSGCVEpoch F r y_p c_p L α Λ_min Λ_max γ dirFn it₀
    let it := ep j.val
    let next := ep (j.val + 1)
    let Z_M := slimTrainCachedFeatureMemory r F y_p (fun i ↦ (ep i.val).theta) j
    let Z_k := batchFeatureMatrix F (y_p j) it.theta
    let C_k := batchTargetMatrix (c_p j)
    let Λ_j := slimTrainSGCVSchedule F r y_p c_p L α Λ_min Λ_max γ dirFn it₀ j
    next = slimTrainStep F (y_p j) (c_p j) Z_M L α Λ_j γ (dirFn j) it ∧
      Λ_j ∈ Set.Icc Λ_min Λ_max ∧ 0 < Λ_j ∧ it.cumReg < next.cumReg ∧
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (Set.Icc Λ_min Λ_max) Λ_j ∧
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (Set.Icc Λ_min Λ_max) Λ_j ∧
      ∀ w : nOut × nTarget → ℝ,
        IsMinOn (slimTrainUnscaledTikObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) it.weights.vec Λ_j it.cumReg) Set.univ w ↔ w = next.weights.vec := by
  intro ep it next Z_M Z_k C_k Λ_j
  have hit_j : 0 ≤ it.cumReg :=
    slimTrainSGCVEpoch_cumReg_nonneg F r y_p c_p L α hΛ_min.le γ dirFn hit₀ j.val
  have hpos_j : 0 < Λ_min + it.cumReg := add_pos_of_pos_of_nonneg hΛ_min hit_j
  have hΛ_eq : Λ_j = slimTrainSelectRegIcc (batchKroneckerMatrix (nTarget := nTarget) Z_M)
      (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
      it.weights.vec it.cumReg Λ_min Λ_max hle hpos_j := by
    dsimp only [Λ_j, slimTrainSGCVSchedule, slimTrainAdaptiveSchedule, slimTrainSGCVStepSelector,
      ep, slimTrainSGCVEpoch, it, Z_M, Z_k, C_k]
    split_ifs with h
    · rfl
    · exact absurd ⟨hle, hpos_j⟩ h
  have hstep : next = slimTrainStep F (y_p j) (c_p j) Z_M L α Λ_j γ (dirFn j) it :=
    slimTrainAdaptiveEpoch_step F r y_p c_p L α (slimTrainSGCVStepSelector r Λ_min Λ_max)
      γ dirFn it₀ j
  have hspec := slimTrainStep_selectRegIcc F (y_p j) (c_p j) Z_M L α γ (dirFn j) it hit_j
    Λ_min Λ_max hle hΛ_min
  dsimp only at hspec
  rw [← hΛ_eq, ← hstep] at hspec
  exact ⟨hstep, hspec⟩

/-- **Zero-Learning-Rate (`γ = 0`) Full-Memory Exactness for Inline-`sGCV` `slimTrainSGCVEpoch`**:
when `γ = 0`, `it₀.cumReg = 0`, `0 < Λ_min ≤ Λ_max`, `K ≤ r + 1`, and `0 < K`, the epoch-end
linear weights equal the exact full-epoch Tikhonov solution with `λ = ∑ i, Λ_i` where `Λ_i` is
the inline `sGCV`-selected schedule. -/
theorem slimTrainSGCVEpoch_zero_lr_full_memory_weights [Nonempty batch] [Nonempty nTarget]
    {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max) (hΛ_min : 0 < Λ_min)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (hit₀ : it₀.cumReg = 0)
    (hr : K ≤ r + 1) (hK : 0 < K) :
    let Λ := slimTrainSGCVSchedule F r y_p c_p L α Λ_min Λ_max 0 dirFn it₀
    let Z : Fin K → Matrix nOut batch ℝ := fun i ↦ batchFeatureMatrix F (y_p i) it₀.theta
    let C : Fin K → Matrix nTarget batch ℝ := fun i ↦ batchTargetMatrix (c_p i)
    (slimTrainSGCVEpoch F r y_p c_p L α Λ_min Λ_max 0 dirFn it₀ K).weights =
      (∑ i : Fin K, C i * (Z i)ᵀ) *
        ((∑ i : Fin K, Λ i) • (1 : Matrix nOut nOut ℝ) + ∑ i : Fin K, Z i * (Z i)ᵀ)⁻¹ := by
  intro Λ Z C
  have hpos : ∀ j : Fin K, 0 < ∑ i : Fin K with i ≤ j, Λ i := fun j ↦
    Finset.sum_pos
      (fun i _ ↦ (slimTrainSGCVEpoch_step_spec F r y_p c_p L α hle hΛ_min 0 dirFn
        hit₀.ge i).2.2.1)
      ⟨j, by simp⟩
  rw [slimTrainSGCVEpoch_eq_slimTrainEpoch]
  exact slimTrainEpoch_zero_lr_full_memory_weights F y_p c_p L α Λ dirFn it₀ hit₀ hr hK hpos

/-- Algorithm 3.1 (lines 6–16) epoch trajectory using finite-grid inline
`sGCV` regularization selection (`slimTrainSelectReg`) over `grid`. -/
def slimTrainGridSGCVEpoch (grid : Finset ℝ) (hgrid : grid.Nonempty) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (m : ℕ) :
    SlimTrainIterate nTarget nOut nTheta :=
  slimTrainAdaptiveEpoch F r y_p c_p L α
    (fun _ Z_M Z_k C_k W_prev Λ_prev ↦
      slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
        W_prev.vec Λ_prev grid hgrid)
    γ dirFn it₀ m

theorem slimTrainGridSGCVEpoch_def (grid : Finset ℝ) (hgrid : grid.Nonempty) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (m : ℕ) :
    slimTrainGridSGCVEpoch F r y_p c_p L α grid hgrid γ dirFn it₀ m =
      slimTrainAdaptiveEpoch F r y_p c_p L α
        (fun _ Z_M Z_k C_k W_prev Λ_prev ↦
          slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
            (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
            W_prev.vec Λ_prev grid hgrid)
        γ dirFn it₀ m := by rfl

@[simp, grind =] theorem slimTrainGridSGCVEpoch_zero (grid : Finset ℝ) (hgrid : grid.Nonempty)
    (γ : ℝ) (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) :
    slimTrainGridSGCVEpoch F r y_p c_p L α grid hgrid γ dirFn it₀ 0 = it₀ := by rfl

/-- Endogenous finite-grid `sGCV` schedule selected inline along `slimTrainGridSGCVEpoch`. -/
def slimTrainGridSGCVSchedule (grid : Finset ℝ) (hgrid : grid.Nonempty) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (j : Fin K) : ℝ :=
  slimTrainAdaptiveSchedule F r y_p c_p L α
    (fun _ Z_M Z_k C_k W_prev Λ_prev ↦
      slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
        W_prev.vec Λ_prev grid hgrid)
    γ dirFn it₀ j

theorem slimTrainGridSGCVSchedule_def (grid : Finset ℝ) (hgrid : grid.Nonempty) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (j : Fin K) :
    slimTrainGridSGCVSchedule F r y_p c_p L α grid hgrid γ dirFn it₀ j =
      slimTrainAdaptiveSchedule F r y_p c_p L α
        (fun _ Z_M Z_k C_k W_prev Λ_prev ↦
          slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
            (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
            W_prev.vec Λ_prev grid hgrid)
        γ dirFn it₀ j := by rfl

theorem slimTrainGridSGCVEpoch_eq_slimTrainEpoch (grid : Finset ℝ) (hgrid : grid.Nonempty) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (m : ℕ) :
    slimTrainGridSGCVEpoch F r y_p c_p L α grid hgrid γ dirFn it₀ m =
      slimTrainEpoch F r y_p c_p L α
        (slimTrainGridSGCVSchedule F r y_p c_p L α grid hgrid γ dirFn it₀) γ dirFn it₀ m :=
  slimTrainAdaptiveEpoch_eq_slimTrainEpoch F r y_p c_p L α _ γ dirFn it₀ m

theorem slimTrainGridSGCVEpoch_cumReg_nonneg {grid : Finset ℝ} (hgrid : grid.Nonempty)
    (hpos : ∀ Λ ∈ grid, 0 < Λ) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    {it₀ : SlimTrainIterate nTarget nOut nTheta} (hit₀ : 0 ≤ it₀.cumReg) (m : ℕ) :
    0 ≤ (slimTrainGridSGCVEpoch F r y_p c_p L α grid hgrid γ dirFn it₀ m).cumReg := by
  induction m with
  | zero => simpa using hit₀
  | succ m ih =>
    by_cases hm : m < K
    · let j : Fin K := ⟨m, hm⟩
      change 0 ≤ (slimTrainAdaptiveEpoch F r y_p c_p L α _ γ dirFn it₀ (j.val + 1)).cumReg
      rw [slimTrainAdaptiveEpoch_step, slimTrainStep_cumReg]
      exact add_nonneg ih (slimTrainSelectReg_pos _ _ _ _ _ grid hgrid hpos).le
    · simpa [slimTrainGridSGCVEpoch, slimTrainAdaptiveEpoch, slimTrainAdaptiveEpochAux, hm] using
        ih

/-- **Algorithm 3.1 Finite-Grid Inline-`sGCV` Stepwise Specification**
(`slimTrainGridSGCVEpoch`). -/
theorem slimTrainGridSGCVEpoch_step_spec [Nonempty nTarget]
    {grid : Finset ℝ} (hgrid : grid.Nonempty) (hpos : ∀ Λ ∈ grid, 0 < Λ) (γ : ℝ)
    (dirFn : Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    {it₀ : SlimTrainIterate nTarget nOut nTheta} (hit₀ : 0 ≤ it₀.cumReg) (j : Fin K) :
    let ep := slimTrainGridSGCVEpoch F r y_p c_p L α grid hgrid γ dirFn it₀
    let it := ep j.val
    let next := ep (j.val + 1)
    let Z_M := slimTrainCachedFeatureMemory r F y_p (fun i ↦ (ep i.val).theta) j
    let Z_k := batchFeatureMatrix F (y_p j) it.theta
    let C_k := batchTargetMatrix (c_p j)
    let Λ_j := slimTrainGridSGCVSchedule F r y_p c_p L α grid hgrid γ dirFn it₀ j
    next = slimTrainStep F (y_p j) (c_p j) Z_M L α Λ_j γ (dirFn j) it ∧
      Λ_j ∈ grid ∧ 0 < Λ_j ∧ it.cumReg < next.cumReg ∧
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (grid : Set ℝ) Λ_j ∧
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (grid : Set ℝ) Λ_j ∧
      ∀ w : nOut × nTarget → ℝ,
        IsMinOn (slimTrainUnscaledTikObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) it.weights.vec Λ_j it.cumReg) Set.univ w ↔ w = next.weights.vec := by
  intro ep it next Z_M Z_k C_k Λ_j
  have hit_j : 0 ≤ it.cumReg :=
    slimTrainGridSGCVEpoch_cumReg_nonneg F r y_p c_p L α hgrid hpos γ dirFn hit₀ j.val
  have hΛ_eq : Λ_j = slimTrainSelectReg (batchKroneckerMatrix (nTarget := nTarget) Z_M)
      (batchKroneckerMatrix (nTarget := nTarget) Z_k) (batchTargetVec C_k)
      it.weights.vec it.cumReg grid hgrid := rfl
  have hstep : next = slimTrainStep F (y_p j) (c_p j) Z_M L α Λ_j γ (dirFn j) it :=
    slimTrainAdaptiveEpoch_step F r y_p c_p L α _ γ dirFn it₀ j
  have hspec := slimTrainStep_selectReg F (y_p j) (c_p j) Z_M L α γ (dirFn j) it hit_j grid
    hgrid hpos
  dsimp only at hspec
  rw [← hΛ_eq, ← hstep] at hspec
  exact ⟨hstep, hspec⟩
end InlineSGCVEpoch

section MultiEpoch
variable [DecidableEq nTarget] [Nonempty batch] [Nonempty nTarget]

/-- Full multi-epoch `slimTrain` outer loop (Algorithm 3.1 lines 4–16), iterating
`slimTrainSGCVEpoch` across per-epoch mini-batch partitions `(y_ep e, c_ep e)`. -/
def slimTrainSGCVMultiEpoch
    (y_ep : ℕ → Fin K → batch → Y)
    (c_ep : ℕ → Fin K → batch → EuclideanSpace ℝ nTarget)
    (Λ_min Λ_max γ : ℝ)
    (dirFn : ℕ → Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) : ℕ → SlimTrainIterate nTarget nOut nTheta
  | 0 => it₀
  | e + 1 =>
    slimTrainSGCVEpoch F r (y_ep e) (c_ep e) L α Λ_min Λ_max γ (dirFn e)
      (slimTrainSGCVMultiEpoch y_ep c_ep Λ_min Λ_max γ dirFn it₀ e) K

@[simp, grind =] theorem slimTrainSGCVMultiEpoch_zero
    (y_ep : ℕ → Fin K → batch → Y)
    (c_ep : ℕ → Fin K → batch → EuclideanSpace ℝ nTarget)
    (Λ_min Λ_max γ : ℝ)
    (dirFn : ℕ → Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) :
    slimTrainSGCVMultiEpoch F r L α y_ep c_ep Λ_min Λ_max γ dirFn it₀ 0 = it₀ := by rfl

@[simp, grind =] theorem slimTrainSGCVMultiEpoch_succ
    (y_ep : ℕ → Fin K → batch → Y)
    (c_ep : ℕ → Fin K → batch → EuclideanSpace ℝ nTarget)
    (Λ_min Λ_max γ : ℝ)
    (dirFn : ℕ → Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    (it₀ : SlimTrainIterate nTarget nOut nTheta) (e : ℕ) :
    slimTrainSGCVMultiEpoch F r L α y_ep c_ep Λ_min Λ_max γ dirFn it₀ (e + 1) =
      slimTrainSGCVEpoch F r (y_ep e) (c_ep e) L α Λ_min Λ_max γ (dirFn e)
        (slimTrainSGCVMultiEpoch F r L α y_ep c_ep Λ_min Λ_max γ dirFn it₀ e) K := by rfl

theorem slimTrainSGCVMultiEpoch_cumReg_nonneg
    (y_ep : ℕ → Fin K → batch → Y)
    (c_ep : ℕ → Fin K → batch → EuclideanSpace ℝ nTarget)
    {Λ_min Λ_max : ℝ} (hΛ_min : 0 ≤ Λ_min) (γ : ℝ)
    (dirFn : ℕ → Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    {it₀ : SlimTrainIterate nTarget nOut nTheta} (hit₀ : 0 ≤ it₀.cumReg) (e : ℕ) :
    0 ≤ (slimTrainSGCVMultiEpoch F r L α y_ep c_ep Λ_min Λ_max γ dirFn it₀ e).cumReg := by
  induction e with
  | zero => simpa using hit₀
  | succ e ih =>
    exact slimTrainSGCVEpoch_cumReg_nonneg F r (y_ep e) (c_ep e) L α hΛ_min γ (dirFn e) ih K

/-- **Algorithm 3.1 Multi-Epoch Batch Specification**: at every epoch `e : ℕ` and mini-batch
`j : Fin K`, `slimTrainSGCVMultiEpoch` executes an inline continuous-interval `sGCV` + `slimTik`
step satisfying all optimality and regularization-progress invariants of
`slimTrainSGCVEpoch_step_spec`. -/
theorem slimTrainSGCVMultiEpoch_batch_spec
    (y_ep : ℕ → Fin K → batch → Y)
    (c_ep : ℕ → Fin K → batch → EuclideanSpace ℝ nTarget)
    {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max) (hΛ_min : 0 < Λ_min) (γ : ℝ)
    (dirFn : ℕ → Fin K → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta)
    {it₀ : SlimTrainIterate nTarget nOut nTheta} (hit₀ : 0 ≤ it₀.cumReg) (e : ℕ) (j : Fin K) :
    let it_e := slimTrainSGCVMultiEpoch F r L α y_ep c_ep Λ_min Λ_max γ dirFn it₀ e
    let ep := slimTrainSGCVEpoch F r (y_ep e) (c_ep e) L α Λ_min Λ_max γ (dirFn e) it_e
    let it := ep j.val
    let next := ep (j.val + 1)
    let Z_M := slimTrainCachedFeatureMemory r F (y_ep e) (fun i ↦ (ep i.val).theta) j
    let Z_k := batchFeatureMatrix F (y_ep e j) it.theta
    let C_k := batchTargetMatrix (c_ep e j)
    let Λ_j := slimTrainSGCVSchedule F r (y_ep e) (c_ep e) L α Λ_min Λ_max γ (dirFn e) it_e j
    next = slimTrainStep F (y_ep e j) (c_ep e j) Z_M L α Λ_j γ (dirFn e j) it ∧
      Λ_j ∈ Set.Icc Λ_min Λ_max ∧ 0 < Λ_j ∧ it.cumReg < next.cumReg ∧
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (Set.Icc Λ_min Λ_max) Λ_j ∧
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k it.weights Λ it.cumReg)
        (Set.Icc Λ_min Λ_max) Λ_j ∧
      ∀ w : nOut × nTarget → ℝ,
        IsMinOn (slimTrainUnscaledTikObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) it.weights.vec Λ_j it.cumReg) Set.univ w ↔ w = next.weights.vec :=
  slimTrainSGCVEpoch_step_spec F r (y_ep e) (c_ep e) L α hle hΛ_min γ (dirFn e)
    (slimTrainSGCVMultiEpoch_cumReg_nonneg F r L α y_ep c_ep hΛ_min.le γ dirFn hit₀ e) j
end MultiEpoch
end AdaptiveEpochAPI

/-! ### 4. Concrete `Fin 2` Separation Witness (Cached vs Recomputed vs Fixed-`θ₁`) -/

section FinTwoWitness
private def diag2 (d₀ d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = j then (if i = 0 then d₀ else d₁) else 0
private def row0Const2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i _ ↦ if i = 0 then a else 0
private def e00Mat2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 0 ∧ j = 0 then a else 0
private lemma inv_diag2 {d₀ d₁ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (diag2 d₀ d₁)⁻¹ = diag2 d₀⁻¹ d₁⁻¹ :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag2, Matrix.mul_apply, h₀, h₁])
private lemma row0Const2_mul_transpose (a b : ℝ) :
    row0Const2 a * (row0Const2 b)ᵀ = e00Mat2 (2 * a * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [row0Const2, e00Mat2, Matrix.mul_apply]; ring
private lemma cached_mem1_mul_transpose
    (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y_p : Fin 2 → Fin 2 → Fin 2) (θ_h : Fin 2 → EuclideanSpace ℝ (Fin 2)) {a : ℝ}
    (h0 : batchFeatureMatrix F (y_p 0) (θ_h 0) = row0Const2 a) :
    slimTrainCachedFeatureMemory 1 F y_p θ_h 1 *
      (slimTrainCachedFeatureMemory 1 F y_p θ_h 1)ᵀ = e00Mat2 (2 * a * a) := by
  have hwin1 : NumericalAnalysis.slimTikWindow 1 (1 : Fin 2) = {0} := by
    ext i; fin_cases i <;> simp
  ext l₁ l₂; simp only [Matrix.mul_apply, transpose_apply, slimTrainCachedFeatureMemory_def,
    of_apply, Fintype.sum_prod_type, Finset.univ_eq_attach]
  rw [Finset.sum_attach (NumericalAnalysis.slimTikWindow 1 (1 : Fin 2)) fun i ↦
      ∑ s : Fin 2, batchFeatureMatrix F (y_p i) (θ_h i) l₁ s *
        batchFeatureMatrix F (y_p i) (θ_h i) l₂ s, hwin1, Finset.sum_singleton, h0]
  fin_cases l₁ <;> fin_cases l₂ <;> simp [row0Const2, e00Mat2]; ring
private lemma step_row0 {mem : Type*} [Fintype mem] {M : Matrix (Fin 2) mem ℝ} {c a w₀ Λ_p : ℝ}
    (hM : M * Mᵀ = e00Mat2 c) (h1 : 1 + Λ_p + c + 2 ≠ 0) (h2 : 1 + Λ_p ≠ 0) :
    slimTrainMatrixWeightStep M (row0Const2 1) (row0Const2 a) (e00Mat2 w₀) 1 Λ_p =
      e00Mat2 (w₀ - (3 * w₀ - 2 * a) * (1 + Λ_p + c + 2)⁻¹) := by
  have hN : Matrix.sampledTikNormal Mᵀ (row0Const2 1)ᵀ 1 Λ_p =
      diag2 (1 + Λ_p + c + 2) (1 + Λ_p) := by
    rw [Matrix.sampledTikNormal_def, transpose_transpose, transpose_transpose, hM,
      row0Const2_mul_transpose]
    ext l₁ l₂; fin_cases l₁ <;> fin_cases l₂ <;> simp [diag2, e00Mat2]; ring
  rw [slimTrainMatrixWeightStep_def, Matrix.sampledTikInvCurvature_def, hN, inv_diag2 h1 h2]
  ext r l; fin_cases r <;> fin_cases l <;>
    simp [-mul_eq_mul_right_iff, row0Const2, diag2, e00Mat2, Matrix.mul_apply]; ring

/-- **Concrete `Fin 2` Separation Witness (`slimTrain` vs Recomputed `slimTik` vs Fixed-`θ₁`
`slimTik`)**: on a 2-batch, `r = 1` nonlinear problem over `Fin 2` with learning rate `γ = 1 ≠ 0`,
`θ₁ = ![3, 0] ≠ ![1, 0] = θ₀`, and the step-2 cached-memory `slimTrain` linear weights (`1`),
recomputed-memory `slimTik` weights (`19 / 11`, Chung et al. 2019, lines 393–398), and fixed-`θ₁`
`slimTik` weights (`9 / 11`, line 361) are pairwise distinct. -/
theorem exists_slimTrain_cached_ne_recomputed_fin_two :
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y θ ↦ WithLp.toLp 2 ![if y = 0 then θ 0 else 1, 0]
    let y_p : Fin 2 → Fin 2 → Fin 2 := fun k _ ↦ k
    let c_p : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k _ ↦ WithLp.toLp 2 ![if k = 0 then 3 else 0, 0]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
    let Λ : Fin 2 → ℝ := ![1, 1]
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let it₀ : SlimTrainIterate (Fin 2) (Fin 2) (Fin 2) := SlimTrainIterate.init θ₀ 0
    let it₁ := slimTrainEpoch F 1 y_p c_p L 0 Λ 1 (fun _ ↦ slimTrainSGDDirection) it₀ 1
    let it₂ := slimTrainEpoch F 1 y_p c_p L 0 Λ 1 (fun _ ↦ slimTrainSGDDirection) it₀ 2
    let W₂_recomp := slimTrainMatrixWeightStep
      (slimTrainRecomputedFeatureMemory 1 F y_p it₁.theta 1)
      (batchFeatureMatrix F (y_p 1) it₁.theta) (batchTargetMatrix (c_p 1))
      it₁.weights (Λ 1) it₁.cumReg
    let W₂_fixed := (vecLinearEquiv ℝ (Fin 2) (Fin 2)).symm
      (NumericalAnalysis.slimTikTrajectory
        (fun i ↦ batchKroneckerMatrix (batchFeatureMatrix F (y_p i) it₁.theta))
        (fun i ↦ batchTargetVec (batchTargetMatrix (c_p i))) 1 Λ (0 : Matrix (Fin 2) (Fin 2) ℝ).vec
        ⟨2, by decide⟩)
    it₁.theta ≠ θ₀ ∧ it₂.weights ≠ W₂_recomp ∧ it₂.weights ≠ W₂_fixed ∧ W₂_recomp ≠ W₂_fixed := by
  intro F y_p c_p L Λ θ₀ it₀ it₁ it₂ W₂_recomp W₂_fixed
  let ep := slimTrainEpoch F 1 y_p c_p L 0 Λ 1 (fun _ ↦ slimTrainSGDDirection) it₀
  have hstep1 : ep 1 = slimTrainStep F (y_p 0) (c_p 0)
      (slimTrainCachedFeatureMemory 1 F y_p (fun i ↦ (ep i.val).theta) 0)
      L 0 1 1 slimTrainSGDDirection it₀ :=
    slimTrainEpoch_step F 1 y_p c_p L 0 Λ 1 (fun _ ↦ slimTrainSGDDirection) it₀ 0
  have hstep2 : ep 2 = slimTrainStep F (y_p 1) (c_p 1)
      (slimTrainCachedFeatureMemory 1 F y_p (fun i ↦ (ep i.val).theta) 1)
      L 0 1 1 slimTrainSGDDirection it₁ :=
    slimTrainEpoch_step F 1 y_p c_p L 0 Λ 1 (fun _ ↦ slimTrainSGDDirection) it₀ 1
  have hZ₀ : batchFeatureMatrix F (y_p 0) θ₀ = row0Const2 1 := by
    ext l s; fin_cases l <;> fin_cases s <;> simp [row0Const2, F, y_p, θ₀]
  have hC₀ : batchTargetMatrix (c_p 0) = row0Const2 3 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [row0Const2, c_p]
  have hW₁ : it₁.weights = e00Mat2 2 := by
    have hM0 : slimTrainCachedFeatureMemory 1 F y_p (fun i ↦ (ep i.val).theta) 0 *
        (slimTrainCachedFeatureMemory 1 F y_p (fun i ↦ (ep i.val).theta) 0)ᵀ = e00Mat2 0 := by
      ext l₁ l₂; simp only [Matrix.mul_apply, e00Mat2, ite_self]
      exact Finset.sum_eq_zero fun ⟨⟨i, hi⟩, _⟩ _ ↦ by fin_cases i <;> simp at hi
    change (ep 1).weights = _
    rw [hstep1, slimTrainStep_weights, SlimTrainIterate.init_theta, SlimTrainIterate.init_weights,
      SlimTrainIterate.init_cumReg, hZ₀, hC₀, show (0 : Matrix (Fin 2) (Fin 2) ℝ) = e00Mat2 0 by
        ext r l; fin_cases r <;> fin_cases l <;> simp [e00Mat2],
      step_row0 hM0 (by norm_num) (by norm_num)]; norm_num
  have hθ₁ : it₁.theta = WithLp.toLp 2 ![(3 : ℝ), 0] := by
    let dF₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap ⟨⟨F 0, fun u v ↦ by ext i; fin_cases i <;> simp [F]⟩,
        fun c u ↦ by ext i; fin_cases i <;> simp [F]⟩
    have hdF : ∀ s : Fin 2, HasFDerivAt (F (y_p 0 s)) dF₀ θ₀ := fun _ ↦ dF₀.hasFDerivAt
    have hgrad : slimTrainBatchGradTheta F (y_p 0) (c_p 0) L 0 it₁.weights θ₀ =
        WithLp.toLp 2 ![(-2 : ℝ), 0] := by
      apply ext_inner_right ℝ; intro u
      rw [slimTrainBatchGradTheta_def, gradient, InnerProductSpace.toDual_symm_apply,
        (hasFDerivAt_batchLSObj_theta (y_p 0) (c_p 0) F L 0 0 it₁.weights hdF).fderiv,
        batchLSGradThetaCLM_apply, PiLp.inner_apply]
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, mulVec, dotProduct, hW₁, e00Mat2, F, y_p, c_p,
        θ₀, L, dF₀]; ring
    change (ep 1).theta = _
    rw [hstep1, slimTrainStep_theta, ← congrArg SlimTrainIterate.weights hstep1]
    change varProSAUpdate 1 it₀.theta (slimTrainSGDDirection
      (slimTrainBatchGradTheta F (y_p 0) (c_p 0) L 0 it₁.weights it₀.theta)) = _
    rw [SlimTrainIterate.init_theta, hgrad, varProSAUpdate_def, slimTrainSGDDirection_def]
    ext i; fin_cases i <;> simp [θ₀]; norm_num
  have hθ₁_ne : it₁.theta ≠ θ₀ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [hθ₁, θ₀] at h0
  have hcum₁ : it₁.cumReg = 1 := by
    change (ep 1).cumReg = 1; rw [hstep1, slimTrainStep_cumReg, SlimTrainIterate.init_cumReg]
    norm_num
  have hZ₁ : batchFeatureMatrix F (y_p 1) it₁.theta = row0Const2 1 := by
    ext l s; fin_cases l <;> fin_cases s <;> simp [row0Const2, F, y_p]
  have hZ0_1 : batchFeatureMatrix F (y_p 0) it₁.theta = row0Const2 3 := by
    ext l s; fin_cases l <;> fin_cases s <;> simp [row0Const2, F, y_p, hθ₁]
  have hC₁ : batchTargetMatrix (c_p 1) = row0Const2 0 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [row0Const2, c_p]
  have hW₂_cached : it₂.weights = e00Mat2 1 := by
    change (ep 2).weights = e00Mat2 1
    rw [hstep2, slimTrainStep_weights, hZ₁, hC₁, hW₁, hcum₁,
      step_row0 (cached_mem1_mul_transpose F y_p (fun i ↦ (ep i.val).theta) hZ₀)
        (by norm_num) (by norm_num)]; norm_num
  have hW₂_recomp : W₂_recomp = e00Mat2 (19 / 11) := by
    dsimp only [W₂_recomp]
    rw [slimTrainRecomputedFeatureMemory_def, hZ₁, hC₁, hW₁, hcum₁, show Λ 1 = 1 from rfl,
      step_row0 (cached_mem1_mul_transpose F y_p (fun _ ↦ it₁.theta) hZ0_1)
        (by norm_num) (by norm_num)]; norm_num
  have hW₂_fixed : W₂_fixed = e00Mat2 (9 / 11) := by
    have htr := slimTrainEpoch_zero_lr_weights_vec_eq_slimTikTrajectory F 1 y_p c_p L 0 Λ
      (fun _ ↦ slimTrainSGDDirection) (SlimTrainIterate.init it₁.theta 0) rfl ⟨2, by decide⟩
    have hfull := slimTrainEpoch_zero_lr_full_memory_weights F y_p c_p L 0 Λ
      (fun _ ↦ slimTrainSGDDirection) (SlimTrainIterate.init it₁.theta 0) rfl (r := 1)
      (by decide) (by decide) fun j ↦ Finset.sum_pos (fun i _ ↦ by fin_cases i <;> simp [Λ])
        ⟨j, by simp⟩
    simp only [SlimTrainIterate.init_theta, SlimTrainIterate.init_weights] at htr hfull
    have hNf : ((∑ i : Fin 2, Λ i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ∑ i : Fin 2, batchFeatureMatrix F (y_p i) it₁.theta *
          (batchFeatureMatrix F (y_p i) it₁.theta)ᵀ) = diag2 22 2 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hZ0_1, hZ₁, row0Const2_mul_transpose,
        row0Const2_mul_transpose]
      ext l₁ l₂; fin_cases l₁ <;> fin_cases l₂ <;> simp [Λ, diag2, e00Mat2] <;> norm_num
    dsimp only [W₂_fixed]; rw [← htr, vecLinearEquiv_symm_vec, hfull, hNf,
      inv_diag2 (by norm_num) (by norm_num), Fin.sum_univ_two, hC₀, hC₁, hZ0_1, hZ₁,
      row0Const2_mul_transpose, row0Const2_mul_transpose]
    ext r l; fin_cases r <;> fin_cases l <;>
      simp [e00Mat2, diag2, Matrix.mul_apply]; norm_num
  refine ⟨hθ₁_ne, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0; norm_num [hW₂_cached, hW₂_recomp, e00Mat2] at h00
  · have h00 := congrFun (congrFun h 0) 0; norm_num [hW₂_cached, hW₂_fixed, e00Mat2] at h00
  · have h00 := congrFun (congrFun h 0) 0; norm_num [hW₂_recomp, hW₂_fixed, e00Mat2] at h00
end FinTwoWitness

end Papers.arxiv_2109_14002
