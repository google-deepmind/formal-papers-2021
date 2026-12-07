module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Accelerated
   Gradient Tracking over Time-varying Graphs for Decentralized Optimization",
   arXiv:2104.02596 (v1), https://arxiv.org/abs/2104.02596. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Aggregate Operators, Smoothness, and Network Weight Assumptions

Foundational operators, objective regularity assumptions, and static and time-varying graph
weight matrix assumptions for accelerated gradient tracking over decentralized networks,
formalized in Lean under standard Lean axioms.

## Main declarations

* **Aggregate and consensus operators**:
  `Papers.arxiv_2104_02596.aggregateObj`,
  `Papers.arxiv_2104_02596.aggregateGrad`,
  `Papers.arxiv_2104_02596.agentAvg`,
  `Papers.arxiv_2104_02596.consensusProj`,
  `Papers.arxiv_2104_02596.inexactLinearization`,
  `Papers.arxiv_2104_02596.bregmanDiv`,
  `Papers.arxiv_2104_02596.inexactLinearization_add_bregmanDiv`,
  `Papers.arxiv_2104_02596.inexactLinearization_agentAvg_add_inner_eq_sub_bregmanDiv`.
* **Smoothness, strong convexity, and inexact gradient bounds**:
  `Papers.arxiv_2104_02596.IsSmoothStrongConvexFamily`,
  `Papers.arxiv_2104_02596.bregman_lower_bound_of_hasLipschitzGrad`,
  `Papers.arxiv_2104_02596.bregmanDiv_nonneg`,
  `Papers.arxiv_2104_02596.sum_norm_grad_sub_le_bregmanDiv`,
  `Papers.arxiv_2104_02596.inexact_strongConvex_lower`,
  `Papers.arxiv_2104_02596.inexact_smooth_upper`.
* **Static and time-varying network weight matrices and Metropolis weights**:
  `Papers.arxiv_2104_02596.IsDecentralizedMatrix`,
  `Papers.arxiv_2104_02596.IsStaticWeightMatrix`,
  `Papers.arxiv_2104_02596.norm_kronIdMap_le_of_l2OpNorm_le`,
  `Papers.arxiv_2104_02596.norm_consensusProj_kronIdMap_le`,
  `Papers.arxiv_2104_02596.norm_consensusProj_static_le`,
  `Papers.arxiv_2104_02596.l2OpNorm_sub_completeConsensus_le_one`,
  `Papers.arxiv_2104_02596.static_spectral_lt_one_of_connected`,
  `Papers.arxiv_2104_02596.tvWindowProd`,
  `Papers.arxiv_2104_02596.IsGammaConnected`,
  `Papers.arxiv_2104_02596.IsTimeVaryingWeightSeq`,
  `Papers.arxiv_2104_02596.IsTimeVaryingWeightTriple`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvWindowProd_le`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvWindowProd_nonexpansive`,
  `Papers.arxiv_2104_02596.metropolisWeight`,
  `Papers.arxiv_2104_02596.isStaticWeightMatrix_metropolisWeight_of_connected`,
  `Papers.arxiv_2104_02596.isTimeVaryingWeightSeq_metropolisWeight_of_isGammaConnected`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Sections 1.2 and 4.1:

* Section 1.2, equations (1)–(3): `aggregateObj`, `aggregateGrad`, `agentAvg`, `consensusProj`.
* Section 1.2, Assumption 1 and equation (4): `IsSmoothStrongConvexFamily`,
  `bregman_lower_bound_of_hasLipschitzGrad`.
* Section 1.2, Assumption 2 and equation (5): `IsDecentralizedMatrix`, `IsStaticWeightMatrix`,
  `norm_consensusProj_static_le`, `static_spectral_lt_one_of_connected`.
* Section 1.2, equation (6), Assumption 3, Definition 1, equations (10)–(12): `tvWindowProd`,
  `IsGammaConnected`, `IsTimeVaryingWeightSeq`, `IsTimeVaryingWeightTriple`,
  `metropolisWeight`, `norm_consensusProj_tvWindowProd_le`,
  `norm_consensusProj_tvWindowProd_nonexpansive`,
  `isStaticWeightMatrix_metropolisWeight_of_connected`,
  `isTimeVaryingWeightSeq_metropolisWeight_of_isGammaConnected`.
* Section 4.1, Lemma 1, equations (18)–(22), and Section 4.2,
  equation (31): `inexactLinearization`, `bregmanDiv`, `inexact_strongConvex_lower`,
  `inexact_smooth_upper`, `sum_norm_grad_sub_le_bregmanDiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2104_02596

/-! ### 1. Aggregate and Consensus Operators -/

section AggregateAndConsensus

variable {ι E : Type*}

/-- Global average objective `F(x) = (card ι)⁻¹ * ∑ i, f i x` over all agents `i : ι`. -/
def aggregateObj [Fintype ι] (f : ι → E → ℝ) (x : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x

theorem aggregateObj_def [Fintype ι] (f : ι → E → ℝ) (x : E) :
    aggregateObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x := rfl

@[simp, grind =]
theorem aggregateObj_apply [Fintype ι] (f : ι → E → ℝ) (x : E) :
    aggregateObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x := rfl

/-- Stacked local gradient map `(x_i)_{i} ↦ (g_i(x_i))_{i}` on `PiLp 2 (fun _ : ι ↦ E)`. -/
def aggregateGrad (g : ι → E → E) (x : PiLp 2 fun _ : ι ↦ E) :
    PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i ↦ g i (x i)

theorem aggregateGrad_def (g : ι → E → E) (x : PiLp 2 fun _ : ι ↦ E) :
    aggregateGrad g x = WithLp.toLp 2 fun i ↦ g i (x i) := rfl

@[simp, grind =]
theorem aggregateGrad_apply (g : ι → E → E) (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    aggregateGrad g x i = g i (x i) := rfl

/-- Squared Euclidean norm of the difference of two stacked local gradients. -/
theorem norm_aggregateGrad_sub_sq [Fintype ι] [NormedAddCommGroup E]
    (g : ι → E → E) (x y : PiLp 2 fun _ : ι ↦ E) :
    ‖aggregateGrad g x - aggregateGrad g y‖ ^ 2 = ∑ i : ι, ‖g i (x i) - g i (y i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [aggregateGrad_apply]

section AvgAndProj

variable [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Network-wide agent average `(card ι)⁻¹ • ∑ i, x i` for `x : PiLp 2 (fun _ : ι ↦ E)`. -/
def agentAvg (x : PiLp 2 fun _ : ι ↦ E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i

theorem agentAvg_def (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := rfl

@[simp, grind =]
theorem agentAvg_apply (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := rfl

theorem agentAvg_zero : agentAvg (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  simp [agentAvg]

theorem agentAvg_add (x y : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (x + y) = agentAvg x + agentAvg y := by
  simp [agentAvg, Finset.sum_add_distrib, smul_add]

theorem agentAvg_sub (x y : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (x - y) = agentAvg x - agentAvg y := by
  simp [agentAvg, Finset.sum_sub_distrib, smul_sub]

theorem agentAvg_neg (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (-x) = -agentAvg x := by
  simp [agentAvg, Finset.sum_neg_distrib]

theorem agentAvg_smul (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (c • x) = c • agentAvg x := by
  simp only [agentAvg, PiLp.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

/-- On a nonempty network, the agent average of a replicated vector equals that vector. -/
theorem agentAvg_const [Nonempty ι] (z : E) :
    agentAvg (WithLp.toLp 2 fun _ : ι ↦ z) = z := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [agentAvg, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Sum of deviations from the agent average vanishes on any nonempty network. -/
theorem sum_sub_agentAvg [Nonempty ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, (x i - agentAvg x) = 0 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, agentAvg_apply,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]

/-- Sum of inner products against deviations from the agent average vanishes. -/
theorem sum_inner_sub_agentAvg_eq_zero [Nonempty ι] (w : E) (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, ⟪w, agentAvg x - x i⟫_ℝ = 0 := by
  rw [← inner_sum]
  have hsum : ∑ i : ι, (agentAvg x - x i) = 0 := by
    rw [← neg_zero, ← sum_sub_agentAvg x, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    abel
  rw [hsum, inner_zero_right]

/-- Multiplication by any doubly stochastic matrix preserves the agent average. -/
theorem agentAvg_kronIdMap_of_mem_doublyStochastic [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (Matrix.kronIdMap M x) = agentAvg x := by
  simp only [agentAvg_apply, Matrix.sum_kronIdMap_of_mem_doublyStochastic hM]

/-- Consensus disagreement projection `Π x = (I - (card ι)⁻¹ 1 1ᵀ) ⊗ I_E` on `PiLp 2`. -/
def consensusProj [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x

theorem consensusProj_def [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusProj x = Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x := rfl

/-- Coordinatewise formula `(consensusProj x) i = x i - agentAvg x`. -/
@[simp, grind =]
theorem consensusProj_apply [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    consensusProj x i = x i - agentAvg x := by
  rw [consensusProj_def, Matrix.kronIdMap_apply, agentAvg_apply]
  simp only [Matrix.consensusProjMatrix_apply, sub_smul]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp
  · rw [← Finset.smul_sum]

/-- Squared `L²` norm of `consensusProj x` equals the sum of squared deviations from
`agentAvg x`. -/
theorem norm_consensusProj_sq_eq_sum [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj x‖ ^ 2 = ∑ i : ι, ‖x i - agentAvg x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [consensusProj_apply]

theorem inner_consensusProj_left [DecidableEq ι] (x y : PiLp 2 fun _ : ι ↦ E) :
    ⟪consensusProj x, y⟫_ℝ = ⟪x, consensusProj y⟫_ℝ := by
  rw [consensusProj_def, consensusProj_def, Matrix.inner_kronIdMap_left,
    Matrix.transpose_consensusProjMatrix]

theorem norm_consensusProj_sq_eq_inner [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj x‖ ^ 2 = ⟪x, consensusProj x⟫_ℝ := by
  rw [consensusProj_def, Matrix.norm_kronIdMap_sq_eq_inner, Matrix.transpose_consensusProjMatrix,
    Matrix.consensusProjMatrix_mul_self]

/-- Nonexpansiveness of the orthogonal consensus projector: `‖consensusProj x‖ ≤ ‖x‖`. -/
theorem norm_consensusProj_le [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj x‖ ≤ ‖x‖ := by
  have hsq : ‖consensusProj x‖ ^ 2 ≤ ‖x‖ * ‖consensusProj x‖ := by
    rw [norm_consensusProj_sq_eq_inner]
    exact real_inner_le_norm x (consensusProj x)
  by_cases h0 : ‖consensusProj x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

@[simp]
theorem consensusProj_idempotent [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusProj (consensusProj x) = consensusProj x := by
  rw [consensusProj_def, consensusProj_def, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
    Matrix.consensusProjMatrix_mul_self]

@[simp]
theorem consensusProj_zero [DecidableEq ι] :
    consensusProj (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  rw [consensusProj_def, map_zero]

theorem consensusProj_add [DecidableEq ι] (x y : PiLp 2 fun _ : ι ↦ E) :
    consensusProj (x + y) = consensusProj x + consensusProj y := by
  rw [consensusProj_def, map_add]; rfl

theorem consensusProj_sub [DecidableEq ι] (x y : PiLp 2 fun _ : ι ↦ E) :
    consensusProj (x - y) = consensusProj x - consensusProj y := by
  rw [consensusProj_def, map_sub]; rfl

theorem consensusProj_neg [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusProj (-x) = -consensusProj x := by
  rw [consensusProj_def, map_neg]; rfl

theorem consensusProj_smul [DecidableEq ι] (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusProj (c • x) = c • consensusProj x := by
  rw [consensusProj_def, map_smul]; rfl

/-- Each agent's deviation from the average is bounded by the total consensus norm. -/
theorem norm_sub_agentAvg_le_norm_consensusProj [DecidableEq ι]
    (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    ‖x i - agentAvg x‖ ≤ ‖consensusProj x‖ := by
  rw [← consensusProj_apply]
  exact PiLp.norm_apply_le (consensusProj x) i

/-- `consensusProj x = 0` if and only if all agents hold equal vectors. -/
theorem consensusProj_eq_zero_iff [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusProj x = 0 ↔ ∀ i j : ι, x i = x j := by
  rw [PiLp.ext_iff]
  simp only [consensusProj_apply, PiLp.zero_apply, sub_eq_zero]
  constructor
  · intro h i j
    rw [h i, h j]
  · intro h i
    have : Nonempty ι := ⟨i⟩
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [agentAvg_apply]
    calc x i = ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)) • x i := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (Fintype.card ι : ℝ)⁻¹ • ∑ _j : ι, x i := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      _ = (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, x j := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ h i j

@[simp]
theorem consensusProj_replicate [DecidableEq ι] (z : E) :
    consensusProj (WithLp.toLp 2 fun _ : ι ↦ z) = 0 :=
  (consensusProj_eq_zero_iff _).mpr fun _ _ ↦ rfl

theorem consensusProj_sub_replicate [DecidableEq ι]
    (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    consensusProj (x - WithLp.toLp 2 fun _ : ι ↦ z) = consensusProj x := by
  rw [consensusProj_sub, consensusProj_replicate, sub_zero]

/-- Inexact linearization `f(w, y) = (card ι)⁻¹ * ∑ i, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ)`. -/
def inexactLinearization (f : ι → E → ℝ) (g : ι → E → E)
    (y : PiLp 2 fun _ : ι ↦ E) (w : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ)

theorem inexactLinearization_def (f : ι → E → ℝ) (g : ι → E → E)
    (y : PiLp 2 fun _ : ι ↦ E) (w : E) :
    inexactLinearization f g y w =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ) := rfl

@[simp, grind =]
theorem inexactLinearization_apply (f : ι → E → ℝ) (g : ι → E → E)
    (y : PiLp 2 fun _ : ι ↦ E) (w : E) :
    inexactLinearization f g y w =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ) := rfl

/-- Average Bregman divergence
`D_f(x, y) = (card ι)⁻¹ * ∑ i, (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ)`. -/
def bregmanDiv (f : ι → E → ℝ) (g : ι → E → E) (x : E) (y : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ)

theorem bregmanDiv_def (f : ι → E → ℝ) (g : ι → E → E)
    (x : E) (y : PiLp 2 fun _ : ι ↦ E) :
    bregmanDiv f g x y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ) := rfl

@[simp, grind =]
theorem bregmanDiv_apply (f : ι → E → ℝ) (g : ι → E → E)
    (x : E) (y : PiLp 2 fun _ : ι ↦ E) :
    bregmanDiv f g x y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ) := rfl

/-- Decomposition of `aggregateObj f w` into `inexactLinearization f g y w + bregmanDiv f g w y`. -/
theorem inexactLinearization_add_bregmanDiv (f : ι → E → ℝ) (g : ι → E → E)
    (y : PiLp 2 fun _ : ι ↦ E) (w : E) :
    inexactLinearization f g y w + bregmanDiv f g w y = aggregateObj f w := by
  simp only [inexactLinearization_apply, bregmanDiv_apply, aggregateObj_apply, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Shifting the base point of `inexactLinearization` via `agentAvg (aggregateGrad g y)`. -/
theorem inexactLinearization_add_inner_agentAvg (f : ι → E → ℝ) (g : ι → E → E)
    (y : PiLp 2 fun _ : ι ↦ E) (w₁ w₂ : E) :
    inexactLinearization f g y w₁ + ⟪agentAvg (aggregateGrad g y), w₂ - w₁⟫_ℝ =
      inexactLinearization f g y w₂ := by
  rw [inexactLinearization_apply, inexactLinearization_apply, agentAvg_apply, real_inner_smul_left,
    sum_inner, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aggregateGrad_apply, add_assoc, ← inner_add_right,
    show w₁ - y i + (w₂ - w₁) = w₂ - y i by abel]

/-- Combined identity relating `inexactLinearization`, inner product with
`agentAvg (aggregateGrad g y)`, and `bregmanDiv` to `aggregateObj`. -/
theorem inexactLinearization_add_inner_agentAvg_add_bregmanDiv (f : ι → E → ℝ) (g : ι → E → E)
    (y : PiLp 2 fun _ : ι ↦ E) (w₁ w₂ : E) :
    inexactLinearization f g y w₁ + ⟪agentAvg (aggregateGrad g y), w₂ - w₁⟫_ℝ +
        bregmanDiv f g w₂ y =
      aggregateObj f w₂ := by
  rw [inexactLinearization_add_inner_agentAvg, inexactLinearization_add_bregmanDiv]

/-- Specialization of the linearization-Bregman identity at `w₁ = agentAvg y` and `w₂ = x`. -/
theorem inexactLinearization_agentAvg_add_inner_eq_sub_bregmanDiv (f : ι → E → ℝ) (g : ι → E → E)
    (x : E) (y : PiLp 2 fun _ : ι ↦ E) :
    inexactLinearization f g y (agentAvg y) +
        ⟪agentAvg (aggregateGrad g y), x - agentAvg y⟫_ℝ =
      aggregateObj f x - bregmanDiv f g x y :=
  eq_sub_of_add_eq (inexactLinearization_add_inner_agentAvg_add_bregmanDiv f g y (agentAvg y) x)

end AvgAndProj

end AggregateAndConsensus

/-! ### 2. Smoothness, Strong Convexity, and Inexact Gradient Lemmas -/

section SmoothStrongConvex

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Family of `μ`-strongly convex (`μ ≥ 0`) and `L`-smooth (`L > 0`) local objectives
`(f_i, g_i)`. -/
def IsSmoothStrongConvexFamily (μ L : ℝ) (f : ι → E → ℝ) (g : ι → E → E) : Prop :=
  0 ≤ μ ∧ 0 < L ∧ (∀ i : ι, StrongConvexOn Set.univ μ (f i)) ∧
    (∀ i : ι, TauCeti.HasLipschitzGrad L (f i) (g i))

theorem isSmoothStrongConvexFamily_def (μ L : ℝ) (f : ι → E → ℝ) (g : ι → E → E) :
    IsSmoothStrongConvexFamily μ L f g =
      (0 ≤ μ ∧ 0 < L ∧ (∀ i : ι, StrongConvexOn Set.univ μ (f i)) ∧
        (∀ i : ι, TauCeti.HasLipschitzGrad L (f i) (g i))) := rfl

@[simp, grind =]
theorem isSmoothStrongConvexFamily_iff {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} :
    IsSmoothStrongConvexFamily μ L f g ↔
      0 ≤ μ ∧ 0 < L ∧ (∀ i : ι, StrongConvexOn Set.univ μ (f i)) ∧
        (∀ i : ι, TauCeti.HasLipschitzGrad L (f i) (g i)) := Iff.rfl

namespace IsSmoothStrongConvexFamily

variable {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}

theorem nonneg_mu (h : IsSmoothStrongConvexFamily μ L f g) : 0 ≤ μ := h.1
theorem pos_L (h : IsSmoothStrongConvexFamily μ L f g) : 0 < L := h.2.1
theorem nonneg_L (h : IsSmoothStrongConvexFamily μ L f g) : 0 ≤ L := h.2.1.le

theorem strongConvexOn (h : IsSmoothStrongConvexFamily μ L f g) (i : ι) :
    StrongConvexOn Set.univ μ (f i) := h.2.2.1 i

theorem convexOn (h : IsSmoothStrongConvexFamily μ L f g) (i : ι) :
    ConvexOn ℝ Set.univ (f i) :=
  strongConvexOn_zero.mp ((h.strongConvexOn i).mono h.nonneg_mu)

theorem hasLipschitzGrad (h : IsSmoothStrongConvexFamily μ L f g) (i : ι) :
    TauCeti.HasLipschitzGrad L (f i) (g i) := h.2.2.2 i

theorem hasFDerivAt (h : IsSmoothStrongConvexFamily μ L f g) (i : ι) (x : E) :
    HasFDerivAt (f i) (innerSL ℝ (g i x)) x := (h.hasLipschitzGrad i).hasFDerivAt x

theorem lipschitz_grad (h : IsSmoothStrongConvexFamily μ L f g) (i : ι) (x y : E) :
    ‖g i x - g i y‖ ≤ L * ‖x - y‖ := (h.hasLipschitzGrad i).lipschitz x y

theorem mu_le_L [Nonempty ι] [Nontrivial E] (h : IsSmoothStrongConvexFamily μ L f g) :
    μ ≤ L := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h.strongConvexOn i).le_of_hasLipschitzGrad (h.hasLipschitzGrad i)

end IsSmoothStrongConvexFamily

/-- Co-coercivity / Bregman lower bound for convex `L`-smooth functions:
`(2 * L)⁻¹ * ‖gi y - gi x‖ ^ 2 ≤ fi y - fi x - ⟪gi x, y - x⟫_ℝ`. -/
theorem bregman_lower_bound_of_hasLipschitzGrad {L : ℝ} {fi : E → ℝ} {gi : E → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ fi) (hsmooth : TauCeti.HasLipschitzGrad L fi gi)
    (x y : E) :
    (2 * L)⁻¹ * ‖gi y - gi x‖ ^ 2 ≤ fi y - fi x - ⟪gi x, y - x⟫_ℝ := by
  let φ : E → ℝ := fun z ↦ fi z - ⟪gi x, z⟫_ℝ
  let gφ : E → E := fun z ↦ gi z - gi x
  have hφ_smooth : TauCeti.HasLipschitzGrad L φ gφ := by
    refine ⟨hL.le, fun z ↦ ?_, fun u v ↦ ?_⟩
    · have hsub : HasFDerivAt (fun w ↦ fi w - (innerSL ℝ (gi x)) w)
          (innerSL ℝ (gi z) - innerSL ℝ (gi x)) z :=
        (hsmooth.hasFDerivAt z).sub (innerSL ℝ (gi x)).hasFDerivAt
      refine hsub.congr_fderiv ?_
      ext v
      simp [gφ]
    · simpa [gφ, sub_sub_sub_cancel_right] using hsmooth.lipschitz u v
  have hφ_min : IsMinOn φ Set.univ x := by
    rw [isMinOn_univ_iff]
    intro z
    have htan := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) z
    rw [inner_sub_right] at htan
    change fi x - ⟪gi x, x⟫_ℝ ≤ fi z - ⟪gi x, z⟫_ℝ
    linarith
  have hgrad := hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min y
  have hdiff : φ y - φ x = fi y - fi x - ⟪gi x, y - x⟫_ℝ := by
    dsimp only [φ]
    rw [inner_sub_right]
    ring
  rw [hdiff] at hgrad
  have h2L : 0 < 2 * L := by positivity
  calc (2 * L)⁻¹ * ‖gi y - gi x‖ ^ 2
      = (2 * L)⁻¹ * ‖gφ y‖ ^ 2 := rfl
    _ ≤ (2 * L)⁻¹ * (2 * L * (fi y - fi x - ⟪gi x, y - x⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left hgrad (inv_nonneg.mpr h2L.le)
    _ = fi y - fi x - ⟪gi x, y - x⟫_ℝ := by
        rw [← mul_assoc, inv_mul_cancel₀ h2L.ne', one_mul]

section FiniteSmooth

variable [Fintype ι]

/-- Nonnegativity of the average Bregman divergence `bregmanDiv f g x y`. -/
theorem bregmanDiv_nonneg {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (h : IsSmoothStrongConvexFamily μ L f g) (x : E) (y : PiLp 2 fun _ : ι ↦ E) :
    0 ≤ bregmanDiv f g x y := by
  rw [bregmanDiv_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  linarith [(h.convexOn i).add_inner_le_of_hasFDerivAt (h.hasFDerivAt i (y i)) x]

/-- Upper bound on the sum of squared local gradient differences by
`2 * card ι * L * bregmanDiv f g x y`. -/
theorem sum_norm_grad_sub_le_bregmanDiv {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (h : IsSmoothStrongConvexFamily μ L f g) (x : E) (y : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, ‖g i x - g i (y i)‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * L * bregmanDiv f g x y := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2L : 0 < 2 * L := by positivity [h.pos_L]
    have hterm : ∀ i : ι, ‖g i x - g i (y i)‖ ^ 2 ≤
        (2 * L) * (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ) := fun i ↦ by
      have hlb := bregman_lower_bound_of_hasLipschitzGrad h.pos_L (h.convexOn i)
        (h.hasLipschitzGrad i) (y i) x
      calc ‖g i x - g i (y i)‖ ^ 2
          = (2 * L) * ((2 * L)⁻¹ * ‖g i x - g i (y i)‖ ^ 2) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2L.ne', one_mul]
        _ ≤ (2 * L) * (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ) :=
              mul_le_mul_of_nonneg_left hlb h2L.le
    calc ∑ i : ι, ‖g i x - g i (y i)‖ ^ 2
        ≤ ∑ i : ι, (2 * L) * (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (2 * L) * ∑ i : ι, (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ) := by
            rw [← Finset.mul_sum]
      _ = (2 * L) * (((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹) *
            ∑ i : ι, (f i x - f i (y i) - ⟪g i (y i), x - y i⟫_ℝ)) := by
            rw [mul_inv_cancel₀ hne, one_mul]
      _ = 2 * (Fintype.card ι : ℝ) * L * bregmanDiv f g x y := by
            rw [bregmanDiv_apply]
            ring

private lemma inv_card_sum_norm_sub_sq [Nonempty ι]
    (y : PiLp 2 fun _ : ι ↦ E) (w : E) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖w - y i‖ ^ 2 =
      ‖w - agentAvg y‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖y i - agentAvg y‖ ^ 2 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∑ i : ι, ‖w - y i‖ ^ 2 =
      ∑ i : ι, (‖w - agentAvg y‖ ^ 2 + 2 * ⟪w - agentAvg y, agentAvg y - y i⟫_ℝ +
        ‖y i - agentAvg y‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : w - y i = (w - agentAvg y) + (agentAvg y - y i) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev (agentAvg y) (y i)]
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, sum_inner_sub_agentAvg_eq_zero,
    mul_zero, add_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Lower strong-convexity bound for the inexact gradient oracle at `agentAvg y`. -/
theorem inexact_strongConvex_lower [Nonempty ι]
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (h : IsSmoothStrongConvexFamily μ L f g) (y : PiLp 2 fun _ : ι ↦ E) (w : E) :
    let sBar := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i (y i)
    inexactLinearization f g y (agentAvg y) + ⟪sBar, w - agentAvg y⟫_ℝ +
        (μ / 2) * ‖w - agentAvg y‖ ^ 2 ≤
      aggregateObj f w := by
  intro sBar
  have hterm : ∀ i : ι,
      f i (y i) + ⟪g i (y i), w - y i⟫_ℝ + (μ / 2) * ‖w - y i‖ ^ 2 ≤ f i w := fun i ↦
    (h.strongConvexOn i).add_inner_add_half_le_of_hasFDerivAt (h.hasFDerivAt i (y i)) w
  have havg : (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ + (μ / 2) * ‖w - y i‖ ^ 2) ≤
      aggregateObj f w :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at havg
  have hlin : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ) =
      inexactLinearization f g y (agentAvg y) + ⟪sBar, w - agentAvg y⟫_ℝ := by
    have hsBar : sBar = agentAvg (aggregateGrad g y) := rfl
    rw [hsBar, inexactLinearization_add_inner_agentAvg, inexactLinearization_apply]
  have hquad : (μ / 2) * ‖w - agentAvg y‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ((μ / 2) * ∑ i : ι, ‖w - y i‖ ^ 2) := by
    rw [mul_left_comm, inv_card_sum_norm_sub_sq y w, mul_add]
    have hnn : 0 ≤ (μ / 2) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖y i - agentAvg y‖ ^ 2) := by
      positivity [h.nonneg_mu]
    linarith
  linarith

/-- Upper smoothness bound for the inexact gradient oracle at `agentAvg y` with consensus
penalty. -/
theorem inexact_smooth_upper [Nonempty ι] [DecidableEq ι]
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (h : IsSmoothStrongConvexFamily μ L f g) (y : PiLp 2 fun _ : ι ↦ E) (w : E) :
    let sBar := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i (y i)
    aggregateObj f w ≤
      inexactLinearization f g y (agentAvg y) + ⟪sBar, w - agentAvg y⟫_ℝ +
        (L / 2) * ‖w - agentAvg y‖ ^ 2 +
        (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj y‖ ^ 2 := by
  intro sBar
  have hterm : ∀ i : ι,
      f i w ≤ f i (y i) + ⟪g i (y i), w - y i⟫_ℝ + (L / 2) * ‖w - y i‖ ^ 2 := fun i ↦
    (h.hasLipschitzGrad i).apply_le_add_inner_add_div_norm_sq (y i) w
  have havg : aggregateObj f w ≤
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ + (L / 2) * ‖w - y i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at havg
  have hlin : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i (y i) + ⟪g i (y i), w - y i⟫_ℝ) =
      inexactLinearization f g y (agentAvg y) + ⟪sBar, w - agentAvg y⟫_ℝ := by
    have hsBar : sBar = agentAvg (aggregateGrad g y) := rfl
    rw [hsBar, inexactLinearization_add_inner_agentAvg, inexactLinearization_apply]
  have hquad : (Fintype.card ι : ℝ)⁻¹ * ((L / 2) * ∑ i : ι, ‖w - y i‖ ^ 2) =
      (L / 2) * ‖w - agentAvg y‖ ^ 2 +
        (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj y‖ ^ 2 := by
    rw [mul_left_comm, inv_card_sum_norm_sub_sq y w, ← norm_consensusProj_sq_eq_sum]
    ring
  linarith

end FiniteSmooth

end SmoothStrongConvex

/-! ### 3. Network Weight Matrices, Spectral Contraction, and Metropolis Weights -/

section NetworkWeights

open scoped Matrix.Norms.L2Operator

section Decentralized

variable {ι : Type*}

/-- A real matrix `W` is decentralized with respect to `G : SimpleGraph ι` when `0 < W i j`
if and only if `G.Adj i j ∨ i = j`, and all remaining entries vanish. -/
def IsDecentralizedMatrix (G : SimpleGraph ι) (W : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 < W i j ↔ G.Adj i j ∨ i = j) ∧ (∀ i j, ¬ (G.Adj i j ∨ i = j) → W i j = 0)

theorem isDecentralizedMatrix_def (G : SimpleGraph ι) (W : Matrix ι ι ℝ) :
    IsDecentralizedMatrix G W =
      ((∀ i j, 0 < W i j ↔ G.Adj i j ∨ i = j) ∧
        (∀ i j, ¬ (G.Adj i j ∨ i = j) → W i j = 0)) := rfl

@[simp, grind =]
theorem isDecentralizedMatrix_iff {G : SimpleGraph ι} {W : Matrix ι ι ℝ} :
    IsDecentralizedMatrix G W ↔
      (∀ i j, 0 < W i j ↔ G.Adj i j ∨ i = j) ∧
        (∀ i j, ¬ (G.Adj i j ∨ i = j) → W i j = 0) := Iff.rfl

namespace IsDecentralizedMatrix

variable {G : SimpleGraph ι} {W : Matrix ι ι ℝ}

theorem pos_iff (h : IsDecentralizedMatrix G W) (i j : ι) :
    0 < W i j ↔ G.Adj i j ∨ i = j := h.1 i j
theorem pos_of_adj (h : IsDecentralizedMatrix G W) {i j : ι} (hadj : G.Adj i j) :
    0 < W i j := (h.pos_iff i j).mpr (Or.inl hadj)
theorem pos_diag (h : IsDecentralizedMatrix G W) (i : ι) :
    0 < W i i := (h.pos_iff i i).mpr (Or.inr rfl)
theorem eq_zero_of_not (h : IsDecentralizedMatrix G W) {i j : ι}
    (hnot : ¬ (G.Adj i j ∨ i = j)) : W i j = 0 := h.2 i j hnot

theorem nonneg (h : IsDecentralizedMatrix G W) (i j : ι) : 0 ≤ W i j := by
  by_cases hij : G.Adj i j ∨ i = j
  · exact ((h.pos_iff i j).mpr hij).le
  · rw [h.eq_zero_of_not hij]

end IsDecentralizedMatrix

end Decentralized

section StaticWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Static consensus weight matrix assumption: `W` is decentralized on `G`, doubly stochastic,
and satisfies `‖W - completeConsensus ι‖ ≤ σ` with `0 ≤ σ < 1`. -/
def IsStaticWeightMatrix (G : SimpleGraph ι) (W : Matrix ι ι ℝ) (σ : ℝ) : Prop :=
  IsDecentralizedMatrix G W ∧ W ∈ doublyStochastic ℝ ι ∧ 0 ≤ σ ∧ σ < 1 ∧
    ‖W - Matrix.completeConsensus ι‖ ≤ σ

theorem isStaticWeightMatrix_def (G : SimpleGraph ι) (W : Matrix ι ι ℝ) (σ : ℝ) :
    IsStaticWeightMatrix G W σ =
      (IsDecentralizedMatrix G W ∧ W ∈ doublyStochastic ℝ ι ∧ 0 ≤ σ ∧ σ < 1 ∧
        ‖W - Matrix.completeConsensus ι‖ ≤ σ) := rfl

@[simp, grind =]
theorem isStaticWeightMatrix_iff {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ} :
    IsStaticWeightMatrix G W σ ↔
      IsDecentralizedMatrix G W ∧ W ∈ doublyStochastic ℝ ι ∧ 0 ≤ σ ∧ σ < 1 ∧
        ‖W - Matrix.completeConsensus ι‖ ≤ σ := Iff.rfl

namespace IsStaticWeightMatrix

variable {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ}

theorem isDecentralized (h : IsStaticWeightMatrix G W σ) : IsDecentralizedMatrix G W := h.1
theorem mem_doublyStochastic (h : IsStaticWeightMatrix G W σ) :
    W ∈ doublyStochastic ℝ ι := h.2.1
theorem nonneg_sigma (h : IsStaticWeightMatrix G W σ) : 0 ≤ σ := h.2.2.1
theorem sigma_lt_one (h : IsStaticWeightMatrix G W σ) : σ < 1 := h.2.2.2.1
theorem norm_sub_le (h : IsStaticWeightMatrix G W σ) :
    ‖W - Matrix.completeConsensus ι‖ ≤ σ := h.2.2.2.2

end IsStaticWeightMatrix

/-- Spectral operator norm bound `‖A‖ ≤ c` implies `‖kronIdMap A x‖ ≤ c * ‖x‖` over any
real inner product space `E`. -/
theorem norm_kronIdMap_le_of_l2OpNorm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap A x‖ ≤ c * ‖x‖ := by
  have hHerm : (c ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPSD : (c ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hu_norm : v ⬝ᵥ v = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [u, dotProduct, sq]
    have hAu : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ u)‖ ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_transpose, PiLp.norm_sq_eq_of_L2]
      simp [u, dotProduct, sq]
    have hle : ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ u)‖ ≤ c * ‖u‖ :=
      (A.l2_opNorm_mulVec u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u))
    have hsq : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v) := by
      rw [hAu, hu_norm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact hsq
  exact Matrix.norm_kronIdMap_le_of_mul_transpose hc hPSD x

private lemma consensusProjMatrix_mul_of_mem_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) :
    Matrix.consensusProjMatrix ι * W =
      (W - Matrix.completeConsensus ι) * Matrix.consensusProjMatrix ι := by
  have hcp : Matrix.consensusProjMatrix ι = 1 - Matrix.completeConsensus ι := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix]; abel
  rw [hcp, sub_mul, one_mul, mul_sub, mul_one, sub_mul,
    Matrix.completeConsensus_mul_of_mem_doublyStochastic hW,
    Matrix.mul_completeConsensus_of_mem_doublyStochastic hW,
    Matrix.completeConsensus_mul_self]
  abel

/-- Consensus contraction for any doubly stochastic matrix `W` in terms of
`‖W - completeConsensus ι‖`. -/
theorem norm_consensusProj_kronIdMap_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap W x)‖ ≤
      ‖W - Matrix.completeConsensus ι‖ * ‖consensusProj x‖ := by
  have hcomm : consensusProj (Matrix.kronIdMap W x) =
      Matrix.kronIdMap (W - Matrix.completeConsensus ι) (consensusProj x) := by
    rw [consensusProj_def, consensusProj_def, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      consensusProjMatrix_mul_of_mem_doublyStochastic hW, Matrix.kronIdMap_mul,
      LinearMap.comp_apply]
  rw [hcomm]
  exact norm_kronIdMap_le_of_l2OpNorm_le (norm_nonneg _) le_rfl (consensusProj x)

/-- Static consensus contraction: `‖consensusProj (kronIdMap W x)‖ ≤ σ * ‖consensusProj x‖`. -/
theorem norm_consensusProj_static_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ}
    (hW : IsStaticWeightMatrix G W σ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap W x)‖ ≤ σ * ‖consensusProj x‖ :=
  (norm_consensusProj_kronIdMap_le hW.mem_doublyStochastic x).trans
    (mul_le_mul_of_nonneg_right hW.norm_sub_le (norm_nonneg _))

/-- For any doubly stochastic matrix `M`, `‖M - completeConsensus ι‖ ≤ 1`. -/
theorem l2OpNorm_sub_completeConsensus_le_one {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) :
    ‖M - Matrix.completeConsensus ι‖ ≤ 1 := by
  let B := M - Matrix.completeConsensus ι
  rw [Matrix.cstar_norm_def]
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B).opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  let v := x.ofLp
  have hBx : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B x‖ ^ 2 =
      ∑ i : ι, ((M *ᵥ v) i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, v j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [B, v, Matrix.completeConsensus_mulVec_apply, Real.norm_eq_abs, sq_abs]
  have hx : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [v, dotProduct, sq]
  rw [hBx, hx]
  exact (Matrix.sum_sub_mean_sq_mulVec_le hM v).trans (Matrix.sum_sub_mean_sq_le_dotProduct v)

private lemma dotProduct_mulVec_unitary_diag
    (U : Matrix.unitaryGroup ι ℝ) (d y : ι → ℝ) :
    y ⬝ᵥ (((U : Matrix ι ι ℝ) * Matrix.diagonal d * star (U : Matrix ι ι ℝ)) *ᵥ y) =
      ∑ k, d k * ((star (U : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (U : Matrix ι ι ℝ)ᵀ = star (U : Matrix ι ι ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, hUs]
  simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_eigenvectorUnitary {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (y : ι → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma static_spectral_lt_one_of_symm {G : SimpleGraph ι} (hG : G.Connected)
    {M : Matrix ι ι ℝ} (hM_symm : M.IsSymm) (hM_ds : M ∈ doublyStochastic ℝ ι)
    (hM_diag : ∀ a, 0 < M a a) (hM_adj : ∀ a b, G.Adj a b → 0 < M a b) :
    ‖M - Matrix.completeConsensus ι‖ < 1 := by
  have : Nonempty ι := hG.nonempty
  obtain ⟨i₀⟩ := hG.nonempty
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM_nn : ∀ i j, 0 ≤ M i j := (mem_doublyStochastic_iff_sum.mp hM_ds).1
  let B := M - Matrix.completeConsensus ι
  have hB_symm : B.IsSymm := by
    simp [B, Matrix.IsSymm, hM_symm.eq, Matrix.transpose_completeConsensus]
  have hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  let d := hB.eigenvalues
  have hd_lt : ∀ k : ι, |d k| < 1 := by
    intro k
    by_contra! hk
    let v : ι → ℝ := ⇑(hB.eigenvectorBasis k)
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hB.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hB.eigenvectorBasis.orthonormal.1 k, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simpa [v, dotProduct, sq] using h1
    have hv_eig : B *ᵥ v = d k • v := hB.mulVec_eigenvectorBasis k
    have hB_le : ‖B‖ ≤ 1 := l2OpNorm_sub_completeConsensus_le_one hM_ds
    have hBv_le : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ 1 := by
      let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hu : ‖u‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
        simpa [u, dotProduct, sq] using hv_norm
      have hmul := (B.l2_opNorm_mulVec u).trans (mul_le_mul_of_nonneg_right hB_le (norm_nonneg u))
      rw [hu, mul_one] at hmul
      have hsq : ‖(EuclideanSpace.equiv ι ℝ).symm (B *ᵥ u)‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmul 2
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simpa [u, dotProduct, sq] using hsq
    have hBv_eq : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = (d k) ^ 2 := by
      rw [hv_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hv_norm, mul_one, sq]
    have hd_sq_ge : 1 ≤ (d k) ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hk
    have hd_sq : (d k) ^ 2 = 1 := le_antisymm (hBv_eq ▸ hBv_le) hd_sq_ge
    have hd_ne : d k ≠ 0 := fun h0 ↦ by simp [h0] at hd_sq
    let vbar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, v i
    have hBv_sum : ∑ i : ι, (B *ᵥ v) i = 0 := by
      simp only [B, sub_mulVec, Matrix.completeConsensus_mulVec_apply, Pi.sub_apply,
        Finset.sum_sub_distrib, sum_mulVec_of_mem_doublyStochastic hM_ds,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne,
        one_mul, sub_self]
    have hv_sum : ∑ i : ι, v i = 0 := (mul_eq_zero.mp (by
      calc d k * ∑ i : ι, v i = ∑ i : ι, d k * v i := Finset.mul_sum _ _ _
        _ = ∑ i : ι, (B *ᵥ v) i := by simp [hv_eig]
        _ = 0 := hBv_sum)).resolve_left hd_ne
    have hvbar : vbar = 0 := by simp [vbar, hv_sum]
    have hMv : M *ᵥ v = d k • v := by
      ext i
      have hBi := congrFun hv_eig i
      simp only [B, sub_mulVec, Matrix.completeConsensus_mulVec_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hBi
      change (M *ᵥ v) i - vbar = d k * v i at hBi
      rw [hvbar, sub_zero] at hBi; exact hBi
    have hvar := Matrix.sum_sub_mean_sq_sub_mulVec_eq hM_ds v
    change ∑ i : ι, (v i - vbar) ^ 2 - ∑ i : ι, ((M *ᵥ v) i - vbar) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ a : ι, ∑ b : ι, M i a * M i b * (v a - v b) ^ 2 at hvar
    have hsum_sq : ∑ i : ι, v i ^ 2 = 1 := by simpa [dotProduct, sq] using hv_norm
    have hM_sq : ∑ i : ι, ((M *ᵥ v) i) ^ 2 = 1 := by
      simp only [hMv, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsum_sq, hd_sq,
        mul_one]
    have hpair_zero :
        ∑ i : ι, ∑ a : ι, ∑ b : ι, M i a * M i b * (v a - v b) ^ 2 = 0 := by
      rw [hvbar] at hvar; simp only [sub_zero, hsum_sq, hM_sq, sub_self] at hvar; linarith
    have hterm_nn : ∀ i a b : ι, 0 ≤ M i a * M i b * (v a - v b) ^ 2 := fun i a b ↦
      mul_nonneg (mul_nonneg (hM_nn i a) (hM_nn i b)) (sq_nonneg _)
    have hadj_eq : ∀ a b : ι, G.Adj a b → v a = v b := by
      intro a b hab
      have hsum1 : ∑ a' : ι, ∑ b' : ι, M a a' * M a b' * (v a' - v b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hterm_nn i a' b').mp
          hpair_zero a (Finset.mem_univ a)
      have hsum2 : ∑ b' : ι, M a a * M a b' * (v a - v b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
          Finset.sum_nonneg fun b' _ ↦ hterm_nn a a' b').mp hsum1 a (Finset.mem_univ a)
      have hterm0 : M a a * M a b * (v a - v b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hterm_nn a a b').mp
          hsum2 b (Finset.mem_univ b)
      have hsq0 : (v a - v b) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left
        (mul_ne_zero (hM_diag a).ne' (hM_adj a b hab).ne')
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hconst : ∀ i : ι, v i = v i₀ := fun i ↦ by
      have hrt : Relation.ReflTransGen G.Adj i i₀ :=
        (SimpleGraph.reachable_iff_reflTransGen i i₀).mp (hG.preconnected i i₀)
      induction hrt with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hadj_eq _ _ hbc)
    have hvi0 : v i₀ = 0 := (mul_eq_zero.mp (by
      calc (Fintype.card ι : ℝ) * v i₀ = ∑ _i : ι, v i₀ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ i : ι, v i := Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
        _ = 0 := hv_sum)).resolve_left hne
    have hv0 : v = 0 := funext fun i ↦ (hconst i).trans hvi0
    simp [hv0] at hv_norm
  let Mbound : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun k ↦ |d k|)
  have hM_nn : 0 ≤ Mbound :=
    (abs_nonneg (d i₀)).trans (Finset.le_sup' (fun k ↦ |d k|) (Finset.mem_univ i₀))
  have hM_lt : Mbound < 1 :=
    (Finset.sup'_lt_iff (f := fun k ↦ |d k|) ⟨i₀, Finset.mem_univ i₀⟩).mpr fun k _ ↦ hd_lt k
  have hB_le_M : ‖B‖ ≤ Mbound := by
    rw [Matrix.cstar_norm_def]
    refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B).opNorm_le_bound hM_nn fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hM_nn (norm_nonneg x))
    let U : Matrix ι ι ℝ := hB.eigenvectorUnitary
    have hsu : star U * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    have hspec : B = U * Matrix.diagonal d * star U := by
      simpa [U, d, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
    have hBB : B * B = U * Matrix.diagonal (fun k ↦ d k ^ 2) * star U := by
      conv_lhs => rw [hspec]
      calc (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U)
          = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal d * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
            simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ d k ^ 2) * star U := by
            rw [Matrix.diagonal_mul_diagonal]; simp [sq]
    let y : ι → ℝ := star U *ᵥ x.ofLp
    have hnorm_Bx : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B x‖ ^ 2 =
        ∑ k : ι, d k ^ 2 * y k ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B x‖ ^ 2 =
          x.ofLp ⬝ᵥ ((B * B) *ᵥ x.ofLp) := by
        rw [PiLp.norm_sq_eq_of_L2, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose, hB_symm.eq]
        simp [dotProduct, sq]
      rw [h1, hBB]
      exact dotProduct_mulVec_unitary_diag hB.eigenvectorUnitary (fun k ↦ d k ^ 2) x.ofLp
    have hnorm_x : ‖x‖ ^ 2 = ∑ k : ι, y k ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [dotProduct, sq] using dotProduct_self_eq_sum_star_eigenvectorUnitary hB x.ofLp
    rw [mul_pow, hnorm_Bx, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ k)) 2
  exact hB_le_M.trans_lt hM_lt

/-- For a connected graph `G` and a doubly stochastic decentralized matrix `W`,
`‖W - completeConsensus ι‖ < 1`. -/
theorem static_spectral_lt_one_of_connected {G : SimpleGraph ι} (hG : G.Connected)
    {W : Matrix ι ι ℝ} (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) :
    ‖W - Matrix.completeConsensus ι‖ < 1 := by
  have : Nonempty ι := hG.nonempty
  obtain ⟨hW_nn, hW_row, hW_col⟩ := mem_doublyStochastic_iff_sum.mp hW_ds
  have hWt_ds : Wᵀ ∈ doublyStochastic ℝ ι :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j ↦ hW_nn j i, hW_col, hW_row⟩
  let M : Matrix ι ι ℝ := Wᵀ * W
  have hM_symm : M.IsSymm := by simp [M, Matrix.IsSymm, Matrix.transpose_mul]
  have hM_pos : ∀ a b : ι, 0 < W a a * W a b → 0 < M a b := fun a b hpos ↦ by
    refine lt_of_lt_of_le hpos ?_
    simpa [M, Matrix.mul_apply] using
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (hW_nn k a) (hW_nn k b)) (Finset.mem_univ a)
  have hM_lt : ‖M - Matrix.completeConsensus ι‖ < 1 :=
    static_spectral_lt_one_of_symm hG hM_symm (mul_mem hWt_ds hW_ds)
      (fun a ↦ hM_pos a a (mul_pos (hW_dec.pos_diag a) (hW_dec.pos_diag a)))
      (fun a b hab ↦ hM_pos a b (mul_pos (hW_dec.pos_diag a) (hW_dec.pos_of_adj hab)))
  have hstar_eq : star (W - Matrix.completeConsensus ι) * (W - Matrix.completeConsensus ι) =
      M - Matrix.completeConsensus ι := by
    rw [show star (W - Matrix.completeConsensus ι) = Wᵀ - Matrix.completeConsensus ι by
        simp [Matrix.star_eq_conjTranspose, Matrix.transpose_completeConsensus],
      sub_mul, mul_sub, mul_sub, Matrix.completeConsensus_mul_of_mem_doublyStochastic hW_ds,
      Matrix.mul_completeConsensus_of_mem_doublyStochastic hWt_ds,
      Matrix.completeConsensus_mul_self, sub_self, sub_zero]
  have hB_sq : ‖W - Matrix.completeConsensus ι‖ ^ 2 < 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hstar_eq]; exact hM_lt
  nlinarith [norm_nonneg (W - Matrix.completeConsensus ι)]

/-- A doubly stochastic decentralized matrix on a connected graph satisfies
`IsStaticWeightMatrix G W ‖W - completeConsensus ι‖`. -/
theorem isStaticWeightMatrix_of_connected {G : SimpleGraph ι} (hG : G.Connected)
    {W : Matrix ι ι ℝ} (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) :
    IsStaticWeightMatrix G W ‖W - Matrix.completeConsensus ι‖ :=
  ⟨hW_dec, hW_ds, norm_nonneg _,
    static_spectral_lt_one_of_connected hG hW_ds hW_dec, le_rfl⟩

end StaticWeights

section TimeVaryingWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Windowed backward transition product `W^{k, t} = W k * W (k - 1) * ... * W (k - t + 1)`
for `t ≥ 1`, and `1` for `t = 0`. -/
def tvWindowProd (W : ℕ → Matrix ι ι ℝ) (k t : ℕ) : Matrix ι ι ℝ :=
  if t = 0 then 1 else Matrix.timeVaryingTransition W k (k + 1 - t)

theorem tvWindowProd_def (W : ℕ → Matrix ι ι ℝ) (k t : ℕ) :
    tvWindowProd W k t =
      if t = 0 then 1 else Matrix.timeVaryingTransition W k (k + 1 - t) := rfl

@[simp, grind =]
theorem tvWindowProd_zero (W : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    tvWindowProd W k 0 = 1 := rfl

@[simp]
theorem tvWindowProd_one (W : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    tvWindowProd W k 1 = W k := by
  simp [tvWindowProd_def]

/-- Right-peeling recurrence `tvWindowProd W k (t + 1) = tvWindowProd W k t * W (k - t)`
for `t ≤ k`. -/
theorem tvWindowProd_succ (W : ℕ → Matrix ι ι ℝ) {k t : ℕ} (ht : t ≤ k) :
    tvWindowProd W k (t + 1) = tvWindowProd W k t * W (k - t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · have hsub : k - t ≤ k := Nat.sub_le k t
    have hsucc : k - t + 1 = k + 1 - t := by omega
    rw [tvWindowProd_def, ite_eq_right_iff.2 fun h ↦ absurd h (Nat.succ_ne_zero t),
      tvWindowProd_def, ite_eq_right_iff.2 fun h ↦ absurd h ht_pos.ne']
    rw [show k + 1 - (t + 1) = k - t by omega,
      ← Matrix.timeVaryingTransition_mul_right W hsub, hsucc]

/-- Left-peeling recurrence `tvWindowProd W (k + 1) (t + 1) = W (k + 1) * tvWindowProd W k t`. -/
theorem tvWindowProd_succ_left (W : ℕ → Matrix ι ι ℝ) (k t : ℕ) :
    tvWindowProd W (k + 1) (t + 1) = W (k + 1) * tvWindowProd W k t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · rw [tvWindowProd_def, ite_eq_right_iff.2 fun h ↦ absurd h (Nat.succ_ne_zero t),
      tvWindowProd_def, ite_eq_right_iff.2 fun h ↦ absurd h ht_pos.ne']
    rw [show k + 1 + 1 - (t + 1) = k + 1 - t by omega]
    exact Matrix.timeVaryingTransition_succ_left W (Nat.sub_le (k + 1) t)

/-- Equivalence between `tvWindowProd W k t` and `Matrix.transitionProd W (k + 1 - t) t`
for `t ≤ k + 1`. -/
theorem tvWindowProd_eq_transitionProd (W : ℕ → Matrix ι ι ℝ) {k t : ℕ} (ht : t ≤ k + 1) :
    tvWindowProd W k t = Matrix.transitionProd W (k + 1 - t) t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · have hle : k + 1 - t ≤ k := by omega
    rw [tvWindowProd_def, ite_eq_right_iff.2 fun h ↦ absurd h ht_pos.ne',
      Matrix.timeVaryingTransition_of_le W hle]
    congr 1
    omega

theorem tvWindowProd_mem_doublyStochastic {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k t : ℕ) :
    tvWindowProd W k t ∈ doublyStochastic ℝ ι := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [tvWindowProd_def, ite_eq_right_iff.2 fun h ↦ absurd h ht]
    exact Matrix.timeVaryingTransition_mem_doublyStochastic hW k (k + 1 - t)

/-- A time-varying graph sequence `G : ℕ → SimpleGraph ι` is `γ`-connected when `1 ≤ γ` and the
union graph `⨆ r : Fin γ, G (k + r)` is connected for every `k : ℕ`. -/
def IsGammaConnected {ι : Type*} (G : ℕ → SimpleGraph ι) (γ : ℕ) : Prop :=
  1 ≤ γ ∧ ∀ k : ℕ, (⨆ r : Fin γ, G (k + r)).Connected

theorem isGammaConnected_def {ι : Type*} (G : ℕ → SimpleGraph ι) (γ : ℕ) :
    IsGammaConnected G γ = (1 ≤ γ ∧ ∀ k : ℕ, (⨆ r : Fin γ, G (k + r)).Connected) := rfl

@[simp, grind =]
theorem isGammaConnected_iff {ι : Type*} {G : ℕ → SimpleGraph ι} {γ : ℕ} :
    IsGammaConnected G γ ↔ 1 ≤ γ ∧ ∀ k : ℕ, (⨆ r : Fin γ, G (k + r)).Connected := Iff.rfl

namespace IsGammaConnected

variable {ι : Type*} {G : ℕ → SimpleGraph ι} {γ : ℕ}

theorem one_le (h : IsGammaConnected G γ) : 1 ≤ γ := h.1
theorem connected_sup (h : IsGammaConnected G γ) (k : ℕ) :
    (⨆ r : Fin γ, G (k + r)).Connected := h.2 k

end IsGammaConnected

/-- Time-varying weight sequence assumption: `1 ≤ γ`, each `W k` is decentralized on `G k` and
doubly stochastic, `0 ≤ σγ < 1`, and `‖tvWindowProd W k γ - completeConsensus ι‖ ≤ σγ`
for all `k ≥ γ - 1`. -/
def IsTimeVaryingWeightSeq (G : ℕ → SimpleGraph ι) (W : ℕ → Matrix ι ι ℝ)
    (γ : ℕ) (σγ : ℝ) : Prop :=
  1 ≤ γ ∧ (∀ k, IsDecentralizedMatrix (G k) (W k)) ∧
    (∀ k, W k ∈ doublyStochastic ℝ ι) ∧ 0 ≤ σγ ∧ σγ < 1 ∧
    ∀ k, γ - 1 ≤ k → ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ

theorem isTimeVaryingWeightSeq_def (G : ℕ → SimpleGraph ι) (W : ℕ → Matrix ι ι ℝ)
    (γ : ℕ) (σγ : ℝ) :
    IsTimeVaryingWeightSeq G W γ σγ =
      (1 ≤ γ ∧ (∀ k, IsDecentralizedMatrix (G k) (W k)) ∧
        (∀ k, W k ∈ doublyStochastic ℝ ι) ∧ 0 ≤ σγ ∧ σγ < 1 ∧
        ∀ k, γ - 1 ≤ k → ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ) := rfl

@[simp, grind =]
theorem isTimeVaryingWeightSeq_iff {G : ℕ → SimpleGraph ι} {W : ℕ → Matrix ι ι ℝ}
    {γ : ℕ} {σγ : ℝ} :
    IsTimeVaryingWeightSeq G W γ σγ ↔
      1 ≤ γ ∧ (∀ k, IsDecentralizedMatrix (G k) (W k)) ∧
        (∀ k, W k ∈ doublyStochastic ℝ ι) ∧ 0 ≤ σγ ∧ σγ < 1 ∧
        ∀ k, γ - 1 ≤ k → ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ := Iff.rfl

namespace IsTimeVaryingWeightSeq

variable {G : ℕ → SimpleGraph ι} {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}

theorem one_le (h : IsTimeVaryingWeightSeq G W γ σγ) : 1 ≤ γ := h.1
theorem isDecentralized (h : IsTimeVaryingWeightSeq G W γ σγ) (k : ℕ) :
    IsDecentralizedMatrix (G k) (W k) := h.2.1 k
theorem mem_doublyStochastic (h : IsTimeVaryingWeightSeq G W γ σγ) (k : ℕ) :
    W k ∈ doublyStochastic ℝ ι := h.2.2.1 k
theorem nonneg_sigma (h : IsTimeVaryingWeightSeq G W γ σγ) : 0 ≤ σγ := h.2.2.2.1
theorem sigma_lt_one (h : IsTimeVaryingWeightSeq G W γ σγ) : σγ < 1 := h.2.2.2.2.1
theorem norm_sub_le (h : IsTimeVaryingWeightSeq G W γ σγ) (k : ℕ) (hk : γ - 1 ≤ k) :
    ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ := h.2.2.2.2.2 k hk

end IsTimeVaryingWeightSeq

/-- Triple of time-varying weight sequences sharing common window length `γ` and contraction
factor `σγ`. -/
def IsTimeVaryingWeightTriple (G₁ G₂ G₃ : ℕ → SimpleGraph ι)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (γ : ℕ) (σγ : ℝ) : Prop :=
  IsTimeVaryingWeightSeq G₁ W₁ γ σγ ∧ IsTimeVaryingWeightSeq G₂ W₂ γ σγ ∧
    IsTimeVaryingWeightSeq G₃ W₃ γ σγ

theorem isTimeVaryingWeightTriple_def (G₁ G₂ G₃ : ℕ → SimpleGraph ι)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (γ : ℕ) (σγ : ℝ) :
    IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ =
      (IsTimeVaryingWeightSeq G₁ W₁ γ σγ ∧ IsTimeVaryingWeightSeq G₂ W₂ γ σγ ∧
        IsTimeVaryingWeightSeq G₃ W₃ γ σγ) := rfl

@[simp, grind =]
theorem isTimeVaryingWeightTriple_iff {G₁ G₂ G₃ : ℕ → SimpleGraph ι}
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ} :
    IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ ↔
      IsTimeVaryingWeightSeq G₁ W₁ γ σγ ∧ IsTimeVaryingWeightSeq G₂ W₂ γ σγ ∧
        IsTimeVaryingWeightSeq G₃ W₃ γ σγ := Iff.rfl

namespace IsTimeVaryingWeightTriple

variable {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ}
  {γ : ℕ} {σγ : ℝ}

theorem seq₁ (h : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingWeightSeq G₁ W₁ γ σγ := h.1
theorem seq₂ (h : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingWeightSeq G₂ W₂ γ σγ := h.2.1
theorem seq₃ (h : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingWeightSeq G₃ W₃ γ σγ := h.2.2

end IsTimeVaryingWeightTriple

/-- `γ`-step time-varying consensus contraction for `k ≥ γ - 1`. -/
theorem norm_consensusProj_tvWindowProd_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : ℕ → SimpleGraph ι} {W : ℕ → Matrix ι ι ℝ}
    {γ : ℕ} {σγ : ℝ} (hW : IsTimeVaryingWeightSeq G W γ σγ) {k : ℕ} (hk : γ - 1 ≤ k)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap (tvWindowProd W k γ) x)‖ ≤ σγ * ‖consensusProj x‖ :=
  (norm_consensusProj_kronIdMap_le
    (tvWindowProd_mem_doublyStochastic hW.mem_doublyStochastic k γ) x).trans
    (mul_le_mul_of_nonneg_right (hW.norm_sub_le k hk) (norm_nonneg _))

/-- Short-window nonexpansiveness of `tvWindowProd W k t` for `t ≤ k + 1`. -/
theorem norm_consensusProj_tvWindowProd_nonexpansive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ r, W r ∈ doublyStochastic ℝ ι) {k t : ℕ} (ht : t ≤ k + 1)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap (tvWindowProd W k t) x)‖ ≤ ‖consensusProj x‖ := by
  have hmem : tvWindowProd W k t ∈ doublyStochastic ℝ ι := by
    rw [tvWindowProd_eq_transitionProd W ht]
    exact Matrix.transitionProd_mem_doublyStochastic hW (k + 1 - t) t
  exact (norm_consensusProj_kronIdMap_le hmem x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2OpNorm_sub_completeConsensus_le_one hmem))

end TimeVaryingWeights

section MetropolisWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Metropolis-Hastings consensus weight matrix associated with a simple graph `G`:
off-diagonal entry `(1 + max (G.degree i) (G.degree j))⁻¹` on edges, `0` on non-edges,
and diagonal `1 - ∑ l ∈ G.neighborFinset i, (1 + max (G.degree i) (G.degree l))⁻¹`. -/
noncomputable def metropolisWeight (G : SimpleGraph ι) : Matrix ι ι ℝ :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun i j ↦
    if i = j then
      1 - ∑ l ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹
    else if G.Adj i j then
      (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹
    else 0

omit [Fintype ι] [DecidableEq ι] in
private lemma simpleGraph_degree_eq_of_fintype (G : SimpleGraph ι) (u : ι)
    (inst₁ inst₂ : Fintype (G.neighborSet u)) :
    @SimpleGraph.degree ι G u inst₁ = @SimpleGraph.degree ι G u inst₂ := by
  have h1 := @SimpleGraph.card_neighborSet_eq_degree ι G u inst₁
  have h2 := @SimpleGraph.card_neighborSet_eq_degree ι G u inst₂
  rw [← h1, ← h2]
  exact @Fintype.card_congr (G.neighborSet u) (G.neighborSet u) inst₁ inst₂ (Equiv.refl _)

/-- Definitional formula for `metropolisWeight` with an explicit adjacency decidability instance. -/
theorem metropolisWeight_def (G : SimpleGraph ι) [DecidableRel G.Adj] :
    metropolisWeight G = Matrix.of fun i j ↦
      if i = j then
        1 - ∑ l ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹
      else if G.Adj i j then
        (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹
      else 0 := by
  ext i j
  dsimp only [metropolisWeight, Matrix.of_apply]
  split_ifs with hij hadj
  · congr 1
    refine Finset.sum_bij (fun l _ ↦ l)
      (fun l hl ↦ by rw [SimpleGraph.mem_neighborFinset] at hl ⊢; exact hl)
      (fun _ _ _ _ h ↦ h)
      (fun l hl ↦ ⟨l, by rw [SimpleGraph.mem_neighborFinset] at hl ⊢; exact hl, rfl⟩)
      (fun l _ ↦ by congr 4 <;> exact simpleGraph_degree_eq_of_fintype G _ _ _)
  · congr 4 <;> exact simpleGraph_degree_eq_of_fintype G _ _ _
  · rfl

@[simp]
theorem metropolisWeight_apply_diag (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    metropolisWeight G i i =
      1 - ∑ l ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹ := by
  rw [metropolisWeight_def G]; simp

@[simp]
theorem metropolisWeight_apply_adj (G : SimpleGraph ι) [DecidableRel G.Adj]
    {i j : ι} (hadj : G.Adj i j) :
    metropolisWeight G i j = (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹ := by
  rw [metropolisWeight_def G]; simp [G.ne_of_adj hadj, hadj]

@[simp]
theorem metropolisWeight_apply_of_not_adj (G : SimpleGraph ι)
    {i j : ι} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
    metropolisWeight G i j = 0 := by
  classical
  rw [metropolisWeight_def G]; simp [hne, hnadj]

/-- Symmetry of the Metropolis weight matrix `metropolisWeight G`. -/
theorem metropolisWeight_symm (G : SimpleGraph ι) : (metropolisWeight G).IsSymm := by
  classical
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [metropolisWeight_apply_adj G hadj, metropolisWeight_apply_adj G hadj.symm, max_comm]
    · have hnadj : ¬ G.Adj j i := fun h ↦ hadj h.symm
      rw [metropolisWeight_apply_of_not_adj G hij hadj,
        metropolisWeight_apply_of_not_adj G (Ne.symm hij) hnadj]

/-- Every diagonal entry of `metropolisWeight G` is at least `(Fintype.card ι : ℝ)⁻¹`. -/
theorem inv_card_le_metropolisWeight_diag (G : SimpleGraph ι) (i : ι) :
    (Fintype.card ι : ℝ)⁻¹ ≤ metropolisWeight G i i := by
  classical
  have : Nonempty ι := ⟨i⟩
  rw [metropolisWeight_apply_diag G i]
  have hdeg_lt : G.degree i < Fintype.card ι := G.degree_lt_card_verts i
  have hdeg_le : (1 : ℝ) + G.degree i ≤ Fintype.card ι := by
    exact_mod_cast (by omega : 1 + G.degree i ≤ Fintype.card ι)
  have hterm_le : ∀ l ∈ G.neighborFinset i,
      (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹ ≤ (1 + (G.degree i : ℝ))⁻¹ := fun l _ ↦ by
    refine inv_anti₀ (by positivity) ?_
    gcongr
    exact le_max_left _ _
  have hsum_le : ∑ l ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹ ≤
      (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ := by
    calc ∑ l ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹
        ≤ ∑ _l ∈ G.neighborFinset i, (1 + (G.degree i : ℝ))⁻¹ := Finset.sum_le_sum hterm_le
      _ = (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have h1d : (1 : ℝ) + G.degree i ≠ 0 := by positivity
  have hcard_le : (Fintype.card ι : ℝ)⁻¹ ≤ (1 + (G.degree i : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hdeg_le
  have hid : (1 : ℝ) - (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ = (1 + (G.degree i : ℝ))⁻¹ := by
    field_simp [h1d]
    ring
  linarith

/-- Every strictly positive entry of `metropolisWeight G` is at least `(Fintype.card ι : ℝ)⁻¹`. -/
theorem inv_card_le_metropolisWeight_of_pos (G : SimpleGraph ι) {i j : ι}
    (hpos : 0 < metropolisWeight G i j) :
    (Fintype.card ι : ℝ)⁻¹ ≤ metropolisWeight G i j := by
  classical
  have : Nonempty ι := ⟨i⟩
  by_cases hij : i = j
  · subst hij
    exact inv_card_le_metropolisWeight_diag G i
  · have hadj : G.Adj i j := by
      by_contra hnadj
      rw [metropolisWeight_apply_of_not_adj G hij hnadj] at hpos
      exact lt_irrefl 0 hpos
    rw [metropolisWeight_apply_adj G hadj]
    have hdi : G.degree i < Fintype.card ι := G.degree_lt_card_verts i
    have hdj : G.degree j < Fintype.card ι := G.degree_lt_card_verts j
    have hmax_nat : 1 + max (G.degree i) (G.degree j) ≤ Fintype.card ι := by omega
    have hmax : (1 : ℝ) + max (G.degree i : ℝ) (G.degree j : ℝ) ≤ Fintype.card ι := by
      rw [← Nat.cast_max]
      exact_mod_cast hmax_nat
    exact inv_anti₀ (by positivity) hmax

/-- `metropolisWeight G` is doubly stochastic for every finite simple graph `G`. -/
theorem metropolisWeight_mem_doublyStochastic (G : SimpleGraph ι) :
    metropolisWeight G ∈ doublyStochastic ℝ ι := by
  classical
  rw [mem_doublyStochastic_iff_sum]
  have hnonneg : ∀ i j : ι, 0 ≤ metropolisWeight G i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      exact (inv_nonneg.mpr (Nat.cast_nonneg _)).trans (inv_card_le_metropolisWeight_diag G i)
    · by_cases hadj : G.Adj i j
      · rw [metropolisWeight_apply_adj G hadj]; positivity
      · rw [metropolisWeight_apply_of_not_adj G hij hadj]
  have hrow : ∀ i : ι, ∑ j : ι, metropolisWeight G i j = 1 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), metropolisWeight_apply_diag G i]
    have hoff : ∑ j ∈ Finset.univ.erase i, metropolisWeight G i j =
        ∑ l ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree l) : ℝ))⁻¹ := by
      have h1 : ∑ j ∈ Finset.univ.erase i, metropolisWeight G i j =
          ∑ j ∈ Finset.univ.erase i,
            if G.Adj i j then (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases hadj : G.Adj i j
        · simp [hadj]
        · simp [metropolisWeight_apply_of_not_adj G hji hadj, hadj]
      have hfilt : (Finset.univ.erase i).filter (G.Adj i) = G.neighborFinset i := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨And.right, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [h1, ← Finset.sum_filter, hfilt]
    rw [hoff]
    ring
  refine ⟨hnonneg, hrow, fun j ↦ ?_⟩
  calc ∑ i : ι, metropolisWeight G i j
      = ∑ i : ι, (metropolisWeight G)ᵀ j i := rfl
    _ = ∑ i : ι, metropolisWeight G j i := by rw [metropolisWeight_symm G]
    _ = 1 := hrow j

/-- `metropolisWeight G` is decentralized with respect to `G`. -/
theorem isDecentralizedMatrix_metropolisWeight (G : SimpleGraph ι) :
    IsDecentralizedMatrix G (metropolisWeight G) := by
  classical
  refine ⟨fun i j ↦ ⟨fun hpos ↦ ?_, fun hor ↦ ?_⟩, fun i j hnot ↦ ?_⟩
  · by_cases hij : i = j
    · exact Or.inr hij
    · refine Or.inl ?_
      by_contra hnadj
      rw [metropolisWeight_apply_of_not_adj G hij hnadj] at hpos
      exact lt_irrefl 0 hpos
  · rcases hor with hadj | rfl
    · rw [metropolisWeight_apply_adj G hadj]; positivity
    · have : Nonempty ι := ⟨i⟩
      have hcard : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      exact hcard.trans_le (inv_card_le_metropolisWeight_diag G i)
  · push Not at hnot
    exact metropolisWeight_apply_of_not_adj G hnot.2 hnot.1

/-- On any connected finite simple graph `G`, `metropolisWeight G` satisfies
`IsStaticWeightMatrix`. -/
theorem isStaticWeightMatrix_metropolisWeight_of_connected {G : SimpleGraph ι} (hG : G.Connected) :
    IsStaticWeightMatrix G (metropolisWeight G)
      ‖metropolisWeight G - Matrix.completeConsensus ι‖ :=
  isStaticWeightMatrix_of_connected hG
    (metropolisWeight_mem_doublyStochastic G) (isDecentralizedMatrix_metropolisWeight G)

private lemma transitionProd_shift_eq {W : ℕ → Matrix ι ι ℝ} (k₀ d : ℕ) :
    let W' : ℕ → Matrix ι ι ℝ := fun t ↦ if t = 0 then 1 else W (k₀ + t - 1)
    Matrix.transitionProd W' 1 d = Matrix.transitionProd W k₀ d := by
  intro W'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Matrix.transitionProd_succ, Matrix.transitionProd_succ, ih]
    have hW' : W' (1 + d) = W (k₀ + d) := by
      dsimp only [W']; rw [ite_eq_right_iff.2 (by omega)]; congr 1; omega
    rw [hW']

/-- On any `γ`-connected sequence of finite simple graphs `G`, `fun k ↦ metropolisWeight (G k)`
satisfies `IsTimeVaryingWeightSeq` with explicit contraction bound `0` for `card ι = 1` and
`Real.sqrt (1 - 4 * (Fintype.card ι : ℝ)⁻¹ / (Fintype.card ι : ℝ) ^ 2)` for `2 ≤ card ι`. -/
theorem isTimeVaryingWeightSeq_metropolisWeight_of_isGammaConnected
    {G : ℕ → SimpleGraph ι} {γ : ℕ} (hG : IsGammaConnected G γ) :
    IsTimeVaryingWeightSeq G (fun k ↦ metropolisWeight (G k)) γ
      (if 2 ≤ Fintype.card ι then
        Real.sqrt (1 - 4 * (Fintype.card ι : ℝ)⁻¹ / (Fintype.card ι : ℝ) ^ 2)
      else 0) := by
  have : Nonempty ι := (hG.connected_sup 0).nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let W : ℕ → Matrix ι ι ℝ := fun k ↦ metropolisWeight (G k)
  let η : ℝ := (Fintype.card ι : ℝ)⁻¹
  let σγ : ℝ :=
    if 2 ≤ Fintype.card ι then Real.sqrt (1 - 4 * η / (Fintype.card ι : ℝ) ^ 2) else 0
  have hη_pos : 0 < η := inv_pos.mpr hcard_pos
  have hσ_nn : 0 ≤ σγ := by
    dsimp only [σγ]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
  have hσ_lt : σγ < 1 := by
    dsimp only [σγ]; split_ifs
    · have hdiv_pos : 0 < 4 * η / (Fintype.card ι : ℝ) ^ 2 := by positivity
      exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by rw [one_pow]; linarith)
    · norm_num
  refine ⟨hG.one_le, fun k ↦ isDecentralizedMatrix_metropolisWeight (G k),
    fun k ↦ metropolisWeight_mem_doublyStochastic (G k), hσ_nn, hσ_lt, fun k hk ↦ ?_⟩
  by_cases hcard1 : Fintype.card ι ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hzero : tvWindowProd W k γ - Matrix.completeConsensus ι = 0 := by
      ext i j; obtain rfl : i = j := Subsingleton.elim i j
      have hmem := tvWindowProd_mem_doublyStochastic
        (fun r ↦ metropolisWeight_mem_doublyStochastic (G r)) k γ
      have hsum1 : ∑ l : ι, tvWindowProd W k γ i l = tvWindowProd W k γ i i :=
        Finset.sum_eq_single i (fun l _ hli ↦ absurd (Subsingleton.elim l i) hli)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      have hrow : tvWindowProd W k γ i i = 1 :=
        hsum1.symm.trans (sum_row_of_mem_doublyStochastic hmem i)
      simp [hrow, le_antisymm hcard1 Fintype.card_pos]
    rw [hzero, norm_zero]; exact hσ_nn
  · have hcard2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
    have hrad_nn : 0 ≤ 1 - 4 * η / (Fintype.card ι : ℝ) ^ 2 := by
      have hη_le : η ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hcard2
      have hden_ge : (4 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
      have hfrac_le : 4 * η / (Fintype.card ι : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hσ_eq : σγ = Real.sqrt (1 - 4 * η / (Fintype.card ι : ℝ) ^ 2) :=
      ite_eq_left_iff.2 fun h ↦ absurd (by omega : 2 ≤ Fintype.card ι) h
    have hσ_sq : σγ ^ 2 = 1 - 4 * η / (Fintype.card ι : ℝ) ^ 2 := by
      rw [hσ_eq, Real.sq_sqrt hrad_nn]
    let k₀ : ℕ := k + 1 - γ
    let W' : ℕ → Matrix ι ι ℝ := fun t ↦ if t = 0 then 1 else W (k₀ + t - 1)
    have hW'_ds : ∀ t, W' t ∈ doublyStochastic ℝ ι := fun t ↦ by
      dsimp only [W']
      split_ifs
      · exact one_mem _
      · exact metropolisWeight_mem_doublyStochastic (G _)
    have hW'_diag : ∀ t i, η ≤ W' t i i := fun t i ↦ by
      dsimp only [W']
      split_ifs
      · simp only [Matrix.one_apply_eq]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
      · exact inv_card_le_metropolisWeight_diag (G _) i
    have hW'_pos : ∀ t i j, 0 < W' t i j → η ≤ W' t i j := fun t i j hij ↦ by
      dsimp only [W'] at hij ⊢
      split_ifs at hij ⊢
      · by_cases heq : i = j
        · subst heq
          simp only [Matrix.one_apply_eq]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
        · simp [Matrix.one_apply_ne heq] at hij
      · exact inv_card_le_metropolisWeight_of_pos (G _) hij
    have hW'_conn : Matrix.IsPeriodicStronglyConnected W' γ := by
      refine ⟨hG.one_le, fun m u v ↦ ?_⟩
      set D := Digraph.ofArcSet
        {(j, i) | ∃ l ∈ Finset.Icc 1 γ, 0 < W' (m + l) i j}
      have hadj : ∀ a b : ι, (⨆ r : Fin γ, G ((k₀ + m) + r)).Adj a b → D.Adj a b := by
        intro a b hab
        rw [SimpleGraph.iSup_adj] at hab
        obtain ⟨r, hr⟩ := hab
        have hr' : (G ((k₀ + m) + r.val)).Adj b a := hr.symm
        have hpos_ba : 0 < W ((k₀ + m) + r.val) b a :=
          (isDecentralizedMatrix_metropolisWeight (G ((k₀ + m) + r.val))).pos_of_adj hr'
        simp only [D, Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
        refine ⟨r.val + 1, ⟨by omega, by omega⟩, ?_⟩
        dsimp only [W']
        rw [ite_eq_right_iff.2 (by omega)]
        simpa only [show k₀ + (m + (r.val + 1)) - 1 = (k₀ + m) + r.val by omega] using hpos_ba
      have hrt : Relation.ReflTransGen (⨆ r : Fin γ, G ((k₀ + m) + r)).Adj u v :=
        (SimpleGraph.reachable_iff_reflTransGen u v).mp
          ((hG.connected_sup (k₀ + m)).preconnected u v)
      induction hrt with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail (hadj _ _ hbc)
    have hwin_eq : tvWindowProd W k γ = Matrix.transitionProd W' (0 + 1) γ := by
      have hle : γ ≤ k + 1 := by omega
      rw [tvWindowProd_eq_transitionProd W hle, zero_add]
      exact (transitionProd_shift_eq k₀ γ).symm
    let B := tvWindowProd W k γ - Matrix.completeConsensus ι
    rw [Matrix.cstar_norm_def]
    refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B).opNorm_le_bound hσ_nn fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hσ_nn (norm_nonneg x))
    let v := x.ofLp
    have hBx : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B x‖ ^ 2 =
        ∑ i : ι, ((Matrix.transitionProd W' (0 + 1) γ *ᵥ v) i -
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, v j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [B, hwin_eq, v, Matrix.completeConsensus_mulVec_apply,
        Real.norm_eq_abs, sq_abs]
    have hx : ‖x‖ ^ 2 = v ⬝ᵥ v := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [v, dotProduct, sq]
    have hvar := (Matrix.variance_transitionProd_le_of_isPeriodicStronglyConnected
      hη_pos hW'_ds hW'_diag hW'_pos hW'_conn 0 v).1
    rw [hBx, mul_pow, hσ_sq, hx]
    exact hvar.trans (mul_le_mul_of_nonneg_left (Matrix.sum_sub_mean_sq_le_dotProduct v) hrad_nn)

end MetropolisWeights

end NetworkWeights

end Papers.arxiv_2104_02596

end
