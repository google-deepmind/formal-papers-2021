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

public import Papers.arxiv_2104_02596.Assumptions

/-!
# Accelerated Gradient Tracking Algorithm, Step Sizes, and Inexact Descent

General consensus gossip matrices, accelerated gradient tracking iterates over time-varying
and static networks, agent-average recurrences, single-step consensus disagreement inequalities,
Nesterov extrapolation step-size sequences, and inexact accelerated gradient descent telescoping
lemmas, formalized in Lean under standard Lean axioms.

## Main declarations

* **General consensus gossip matrices**: `Papers.arxiv_2104_02596.IsConsensusGossipMatrix`,
  `Papers.arxiv_2104_02596.agentAvg_kronIdMap_of_colSum_one`,
  `Papers.arxiv_2104_02596.agentAvg_kronIdMap_of_isConsensusGossipMatrix`,
  `Papers.arxiv_2104_02596.norm_consensusProj_kronIdMap_of_isConsensusGossipMatrix`,
  `Papers.arxiv_2104_02596.IsStaticWeightMatrix.isConsensusGossipMatrix`.
* **Accelerated gradient tracking iterates**: `Papers.arxiv_2104_02596.AccGTIterate`,
  `Papers.arxiv_2104_02596.tvAccGTInit`, `Papers.arxiv_2104_02596.tvAccGTStep`,
  `Papers.arxiv_2104_02596.tvAccGTSeq`, `Papers.arxiv_2104_02596.staticAccGTSeq`,
  `Papers.arxiv_2104_02596.tvAccGTSeq_local_step_of_isolated`,
  `Papers.arxiv_2104_02596.tvAccGTSeq_local_step_of_eq_one`.
* **Average recurrences and consensus step bounds**:
  `Papers.arxiv_2104_02596.agentAvg_tvAccGTSeq_y`,
  `Papers.arxiv_2104_02596.agentAvg_tvAccGTSeq_s_sub`,
  `Papers.arxiv_2104_02596.agentAvg_tvAccGTSeq_s`,
  `Papers.arxiv_2104_02596.agentAvg_tvAccGTSeq_z`,
  `Papers.arxiv_2104_02596.agentAvg_tvAccGTSeq_x`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvAccGTSeq_y`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvAccGTSeq_y_le`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvAccGTSeq_s_succ`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvAccGTSeq_z_succ`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvAccGTSeq_x_succ`.
* **Nesterov step-size sequence**: `Papers.arxiv_2104_02596.IsNesterovStepSeq`,
  `Papers.arxiv_2104_02596.nesterovTheta`,
  `Papers.arxiv_2104_02596.isNesterovStepSeq_nesterovTheta`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.eq_nesterovTheta`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.le_one`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.strictAnti`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.inv_sub_inv_le_one`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.inv_add_half_le_inv`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.inv_le_add_one`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.inv_add_one_le`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.add_two_div_two_le_inv`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.le_two_div_add_two`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.le_two_div_add_one`,
  `Papers.arxiv_2104_02596.IsNesterovStepSeq.le_mul_succ`.
* **Inexact accelerated gradient descent lemmas**: `Papers.arxiv_2104_02596.thetaPrevInvSq`,
  `Papers.arxiv_2104_02596.inexactAccGT_step_descent`,
  `Papers.arxiv_2104_02596.inexactAccGT_nonstrong_telescope`,
  `Papers.arxiv_2104_02596.inexactAccGT_strong_telescope`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Sections 2.2–2.3, 3.1,
4.1, and 4.2:

* Section 2.2, equations–, and Section 3.1, equations–: `AccGTIterate`, `tvAccGTInit`,
  `tvAccGTStep`,
  `tvAccGTSeq`, `staticAccGTSeq`.
* Section 2.3 (lines 417–430): `IsConsensusGossipMatrix` (unifying doubly stochastic static
  weight matrices and multi-step Chebyshev gossip polynomials).
* Section 3.1, local computation remark (lines 482–492): `tvAccGTSeq_local_step_of_isolated`,
  `tvAccGTSeq_local_step_of_eq_one`.
* Section 4.1, equations–: `agentAvg_tvAccGTSeq_y`,
  `agentAvg_tvAccGTSeq_s_sub`, `agentAvg_tvAccGTSeq_s`, `agentAvg_tvAccGTSeq_z`,
  `agentAvg_tvAccGTSeq_x`.
* Section 4.1, Lemma 4, equations,,: `inexactAccGT_step_descent`,
  `inexactAccGT_nonstrong_telescope`,
  `inexactAccGT_strong_telescope`.
* Section 4.2, equations–:
  `norm_consensusProj_tvAccGTSeq_y`, `norm_consensusProj_tvAccGTSeq_y_le`,
  `norm_consensusProj_tvAccGTSeq_s_succ`, `norm_consensusProj_tvAccGTSeq_z_succ`,
  `norm_consensusProj_tvAccGTSeq_x_succ`.
* Section 4.2, Lemma 6, equation, and Section 4.3,
  Lemma 9: `IsNesterovStepSeq`, `nesterovTheta`, and step-size bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. General Consensus Gossip Matrix Predicate -/

section ConsensusGossipMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General consensus gossip matrix assumption: `W` has all row sums and column sums equal to
`1`, `0 ≤ σ < 1`, and spectral norm distance `‖W - completeConsensus ι‖ ≤ σ` (without requiring
entrywise nonnegativity, covering both doubly stochastic matrices and Chebyshev gossip polynomials).
-/
def IsConsensusGossipMatrix (W : Matrix ι ι ℝ) (σ : ℝ) : Prop :=
  (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1) ∧ 0 ≤ σ ∧ σ < 1 ∧
    ‖W - Matrix.completeConsensus ι‖ ≤ σ

theorem isConsensusGossipMatrix_def (W : Matrix ι ι ℝ) (σ : ℝ) :
    IsConsensusGossipMatrix W σ =
      ((∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1) ∧ 0 ≤ σ ∧ σ < 1 ∧
        ‖W - Matrix.completeConsensus ι‖ ≤ σ) := rfl

@[simp, grind =]
theorem isConsensusGossipMatrix_iff {W : Matrix ι ι ℝ} {σ : ℝ} :
    IsConsensusGossipMatrix W σ ↔
      (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1) ∧ 0 ≤ σ ∧ σ < 1 ∧
        ‖W - Matrix.completeConsensus ι‖ ≤ σ := Iff.rfl

namespace IsConsensusGossipMatrix
variable {W : Matrix ι ι ℝ} {σ : ℝ}
theorem rowSum_one (h : IsConsensusGossipMatrix W σ) (i : ι) : ∑ j, W i j = 1 := h.1 i
theorem colSum_one (h : IsConsensusGossipMatrix W σ) (j : ι) : ∑ i, W i j = 1 := h.2.1 j
theorem nonneg_sigma (h : IsConsensusGossipMatrix W σ) : 0 ≤ σ := h.2.2.1
theorem sigma_lt_one (h : IsConsensusGossipMatrix W σ) : σ < 1 := h.2.2.2.1
theorem norm_sub_le (h : IsConsensusGossipMatrix W σ) :
    ‖W - Matrix.completeConsensus ι‖ ≤ σ := h.2.2.2.2
end IsConsensusGossipMatrix

omit [DecidableEq ι] in
/-- Multiplication by any column-sum-`1` real matrix preserves the agent average on `PiLp 2`. -/
theorem agentAvg_kronIdMap_of_colSum_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : Matrix ι ι ℝ} (hM : ∀ j, ∑ i, M i j = 1)
    (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (Matrix.kronIdMap M x) = agentAvg x := by
  simp only [agentAvg_apply, Matrix.kronIdMap_apply]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, hM j, one_smul]

/-- Multiplication by any consensus gossip matrix preserves the agent average on `PiLp 2`. -/
theorem agentAvg_kronIdMap_of_isConsensusGossipMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (Matrix.kronIdMap W x) = agentAvg x :=
  agentAvg_kronIdMap_of_colSum_one hW.colSum_one x

omit [DecidableEq ι] in
private lemma completeConsensus_mul_of_colSum_one {W : Matrix ι ι ℝ}
    (hcol : ∀ j, ∑ i, W i j = 1) :
    Matrix.completeConsensus ι * W = Matrix.completeConsensus ι := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.mul_sum, hcol j, mul_one]

omit [DecidableEq ι] in
private lemma mul_completeConsensus_of_rowSum_one {W : Matrix ι ι ℝ}
    (hrow : ∀ i, ∑ j, W i j = 1) :
    W * Matrix.completeConsensus ι = Matrix.completeConsensus ι := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul, hrow i, one_mul]

private lemma consensusProjMatrix_mul_of_sum_eq_one {W : Matrix ι ι ℝ}
    (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1) :
    Matrix.consensusProjMatrix ι * W =
      (W - Matrix.completeConsensus ι) * Matrix.consensusProjMatrix ι := by
  have hcp : Matrix.consensusProjMatrix ι = 1 - Matrix.completeConsensus ι := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix]; abel
  rw [hcp, sub_mul, one_mul, mul_sub, mul_one, sub_mul,
    completeConsensus_mul_of_colSum_one hcol, mul_completeConsensus_of_rowSum_one hrow,
    Matrix.completeConsensus_mul_self]
  abel

/-- Consensus disagreement contraction for any consensus gossip matrix:
`‖consensusProj (kronIdMap W x)‖ ≤ σ * ‖consensusProj x‖`. -/
theorem norm_consensusProj_kronIdMap_of_isConsensusGossipMatrix {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ} {σ : ℝ}
    (hW : IsConsensusGossipMatrix W σ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap W x)‖ ≤ σ * ‖consensusProj x‖ := by
  have hcomm : consensusProj (Matrix.kronIdMap W x) =
      Matrix.kronIdMap (W - Matrix.completeConsensus ι) (consensusProj x) := by
    rw [consensusProj_def, consensusProj_def, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      consensusProjMatrix_mul_of_sum_eq_one hW.rowSum_one hW.colSum_one, Matrix.kronIdMap_mul,
      LinearMap.comp_apply]
  rw [hcomm]
  exact norm_kronIdMap_le_of_l2OpNorm_le hW.nonneg_sigma hW.norm_sub_le (consensusProj x)

/-- Any static doubly stochastic weight matrix `IsStaticWeightMatrix G W σ` satisfies
`IsConsensusGossipMatrix W σ`. -/
theorem IsStaticWeightMatrix.isConsensusGossipMatrix {G : SimpleGraph ι}
    {W : Matrix ι ι ℝ} {σ : ℝ} (h : IsStaticWeightMatrix G W σ) :
    IsConsensusGossipMatrix W σ :=
  ⟨sum_row_of_mem_doublyStochastic h.mem_doublyStochastic,
    sum_col_of_mem_doublyStochastic h.mem_doublyStochastic,
    h.nonneg_sigma, h.sigma_lt_one, h.norm_sub_le⟩

/-- When `γ = 1`, each matrix `W k` of a time-varying weight sequence satisfies
`IsConsensusGossipMatrix (W k) σ`. -/
theorem IsTimeVaryingWeightSeq.isConsensusGossipMatrix_of_gamma_one {G : ℕ → SimpleGraph ι}
    {W : ℕ → Matrix ι ι ℝ} {σ : ℝ} (h : IsTimeVaryingWeightSeq G W 1 σ) (k : ℕ) :
    IsConsensusGossipMatrix (W k) σ := by
  refine ⟨sum_row_of_mem_doublyStochastic (h.mem_doublyStochastic k),
    sum_col_of_mem_doublyStochastic (h.mem_doublyStochastic k),
    h.nonneg_sigma, h.sigma_lt_one, ?_⟩
  simpa using h.norm_sub_le k (by omega)

end ConsensusGossipMatrix

/-! ### 2. Accelerated Gradient Tracking Iterates -/

section Iterates

/-- State of the accelerated gradient tracking algorithm at a single outer iteration, bundling
the four stacked agent vectors `x`, `y`, `z`, and `s` on `PiLp 2 (fun _ : ι ↦ E)`. -/
@[ext]
structure AccGTIterate (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  /-- Primary primal iterate `x^k` stacked across all agents. -/
  x : PiLp 2 fun _ : ι ↦ E
  /-- Extrapolated gradient-evaluation point `y^k` stacked across all agents. -/
  y : PiLp 2 fun _ : ι ↦ E
  /-- Mirror-descent / dual auxiliary iterate `z^k` stacked across all agents. -/
  z : PiLp 2 fun _ : ι ↦ E
  /-- Gradient-tracking auxiliary variable `s^k` stacked across all agents. -/
  s : PiLp 2 fun _ : ι ↦ E

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Initial state of accelerated gradient tracking with `x^0 = y^0 = z^0 = x₀` and
`s^0 = aggregateGrad g x₀`. -/
def tvAccGTInit (g : ι → E → E) (x₀ : PiLp 2 fun _ : ι ↦ E) : AccGTIterate ι E :=
  ⟨x₀, x₀, x₀, aggregateGrad g x₀⟩

theorem tvAccGTInit_def (g : ι → E → E) (x₀ : PiLp 2 fun _ : ι ↦ E) :
    tvAccGTInit g x₀ = ⟨x₀, x₀, x₀, aggregateGrad g x₀⟩ := rfl

section InitLemmas
variable (g : ι → E → E) (x₀ : PiLp 2 fun _ : ι ↦ E)
@[simp, grind =] theorem tvAccGTInit_x : (tvAccGTInit g x₀).x = x₀ := rfl
@[simp, grind =] theorem tvAccGTInit_y : (tvAccGTInit g x₀).y = x₀ := rfl
@[simp, grind =] theorem tvAccGTInit_z : (tvAccGTInit g x₀).z = x₀ := rfl
@[simp, grind =] theorem tvAccGTInit_s : (tvAccGTInit g x₀).s = aggregateGrad g x₀ := rfl
end InitLemmas

/-- Single time-varying accelerated gradient tracking transition from iteration `k` to `k + 1`
using mixing matrices `W₂ k`, `W₃ k`, and `W₁ (k + 1)`, strong convexity parameter `μ`,
step size `α`, and extrapolation sequence `θ`. -/
def tvAccGTStep (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
    (k : ℕ) (cur : AccGTIterate ι E) : AccGTIterate ι E :=
  let zNext := (1 + μ * α / θ k)⁻¹ •
    (Matrix.kronIdMap (W₂ k) ((μ * α / θ k) • cur.y + cur.z) - (α / θ k) • cur.s)
  let xNext := θ k • zNext + (1 - θ k) • Matrix.kronIdMap (W₃ k) cur.x
  let yNext := θ (k + 1) • zNext + (1 - θ (k + 1)) • xNext
  let sNext := Matrix.kronIdMap (W₁ (k + 1)) cur.s + aggregateGrad g yNext - aggregateGrad g cur.y
  ⟨xNext, yNext, zNext, sNext⟩

theorem tvAccGTStep_def (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
    (k : ℕ) (cur : AccGTIterate ι E) :
    tvAccGTStep g W₁ W₂ W₃ μ α θ k cur =
      let zNext := (1 + μ * α / θ k)⁻¹ •
        (Matrix.kronIdMap (W₂ k) ((μ * α / θ k) • cur.y + cur.z) - (α / θ k) • cur.s)
      let xNext := θ k • zNext + (1 - θ k) • Matrix.kronIdMap (W₃ k) cur.x
      let yNext := θ (k + 1) • zNext + (1 - θ (k + 1)) • xNext
      let sNext := Matrix.kronIdMap (W₁ (k + 1)) cur.s + aggregateGrad g yNext -
        aggregateGrad g cur.y
      ⟨xNext, yNext, zNext, sNext⟩ := rfl

/-- Trajectory of the time-varying accelerated gradient tracking algorithm indexed by `k : ℕ`.
-/
def tvAccGTSeq (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) : ℕ → AccGTIterate ι E
  | 0 => tvAccGTInit g x₀
  | k + 1 => tvAccGTStep g W₁ W₂ W₃ μ α θ k (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k)

section TvSeqLemmas

variable (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
  (x₀ : PiLp 2 fun _ : ι ↦ E)

theorem tvAccGTSeq_def :
    tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ =
      Nat.rec (tvAccGTInit g x₀) fun k cur ↦ tvAccGTStep g W₁ W₂ W₃ μ α θ k cur := by
  funext k; induction k with | zero => rfl | succ k ih => simp [tvAccGTSeq, ih]

@[simp, grind =]
theorem tvAccGTSeq_zero : tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ 0 = tvAccGTInit g x₀ := rfl

theorem tvAccGTSeq_succ (k : ℕ) :
    tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1) =
      tvAccGTStep g W₁ W₂ W₃ μ α θ k (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k) := rfl

@[simp, grind =]
theorem tvAccGTSeq_succ_z (k : ℕ) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).z =
      (1 + μ * α / θ k)⁻¹ •
        (Matrix.kronIdMap (W₂ k)
            ((μ * α / θ k) • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).y +
              (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).z) -
          (α / θ k) • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).s) := rfl

@[simp, grind =]
theorem tvAccGTSeq_succ_x (k : ℕ) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).x =
      θ k • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).z +
        (1 - θ k) • Matrix.kronIdMap (W₃ k) (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).x := rfl

@[simp, grind =]
theorem tvAccGTSeq_y (k : ℕ) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).y =
      θ k • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).z +
        (1 - θ k) • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).x := by
  cases k with
  | zero =>
    simp only [tvAccGTSeq_zero, tvAccGTInit_y, tvAccGTInit_z, tvAccGTInit_x]
    rw [← add_smul, add_sub_cancel, one_smul]
  | succ k => rfl

@[simp, grind =]
theorem tvAccGTSeq_succ_s (k : ℕ) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).s =
      Matrix.kronIdMap (W₁ (k + 1)) (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).s +
        aggregateGrad g (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).y -
        aggregateGrad g (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).y := rfl

/-- Coordinatewise `y` update at agent `i` for all `k : ℕ`. -/
theorem tvAccGTSeq_y_apply (k : ℕ) (i : ι) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).y i =
      θ k • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).z i +
        (1 - θ k) • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).x i := by
  rw [tvAccGTSeq_y, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]

/-- Coordinatewise `z` update at agent `i` from `k` to `k + 1`. -/
theorem tvAccGTSeq_succ_z_apply (k : ℕ) (i : ι) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).z i =
      (1 + μ * α / θ k)⁻¹ •
        (∑ j, W₂ k i j • ((μ * α / θ k) • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).y j +
          (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).z j) -
          (α / θ k) • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).s i) := by
  simp only [tvAccGTSeq_succ_z, PiLp.smul_apply, PiLp.sub_apply, Matrix.kronIdMap_apply,
    PiLp.add_apply]

/-- Coordinatewise `x` update at agent `i` from `k` to `k + 1`. -/
theorem tvAccGTSeq_succ_x_apply (k : ℕ) (i : ι) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).x i =
      θ k • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).z i +
        (1 - θ k) • ∑ j, W₃ k i j • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).x j := by
  simp only [tvAccGTSeq_succ_x, PiLp.add_apply, PiLp.smul_apply, Matrix.kronIdMap_apply]

/-- Coordinatewise `s` update at agent `i` from `k` to `k + 1`. -/
theorem tvAccGTSeq_succ_s_apply (k : ℕ) (i : ι) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).s i =
      ∑ j, W₁ (k + 1) i j • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).s j +
        g i ((tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ (k + 1)).y i) -
        g i ((tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ k).y i) := by
  simp only [tvAccGTSeq_succ_s, PiLp.sub_apply, PiLp.add_apply, Matrix.kronIdMap_apply,
    aggregateGrad_apply]

end TvSeqLemmas

/-- Trajectory of static accelerated gradient tracking with a fixed mixing matrix `W`. -/
def staticAccGTSeq (g : ι → E → E) (W : Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) : ℕ → AccGTIterate ι E :=
  tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀

section StaticSeqLemmas

variable (g : ι → E → E) (W : Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E)

theorem staticAccGTSeq_def :
    staticAccGTSeq g W μ α θ x₀ =
      tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀ := rfl

@[simp, grind =]
theorem staticAccGTSeq_zero : staticAccGTSeq g W μ α θ x₀ 0 = tvAccGTInit g x₀ := rfl

@[simp, grind =]
theorem staticAccGTSeq_succ_z (k : ℕ) :
    (staticAccGTSeq g W μ α θ x₀ (k + 1)).z =
      (1 + μ * α / θ k)⁻¹ •
        (Matrix.kronIdMap W ((μ * α / θ k) • (staticAccGTSeq g W μ α θ x₀ k).y +
          (staticAccGTSeq g W μ α θ x₀ k).z) - (α / θ k) • (staticAccGTSeq g W μ α θ x₀ k).s) :=
  rfl

@[simp, grind =]
theorem staticAccGTSeq_succ_x (k : ℕ) :
    (staticAccGTSeq g W μ α θ x₀ (k + 1)).x =
      θ k • (staticAccGTSeq g W μ α θ x₀ (k + 1)).z +
        (1 - θ k) • Matrix.kronIdMap W (staticAccGTSeq g W μ α θ x₀ k).x := rfl

@[simp, grind =]
theorem staticAccGTSeq_y (k : ℕ) :
    (staticAccGTSeq g W μ α θ x₀ k).y =
      θ k • (staticAccGTSeq g W μ α θ x₀ k).z +
        (1 - θ k) • (staticAccGTSeq g W μ α θ x₀ k).x :=
  tvAccGTSeq_y g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀ k

@[simp, grind =]
theorem staticAccGTSeq_succ_s (k : ℕ) :
    (staticAccGTSeq g W μ α θ x₀ (k + 1)).s =
      Matrix.kronIdMap W (staticAccGTSeq g W μ α θ x₀ k).s +
        aggregateGrad g (staticAccGTSeq g W μ α θ x₀ (k + 1)).y -
        aggregateGrad g (staticAccGTSeq g W μ α θ x₀ k).y := rfl

end StaticSeqLemmas

private lemma kronIdMap_apply_of_row_eq_single {M : Matrix ι ι ℝ} {i : ι}
    (hdiag : M i i = 1) (hoff : ∀ j, j ≠ i → M i j = 0) (v : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap M v i = v i := by
  rw [Matrix.kronIdMap_apply, Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [hoff j hji, zero_smul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag, one_smul]

/-- Single-agent isolated-step reduction: when agent `i` has self-weight `1` and zero neighbor
weights in `W₁ (k + 1)`, `W₂ k`, and `W₃ k`, its updates at step `k` reduce purely to a local
inexact accelerated gradient descent step without neighbor communication. -/
theorem tvAccGTSeq_local_step_of_isolated (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ)
    (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ) (i : ι)
    (hW₁ : W₁ (k + 1) i i = 1 ∧ ∀ j, j ≠ i → W₁ (k + 1) i j = 0)
    (hW₂ : W₂ k i i = 1 ∧ ∀ j, j ≠ i → W₂ k i j = 0)
    (hW₃ : W₃ k i i = 1 ∧ ∀ j, j ≠ i → W₃ k i j = 0) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    (seq (k + 1)).z i =
        (1 + μ * α / θ k)⁻¹ •
          (((μ * α / θ k) • (seq k).y i + (seq k).z i) - (α / θ k) • (seq k).s i) ∧
      (seq (k + 1)).x i = θ k • (seq (k + 1)).z i + (1 - θ k) • (seq k).x i ∧
      (seq (k + 1)).y i =
        θ (k + 1) • (seq (k + 1)).z i + (1 - θ (k + 1)) • (seq (k + 1)).x i ∧
      (seq (k + 1)).s i =
        (seq k).s i + g i ((seq (k + 1)).y i) - g i ((seq k).y i) := by
  intro seq
  refine ⟨?_, ?_, tvAccGTSeq_y_apply g W₁ W₂ W₃ μ α θ x₀ (k + 1) i, ?_⟩
  · rw [tvAccGTSeq_succ_z, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      kronIdMap_apply_of_row_eq_single hW₂.1 hW₂.2, PiLp.add_apply, PiLp.smul_apply]
  · rw [tvAccGTSeq_succ_x, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      kronIdMap_apply_of_row_eq_single hW₃.1 hW₃.2]
  · rw [tvAccGTSeq_succ_s, PiLp.sub_apply, PiLp.add_apply,
      kronIdMap_apply_of_row_eq_single hW₁.1 hW₁.2, aggregateGrad_apply, aggregateGrad_apply]

/-- Identity-matrix local-computation step: when `W₁ (k + 1) = 1`, `W₂ k = 1`, and `W₃ k = 1`,
every agent `i` updates purely locally without inter-agent communication. -/
theorem tvAccGTSeq_local_step_of_eq_one [DecidableEq ι] (g : ι → E → E)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ)
    (hW₁ : W₁ (k + 1) = 1) (hW₂ : W₂ k = 1) (hW₃ : W₃ k = 1) (i : ι) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    (seq (k + 1)).z i =
        (1 + μ * α / θ k)⁻¹ •
          (((μ * α / θ k) • (seq k).y i + (seq k).z i) - (α / θ k) • (seq k).s i) ∧
      (seq (k + 1)).x i = θ k • (seq (k + 1)).z i + (1 - θ k) • (seq k).x i ∧
      (seq (k + 1)).y i =
        θ (k + 1) • (seq (k + 1)).z i + (1 - θ (k + 1)) • (seq (k + 1)).x i ∧
      (seq (k + 1)).s i =
        (seq k).s i + g i ((seq (k + 1)).y i) - g i ((seq k).y i) :=
  tvAccGTSeq_local_step_of_isolated g W₁ W₂ W₃ μ α θ x₀ k i
    ⟨by simp [hW₁], fun j hj ↦ by simp [hW₁, Matrix.one_apply_ne hj.symm]⟩
    ⟨by simp [hW₂], fun j hj ↦ by simp [hW₂, Matrix.one_apply_ne hj.symm]⟩
    ⟨by simp [hW₃], fun j hj ↦ by simp [hW₃, Matrix.one_apply_ne hj.symm]⟩

end Iterates

/-! ### 3. Agent-Average Recurrences -/

section AverageRecurrences

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section AvgTvLemmas

variable (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
  (x₀ : PiLp 2 fun _ : ι ↦ E)

/-- Network-wide average relation for `y^k`: `agentAvg (seq k).y = θ k • agentAvg (seq k).z +
(1 - θ k) • agentAvg (seq k).x` for all `k : ℕ`. -/
theorem agentAvg_tvAccGTSeq_y (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    agentAvg (seq k).y = θ k • agentAvg (seq k).z + (1 - θ k) • agentAvg (seq k).x := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_y, agentAvg_add, agentAvg_smul, agentAvg_smul]

/-- Single-step gradient-tracking average conservation identity when `W₁ (k + 1)` has column
sums equal to `1`. -/
theorem agentAvg_tvAccGTSeq_s_sub (hW₁ : ∀ k j, ∑ i, W₁ k i j = 1) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    agentAvg (seq (k + 1)).s - agentAvg (aggregateGrad g (seq (k + 1)).y) =
      agentAvg (seq k).s - agentAvg (aggregateGrad g (seq k).y) := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_succ_s, agentAvg_sub, agentAvg_add,
    agentAvg_kronIdMap_of_colSum_one (hW₁ (k + 1))]
  abel

/-- Gradient-tracking invariant `agentAvg (seq k).s = agentAvg (aggregateGrad g (seq k).y)` for
all `k : ℕ` when all `W₁ k` have column sums equal to `1`. -/
theorem agentAvg_tvAccGTSeq_s (hW₁ : ∀ k j, ∑ i, W₁ k i j = 1) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    agentAvg (seq k).s = agentAvg (aggregateGrad g (seq k).y) := by
  intro seq
  induction k with
  | zero => simp [seq]
  | succ k ih =>
    have hsub := agentAvg_tvAccGTSeq_s_sub g W₁ W₂ W₃ μ α θ x₀ hW₁ k
    dsimp only at hsub
    rw [ih, sub_self, sub_eq_zero] at hsub
    exact hsub

/-- Network-wide average recurrence for `z^{k+1}` when `W₂ k` has column sums equal to `1`. -/
theorem agentAvg_tvAccGTSeq_z (hW₂ : ∀ k j, ∑ i, W₂ k i j = 1) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    agentAvg (seq (k + 1)).z =
      (1 + μ * α / θ k)⁻¹ •
        ((μ * α / θ k) • agentAvg (seq k).y + agentAvg (seq k).z -
          (α / θ k) • agentAvg (seq k).s) := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_succ_z, agentAvg_smul, agentAvg_sub, agentAvg_smul,
    agentAvg_kronIdMap_of_colSum_one (hW₂ k), agentAvg_add, agentAvg_smul]

/-- Network-wide average recurrence for `x^{k+1}` when `W₃ k` has column sums equal to `1`. -/
theorem agentAvg_tvAccGTSeq_x (hW₃ : ∀ k j, ∑ i, W₃ k i j = 1) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    agentAvg (seq (k + 1)).x =
      θ k • agentAvg (seq (k + 1)).z + (1 - θ k) • agentAvg (seq k).x := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_succ_x, agentAvg_add, agentAvg_smul, agentAvg_smul,
    agentAvg_kronIdMap_of_colSum_one (hW₃ k)]

end AvgTvLemmas

/-- Average recurrences for `tvAccGTSeq` under `IsTimeVaryingWeightTriple`. -/
theorem agentAvg_tvAccGTSeq_of_isTimeVaryingWeightTriple [DecidableEq ι]
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    (g : ι → E → E) (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    agentAvg (seq k).y = θ k • agentAvg (seq k).z + (1 - θ k) • agentAvg (seq k).x ∧
      agentAvg (seq k).s = agentAvg (aggregateGrad g (seq k).y) ∧
      agentAvg (seq (k + 1)).z =
        (1 + μ * α / θ k)⁻¹ •
          ((μ * α / θ k) • agentAvg (seq k).y + agentAvg (seq k).z -
            (α / θ k) • agentAvg (seq k).s) ∧
      agentAvg (seq (k + 1)).x =
        θ k • agentAvg (seq (k + 1)).z + (1 - θ k) • agentAvg (seq k).x :=
  ⟨agentAvg_tvAccGTSeq_y g W₁ W₂ W₃ μ α θ x₀ k,
    agentAvg_tvAccGTSeq_s g W₁ W₂ W₃ μ α θ x₀
      (fun r ↦ sum_col_of_mem_doublyStochastic (hW.seq₁.mem_doublyStochastic r)) k,
    agentAvg_tvAccGTSeq_z g W₁ W₂ W₃ μ α θ x₀
      (fun r ↦ sum_col_of_mem_doublyStochastic (hW.seq₂.mem_doublyStochastic r)) k,
    agentAvg_tvAccGTSeq_x g W₁ W₂ W₃ μ α θ x₀
      (fun r ↦ sum_col_of_mem_doublyStochastic (hW.seq₃.mem_doublyStochastic r)) k⟩

/-- Average recurrences for `staticAccGTSeq` under `IsConsensusGossipMatrix`. -/
theorem agentAvg_staticAccGTSeq_of_isConsensusGossipMatrix [DecidableEq ι]
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    (g : ι → E → E) (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    let seq := staticAccGTSeq g W μ α θ x₀
    agentAvg (seq k).y = θ k • agentAvg (seq k).z + (1 - θ k) • agentAvg (seq k).x ∧
      agentAvg (seq k).s = agentAvg (aggregateGrad g (seq k).y) ∧
      agentAvg (seq (k + 1)).z =
        (1 + μ * α / θ k)⁻¹ •
          ((μ * α / θ k) • agentAvg (seq k).y + agentAvg (seq k).z -
            (α / θ k) • agentAvg (seq k).s) ∧
      agentAvg (seq (k + 1)).x =
        θ k • agentAvg (seq (k + 1)).z + (1 - θ k) • agentAvg (seq k).x :=
  ⟨agentAvg_tvAccGTSeq_y g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀ k,
    agentAvg_tvAccGTSeq_s g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀
      (fun _ ↦ hW.colSum_one) k,
    agentAvg_tvAccGTSeq_z g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀
      (fun _ ↦ hW.colSum_one) k,
    agentAvg_tvAccGTSeq_x g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀
      (fun _ ↦ hW.colSum_one) k⟩

end AverageRecurrences

/-! ### 4. Consensus Projection Step Inequalities -/

section ConsensusStepInequalities

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section ConsensusTvLemmas

variable (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
  (x₀ : PiLp 2 fun _ : ι ↦ E)

/-- Single-step consensus norm bound for `y^k` when `0 ≤ θ k ≤ 1`:
`‖consensusProj (seq k).y‖ ≤ θ k * ‖consensusProj (seq k).z‖ +
(1 - θ k) * ‖consensusProj (seq k).x‖`. -/
theorem norm_consensusProj_tvAccGTSeq_y (k : ℕ) (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq k).y‖ ≤
      θ k * ‖consensusProj (seq k).z‖ + (1 - θ k) * ‖consensusProj (seq k).x‖ := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_y, consensusProj_add, consensusProj_smul, consensusProj_smul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₀, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁)]

/-- Relaxed consensus norm bound for `y^k` when `0 ≤ θ k ≤ 1`:
`‖consensusProj (seq k).y‖ ≤ θ k * ‖consensusProj (seq k).z‖ + ‖consensusProj (seq k).x‖`. -/
theorem norm_consensusProj_tvAccGTSeq_y_le (k : ℕ) (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq k).y‖ ≤ θ k * ‖consensusProj (seq k).z‖ + ‖consensusProj (seq k).x‖ := by
  intro seq
  have h1 := norm_consensusProj_tvAccGTSeq_y g W₁ W₂ W₃ μ α θ x₀ k hθ₀ hθ₁
  have h2 : (1 - θ k) * ‖consensusProj (seq k).x‖ ≤ ‖consensusProj (seq k).x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  linarith

/-- Single-step consensus norm recurrence for `s^{k+1}` under `IsConsensusGossipMatrix`:
`‖consensusProj (seq (k + 1)).s‖ ≤ σ * ‖consensusProj (seq k).s‖ +
‖aggregateGrad g (seq (k + 1)).y - aggregateGrad g (seq k).y‖`. -/
theorem norm_consensusProj_tvAccGTSeq_s_succ (k : ℕ)
    {σ : ℝ} (hW₁ : IsConsensusGossipMatrix (W₁ (k + 1)) σ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).s‖ ≤
      σ * ‖consensusProj (seq k).s‖ +
        ‖aggregateGrad g (seq (k + 1)).y - aggregateGrad g (seq k).y‖ := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_succ_s, add_sub_assoc, consensusProj_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_consensusProj_kronIdMap_of_isConsensusGossipMatrix hW₁ _) (norm_consensusProj_le _))

/-- Single-step consensus norm recurrence for `z^{k+1}` under `IsConsensusGossipMatrix`:
`‖consensusProj (seq (k + 1)).z‖ ≤ σ * ‖consensusProj (seq k).z‖ +
(μ * α / θ k) * ‖consensusProj (seq k).x‖ + (α / θ k) * ‖consensusProj (seq k).s‖`. -/
theorem norm_consensusProj_tvAccGTSeq_z_succ {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α)
    (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ)
    (hθ₀ : 0 < θ k) (hθ₁ : θ k ≤ 1) {σ : ℝ} (hW₂ : IsConsensusGossipMatrix (W₂ k) σ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).z‖ ≤
      σ * ‖consensusProj (seq k).z‖ + (μ * α / θ k) * ‖consensusProj (seq k).x‖ +
        (α / θ k) * ‖consensusProj (seq k).s‖ := by
  intro seq; dsimp only [seq]
  set d : ℝ := 1 + μ * α / θ k
  have hμα_nn : 0 ≤ μ * α / θ k := div_nonneg (mul_nonneg hμ hα) hθ₀.le
  have hd_ge : 1 ≤ d := le_add_of_nonneg_right hμα_nn
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge
  have hd_inv_le : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge
  have hαθ_nn : 0 ≤ α / θ k := div_nonneg hα hθ₀.le
  rw [tvAccGTSeq_succ_z, consensusProj_smul, consensusProj_sub, consensusProj_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
  have hy := norm_consensusProj_tvAccGTSeq_y_le g W₁ W₂ W₃ μ α θ x₀ k hθ₀.le hθ₁
  have hyz : ‖consensusProj ((μ * α / θ k) • (seq k).y + (seq k).z)‖ ≤
      (μ * α + 1) * ‖consensusProj (seq k).z‖ + (μ * α / θ k) * ‖consensusProj (seq k).x‖ := by
    rw [consensusProj_add, consensusProj_smul]
    have htri : ‖(μ * α / θ k) • consensusProj (seq k).y + consensusProj (seq k).z‖ ≤
        (μ * α / θ k) * ‖consensusProj (seq k).y‖ + ‖consensusProj (seq k).z‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hμα_nn])
    have hy_mul : (μ * α / θ k) * ‖consensusProj (seq k).y‖ ≤
        μ * α * ‖consensusProj (seq k).z‖ + (μ * α / θ k) * ‖consensusProj (seq k).x‖ := by
      refine (mul_le_mul_of_nonneg_left hy hμα_nn).trans_eq ?_
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hθ₀.ne']
    linarith
  have hsub : ‖consensusProj (Matrix.kronIdMap (W₂ k) ((μ * α / θ k) • (seq k).y + (seq k).z)) -
        (α / θ k) • consensusProj (seq k).s‖ ≤
      σ * ((μ * α + 1) * ‖consensusProj (seq k).z‖ + (μ * α / θ k) * ‖consensusProj (seq k).x‖) +
        (α / θ k) * ‖consensusProj (seq k).s‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hαθ_nn]
    exact add_le_add ((norm_consensusProj_kronIdMap_of_isConsensusGossipMatrix hW₂ _).trans
      (mul_le_mul_of_nonneg_left hyz hW₂.nonneg_sigma)) le_rfl
  have hz_coeff : d⁻¹ * (σ * (μ * α + 1)) ≤ σ := by
    have hnum : μ * α + 1 ≤ d := by
      linarith [(le_div_iff₀ hθ₀).mpr (mul_le_of_le_one_right (mul_nonneg hμ hα) hθ₁)]
    have hfrac : d⁻¹ * (μ * α + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hd_pos.le)).trans_eq
        (inv_mul_cancel₀ hd_pos.ne')
    calc d⁻¹ * (σ * (μ * α + 1)) = σ * (d⁻¹ * (μ * α + 1)) := by ring
      _ ≤ σ := mul_le_of_le_one_right hW₂.nonneg_sigma hfrac
  have hx_coeff : d⁻¹ * (σ * (μ * α / θ k)) ≤ μ * α / θ k := by
    have hds : d⁻¹ * σ ≤ 1 :=
      (mul_le_mul hd_inv_le hW₂.sigma_lt_one.le hW₂.nonneg_sigma zero_le_one).trans_eq (one_mul 1)
    calc d⁻¹ * (σ * (μ * α / θ k)) = (d⁻¹ * σ) * (μ * α / θ k) := by ring
      _ ≤ μ * α / θ k := mul_le_of_le_one_left hμα_nn hds
  have hs_coeff : d⁻¹ * (α / θ k) ≤ α / θ k :=
    (mul_le_mul_of_nonneg_right hd_inv_le hαθ_nn).trans_eq (one_mul _)
  have hmain := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hd_pos.le)
  have h1 := mul_le_mul_of_nonneg_right hz_coeff (norm_nonneg (consensusProj (seq k).z))
  have h2 := mul_le_mul_of_nonneg_right hx_coeff (norm_nonneg (consensusProj (seq k).x))
  have h3 := mul_le_mul_of_nonneg_right hs_coeff (norm_nonneg (consensusProj (seq k).s))
  linarith

/-- Single-step consensus norm recurrence for `x^{k+1}` under `IsConsensusGossipMatrix`:
`‖consensusProj (seq (k + 1)).x‖ ≤ θ k * ‖consensusProj (seq (k + 1)).z‖ +
σ * ‖consensusProj (seq k).x‖`. -/
theorem norm_consensusProj_tvAccGTSeq_x_succ (k : ℕ) (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1)
    {σ : ℝ} (hW₃ : IsConsensusGossipMatrix (W₃ k) σ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).x‖ ≤
      θ k * ‖consensusProj (seq (k + 1)).z‖ + σ * ‖consensusProj (seq k).x‖ := by
  intro seq; dsimp only [seq]
  rw [tvAccGTSeq_succ_x, consensusProj_add, consensusProj_smul, consensusProj_smul]
  have h1 : ‖θ k • consensusProj (seq (k + 1)).z +
        (1 - θ k) • consensusProj (Matrix.kronIdMap (W₃ k) (seq k).x)‖ ≤
      θ k * ‖consensusProj (seq (k + 1)).z‖ +
        (1 - θ k) * ‖consensusProj (Matrix.kronIdMap (W₃ k) (seq k).x)‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₀, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁)])
  have h2 : (1 - θ k) * ‖consensusProj (Matrix.kronIdMap (W₃ k) (seq k).x)‖ ≤
      σ * ‖consensusProj (seq k).x‖ :=
    (mul_le_mul_of_nonneg_left (norm_consensusProj_kronIdMap_of_isConsensusGossipMatrix hW₃ _)
      (sub_nonneg.mpr hθ₁)).trans
      ((mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg hW₃.nonneg_sigma (norm_nonneg _))).trans_eq (one_mul _))
  linarith

end ConsensusTvLemmas

section StaticConsensusLemmas

variable (g : ι → E → E) (W : Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E)

/-- Static consensus norm bound for `y^k` when `0 ≤ θ k ≤ 1`. -/
theorem norm_consensusProj_staticAccGTSeq_y (k : ℕ) (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) :
    let seq := staticAccGTSeq g W μ α θ x₀
    ‖consensusProj (seq k).y‖ ≤
      θ k * ‖consensusProj (seq k).z‖ + (1 - θ k) * ‖consensusProj (seq k).x‖ :=
  norm_consensusProj_tvAccGTSeq_y g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀ k hθ₀ hθ₁

/-- Relaxed static consensus norm bound for `y^k` when `0 ≤ θ k ≤ 1`. -/
theorem norm_consensusProj_staticAccGTSeq_y_le (k : ℕ) (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) :
    let seq := staticAccGTSeq g W μ α θ x₀
    ‖consensusProj (seq k).y‖ ≤ θ k * ‖consensusProj (seq k).z‖ + ‖consensusProj (seq k).x‖ :=
  norm_consensusProj_tvAccGTSeq_y_le g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀ k hθ₀ hθ₁

/-- Static consensus norm recurrence for `s^{k+1}` under `IsConsensusGossipMatrix`. -/
theorem norm_consensusProj_staticAccGTSeq_s_succ (k : ℕ)
    {σ : ℝ} (hW : IsConsensusGossipMatrix W σ) :
    let seq := staticAccGTSeq g W μ α θ x₀
    ‖consensusProj (seq (k + 1)).s‖ ≤
      σ * ‖consensusProj (seq k).s‖ +
        ‖aggregateGrad g (seq (k + 1)).y - aggregateGrad g (seq k).y‖ :=
  norm_consensusProj_tvAccGTSeq_s_succ g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) μ α θ x₀ k hW

/-- Static consensus norm recurrence for `z^{k+1}` under `IsConsensusGossipMatrix`. -/
theorem norm_consensusProj_staticAccGTSeq_z_succ {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α)
    (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ)
    (hθ₀ : 0 < θ k) (hθ₁ : θ k ≤ 1) {σ : ℝ} (hW : IsConsensusGossipMatrix W σ) :
    let seq := staticAccGTSeq g W μ α θ x₀
    ‖consensusProj (seq (k + 1)).z‖ ≤
      σ * ‖consensusProj (seq k).z‖ + (μ * α / θ k) * ‖consensusProj (seq k).x‖ +
        (α / θ k) * ‖consensusProj (seq k).s‖ :=
  norm_consensusProj_tvAccGTSeq_z_succ g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W)
    hμ hα θ x₀ k hθ₀ hθ₁ hW

/-- Static consensus norm recurrence for `x^{k+1}` under `IsConsensusGossipMatrix`. -/
theorem norm_consensusProj_staticAccGTSeq_x_succ (k : ℕ) (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1)
    {σ : ℝ} (hW : IsConsensusGossipMatrix W σ) :
    let seq := staticAccGTSeq g W μ α θ x₀
    ‖consensusProj (seq (k + 1)).x‖ ≤
      θ k * ‖consensusProj (seq (k + 1)).z‖ + σ * ‖consensusProj (seq k).x‖ :=
  norm_consensusProj_tvAccGTSeq_x_succ g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W)
    μ α θ x₀ k hθ₀ hθ₁ hW

end StaticConsensusLemmas

end ConsensusStepInequalities

/-! ### 5. Nesterov Extrapolation Step-Size Sequence -/

section NesterovStepSize

/-- Nesterov extrapolation step-size sequence predicate: `θ 0 = 1`, `0 < θ k` for all `k`, and
`(1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2` for all `k`. -/
def IsNesterovStepSeq (θ : ℕ → ℝ) : Prop :=
  θ 0 = 1 ∧ (∀ k, 0 < θ k) ∧ ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2

theorem isNesterovStepSeq_def (θ : ℕ → ℝ) :
    IsNesterovStepSeq θ =
      (θ 0 = 1 ∧ (∀ k, 0 < θ k) ∧ ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) := rfl

@[simp, grind =]
theorem isNesterovStepSeq_iff {θ : ℕ → ℝ} :
    IsNesterovStepSeq θ ↔
      θ 0 = 1 ∧ (∀ k, 0 < θ k) ∧ ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2 := Iff.rfl

/-- Canonical Nesterov extrapolation step-size sequence defined recursively by `nesterovTheta 0 = 1`
and `nesterovTheta (k + 1) = (-t^2 + √(t^4 + 4 t^2)) / 2` where `t = nesterovTheta k`. -/
def nesterovTheta : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let t := nesterovTheta k
    (-t ^ 2 + Real.sqrt (t ^ 4 + 4 * t ^ 2)) / 2

theorem nesterovTheta_def :
    nesterovTheta = Nat.rec 1 (fun _ t ↦ (-t ^ 2 + Real.sqrt (t ^ 4 + 4 * t ^ 2)) / 2) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [nesterovTheta, ih]

@[simp, grind =] theorem nesterovTheta_zero : nesterovTheta 0 = 1 := rfl

@[simp, grind =] theorem nesterovTheta_succ (k : ℕ) :
    nesterovTheta (k + 1) =
      (-nesterovTheta k ^ 2 + Real.sqrt (nesterovTheta k ^ 4 + 4 * nesterovTheta k ^ 2)) / 2 := rfl

private theorem nesterovTheta_pos (k : ℕ) : 0 < nesterovTheta k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [nesterovTheta_succ]
    set t := nesterovTheta k
    have hsq : t ^ 2 < Real.sqrt (t ^ 4 + 4 * t ^ 2) := by
      have h1 : Real.sqrt ((t ^ 2) ^ 2) = t ^ 2 := Real.sqrt_sq (sq_nonneg t)
      rw [← h1, show (t ^ 2) ^ 2 = t ^ 4 by ring]
      exact Real.sqrt_lt_sqrt (by positivity) (lt_add_of_pos_right _ (by positivity))
    linarith

/-- The canonical sequence `nesterovTheta` satisfies `IsNesterovStepSeq`. -/
theorem isNesterovStepSeq_nesterovTheta : IsNesterovStepSeq nesterovTheta := by
  refine ⟨rfl, nesterovTheta_pos, fun k ↦ ?_⟩
  set t := nesterovTheta k
  set s := nesterovTheta (k + 1)
  have hrad : Real.sqrt (t ^ 4 + 4 * t ^ 2) ^ 2 = t ^ 4 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hquad : s ^ 2 + t ^ 2 * s - t ^ 2 = 0 := by
    change ((-t ^ 2 + Real.sqrt (t ^ 4 + 4 * t ^ 2)) / 2) ^ 2 +
      t ^ 2 * ((-t ^ 2 + Real.sqrt (t ^ 4 + 4 * t ^ 2)) / 2) - t ^ 2 = 0
    linear_combination (1 / 4 : ℝ) * hrad
  rw [div_eq_div_iff (pow_ne_zero 2 (nesterovTheta_pos (k + 1)).ne')
    (pow_ne_zero 2 (nesterovTheta_pos k).ne')]
  linear_combination -hquad

namespace IsNesterovStepSeq

variable {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
include hθ

theorem zero_eq : θ 0 = 1 := hθ.1
theorem pos (k : ℕ) : 0 < θ k := hθ.2.1 k
theorem ne_zero (k : ℕ) : θ k ≠ 0 := (hθ.pos k).ne'
theorem nonneg (k : ℕ) : 0 ≤ θ k := (hθ.pos k).le
theorem rec_eq (k : ℕ) : (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2 := hθ.2.2 k

/-- Uniqueness: any sequence satisfying `IsNesterovStepSeq` equals `nesterovTheta`. -/
theorem eq_nesterovTheta : θ = nesterovTheta := by
  funext k
  induction k with
  | zero => rw [hθ.zero_eq, nesterovTheta_zero]
  | succ k ih =>
    rw [nesterovTheta_succ, ← ih]
    have hrec := hθ.rec_eq k
    rw [div_eq_div_iff (pow_ne_zero 2 (hθ.ne_zero (k + 1))) (pow_ne_zero 2 (hθ.ne_zero k))] at hrec
    have hsq : (2 * θ (k + 1) + θ k ^ 2) ^ 2 = θ k ^ 4 + 4 * θ k ^ 2 := by
      linear_combination -4 * hrec
    have hsum_pos : 0 < 2 * θ (k + 1) + θ k ^ 2 := by positivity [hθ.pos (k + 1)]
    have hsqrt : 2 * θ (k + 1) + θ k ^ 2 = Real.sqrt (θ k ^ 4 + 4 * θ k ^ 2) := by
      rw [← hsq, Real.sqrt_sq hsum_pos.le]
    linarith

/-- For every `k > 0`, `θ k < 1`. -/
theorem lt_one_of_pos {k : ℕ} (hk : 0 < k) : θ k < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpos : 0 < (1 - θ (m + 1)) / θ (m + 1) ^ 2 := by
    rw [hθ.rec_eq m]; exact one_div_pos.mpr (sq_pos_of_pos (hθ.pos m))
  by_contra! hle
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg (θ (m + 1)))]

/-- For every `k : ℕ`, `θ k ≤ 1`. -/
theorem le_one (k : ℕ) : θ k ≤ 1 := by
  cases k with | zero => rw [hθ.zero_eq] | succ m => exact (hθ.lt_one_of_pos (Nat.succ_pos m)).le

/-- Strict step decrease `θ (k + 1) < θ k` for all `k : ℕ`. -/
theorem succ_lt (k : ℕ) : θ (k + 1) < θ k := by
  have hk1 : 0 < θ (k + 1) := hθ.pos (k + 1)
  have hk : 0 < θ k := hθ.pos k
  have h1 : (1 - θ (k + 1)) / θ (k + 1) ^ 2 < 1 / θ (k + 1) ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hk1)
  rw [hθ.rec_eq k] at h1
  have hsq : θ (k + 1) ^ 2 < θ k ^ 2 :=
    (one_div_lt_one_div (sq_pos_of_pos hk) (sq_pos_of_pos hk1)).mp h1
  nlinarith

/-- `θ` is strictly decreasing on `ℕ`. -/
theorem strictAnti : StrictAnti θ := strictAnti_nat_of_succ_lt hθ.succ_lt

/-- `θ` is antitone on `ℕ`. -/
theorem antitone : Antitone θ := hθ.strictAnti.antitone

private lemma inv_sq_sub_inv_sq (k : ℕ) :
    (1 / θ (k + 1)) ^ 2 - (1 / θ k) ^ 2 = 1 / θ (k + 1) := by
  have h := hθ.rec_eq k
  rw [div_eq_div_iff (pow_ne_zero 2 (hθ.ne_zero (k + 1))) (pow_ne_zero 2 (hθ.ne_zero k))] at h
  field_simp [hθ.ne_zero k, hθ.ne_zero (k + 1)]
  linear_combination h

/-- Reciprocal difference bound `1 / θ (k + 1) - 1 / θ k ≤ 1`. -/
theorem inv_sub_inv_le_one (k : ℕ) : 1 / θ (k + 1) - 1 / θ k ≤ 1 := by
  set a := 1 / θ (k + 1); set b := 1 / θ k
  have ha : 0 < a := one_div_pos.mpr (hθ.pos (k + 1))
  have hb : 0 < b := one_div_pos.mpr (hθ.pos k)
  have hba : b < a := one_div_lt_one_div_of_lt (hθ.pos (k + 1)) (hθ.succ_lt k)
  have hrec : a ^ 2 - b ^ 2 = a := hθ.inv_sq_sub_inv_sq k
  nlinarith

/-- Reciprocal step growth bound `1 / θ k + 1 / 2 ≤ 1 / θ (k + 1)`. -/
theorem inv_add_half_le_inv (k : ℕ) : 1 / θ k + 1 / 2 ≤ 1 / θ (k + 1) := by
  set a := 1 / θ (k + 1); set b := 1 / θ k
  have ha : 0 < a := one_div_pos.mpr (hθ.pos (k + 1))
  have hba : b < a := one_div_lt_one_div_of_lt (hθ.pos (k + 1)) (hθ.succ_lt k)
  have hrec : a ^ 2 - b ^ 2 = a := hθ.inv_sq_sub_inv_sq k
  have hab : (a - b) * (a + b) = a := by linear_combination hrec
  have hlt2a : (a - b) * (a + b) < (a - b) * (2 * a) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hhalf : 1 / 2 < a - b := by nlinarith
  have hsq : (b + 1 / 2) ^ 2 < a ^ 2 := by nlinarith
  nlinarith

/-- Linear upper bound on reciprocals: `1 / θ k ≤ k + 1` for all `k : ℕ`. -/
theorem inv_le_add_one (k : ℕ) : 1 / θ k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp [hθ.zero_eq]
  | succ k ih => have := hθ.inv_sub_inv_le_one k; push_cast; linarith

/-- Lower bound `((k : ℝ) + 1)⁻¹ ≤ θ k` for all `k : ℕ`. -/
theorem inv_add_one_le (k : ℕ) : ((k : ℝ) + 1)⁻¹ ≤ θ k := by
  simpa [one_div] using inv_anti₀ (one_div_pos.mpr (hθ.pos k)) (hθ.inv_le_add_one k)

/-- Linear lower bound on reciprocals: `((k : ℝ) + 2) / 2 ≤ 1 / θ k` for all `k : ℕ`. -/
theorem add_two_div_two_le_inv (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ 1 / θ k := by
  induction k with
  | zero => simp [hθ.zero_eq]
  | succ k ih => have := hθ.inv_add_half_le_inv k; push_cast; linarith

/-- Upper bound `θ k ≤ 2 / ((k : ℝ) + 2)` for all `k : ℕ`. -/
theorem le_two_div_add_two (k : ℕ) : θ k ≤ 2 / ((k : ℝ) + 2) := by
  simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 2) / 2)
    (hθ.add_two_div_two_le_inv k)

/-- Upper bound `θ k ≤ 2 / ((k : ℝ) + 1)` for all `k : ℕ`. -/
theorem le_two_div_add_one (k : ℕ) : θ k ≤ 2 / ((k : ℝ) + 1) :=
  (hθ.le_two_div_add_two k).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

/-- Ratio bound between consecutive Nesterov step sizes:
`θ k ≤ (162 / 100) * θ (k + 1)` for all `k : ℕ`. -/
theorem le_mul_succ (k : ℕ) : θ k ≤ (162 / 100) * θ (k + 1) := by
  have h1_eq : θ 1 = (-1 + Real.sqrt 5) / 2 := by
    have h := congrFun hθ.eq_nesterovTheta 1
    norm_num [nesterovTheta_succ, nesterovTheta_zero] at h
    exact h
  have hsqrt5 : Real.sqrt 5 ≤ 56 / 25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hinv1_eq : 1 / θ 1 = (1 + Real.sqrt 5) / 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hlt : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [h1_eq, one_div_div, div_eq_iff (by linarith)]
    ring_nf; rw [h5]; norm_num
  have h1_sub_pos : 0 < 1 - θ 1 := sub_pos.mpr (hθ.lt_one_of_pos zero_lt_one)
  have hk1_sub_le : 1 - θ 1 ≤ 1 - θ (k + 1) :=
    sub_le_sub_left (hθ.antitone (Nat.succ_pos k)) 1
  have hratio_sq : (θ k / θ (k + 1)) ^ 2 ≤ (1 / θ 1) ^ 2 := by
    have hk_ne := hθ.ne_zero k; have hk1_ne := hθ.ne_zero (k + 1)
    have h1k1 : 1 - θ (k + 1) ≠ 0 := (h1_sub_pos.trans_le hk1_sub_le).ne'
    have hk_rec := hθ.rec_eq k
    rw [div_eq_div_iff (pow_ne_zero 2 hk1_ne) (pow_ne_zero 2 hk_ne)] at hk_rec
    have hk_eq : (θ k / θ (k + 1)) ^ 2 = (1 - θ (k + 1))⁻¹ := by
      rw [div_pow, inv_eq_one_div, div_eq_div_iff (pow_ne_zero 2 hk1_ne) h1k1, one_mul]; linarith
    have h1_rec : (1 - θ 1) / θ 1 ^ 2 = 1 := by simpa [hθ.zero_eq] using hθ.rec_eq 0
    rw [div_eq_one_iff_eq (pow_ne_zero 2 (hθ.ne_zero 1))] at h1_rec
    rw [hk_eq, one_div, inv_pow, ← h1_rec]
    exact inv_anti₀ h1_sub_pos hk1_sub_le
  have h1_pos : 0 < 1 / θ 1 := one_div_pos.mpr (hθ.pos 1)
  have hratio_le : θ k / θ (k + 1) ≤ 1 / θ 1 := by nlinarith
  exact (div_le_iff₀ (hθ.pos (k + 1))).mp (hratio_le.trans (by linarith))

end IsNesterovStepSeq

end NesterovStepSize

/-! ### 6. Inexact Accelerated Gradient Descent Descent Lemmas -/

section InexactDescent

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sub_sub_eq (u v w : E) :
    ⟪u - v, u - w⟫_ℝ = (‖u - w‖ ^ 2 + ‖u - v‖ ^ 2 - ‖v - w‖ ^ 2) / 2 := by
  have hnorm : ‖v - w‖ ^ 2 = ‖u - w‖ ^ 2 - 2 * ⟪u - w, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
    rw [show v - w = (u - w) - (u - v) by abel, norm_sub_sq_real]
  rw [hnorm, real_inner_comm (u - w) (u - v)]
  ring

/-- Single-step descent inequality for the averaged iterates of accelerated gradient tracking
over arbitrary column-sum-`1` mixing matrices. -/
theorem inexactAccGT_step_descent {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ)
    (hW₁ : ∀ k j, ∑ i, W₁ k i j = 1)
    (hW₂ : ∀ k j, ∑ i, W₂ k i j = 1)
    (hW₃ : ∀ k j, ∑ i, W₃ k i j = 1)
    {α : ℝ} (hα : 0 < α) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (xStar : E)
    (k : ℕ) (hθ : 0 < θ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    aggregateObj f (agentAvg (seq (k + 1)).x) - aggregateObj f xStar +
        (θ k ^ 2 / (2 * α) + μ * θ k / 2) * ‖agentAvg (seq (k + 1)).z - xStar‖ ^ 2 ≤
      (1 - θ k) * (aggregateObj f (agentAvg (seq k).x) - aggregateObj f xStar) +
        (θ k ^ 2 / (2 * α)) * ‖agentAvg (seq k).z - xStar‖ ^ 2 -
        (θ k ^ 2 / (2 * α) - L * θ k ^ 2 / 2) *
          ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 -
        (1 - θ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y +
        (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj (seq k).y‖ ^ 2 := by
  intro seq
  set xBar : ℕ → E := fun n ↦ agentAvg (seq n).x
  set yBar : ℕ → E := fun n ↦ agentAvg (seq n).y
  set zBar : ℕ → E := fun n ↦ agentAvg (seq n).z
  set sBar : ℕ → E := fun n ↦ agentAvg (seq n).s
  have hyBar : yBar k = θ k • zBar k + (1 - θ k) • xBar k :=
    agentAvg_tvAccGTSeq_y g W₁ W₂ W₃ μ α θ x₀ k
  have hxBar : xBar (k + 1) = θ k • zBar (k + 1) + (1 - θ k) • xBar k :=
    agentAvg_tvAccGTSeq_x g W₁ W₂ W₃ μ α θ x₀ hW₃ k
  have hsBar : sBar k = agentAvg (aggregateGrad g (seq k).y) :=
    agentAvg_tvAccGTSeq_s g W₁ W₂ W₃ μ α θ x₀ hW₁ k
  have hzBar : zBar (k + 1) =
      (1 + μ * α / θ k)⁻¹ • ((μ * α / θ k) • yBar k + zBar k - (α / θ k) • sBar k) :=
    agentAvg_tvAccGTSeq_z g W₁ W₂ W₃ μ α θ x₀ hW₂ k
  have hx_sub_y : xBar (k + 1) - yBar k = θ k • (zBar (k + 1) - zBar k) := by
    rw [hxBar, hyBar]; module
  have hsmooth : aggregateObj f (xBar (k + 1)) ≤
      inexactLinearization f g (seq k).y (yBar k) +
        θ k * ⟪sBar k, xStar - zBar k⟫_ℝ + θ k * ⟪sBar k, zBar (k + 1) - xStar⟫_ℝ +
        (L * θ k ^ 2 / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 +
        (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj (seq k).y‖ ^ 2 := by
    have hsm := inexact_smooth_upper hf (seq k).y (xBar (k + 1))
    dsimp only at hsm
    have hsm' : aggregateObj f (xBar (k + 1)) ≤ inexactLinearization f g (seq k).y (yBar k) +
        ⟪sBar k, xBar (k + 1) - yBar k⟫_ℝ + (L / 2) * ‖xBar (k + 1) - yBar k‖ ^ 2 +
        (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj (seq k).y‖ ^ 2 := by
      rw [hsBar]; exact hsm
    have hinner_split : ⟪sBar k, xBar (k + 1) - yBar k⟫_ℝ =
        θ k * ⟪sBar k, xStar - zBar k⟫_ℝ + θ k * ⟪sBar k, zBar (k + 1) - xStar⟫_ℝ := by
      rw [hx_sub_y, real_inner_smul_right,
        show zBar (k + 1) - zBar k = (xStar - zBar k) + (zBar (k + 1) - xStar) by abel,
        inner_add_right, mul_add]
    have hnorm_sq : (L / 2) * ‖xBar (k + 1) - yBar k‖ ^ 2 =
        (L * θ k ^ 2 / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 := by
      rw [hx_sub_y, norm_smul, Real.norm_of_nonneg hθ.le]; ring
    linarith
  have hfirst : inexactLinearization f g (seq k).y (yBar k) +
      θ k * ⟪sBar k, xStar - zBar k⟫_ℝ ≤
      θ k * aggregateObj f xStar - (μ * θ k / 2) * ‖yBar k - xStar‖ ^ 2 +
        (1 - θ k) * aggregateObj f (xBar k) -
        (1 - θ k) * bregmanDiv f g (xBar k) (seq k).y := by
    have hvec : θ k • (xStar - zBar k) =
        θ k • (xStar - yBar k) + (1 - θ k) • (xBar k - yBar k) := by
      have htz : θ k • zBar k = yBar k - (1 - θ k) • xBar k := by rw [hyBar]; abel
      rw [smul_sub, htz]; module
    have hlin_eq : inexactLinearization f g (seq k).y (yBar k) +
          θ k * ⟪sBar k, xStar - zBar k⟫_ℝ =
        θ k * (inexactLinearization f g (seq k).y (yBar k) + ⟪sBar k, xStar - yBar k⟫_ℝ) +
          (1 - θ k) * (inexactLinearization f g (seq k).y (yBar k) +
            ⟪sBar k, xBar k - yBar k⟫_ℝ) := by
      rw [← real_inner_smul_right, hvec, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]; ring
    have h1 := inexact_strongConvex_lower hf (seq k).y xStar
    dsimp only at h1
    have hsc : inexactLinearization f g (seq k).y (yBar k) + ⟪sBar k, xStar - yBar k⟫_ℝ ≤
        aggregateObj f xStar - (μ / 2) * ‖yBar k - xStar‖ ^ 2 := by
      have h1' : inexactLinearization f g (seq k).y (yBar k) + ⟪sBar k, xStar - yBar k⟫_ℝ +
          (μ / 2) * ‖yBar k - xStar‖ ^ 2 ≤ aggregateObj f xStar := by
        rw [hsBar, norm_sub_rev (yBar k) xStar]; exact h1
      linarith
    have hbreg : inexactLinearization f g (seq k).y (yBar k) + ⟪sBar k, xBar k - yBar k⟫_ℝ =
        aggregateObj f (xBar k) - bregmanDiv f g (xBar k) (seq k).y := by
      simpa [hsBar, yBar, xBar] using
        inexactLinearization_agentAvg_add_inner_eq_sub_bregmanDiv f g (xBar k) (seq k).y
    have hmul_sc := mul_le_mul_of_nonneg_left hsc hθ.le
    rw [hlin_eq, hbreg]; linarith
  have hsecond : θ k * ⟪sBar k, zBar (k + 1) - xStar⟫_ℝ ≤
      (θ k ^ 2 / (2 * α)) * (‖zBar k - xStar‖ ^ 2 - ‖zBar (k + 1) - xStar‖ ^ 2 -
          ‖zBar (k + 1) - zBar k‖ ^ 2) +
        (μ * θ k / 2) * (‖yBar k - xStar‖ ^ 2 - ‖zBar (k + 1) - xStar‖ ^ 2) := by
    have hd_pos : 0 < 1 + μ * α / θ k :=
      lt_add_of_lt_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hf.nonneg_mu hα.le) hθ.le)
    have has : (α / θ k) • sBar k =
        -((zBar (k + 1) - zBar k) + (μ * α / θ k) • (zBar (k + 1) - yBar k)) := by
      have hmul_d : (1 + μ * α / θ k) • zBar (k + 1) =
          (μ * α / θ k) • yBar k + zBar k - (α / θ k) • sBar k := by
        rw [hzBar, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [add_smul 1 (μ * α / θ k) (zBar (k + 1)), one_smul] at hmul_d
      rw [eq_sub_of_add_eq' (add_eq_of_eq_sub hmul_d)]; module
    have hs_eq : θ k • sBar k =
        -((θ k ^ 2 / α) • (zBar (k + 1) - zBar k) + (μ * θ k) • (zBar (k + 1) - yBar k)) := by
      rw [show θ k • sBar k = (θ k ^ 2 / α) • ((α / θ k) • sBar k) by
        rw [smul_smul]; congr 1; field_simp [hα.ne', hθ.ne']]
      rw [has, smul_neg, smul_add, smul_smul]; congr 2; field_simp [hα.ne', hθ.ne']
    have hinner_eq : θ k * ⟪sBar k, zBar (k + 1) - xStar⟫_ℝ =
        (θ k ^ 2 / (2 * α)) * (‖zBar k - xStar‖ ^ 2 - ‖zBar (k + 1) - xStar‖ ^ 2 -
            ‖zBar (k + 1) - zBar k‖ ^ 2) +
          (μ * θ k / 2) * (‖yBar k - xStar‖ ^ 2 - ‖zBar (k + 1) - xStar‖ ^ 2 -
            ‖zBar (k + 1) - yBar k‖ ^ 2) := by
      rw [← real_inner_smul_left, hs_eq, inner_neg_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left,
        inner_sub_sub_eq (zBar (k + 1)) (zBar k) xStar,
        inner_sub_sub_eq (zBar (k + 1)) (yBar k) xStar]; ring
    have hdrop : 0 ≤ (μ * θ k / 2) * ‖zBar (k + 1) - yBar k‖ ^ 2 := by
      positivity [hf.nonneg_mu, hθ.le]
    linarith
  linarith

/-- Coefficient `(1 - θ k) / θ k ^ 2` for Nesterov telescoping, taking value `0` at `k = 0`
and `(θ (k - 1))⁻¹ ^ 2` for `k ≥ 1`. -/
def thetaPrevInvSq (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (θ (k - 1))⁻¹ ^ 2

theorem thetaPrevInvSq_def (θ : ℕ → ℝ) (k : ℕ) :
    thetaPrevInvSq θ k = if k = 0 then 0 else (θ (k - 1))⁻¹ ^ 2 := rfl

@[simp, grind =] theorem thetaPrevInvSq_zero (θ : ℕ → ℝ) : thetaPrevInvSq θ 0 = 0 := rfl
@[simp, grind =] theorem thetaPrevInvSq_succ (θ : ℕ → ℝ) (k : ℕ) :
    thetaPrevInvSq θ (k + 1) = (θ k)⁻¹ ^ 2 := rfl

theorem thetaPrevInvSq_nonneg (θ : ℕ → ℝ) (k : ℕ) : 0 ≤ thetaPrevInvSq θ k := by
  cases k <;> simp [sq_nonneg]

/-- For any Nesterov step-size sequence `θ`, `(1 - θ k) / θ k ^ 2 = thetaPrevInvSq θ k` for all
`k : ℕ`. -/
theorem IsNesterovStepSeq.one_sub_div_sq_eq_thetaPrevInvSq {θ : ℕ → ℝ}
    (hθ : IsNesterovStepSeq θ) (k : ℕ) :
    (1 - θ k) / θ k ^ 2 = thetaPrevInvSq θ k := by
  cases k with
  | zero => simp [hθ.zero_eq]
  | succ k => rw [thetaPrevInvSq_succ, hθ.rec_eq k, one_div, inv_pow]

/-- Telescoping inexact accelerated gradient descent bound for nonstrongly convex objectives
(`μ = 0`) and any Nesterov step-size sequence `θ`. -/
theorem inexactAccGT_nonstrong_telescope {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily 0 L f g)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ)
    (hW₁ : ∀ k j, ∑ i, W₁ k i j = 1)
    (hW₂ : ∀ k j, ∑ i, W₂ k i j = 1)
    (hW₃ : ∀ k j, ∑ i, W₃ k i j = 1)
    {α : ℝ} (hα : 0 < α) {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (xStar : E) (K : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar) / θ K ^ 2 +
        (1 / (2 * α)) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
      (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range (K + 1),
          (L / (2 * (Fintype.card ι : ℝ) * θ k ^ 2)) * ‖consensusProj (seq k).y‖ ^ 2 -
        ∑ k ∈ Finset.range (K + 1),
          ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            thetaPrevInvSq θ k * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
  intro seq
  set xBar : ℕ → E := fun n ↦ agentAvg (seq n).x
  set zBar : ℕ → E := fun n ↦ agentAvg (seq n).z
  let V : ℕ → ℝ := fun k ↦
    thetaPrevInvSq θ k * (aggregateObj f (xBar k) - aggregateObj f xStar) +
      (1 / (2 * α)) * ‖zBar k - xStar‖ ^ 2
  have hstep : ∀ k : ℕ, V (k + 1) - V k ≤
      (L / (2 * (Fintype.card ι : ℝ) * θ k ^ 2)) * ‖consensusProj (seq k).y‖ ^ 2 -
        ((1 / (2 * α) - L / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 +
          thetaPrevInvSq θ k * bregmanDiv f g (xBar k) (seq k).y) := fun k ↦ by
    have hd := inexactAccGT_step_descent hf W₁ W₂ W₃ hW₁ hW₂ hW₃ hα θ x₀ xStar k (hθ.pos k)
    simp only [zero_mul, zero_div, add_zero] at hd
    have hθ_ne := hθ.ne_zero k
    have hdiv := div_le_div_of_nonneg_right hd (sq_nonneg (θ k))
    have hV_succ : (aggregateObj f (xBar (k + 1)) - aggregateObj f xStar +
          (θ k ^ 2 / (2 * α)) * ‖zBar (k + 1) - xStar‖ ^ 2) / θ k ^ 2 = V (k + 1) := by
      dsimp only [V, thetaPrevInvSq_succ]; field_simp [hθ_ne]
    have hV_rhs : ((1 - θ k) * (aggregateObj f (xBar k) - aggregateObj f xStar) +
          (θ k ^ 2 / (2 * α)) * ‖zBar k - xStar‖ ^ 2 -
          (θ k ^ 2 / (2 * α) - L * θ k ^ 2 / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 -
          (1 - θ k) * bregmanDiv f g (xBar k) (seq k).y +
          (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj (seq k).y‖ ^ 2) / θ k ^ 2 =
        V k + (L / (2 * (Fintype.card ι : ℝ) * θ k ^ 2)) * ‖consensusProj (seq k).y‖ ^ 2 -
          ((1 / (2 * α) - L / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 +
            thetaPrevInvSq θ k * bregmanDiv f g (xBar k) (seq k).y) := by
      dsimp only [V]; rw [← hθ.one_sub_div_sq_eq_thetaPrevInvSq k]; field_simp [hθ_ne]; ring
    linarith
  have hsum : V (K + 1) - V 0 ≤
      ∑ k ∈ Finset.range (K + 1),
        (L / (2 * (Fintype.card ι : ℝ) * θ k ^ 2)) * ‖consensusProj (seq k).y‖ ^ 2 -
      ∑ k ∈ Finset.range (K + 1),
        ((1 / (2 * α) - L / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 +
          thetaPrevInvSq θ k * bregmanDiv f g (xBar k) (seq k).y) := by
    rw [← Finset.sum_range_sub V (K + 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hstep k
  have hV0 : V 0 = (1 / (2 * α)) * ‖zBar 0 - xStar‖ ^ 2 := by simp [V]
  have hVK : V (K + 1) = (aggregateObj f (xBar (K + 1)) - aggregateObj f xStar) / θ K ^ 2 +
      (1 / (2 * α)) * ‖zBar (K + 1) - xStar‖ ^ 2 := by
    dsimp only [V, thetaPrevInvSq_succ]; rw [inv_pow, inv_mul_eq_div]
  linarith

/-- Telescoping inexact accelerated gradient descent bound for `μ`-strongly convex objectives
(`μ > 0`) with constant extrapolation parameter `θ = √(α * μ) / 2` and `α * μ ≤ 1`. -/
theorem inexactAccGT_strong_telescope {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g) (hμ : 0 < μ)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ)
    (hW₁ : ∀ k j, ∑ i, W₁ k i j = 1)
    (hW₂ : ∀ k j, ∑ i, W₂ k i j = 1)
    (hW₃ : ∀ k j, ∑ i, W₃ k i j = 1)
    {α : ℝ} (hα : 0 < α) (hαμ : α * μ ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (xStar : E) (K : ℕ) :
    let θ : ℝ := Real.sqrt (α * μ) / 2
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α (fun _ ↦ θ) x₀
    (1 / (1 - θ) ^ (K + 1)) *
        (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2) ≤
      aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range (K + 1),
          (L / (2 * (Fintype.card ι : ℝ) * (1 - θ) ^ (k + 1))) *
            ‖consensusProj (seq k).y‖ ^ 2 -
        ∑ k ∈ Finset.range (K + 1),
          ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
              ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
  intro θ seq
  set xBar : ℕ → E := fun n ↦ agentAvg (seq n).x
  set zBar : ℕ → E := fun n ↦ agentAvg (seq n).z
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 2 := by dsimp only [θ]; linarith [Real.sqrt_le_one.mpr hαμ]
  have h1θ_pos : 0 < 1 - θ := by linarith
  have h1θ_ne : 1 - θ ≠ 0 := h1θ_pos.ne'
  have hθ_sq : θ ^ 2 = α * μ / 4 := by
    have hsq : Real.sqrt (α * μ) ^ 2 = α * μ := Real.sq_sqrt (mul_pos hα hμ).le
    dsimp only [θ]; linear_combination (1 / 4 : ℝ) * hsq
  have hcoeff : θ ^ 2 / (2 * α) ≤ (1 - θ) * (θ ^ 2 / (2 * α) + μ * θ / 2) := by
    have hdiv : θ ^ 2 / (2 * α) = μ / 8 := by rw [hθ_sq]; field_simp [hα.ne']; ring
    have hdiff : (1 - θ) * (θ ^ 2 / (2 * α) + μ * θ / 2) - θ ^ 2 / (2 * α) =
        μ * θ * (3 / 8 - θ / 2) := by rw [hdiv]; ring
    linarith [mul_nonneg (mul_nonneg hμ.le hθ_pos.le) (by linarith : 0 ≤ 3 / 8 - θ / 2)]
  let A : ℕ → ℝ := fun k ↦ aggregateObj f (xBar k) - aggregateObj f xStar +
    (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖zBar k - xStar‖ ^ 2
  let W : ℕ → ℝ := fun k ↦ (1 / (1 - θ) ^ k) * A k
  have hstep : ∀ k : ℕ, W (k + 1) - W k ≤
      (L / (2 * (Fintype.card ι : ℝ) * (1 - θ) ^ (k + 1))) * ‖consensusProj (seq k).y‖ ^ 2 -
        ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
            ‖zBar (k + 1) - zBar k‖ ^ 2 +
          (1 / (1 - θ) ^ k) * bregmanDiv f g (xBar k) (seq k).y) := fun k ↦ by
    have hd := inexactAccGT_step_descent hf W₁ W₂ W₃ hW₁ hW₂ hW₃ hα (fun _ ↦ θ) x₀ xStar k hθ_pos
    have hquad_le := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖zBar k - xStar‖)
    have hA : A (k + 1) ≤ (1 - θ) * A k -
        (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) * ‖zBar (k + 1) - zBar k‖ ^ 2 -
        (1 - θ) * bregmanDiv f g (xBar k) (seq k).y +
        (L / (2 * (Fintype.card ι : ℝ))) * ‖consensusProj (seq k).y‖ ^ 2 := by
      dsimp only [A]; linarith
    have hmul := mul_le_mul_of_nonneg_left hA (one_div_pos.mpr (pow_pos h1θ_pos (k + 1))).le
    have hW_eq : (1 / (1 - θ) ^ (k + 1)) * ((1 - θ) * A k) = W k := by
      dsimp only [W]; rw [pow_succ']; field_simp [h1θ_ne]
    have hbreg_eq : (1 / (1 - θ) ^ (k + 1)) * ((1 - θ) * bregmanDiv f g (xBar k) (seq k).y) =
        (1 / (1 - θ) ^ k) * bregmanDiv f g (xBar k) (seq k).y := by
      rw [pow_succ']; field_simp [h1θ_ne]
    have herr_eq : (1 / (1 - θ) ^ (k + 1)) * ((L / (2 * (Fintype.card ι : ℝ))) *
          ‖consensusProj (seq k).y‖ ^ 2) =
        (L / (2 * (Fintype.card ι : ℝ) * (1 - θ) ^ (k + 1))) *
          ‖consensusProj (seq k).y‖ ^ 2 := by field_simp [h1θ_ne]
    change W (k + 1) ≤ _ at hmul
    rw [mul_add, mul_sub, mul_sub, hW_eq, hbreg_eq, herr_eq] at hmul; linarith
  have hsum : W (K + 1) - W 0 ≤
      ∑ k ∈ Finset.range (K + 1),
        (L / (2 * (Fintype.card ι : ℝ) * (1 - θ) ^ (k + 1))) * ‖consensusProj (seq k).y‖ ^ 2 -
      ∑ k ∈ Finset.range (K + 1),
        ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
            ‖zBar (k + 1) - zBar k‖ ^ 2 +
          (1 / (1 - θ) ^ k) * bregmanDiv f g (xBar k) (seq k).y) := by
    rw [← Finset.sum_range_sub W (K + 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hstep k
  have hW0 : W 0 = A 0 := by simp [W]
  have hWK : W (K + 1) = (1 / (1 - θ) ^ (K + 1)) * A (K + 1) := rfl
  dsimp only [A] at hW0 hWK; linarith

section StaticDescentLemmas

variable {f : ι → E → ℝ} {g : ι → E → E} {W : Matrix ι ι ℝ} {σ : ℝ}
  (hW : IsConsensusGossipMatrix W σ) {α : ℝ} (hα : 0 < α)
include hW hα

/-- Static specialization of the nonstrongly convex telescoping descent bound under
`IsConsensusGossipMatrix`. -/
theorem inexactAccGT_nonstrong_telescope_static {L : ℝ}
    (hf : IsSmoothStrongConvexFamily 0 L f g) {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (xStar : E) (K : ℕ) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar) / θ K ^ 2 +
        (1 / (2 * α)) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
      (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range (K + 1),
          (L / (2 * (Fintype.card ι : ℝ) * θ k ^ 2)) * ‖consensusProj (seq k).y‖ ^ 2 -
        ∑ k ∈ Finset.range (K + 1),
          ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            thetaPrevInvSq θ k * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) :=
  inexactAccGT_nonstrong_telescope hf (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W)
    (fun _ ↦ hW.colSum_one) (fun _ ↦ hW.colSum_one) (fun _ ↦ hW.colSum_one) hα hθ x₀ xStar K

/-- Static specialization of the strongly convex telescoping descent bound under
`IsConsensusGossipMatrix`. -/
theorem inexactAccGT_strong_telescope_static {μ L : ℝ}
    (hf : IsSmoothStrongConvexFamily μ L f g) (hμ : 0 < μ) (hαμ : α * μ ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (xStar : E) (K : ℕ) :
    let θ : ℝ := Real.sqrt (α * μ) / 2
    let seq := staticAccGTSeq g W μ α (fun _ ↦ θ) x₀
    (1 / (1 - θ) ^ (K + 1)) *
        (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2) ≤
      aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range (K + 1),
          (L / (2 * (Fintype.card ι : ℝ) * (1 - θ) ^ (k + 1))) *
            ‖consensusProj (seq k).y‖ ^ 2 -
        ∑ k ∈ Finset.range (K + 1),
          ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
              ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) :=
  inexactAccGT_strong_telescope hf hμ (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W)
    (fun _ ↦ hW.colSum_one) (fun _ ↦ hW.colSum_one) (fun _ ↦ hW.colSum_one) hα hαμ x₀ xStar K

end StaticDescentLemmas

end InexactDescent

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

/-- Complete consensus averaging on `Fin 3` gives a concrete `IsConsensusGossipMatrix` with
contraction factor `0`. -/
theorem isConsensusGossipMatrix_completeConsensus_fin_three :
    IsConsensusGossipMatrix (Matrix.completeConsensus (Fin 3)) 0 := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, le_rfl, zero_lt_one, by simp⟩ <;> simp

/-- Non-vacuity check: `AccGTIterate`, `tvAccGTSeq`, `staticAccGTSeq`, and `nesterovTheta`
instantiate cleanly on a concrete 3-agent decentralized quadratic problem. -/
theorem accGT_fin_three_witness :
    let f : Fin 3 → ℝ → ℝ := fun i x ↦ (((i : ℕ) : ℝ) + 1) * x ^ 2 / 2
    let g : Fin 3 → ℝ → ℝ := fun i x ↦ (((i : ℕ) : ℝ) + 1) * x
    let x₀ : PiLp 2 fun _ : Fin 3 ↦ ℝ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let seq := staticAccGTSeq g (Matrix.completeConsensus (Fin 3)) 0 (1 / 4) nesterovTheta x₀
    IsNesterovStepSeq nesterovTheta ∧
      agentAvg (seq 1).s = agentAvg (aggregateGrad g (seq 1).y) ∧
      aggregateObj f 0 = 0 :=
  ⟨isNesterovStepSeq_nesterovTheta,
    agentAvg_tvAccGTSeq_s _ _ _ _ 0 (1 / 4) nesterovTheta _
      (fun _ ↦ isConsensusGossipMatrix_completeConsensus_fin_three.colSum_one) 1,
    by simp only [aggregateObj_apply]; norm_num⟩

end Witnesses

end Papers.arxiv_2104_02596

end
