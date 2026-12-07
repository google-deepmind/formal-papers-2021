module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.MainConvergence

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Network Instantiation and Erratum Witnesses for SD-Push-Pull

Formalizes the 5-agent directed network from Section V (`fig. \ref{digraph}`, `digraph1.png`)
and ridge regression objective `(38)` to verify joint non-vacuity of the standing assumptions
(`IsValidWeightMatrices`, `CommonSpanningRoot`, `IsStrongConvexSmoothCost`) and main theorems,
and provides 1-agent constant-gap witnesses (`erratum_c3Paper_lt_c3`, `erratum_c11Paper_lt_c11`)
for the printed Lemma 9 constants `c₃` (`(39)`, `\label{c1}`) and `c₁₁` (`(42)`, `\label{c3}`)
alongside `ErrataRow0.lean` and `ErrataRow2.lean`.

## Main declarations

* `Papers.«arxiv-2107.04370».sim5RowStochastic`, `sim5PushWeights`: row-stochastic pull matrix `R`
  and out-neighbor push matrix `C̃` for the 5-agent directed network in Section V.
* `Papers.«arxiv-2107.04370».sim5_isValidWeightMatrices`, `sim5_commonSpanningRoot`: verification
  of Assumptions 2 and 3 on the 5-agent directed network.
* `Papers.«arxiv-2107.04370».ridgeCostObj`, `ridgeCostGrad`,
  `ridgeCost_isStrongConvexSmooth`: strong convexity and gradient Lipschitz continuity for the
  ridge regression objective `(38)`.
* `Papers.«arxiv-2107.04370».sim5_convergence_witness`,
  `Papers.«arxiv-2107.04370».sim5_privacy_witness`: joint non-vacuity instantiations of
  Theorem 1 (`sdPushPull_convergence_of_assumptions`) and Theorem 2
  (`sdPushPull_differentiallyPrivate`) on the 5-agent Section V network.
* `Papers.«arxiv-2107.04370».erratum_1agent_network_valid`,
  `Papers.«arxiv-2107.04370».erratum_c3Paper_lt_c3`,
  `Papers.«arxiv-2107.04370».erratum_c11Paper_lt_c11`: valid 1-agent network witness and
  strict constant-gap verifications for printed `c₃` (`(39)`) and `c₁₁` (`(42)`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.Optimization.FirstOrder
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2107_04370

/-! ### 1. Section V 5-Agent Directed Network (`digraph1.png`) -/

section Sim5Network

/-- Row-stochastic pull matrix `R ∈ ℝ^{5×5}` for the 5-agent directed network in Section V
(`digraph1.png`: edges `1→4`, `4→5`, `5→2`, `5→3`, `2→1`, `2→3`, `3→2`, `3→4`, with
`R_{ij} = 1 / (|N_{R,i}^{in}| + 1)`). -/
noncomputable def sim5RowStochastic : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1 / 2, 1 / 2, 0,     0,     0;
     0,     1 / 3, 1 / 3, 0,     1 / 3;
     0,     1 / 3, 1 / 3, 0,     1 / 3;
     1 / 3, 0,     1 / 3, 1 / 3, 0;
     0,     0,     0,     1 / 2, 1 / 2]

/-- Out-neighbor push matrix `C̃ ∈ ℝ^{5×5}` for the 5-agent directed network in Section V with
`α_i = 1 / 100` and `C̃_{li} = (1 - α_i) / (|N_{C,i}^{out}| + 1)`. -/
noncomputable def sim5PushWeights : Matrix (Fin 5) (Fin 5) ℝ :=
  !![99 / 200, 33 / 100, 0,        0,        0;
     0,        33 / 100, 33 / 100, 0,        33 / 100;
     0,        33 / 100, 33 / 100, 0,        33 / 100;
     99 / 200, 0,        33 / 100, 99 / 200, 0;
     0,        0,        0,        99 / 200, 33 / 100]

/-- Decomposition weights `α_i = 0.01` from Section V. -/
noncomputable def sim5Alpha : Fin 5 → ℝ := fun _ ↦ 1 / 100

/-- Decomposition weights `β_i = 0.5` from Section V. -/
noncomputable def sim5Beta : Fin 5 → ℝ := fun _ ↦ 1 / 2

/-- Assumption 2 holds for the 5-agent directed network `(sim5RowStochastic, sim5PushWeights)`. -/
theorem sim5_isValidWeightMatrices :
    IsValidWeightMatrices sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [sim5RowStochastic]
    · rw [Fin.sum_univ_five]
      fin_cases i <;> simp [sim5RowStochastic] <;> norm_num
  · intro i; fin_cases i <;> simp [sim5RowStochastic]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sim5PushWeights] <;> norm_num
  · intro i; fin_cases i <;> simp [sim5PushWeights]
  · intro i; dsimp only [sim5Alpha]; norm_num
  · intro i; dsimp only [sim5Beta]; norm_num
  · intro i; rw [Fin.sum_univ_five]
    fin_cases i <;> simp [sim5PushWeights, sim5Alpha] <;> norm_num

/-- Assumption 3 holds for the 5-agent directed network with common root `0 : Fin 5`. -/
theorem sim5_commonSpanningRoot :
    CommonSpanningRoot sim5RowStochastic
      (stateDecompMatrix sim5PushWeights sim5Alpha sim5Beta) := by
  refine ⟨0, ?_, ?_⟩
  · have e03 : (induceDigraph sim5RowStochastic).Adj 0 3 := by
      simp [induceDigraph_adj, sim5RowStochastic]
    have e34 : (induceDigraph sim5RowStochastic).Adj 3 4 := by
      simp [induceDigraph_adj, sim5RowStochastic]
    have e41 : (induceDigraph sim5RowStochastic).Adj 4 1 := by
      simp [induceDigraph_adj, sim5RowStochastic]
    have e12 : (induceDigraph sim5RowStochastic).Adj 1 2 := by
      simp [induceDigraph_adj, sim5RowStochastic]
    intro j; fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact ((Relation.ReflTransGen.single e03).tail e34).tail e41
    · exact (((Relation.ReflTransGen.single e03).tail e34).tail e41).tail e12
    · exact Relation.ReflTransGen.single e03
    · exact (Relation.ReflTransGen.single e03).tail e34
  · let C := stateDecompMatrix sim5PushWeights sim5Alpha sim5Beta
    let rC : Fin 5 ⊕ Fin 5 → Fin 5 ⊕ Fin 5 → Prop := fun a b ↦ 0 < C a b
    have e01 : rC (Sum.inl 0) (Sum.inl 1) := by
      simp [rC, C, stateDecompMatrix_def, sim5PushWeights]
    have e12 : rC (Sum.inl 1) (Sum.inl 2) := by
      simp [rC, C, stateDecompMatrix_def, sim5PushWeights]
    have e24 : rC (Sum.inl 2) (Sum.inl 4) := by
      simp [rC, C, stateDecompMatrix_def, sim5PushWeights]
    have e43 : rC (Sum.inl 4) (Sum.inl 3) := by
      simp [rC, C, stateDecompMatrix_def, sim5PushWeights]
    have einr (i : Fin 5) : rC (Sum.inl i) (Sum.inr i) := by
      simp [rC, C, stateDecompMatrix_def, sim5Beta]; norm_num
    have hreach_inl (j : Fin 5) :
        Relation.ReflTransGen rC (Sum.inl 0) (Sum.inl j) := by
      fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single e01
      · exact (Relation.ReflTransGen.single e01).tail e12
      · exact (((Relation.ReflTransGen.single e01).tail e12).tail e24).tail e43
      · exact ((Relation.ReflTransGen.single e01).tail e12).tail e24
    intro b; cases b with
    | inl j => exact hreach_inl j
    | inr j => exact (hreach_inl j).tail (einr j)

end Sim5Network

/-! ### 2. Ridge Regression Cost Family `(38)` (`IsStrongConvexSmoothCost`) -/

section RidgeRegression

/-- Local ridge regression objective `f_i(x) = (⟪u_i, x⟫ - v_i)^2 + ρ ‖x‖^2` from `(38)`. -/
noncomputable def ridgeCostObj {n p : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin p))
    (v : Fin n → ℝ) (ρ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (⟪u i, x⟫_ℝ - v i) ^ 2 + ρ * ‖x‖ ^ 2

theorem ridgeCostObj_def {n p : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin p))
    (v : Fin n → ℝ) (ρ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    ridgeCostObj u v ρ i x = (⟪u i, x⟫_ℝ - v i) ^ 2 + ρ * ‖x‖ ^ 2 := rfl

/-- Gradient `∇f_i(x) = 2 (⟪u_i, x⟫ - v_i) u_i + (2 ρ) x` of the ridge regression objective. -/
noncomputable def ridgeCostGrad {n p : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin p))
    (v : Fin n → ℝ) (ρ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (2 * (⟪u i, x⟫_ℝ - v i)) • u i + (2 * ρ) • x

theorem ridgeCostGrad_def {n p : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin p))
    (v : Fin n → ℝ) (ρ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    ridgeCostGrad u v ρ i x = (2 * (⟪u i, x⟫_ℝ - v i)) • u i + (2 * ρ) • x := rfl

/-- Under `0 < ρ`, the ridge regression family `(ridgeCostObj u v ρ, ridgeCostGrad u v ρ)` satisfies
`IsStrongConvexSmoothCost (2 * ρ) (2 * U_max^2 + 2 * ρ)` (Assumption 1). -/
theorem ridgeCost_isStrongConvexSmooth {n p : ℕ} [NeZero n]
    (u : Fin n → EuclideanSpace ℝ (Fin p)) (v : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let Umax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖u i‖)
    IsStrongConvexSmoothCost (2 * ρ) (2 * Umax ^ 2 + 2 * ρ)
      (ridgeCostObj u v ρ) (ridgeCostGrad u v ρ) := by
  dsimp only
  set Umax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖u i‖)
  have hUmax_nn : 0 ≤ Umax :=
    (norm_nonneg (u 0)).trans (Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_univ (0 : Fin n)))
  refine ⟨by positivity, by positivity, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [ridgeCostObj, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    subst ha'
    have hsq_conv : ((1 - b) * ⟪u i, x⟫_ℝ + b * ⟪u i, y⟫_ℝ - v i) ^ 2 ≤
        (1 - b) * (⟪u i, x⟫_ℝ - v i) ^ 2 + b * (⟪u i, y⟫_ℝ - v i) ^ 2 := by
      have hid : (1 - b) * (⟪u i, x⟫_ℝ - v i) ^ 2 + b * (⟪u i, y⟫_ℝ - v i) ^ 2 -
          ((1 - b) * ⟪u i, x⟫_ℝ + b * ⟪u i, y⟫_ℝ - v i) ^ 2 =
          (1 - b) * b * (⟪u i, x⟫_ℝ - ⟪u i, y⟫_ℝ) ^ 2 := by ring
      have : 0 ≤ (1 - b) * b * (⟪u i, x⟫_ℝ - ⟪u i, y⟫_ℝ) ^ 2 := by positivity
      linarith
    have hlin_eq : ⟪u i, (1 - b) • x + b • y⟫_ℝ - v i =
        (1 - b) * ⟪u i, x⟫_ℝ + b * ⟪u i, y⟫_ℝ - v i := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hnorm_id : ‖(1 - b) • x + b • y‖ ^ 2 =
        (1 - b) * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (1 - b) * b * ‖x - y‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm y x]
      ring
    rw [hlin_eq, hnorm_id]
    nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hlin : HasFDerivAt (fun z ↦ ⟪u i, z⟫_ℝ - v i) (innerSL ℝ (u i)) x :=
      (innerSL ℝ (u i)).hasFDerivAt.sub_const (v i)
    have hterm1 : HasFDerivAt (fun z ↦ (⟪u i, z⟫_ℝ - v i) ^ 2)
        ((2 • (⟪u i, x⟫_ℝ - v i) ^ (2 - 1)) • innerSL ℝ (u i)) x := hlin.pow 2
    have hinner_id : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      rw [hasFDerivAt_iff_tendsto]
      have hid : ∀ z : EuclideanSpace ℝ (Fin p),
          ‖z‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) (z - x) = ‖z - x‖ ^ 2 := by
        intro z
        have hnz : ‖z‖ ^ 2 = ‖x + (z - x)‖ ^ 2 := by simp
        rw [hnz, norm_add_sq_real]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      simp_rw [hid, Real.norm_eq_abs, abs_sq]
      have hlim : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z - x‖ ^ 2 * ‖z - x‖⁻¹)
          (nhds x) (nhds 0) := by
        refine Filter.Tendsto.congr' ?_ (tendsto_norm_sub_self x)
        refine Filter.Eventually.of_forall fun z ↦ ?_
        by_cases hzx : z = x
        · subst hzx; simp
        · have hpos : ‖z - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx)
          field_simp
      simpa [mul_comm] using hlim
    have htot := hterm1.add (hinner_id.const_mul ρ)
    refine htot.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      RCLike.conj_to_real, smul_eq_mul, ridgeCostGrad, inner_add_left, inner_smul_left]
    rw [real_inner_comm w x]
    ring
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have hdiff : ridgeCostGrad u v ρ i x - ridgeCostGrad u v ρ i y =
        (2 * ⟪u i, x - y⟫_ℝ) • u i + (2 * ρ) • (x - y) := by
      simp only [ridgeCostGrad, inner_sub_right]
      module
    rw [hdiff]
    have hcs : |⟪u i, x - y⟫_ℝ| ≤ Umax * ‖x - y‖ :=
      (abs_real_inner_le_norm (u i) (x - y)).trans
        (mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ ‖u j‖) (Finset.mem_univ i)) (norm_nonneg _))
    have h1 : ‖(2 * ⟪u i, x - y⟫_ℝ) • u i‖ ≤ 2 * Umax ^ 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have hui : ‖u i‖ ≤ Umax := Finset.le_sup' (fun j ↦ ‖u j‖) (Finset.mem_univ i)
      calc
        2 * |⟪u i, x - y⟫_ℝ| * ‖u i‖ ≤ 2 * (Umax * ‖x - y‖) * Umax := by gcongr
        _ = 2 * Umax ^ 2 * ‖x - y‖ := by ring
    have h2 : ‖(2 * ρ) • (x - y)‖ = 2 * ρ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      ‖(2 * ⟪u i, x - y⟫_ℝ) • u i + (2 * ρ) • (x - y)‖
          ≤ ‖(2 * ⟪u i, x - y⟫_ℝ) • u i‖ + ‖(2 * ρ) • (x - y)‖ := norm_add_le _ _
      _ ≤ 2 * Umax ^ 2 * ‖x - y‖ + 2 * ρ * ‖x - y‖ := by linarith
      _ = (2 * Umax ^ 2 + 2 * ρ) * ‖x - y‖ := by ring

end RidgeRegression

/-! ### 3. Joint Non-Vacuity Witnesses on the 5-Agent Network (`fig. \ref{digraph}`) -/

section JointWitnesses

/-- Joint non-vacuity of Theorem 1 (`sdPushPull_convergence_of_assumptions`) on the 5-agent
directed network (`fig. \ref{digraph}`, `digraph1.png`) and 10-dimensional ridge regression cost
family `(38)` (`ρ = 1 / 100` from Figure 2). -/
theorem sim5_convergence_witness :
    let feat : Fin 5 → EuclideanSpace ℝ (Fin 10) :=
      fun i ↦ WithLp.toLp 2 fun j ↦ ((i.1 : ℝ) + 1) / ((j.1 : ℝ) + 2)
    let resp : Fin 5 → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let ρ : ℝ := 1 / 100
    let μ : ℝ := 2 * ρ
    let Umax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖feat i‖)
    let L : ℝ := 2 * Umax ^ 2 + 2 * ρ
    let x₀ : Fin 5 → EuclideanSpace ℝ (Fin 10) := fun i ↦ WithLp.toLp 2 fun _ ↦ (i.1 : ℝ)
    let θ : Fin 5 → ℝ := fun _ ↦ 1
    IsStrongConvexSmoothCost μ L (ridgeCostObj feat resp ρ) (ridgeCostGrad feat resp ρ) ∧
    IsValidWeightMatrices sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta ∧
    CommonSpanningRoot sim5RowStochastic
      (stateDecompMatrix sim5PushWeights sim5Alpha sim5Beta) ∧
    ∃ (u : Fin 5 → ℝ) (v : Fin 5 ⊕ Fin 5 → ℝ)
      (normR' : (Fin 5 → ℝ) → ℝ) (normC' : (Fin 5 ⊕ Fin 5 → ℝ) → ℝ)
      (σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ),
      (∀ i : Fin 5, 0 ≤ u i) ∧
      (∀ j : Fin 5, ∑ i : Fin 5, u i * sim5RowStochastic i j = u j) ∧
      (∑ i : Fin 5, u i = (5 : ℝ)) ∧
      (∀ a : Fin 5 ⊕ Fin 5, 0 ≤ v a) ∧
      (∀ a : Fin 5 ⊕ Fin 5,
        ∑ b : Fin 5 ⊕ Fin 5,
          stateDecompMatrix sim5PushWeights sim5Alpha sim5Beta a b * v b = v a) ∧
      (∑ a : Fin 5 ⊕ Fin 5, v a = (5 : ℝ)) ∧
      0 < ∑ i : Fin 5, u i * v (Sum.inl i) ∧
      IsVectorNorm normR' ∧ IsVectorNorm normC' ∧
      0 < σ_R ∧ σ_R < 1 ∧ 0 < σ_C ∧ σ_C < 1 ∧
      1 ≤ δ_R2 ∧ 1 ≤ δ_RC ∧ 1 ≤ δ_C2 ∧
      (∀ x : Fin 5 → ℝ, l2VecNorm x ≤ normR' x ∧ normR' x ≤ δ_R2 * l2VecNorm x) ∧
      (∀ y : Fin 5 ⊕ Fin 5 → ℝ,
        l2VecNorm y ≤ normC' y ∧ normC' y ≤ δ_C2 * l2VecNorm y) ∧
      (∀ y : Fin 5 ⊕ Fin 5 → ℝ, normR' (fun i ↦ y (Sum.inl i)) ≤ δ_RC * normC' y) ∧
      (∀ x : Fin 5 → ℝ,
        normR' ((sim5RowStochastic -
          (1 / (5 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤ σ_R * normR' x) ∧
      (∀ y : Fin 5 ⊕ Fin 5 → ℝ,
        normC' ((stateDecompMatrix sim5PushWeights sim5Alpha sim5Beta -
          (1 / (5 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
          σ_C * normC' y) ∧
      0 < sdStepBound μ L σ_R σ_C δ_R2 δ_RC δ_C2 sim5RowStochastic normR' normC' u v ∧
      ∀ {η : ℝ}, 0 < η → effStepSize η u v < 1 / (μ + L) →
        η ≤ sdStepBound465 μ L σ_R σ_C δ_R2 δ_RC δ_C2 sim5RowStochastic normR' normC' u v →
        let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2
          sim5RowStochastic normR' normC' u v
        let b := sdNoiseVec 5 10 η σ_R σ_C δ_R2 δ_C2 sim5RowStochastic normR' u v θ
        let V (K k : ℕ) (i : Fin 3) : ℝ :=
          ∫ ξ, sdLyapVec (ridgeCost_isStrongConvexSmooth feat resp (by norm_num : (0 : ℝ) < ρ))
            sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta η x₀ 0 0
            normR' normC' u v (extendHorizonNoise ξ) k i ∂(noiseHorizonMeasure (p := 10) θ K)
        0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧
        ∃ (w : Fin 3 → ℝ) (C₀ : ℝ),
          (∀ i : Fin 3, 0 < w i) ∧ A.mulVec w = A.realSpectralRadius • w ∧ 0 ≤ C₀ ∧
          (∀ (K k : ℕ), k ≤ K → ∀ i : Fin 3,
            V K k i ≤ A.realSpectralRadius ^ k * C₀ * w i +
              (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) i) ∧
          (∀ i : Fin 3,
            Filter.limsup (fun k ↦ V k k i) Filter.atTop ≤
              (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) i) := by
  dsimp only
  have hCost := ridgeCost_isStrongConvexSmooth
    (fun i : Fin 5 ↦ WithLp.toLp 2 fun j : Fin 10 ↦ ((i.1 : ℝ) + 1) / ((j.1 : ℝ) + 2))
    (fun i : Fin 5 ↦ (i.1 : ℝ) + 1) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨u, v, normR', normC', σ_R, σ_C, δ_R2, δ_RC, δ_C2,
    hunn, huR, huSum, hvnn, hvC, hvSum, huTv, hnormR', hnormC',
    hσR0, hσR1, hσC0, hσC1, hδR2, hδRC, hδC2,
    hR2_eqv, hC2_eqv, hRC_map, hcontrR, hcontrC, hstep, hconv⟩ :=
    sdPushPull_convergence_of_assumptions hCost sim5_isValidWeightMatrices sim5_commonSpanningRoot
      (fun i : Fin 5 ↦ WithLp.toLp 2 fun _ : Fin 10 ↦ (i.1 : ℝ)) 0 0 fun _ ↦ zero_lt_one
  refine ⟨hCost, sim5_isValidWeightMatrices, sim5_commonSpanningRoot,
    u, v, normR', normC', σ_R, σ_C, δ_R2, δ_RC, δ_C2,
    hunn, huR, by simpa using huSum, hvnn, hvC, by simpa using hvSum,
    huTv, hnormR', hnormC', hσR0, hσR1, hσC0, hσC1, hδR2, hδRC, hδC2,
    hR2_eqv, hC2_eqv, by simpa using hRC_map, by simpa using hcontrR, by simpa using hcontrC,
    hstep, ?_⟩
  intro η hη0 hη' hη_bd
  obtain ⟨hr0, hr1, w, C₀, hw, hAw, hC0, hfin, _, _, hlim, _, _⟩ := hconv hη0 hη' hη_bd
  exact ⟨hr0, hr1, w, C₀, hw, hAw, hC0, hfin, hlim⟩

/-- Joint non-vacuity of Theorem 2 (`sdPushPull_differentiallyPrivate`) on the 5-agent directed
network (`fig. \ref{digraph}`, `digraph1.png`, `n = 5`, `p = 10`, `η = 1 / 100`, `β_i = 1 / 2`)
for bounded-gradient linear costs over any horizon `K` and privacy parameter `ε = 1`. -/
theorem sim5_privacy_witness (K : ℕ) :
    let a₁ : Fin 5 → EuclideanSpace ℝ (Fin 10) :=
      fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
    let a₂ : Fin 5 → EuclideanSpace ℝ (Fin 10) :=
      fun i ↦ if i = 0 then -a₁ 0 else a₁ i
    let f₁ : Fin 5 → EuclideanSpace ℝ (Fin 10) → ℝ := fun i x ↦ ⟪a₁ i, x⟫_ℝ
    let f₂ : Fin 5 → EuclideanSpace ℝ (Fin 10) → ℝ := fun i x ↦ ⟪a₂ i, x⟫_ℝ
    let g₁ : Fin 5 → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) := fun i _ ↦ a₁ i
    let g₂ : Fin 5 → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) := fun i _ ↦ a₂ i
    let θ : Fin 5 → ℝ := fun _ ↦ 2 * Real.sqrt 10 * 1 * (K : ℝ) + 1
    let ε : Fin 5 → ℝ := fun _ ↦ 1
    IsValidWeightMatrices sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta ∧
    CommonSpanningRoot sim5RowStochastic
      (stateDecompMatrix sim5PushWeights sim5Alpha sim5Beta) ∧
    (∀ i x, HasGradientAt (f₁ i) (g₁ i x) x) ∧
    (∀ i x, HasGradientAt (f₂ i) (g₂ i x) x) ∧
    HasBoundedIterGradients sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta
      g₁ (1 / 100) 0 0 0 K 1 ∧
    HasBoundedIterGradients sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta
      g₂ (1 / 100) 0 0 0 K 1 ∧
    AdjacentCostSets f₁ f₂ g₁ g₂ ∧
    ∃ i₀ : Fin 5,
      InformationTheory.IsApproxIndistinguishable (ε i₀) 0
        ((noiseHorizonMeasure (p := 10) θ K).map (fun ξ ↦
          observationSeq sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta
            g₁ (1 / 100) 0 0 0 (extendHorizonNoise ξ) K))
        ((noiseHorizonMeasure (p := 10) θ K).map (fun ξ ↦
          observationSeq sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta
            g₂ (1 / 100) 0 0 0 (extendHorizonNoise ξ) K)) := by
  dsimp only
  let a₁ : Fin 5 → EuclideanSpace ℝ (Fin 10) :=
    fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
  let a₂ : Fin 5 → EuclideanSpace ℝ (Fin 10) :=
    fun i ↦ if i = 0 then -a₁ 0 else a₁ i
  let f₁ : Fin 5 → EuclideanSpace ℝ (Fin 10) → ℝ := fun i x ↦ ⟪a₁ i, x⟫_ℝ
  let f₂ : Fin 5 → EuclideanSpace ℝ (Fin 10) → ℝ := fun i x ↦ ⟪a₂ i, x⟫_ℝ
  let g₁ : Fin 5 → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) := fun i _ ↦ a₁ i
  let g₂ : Fin 5 → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) := fun i _ ↦ a₂ i
  let θ : Fin 5 → ℝ := fun _ ↦ 2 * Real.sqrt 10 * 1 * (K : ℝ) + 1
  let ε : Fin 5 → ℝ := fun _ ↦ 1
  have ha₁_norm (i : Fin 5) : ‖a₁ i‖ ≤ 1 := by
    have hsq : ‖a₁ i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a₁]
      norm_num
    nlinarith [norm_nonneg (a₁ i)]
  have ha₂_norm (i : Fin 5) : ‖a₂ i‖ ≤ 1 := by
    by_cases hi : i = 0
    · simp only [a₂, hi, ↓reduceIte, norm_neg]; exact ha₁_norm 0
    · simp only [a₂, hi, ↓reduceIte]; exact ha₁_norm i
  have hb₁ : HasBoundedIterGradients sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta
      g₁ (1 / 100) 0 0 0 K 1 := ⟨zero_lt_one, fun _ _ i _ ↦ ha₁_norm i⟩
  have hb₂ : HasBoundedIterGradients sim5RowStochastic sim5PushWeights sim5Alpha sim5Beta
      g₂ (1 / 100) 0 0 0 K 1 := ⟨zero_lt_one, fun _ _ i _ ↦ ha₂_norm i⟩
  have hadj : AdjacentCostSets f₁ f₂ g₁ g₂ := by
    refine ⟨0, fun i hi ↦ ?_, Or.inr fun h ↦ ?_⟩
    · simp only [f₁, f₂, g₁, g₂, a₂, hi, ↓reduceIte, and_self]
    · have h0 := congrArg (fun fn : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) ↦
        (fn 0).ofLp 0) h
      simp [g₁, g₂, a₂, a₁] at h0
      norm_num at h0
  have hg₁_grad (i : Fin 5) (x : EuclideanSpace ℝ (Fin 10)) :
      HasGradientAt (f₁ i) (g₁ i x) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ (a₁ i)).hasFDerivAt
  have hg₂_grad (i : Fin 5) (x : EuclideanSpace ℝ (Fin 10)) :
      HasGradientAt (f₂ i) (g₂ i x) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ (a₂ i)).hasFDerivAt
  have hβ : ∀ i : Fin 5, 0 < sim5Beta i ∧ sim5Beta i < 1 :=
    fun _ ↦ ⟨by dsimp [sim5Beta]; norm_num, by dsimp [sim5Beta]; norm_num⟩
  have hθ : ∀ i : Fin 5, 0 < θ i := fun _ ↦ by dsimp [θ]; positivity
  have hε : ∀ i : Fin 5, 0 < ε i := fun _ ↦ zero_lt_one
  have hθ_bd : ∀ i : Fin 5, θ i > 2 * Real.sqrt 10 * 1 * (K : ℝ) / ε i := by
    intro i; dsimp [θ, ε]; linarith
  obtain ⟨i₀, _, _, hdp, _⟩ := sdPushPull_differentiallyPrivate sim5RowStochastic
    sim5PushWeights sim5Alpha sim5Beta (1 / 100) 0 0 0 hβ hθ hε hθ_bd
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) hb₁ hb₂ hadj
  exact ⟨sim5_isValidWeightMatrices, sim5_commonSpanningRoot,
    hg₁_grad, hg₂_grad, hb₁, hb₂, hadj, i₀, hdp⟩

end JointWitnesses

/-! ### 4. Counterexamples for `c₃` (`(39)`) and `c₁₁` (`(42)`) in Appendix A -/

section ErratumCounterexamples

/-- Concrete 1-agent stationary-eigenvector witness (`n = 1, p = 1, u = [1], v = [1/2, 1/2]ᵀ`
for `R = [1]`, `C̃ = [1/2]`, `α = β = [1/2]`, where `1₁ᵀ u = 1`, `1₂ᵀ v = 1`, `C v = v`, and
`uᵀ T v = 1/2 > 0`), showing the constant `c₃ = 1/2` printed in `(39)` (`\label{c1}`) is strictly
smaller than the repaired constant `sdConst3Rep = 5/2`. -/
theorem erratum_c3Paper_lt_c3 :
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    sdConst3 1 1 u v < sdConst3Rep 1 1 u v := by
  dsimp only
  rw [sdConst3Rep_def]
  simp only [Nat.cast_one, Fin.sum_univ_one, Sum.elim_inl]
  norm_num

/-- Concrete 1-agent witness (`n = 1, p = 1, σ_C = 1/2, δ_{C,2} = 1, R = I₁, v = [1/2, 1/2]ᵀ`,
satisfying `1₂ᵀ v = 1` and `C v = v` for `C = [[1/2, 1/2], [1/2, 1/2]]`) where
`Q_C = I₂ - v 1₂ᵀ / 1 = [[1/2, -1/2], [-1/2, 1/2]]` has `‖Q_C‖₂ ≥ 1 / √2 > 0`, so the formula
`sdConst11Paper` printed in `(42)` (`\label{c3}`) is strictly smaller than `sdConst11`. -/
theorem erratum_c11Paper_lt_c11 :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    sdConst11Paper 1 1 (1 / 2) 1 R v < sdConst11 1 1 (1 / 2) 1 R v := by
  dsimp only
  rw [sdConst11_def]
  suffices hpos : 0 < 8 * (1 : ℝ) ^ 2 * (1 : ℝ) * (1 : ℝ) *
      (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        (1 / (1 : ℝ)) • Matrix.vecMulVec (Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2))
          (fun _ ↦ 1))) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) by
    linarith
  let Q_C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    1 - (1 / (1 : ℝ)) • Matrix.vecMulVec
      (Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2)) (fun _ ↦ 1)
  let e2 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have he2_norm : l2VecNorm e2 = 1 := by
    simp [l2VecNorm_def, e2, Fintype.sum_sum_type]
  have hQe2 : Q_C.mulVec e2 = Sum.elim (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1 / 2) := by
    ext a; cases a with
    | inl i =>
      fin_cases i
      simp [Q_C, e2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply]
      norm_num
    | inr i =>
      fin_cases i
      simp [Q_C, e2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply]
      norm_num
  have hop_ge : 1 / Real.sqrt 2 ≤ inducedOpNorm l2VecNorm Q_C := by
    have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm Q_C e2
    rw [he2_norm, mul_one] at hle
    have h1 : 1 / Real.sqrt 2 ≤ l2VecNorm (Q_C.mulVec e2) := by
      rw [hQe2, l2VecNorm_def]
      have hsq : (-1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, hsq]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact h1.trans hle
  have hop_pos : 0 < inducedOpNorm l2VecNorm Q_C :=
    lt_of_lt_of_le (by positivity) hop_ge
  positivity

/-- Full validity verification for the 1-agent witness (`n = 1, p = 1`) used in
`erratum_c3Paper_lt_c3` and `erratum_c11Paper_lt_c11`: confirms that
`(R = [1], C̃ = [1/2], α = [1/2], β = [1/2])`, eigenvectors `u = [1], v = [1/2, 1/2]ᵀ`,
Euclidean norms `l2VecNorm`, contraction rates `σ_R = σ_C = 1/2`, norm-equivalence constants
`δ_{R,2} = δ_{R,C} = δ_{C,2} = 1`, and ridge cost `(μ = 2, L = 4)` jointly satisfy every
assumption of Lemma 9 (`\label{mainl}`) and Theorem 1 (`\label{th1}`) alongside strict
underestimation `sdConst3 < sdConst3Rep` (`(39)`) and `sdConst11Paper < sdConst11` (`(42)`). -/
theorem erratum_1agent_network_valid :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ctilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    let feat : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let resp : Fin 1 → ℝ := fun _ ↦ 1
    IsValidWeightMatrices R Ctilde α β ∧
    CommonSpanningRoot R (stateDecompMatrix Ctilde α β) ∧
    (∀ i : Fin 1, 0 ≤ u i) ∧
    (∀ j : Fin 1, ∑ i : Fin 1, u i * R i j = u j) ∧
    (∑ i : Fin 1, u i = (1 : ℝ)) ∧
    (∀ a : Fin 1 ⊕ Fin 1, 0 ≤ v a) ∧
    (∀ a : Fin 1 ⊕ Fin 1, ∑ b : Fin 1 ⊕ Fin 1, stateDecompMatrix Ctilde α β a b * v b = v a) ∧
    (∑ a : Fin 1 ⊕ Fin 1, v a = (1 : ℝ)) ∧
    0 < ∑ i : Fin 1, u i * v (Sum.inl i) ∧
    IsVectorNorm (l2VecNorm : (Fin 1 → ℝ) → ℝ) ∧
    IsVectorNorm (l2VecNorm : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ) ∧
    (∀ x : Fin 1 → ℝ,
      l2VecNorm ((R - (1 / (1 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        (1 / 2 : ℝ) * l2VecNorm x) ∧
    (∀ y : Fin 1 ⊕ Fin 1 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
        (1 / 2 : ℝ) * l2VecNorm y) ∧
    (∀ y : Fin 1 ⊕ Fin 1 → ℝ, l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ 1 * l2VecNorm y) ∧
    IsStrongConvexSmoothCost 2 4 (ridgeCostObj feat resp 1) (ridgeCostGrad feat resp 1) ∧
    0 < sdStepBound 2 4 (1 / 2) (1 / 2) 1 1 1 R l2VecNorm l2VecNorm u v ∧
    sdConst3 1 1 u v < sdConst3Rep 1 1 u v ∧
    sdConst11Paper 1 1 (1 / 2) 1 R v < sdConst11 1 1 (1 / 2) 1 R v := by
  dsimp only
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ctilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let α : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let u : Fin 1 → ℝ := fun _ ↦ 1
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
  let feat : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
  let resp : Fin 1 → ℝ := fun _ ↦ 1
  have hValid : IsValidWeightMatrices R Ctilde α β := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; fin_cases j; simp [R]
      · fin_cases i; simp [R]
    · intro i; fin_cases i; simp [R]
    · intro i j; simp [Ctilde]
    · intro i; simp [Ctilde]
    · intro i; dsimp [α]; norm_num
    · intro i; dsimp [β]; norm_num
    · intro i; simp [Ctilde, α]; norm_num
  have hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β) := by
    refine ⟨0, fun j ↦ ?_, fun b ↦ ?_⟩
    · fin_cases j; exact Relation.ReflTransGen.refl
    · cases b with
      | inl j => fin_cases j; exact Relation.ReflTransGen.refl
      | inr j =>
        fin_cases j
        refine Relation.ReflTransGen.single ?_
        simp [β]
        norm_num
  have hcontrR : ∀ x : Fin 1 → ℝ,
      l2VecNorm ((R - (1 / (1 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        (1 / 2 : ℝ) * l2VecNorm x := by
    intro x
    have h0 : (R - (1 / (1 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x = 0 := by
      ext i; fin_cases i
      simp [R, u, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [h0, IsVectorNorm.l2VecNorm.zero]
    exact mul_nonneg (by norm_num) (l2VecNorm_nonneg x)
  have hcontrC : ∀ y : Fin 1 ⊕ Fin 1 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
        (1 / 2 : ℝ) * l2VecNorm y := by
    intro y
    have h0 : (stateDecompMatrix Ctilde α β -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y = 0 := by
      ext a; cases a with
      | inl i =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, stateDecompMatrix_inl_inl, stateDecompMatrix_inl_inr,
          Matrix.diagonal_apply_eq, Ctilde, Matrix.of_apply, β, v, Fintype.sum_sum_type,
          Fin.sum_univ_one, Sum.elim_inl, smul_eq_mul, Pi.zero_apply]
        ring
      | inr i =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, stateDecompMatrix_inr_inl, stateDecompMatrix_inr_inr,
          Matrix.diagonal_apply_eq, α, β, v, Fintype.sum_sum_type,
          Fin.sum_univ_one, Sum.elim_inr, smul_eq_mul, Pi.zero_apply]
        ring
    rw [h0, IsVectorNorm.l2VecNorm.zero]
    exact mul_nonneg (by norm_num) (l2VecNorm_nonneg y)
  have hproj : ∀ y : Fin 1 ⊕ Fin 1 → ℝ, l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ 1 * l2VecNorm y := by
    intro y
    have hsq : (l2VecNorm (fun i ↦ y (Sum.inl i))) ^ 2 ≤ (l2VecNorm y) ^ 2 := by
      rw [l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (y (Sum.inr i)))]
    rw [one_mul]
    nlinarith [l2VecNorm_nonneg (fun i ↦ y (Sum.inl i)), l2VecNorm_nonneg y]
  have hCost :
      IsStrongConvexSmoothCost 2 4 (ridgeCostObj feat resp 1) (ridgeCostGrad feat resp 1) := by
    have hraw := ridgeCost_isStrongConvexSmooth feat resp zero_lt_one
    have hfn : ‖feat 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [feat]
    have hUmax : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ ‖feat i‖) = 1 := by
      simp [hfn]
    dsimp only at hraw
    rw [hUmax] at hraw
    have h2 : (2 : ℝ) * 1 = 2 := mul_one 2
    have h4 : (2 : ℝ) * 1 ^ 2 + 2 * 1 = 4 := by norm_num
    rwa [h4, h2] at hraw
  have hc5_pos : 0 < sdConst5 4 (1 / 2) 1 l2VecNorm v := by
    have hv_l2 : 0 < l2VecNorm (fun i : Fin 1 ↦ v (Sum.inl i)) := by
      rw [l2VecNorm_def, Real.sqrt_pos]
      simp [v]
    rw [sdConst5_def]
    positivity
  have hc10_pos : 0 < sdConst10 4 (1 / 2) 1 R v := by
    let Q_C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      1 - (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
    let e2 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    have he2_norm : l2VecNorm e2 = 1 := by simp [l2VecNorm_def, e2, Fintype.sum_sum_type]
    have hQe2 : Q_C.mulVec e2 = Sum.elim (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1 / 2) := by
      ext a; cases a with
      | inl i =>
        fin_cases i
        simp [Q_C, e2, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply]
        norm_num
      | inr i =>
        fin_cases i
        simp [Q_C, e2, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply]
        norm_num
    have hQC_pos : 0 < inducedOpNorm l2VecNorm Q_C := by
      have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm Q_C e2
      rw [he2_norm, mul_one] at hle
      have h1 : 0 < l2VecNorm (Q_C.mulVec e2) := by
        rw [hQe2, l2VecNorm_def, Real.sqrt_pos]
        simp [Fintype.sum_sum_type]
        norm_num
      exact lt_of_lt_of_le h1 hle
    let e1 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have he1_norm : l2VecNorm e1 = 1 := by simp [l2VecNorm_def, e1, Fintype.sum_sum_type]
    have hRT_pos : 0 < inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1) := by
      have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
        (R * stateProjMatrix 1) e1
      rw [he1_norm, mul_one] at hle
      have h1 : 0 < l2VecNorm ((R * stateProjMatrix 1).mulVec e1) := by
        rw [l2VecNorm_def, Real.sqrt_pos]
        simp [R, e1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
      exact lt_of_lt_of_le h1 hle
    rw [sdConst10_def, Nat.cast_one]
    change 0 < 6 * 1 ^ 2 * 4 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 *
      (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 / (1 - (1 / 2) ^ 2)
    have h1m : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
    exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hQC_pos))
      (sq_pos_of_pos hRT_pos)) h1m
  have hT_pos : 0 < sdOpNormT (n := 1) l2VecNorm l2VecNorm :=
    sdOpNormT_pos (n := 1) IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
  have hstep_pos : 0 < sdStepBound 2 4 (1 / 2) (1 / 2) 1 1 1 R l2VecNorm l2VecNorm u v := by
    have huTv : 0 < ∑ i : Fin 1, u i * v (Sum.inl i) := by simp [u, v]
    have hd₁ : 0 ≤ sdStepBoundD1 2 4 (1 / 2) (1 / 2) 1 1 R l2VecNorm l2VecNorm u v := by
      rw [sdStepBoundD1_def]; simp only [sdConst1_def, sdConst6_def, sdConst8_def]
      positivity
    have hd₂ : 0 < sdStepBoundD2 2 4 (1 / 2) (1 / 2) 1 1 1 R l2VecNorm l2VecNorm u v := by
      have hc₁ : 0 ≤ sdConst1 2 4 u v := by simp only [sdConst1_def]; positivity
      have hc₂ : 0 ≤ sdConst2 2 u v := by simp only [sdConst2_def]; positivity
      have hc₄ : 0 ≤ sdConst4 4 (1 / 2) 1 l2VecNorm v := by
        simp only [sdConst4_def]; have := l2VecNorm_nonneg (fun i : Fin 1 ↦ v (Sum.inl i))
        positivity
      have hc₆ : 0 ≤ sdConst6 (n := 1) (1 / 2) 1 l2VecNorm l2VecNorm := by
        simp only [sdConst6_def]; positivity
      have hc₈ : 0 ≤ sdConst8 4 (1 / 2) 1 R v := by simp only [sdConst8_def]; positivity
      have hc₉ : 0 ≤ sdConst9 4 (1 / 2) 1 R v := by simp only [sdConst9_def]; positivity
      have h4 : 0 < (∑ i : Fin 1, u i * v (Sum.inl i)) * 2 *
          sdConst6 (n := 1) (1 / 2) 1 l2VecNorm l2VecNorm *
          sdConst9 4 (1 / 2) 1 R v / ((1 : ℕ) : ℝ) := by
        simp only [sdConst6_def, sdConst9_def]
        have hpos_c9 : 0 < 2 * (1 : ℝ) ^ 2 *
            (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
              (1 / ((1 : ℕ) : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 /
            (1 - (1 / 2 : ℝ) ^ 2) *
            (3 * (4 : ℝ) ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 +
              6 * (4 : ℝ) ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm
                (R * stateProjMatrix 1)) ^ 2 * (l2VecNorm v) ^ 2 / ((1 : ℕ) : ℝ)) := by
          have hQc_pos : 0 < inducedOpNorm l2VecNorm
              ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
                (1 / ((1 : ℕ) : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) := by
            let e2 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
            have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
              ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
                (1 / ((1 : ℕ) : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) e2
            have he2 : l2VecNorm e2 = 1 := by simp [l2VecNorm_def, e2, Fintype.sum_sum_type]
            rw [he2, mul_one] at hle
            have h1 : 0 < l2VecNorm (((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
                (1 / ((1 : ℕ) : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec e2) := by
              rw [l2VecNorm_def, Real.sqrt_pos]
              simp [e2, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply]
              norm_num
            exact lt_of_lt_of_le h1 hle
          have hRT_pos : 0 < inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1) := by
            let e1 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
            have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
              (R * stateProjMatrix 1) e1
            have he1 : l2VecNorm e1 = 1 := by simp [l2VecNorm_def, e1, Fintype.sum_sum_type]
            rw [he1, mul_one] at hle
            have h1 : 0 < l2VecNorm ((R * stateProjMatrix 1).mulVec e1) := by
              rw [l2VecNorm_def, Real.sqrt_pos]
              simp [R, e1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
            exact lt_of_lt_of_le h1 hle
          have hv_pos : 0 < l2VecNorm v := by
            rw [l2VecNorm_def, Real.sqrt_pos]; simp [v]
          have h1m : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
          positivity
        positivity
      rw [sdStepBoundD2_def]
      have h123 : 0 ≤ sdConst2 2 u v * sdConst4 4 (1 / 2) 1 l2VecNorm v *
            sdConst9 4 (1 / 2) 1 R v +
          ((1 - (1 / 2 : ℝ) ^ 2) / 2) * sdConst2 2 u v * sdConst8 4 (1 / 2) 1 R v +
          ((1 - (1 / 2 : ℝ) ^ 2) / 2) * sdConst1 2 4 u v *
            sdConst4 4 (1 / 2) 1 l2VecNorm v := by positivity
      linarith
    have hd₃ : 0 < sdStepBoundD3 2 (1 / 2) (1 / 2) u v := by
      rw [sdStepBoundD3_def]; norm_num [u, v]
    rw [sdStepBound_def]; dsimp only
    refine lt_min (by positivity)
      (lt_min (Real.sqrt_pos.mpr (div_pos (by norm_num) (by positivity)))
        (lt_min (Real.sqrt_pos.mpr (div_pos (by norm_num) (by positivity)))
          (Real.sqrt_pos.mpr ?_)))
    have hs : 0 < Real.sqrt (sdStepBoundD2 2 4 (1 / 2) (1 / 2) 1 1 1 R l2VecNorm l2VecNorm u v ^ 2 +
        4 * sdStepBoundD1 2 4 (1 / 2) (1 / 2) 1 1 R l2VecNorm l2VecNorm u v *
          sdStepBoundD3 2 (1 / 2) (1 / 2) u v) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine ⟨hValid, hRoot, fun _ ↦ zero_le_one,
    fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp,
    by simp, fun a ↦ by cases a <;> norm_num, fun a ↦ ?_,
    by simp, by simp,
    IsVectorNorm.l2VecNorm, IsVectorNorm.l2VecNorm, hcontrR, hcontrC, hproj, hCost, hstep_pos,
    erratum_c3Paper_lt_c3, erratum_c11Paper_lt_c11⟩
  cases a with
  | inl i => fin_cases i; simp; norm_num
  | inr i => fin_cases i; simp; norm_num

end ErratumCounterexamples

end Papers.arxiv_2107_04370
