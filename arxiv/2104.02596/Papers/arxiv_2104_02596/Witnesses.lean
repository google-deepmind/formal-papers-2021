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

public import Papers.arxiv_2104_02596.StaticConvergence
public import Papers.arxiv_2104_02596.MultipleConsensus

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Algorithm Equivalences, Initial Step Formulas, and Joint Non-Vacuity Witnesses

Section 2.1 equivalence between the two primal Nesterov updates (`\label{qu-s3}` and
`\label{alg-s4}` when `μ = 0`), Section 2.2 step-1 initialization formulas (`arxiv.tex` line 372),
and concrete non-degenerate joint non-vacuity instantiations of all static, Chebyshev,
time-varying, and multiple-consensus convergence theorems on `Fin 3` over
`EuclideanSpace ℝ (Fin 2)`, formalized in Lean under standard Lean axioms.

## Main declarations

* **Algorithm equivalence and step-1 initialization**:
  `Papers.arxiv_2104_02596.qu_s3_equiv_alg_s4`,
  `Papers.arxiv_2104_02596.staticAccGTSeq_nonstrong_x_succ_eq_qu_s3`,
  `Papers.arxiv_2104_02596.tvAccGTSeq_one_z`,
  `Papers.arxiv_2104_02596.tvAccGTSeq_one_x`.
* **Concrete non-degenerate network and objective witnesses (`Fin 3 × EuclideanSpace ℝ (Fin 2)`)**:
  `Papers.arxiv_2104_02596.pathGraph3`,
  `Papers.arxiv_2104_02596.pathGraph3_connected`,
  `Papers.arxiv_2104_02596.l2OpNorm_metropolisWeight_pathGraph3_sub_completeConsensus`,
  `Papers.arxiv_2104_02596.isStaticWeightMatrix_metropolisWeight_pathGraph3`,
  `Papers.arxiv_2104_02596.tvGraph3`,
  `Papers.arxiv_2104_02596.not_connected_tvGraph3`,
  `Papers.arxiv_2104_02596.tvGraph3_isGammaConnected`,
  `Papers.arxiv_2104_02596.witnessNonstrongObj`,
  `Papers.arxiv_2104_02596.witnessNonstrongGrad`,
  `Papers.arxiv_2104_02596.isSmoothStrongConvexFamily_witnessNonstrong`,
  `Papers.arxiv_2104_02596.witnessStrongObj`,
  `Papers.arxiv_2104_02596.witnessStrongGrad`,
  `Papers.arxiv_2104_02596.isSmoothStrongConvexFamily_witnessStrong`.
* **Joint theorem instantiations**:
  `Papers.arxiv_2104_02596.staticAccGT_joint_witness`,
  `Papers.arxiv_2104_02596.chebyshevStaticAccGT_joint_witness`,
  `Papers.arxiv_2104_02596.tvAccGT_joint_witness`,
  `Papers.arxiv_2104_02596.mcTimeVaryingAccGT_joint_witness`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Sections 2 and 3:

* Section 2.1, equations– and lines 353–356:
  `qu_s3_equiv_alg_s4`, `staticAccGTSeq_nonstrong_x_succ_eq_qu_s3`.
* Section 2.2, line 372 (explicit initialization `z^1` and `x^1`):
  `tvAccGTSeq_one_z`, `tvAccGTSeq_one_x`.
* Theorems 1–4, Remark 1, Section 2.3 (Chebyshev), Section 3.1, and Section 3.2:
  `staticAccGT_joint_witness`, `chebyshevStaticAccGT_joint_witness`,
  `tvAccGT_joint_witness`, `mcTimeVaryingAccGT_joint_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Section 2.1 Update Equivalence and Step-1 Initialization -/

section AlgorithmEquivalences

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between the primal updates `\label{qu-s3}` (`x^{k+1} = W y^k - α s^k`) and
`\label{alg-s4}` (`x^{k+1} = θ_k z^{k+1} + (1 - θ_k) W x^k`) for `μ = 0`, given `\label{qu-s1}`
and `\label{qu-s4}` with `θ_k ≠ 0`. -/
theorem qu_s3_equiv_alg_s4 {W : Matrix ι ι ℝ} {θ α : ℝ} (hθ : θ ≠ 0)
    {x y z zNext xNext s : PiLp 2 fun _ : ι ↦ E}
    (hy : y = θ • z + (1 - θ) • x)
    (hz : zNext = Matrix.kronIdMap W z - (α / θ) • s) :
    xNext = Matrix.kronIdMap W y - α • s ↔
      xNext = θ • zNext + (1 - θ) • Matrix.kronIdMap W x := by
  have hid : Matrix.kronIdMap W y - α • s =
      θ • zNext + (1 - θ) • Matrix.kronIdMap W x := by
    rw [hy, map_add, map_smul, map_smul, hz, smul_sub, smul_smul, mul_div_cancel₀ _ hθ]
    abel
  rw [hid]

/-- For nonstrongly convex static accelerated gradient tracking (`μ = 0`) with `θ k ≠ 0`,
`(seq (k + 1)).x` coincides with the `\label{qu-s3}` update `kronIdMap W (seq k).y - α • (seq k).s`.
-/
theorem staticAccGTSeq_nonstrong_x_succ_eq_qu_s3 (g : ι → E → E) (W : Matrix ι ι ℝ)
    {α : ℝ} {θ : ℕ → ℝ} (x₀ : PiLp 2 fun _ : ι ↦ E) (k : ℕ) (hθ : θ k ≠ 0) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    (seq (k + 1)).x = Matrix.kronIdMap W (seq k).y - α • (seq k).s := by
  intro seq
  have hz : (seq (k + 1)).z = Matrix.kronIdMap W (seq k).z - (α / θ k) • (seq k).s := by
    change (staticAccGTSeq g W 0 α θ x₀ (k + 1)).z = _
    rw [staticAccGTSeq_succ_z, zero_mul, zero_div, add_zero, inv_one, one_smul, zero_smul,
      zero_add]
  exact (qu_s3_equiv_alg_s4 hθ (staticAccGTSeq_y g W 0 α θ x₀ k) hz).mpr
    (staticAccGTSeq_succ_x g W 0 α θ x₀ k)

/-- Explicit step-1 dual iterate `z^1 = (W₂ 0) x₀ - (α / (θ 0 + μ * α)) • aggregateGrad g x₀`
matching `arxiv.tex` line 372 when `0 < θ 0 + μ * α` and `θ 0 ≠ 0`. -/
theorem tvAccGTSeq_one_z (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ)
    {μ α : ℝ} {θ : ℕ → ℝ} (hθ₀ : θ 0 ≠ 0) (hden : θ 0 + μ * α ≠ 0)
    (x₀ : PiLp 2 fun _ : ι ↦ E) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ 1).z =
      Matrix.kronIdMap (W₂ 0) x₀ - (α / (θ 0 + μ * α)) • aggregateGrad g x₀ := by
  have h1 : 1 + μ * α / θ 0 ≠ 0 := by
    rw [one_add_div hθ₀]
    exact div_ne_zero hden hθ₀
  rw [tvAccGTSeq_succ_z, tvAccGTSeq_zero, tvAccGTInit_y, tvAccGTInit_z, tvAccGTInit_s]
  have hcomb : (μ * α / θ 0) • x₀ + x₀ = (1 + μ * α / θ 0) • x₀ := by
    rw [add_smul, one_smul, add_comm]
  rw [hcomb, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_smul]
  congr 2
  field_simp [hθ₀]

/-- Explicit step-1 primal iterate `x^1 = θ 0 • z^1 + (1 - θ 0) • (W₃ 0) x₀` matching `arxiv.tex`
line 372. -/
theorem tvAccGTSeq_one_x (g : ι → E → E) (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ)
    (μ α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) :
    (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ 1).x =
      θ 0 • (tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀ 1).z +
        (1 - θ 0) • Matrix.kronIdMap (W₃ 0) x₀ :=
  tvAccGTSeq_succ_x g W₁ W₂ W₃ μ α θ x₀ 0

end AlgorithmEquivalences

/-! ### 2. Concrete Non-Degenerate Networks on `Fin 3` -/

section NetworkWitnesses

/-- Non-complete connected 3-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance : DecidableRel pathGraph3.Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : pathGraph3.Adj 0 1 := by decide
  have h12 : pathGraph3.Adj 1 2 := by decide
  have h0 : ∀ k : Fin 3, pathGraph3.Reachable 0 k := fun k ↦ by
    fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0 i).symm.trans (h0 j)

/-- Exact spectral contraction norm `‖metropolisWeight pathGraph3 - completeConsensus (Fin 3)‖ =
2 / 3`. -/
theorem l2OpNorm_metropolisWeight_pathGraph3_sub_completeConsensus :
    ‖metropolisWeight pathGraph3 - Matrix.completeConsensus (Fin 3)‖ = 2 / 3 := by
  set W := metropolisWeight pathGraph3
  set B := W - Matrix.completeConsensus (Fin 3)
  have hW_entry : ∀ i j : Fin 3, W i j =
      if i = 0 then (if j = 0 then 2 / 3 else if j = 1 then 1 / 3 else 0)
      else if i = 1 then (1 / 3 : ℝ)
      else (if j = 1 then 1 / 3 else if j = 2 then 2 / 3 else 0) := by
    have hn0 : pathGraph3.neighborFinset 0 = {1} := by ext l; fin_cases l <;> decide
    have hn1 : pathGraph3.neighborFinset 1 = {0, 2} := by ext l; fin_cases l <;> decide
    have hn2 : pathGraph3.neighborFinset 2 = {1} := by ext l; fin_cases l <;> decide
    have hdeg0 : pathGraph3.degree 0 = 1 := by decide
    have hdeg1 : pathGraph3.degree 1 = 2 := by decide
    have hdeg2 : pathGraph3.degree 2 = 1 := by decide
    intro i j
    dsimp only [W]
    fin_cases i <;> fin_cases j
    · rw [metropolisWeight_apply_diag]; simp [hn0, hdeg0, hdeg1]; norm_num
    · rw [metropolisWeight_apply_adj _ (by decide)]; simp [hdeg0, hdeg1]; norm_num
    · rw [metropolisWeight_apply_of_not_adj _ (by decide) (by decide)]; simp
    · rw [metropolisWeight_apply_adj _ (by decide)]; simp [hdeg0, hdeg1]; norm_num
    · rw [metropolisWeight_apply_diag]; simp [hn1, hdeg0, hdeg1, hdeg2]; norm_num
    · rw [metropolisWeight_apply_adj _ (by decide)]; simp [hdeg1, hdeg2]; norm_num
    · rw [metropolisWeight_apply_of_not_adj _ (by decide) (by decide)]; simp
    · rw [metropolisWeight_apply_adj _ (by decide)]; simp [hdeg1, hdeg2]; norm_num
    · rw [metropolisWeight_apply_diag]; simp [hn2, hdeg1, hdeg2]; norm_num
  have hle : ‖B‖ ≤ 2 / 3 := by
    rw [Matrix.cstar_norm_def]
    refine (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) B).opNorm_le_bound (by norm_num)
      fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg x))
    have hB0 : (B *ᵥ x.ofLp) 0 = (1 / 3 : ℝ) * (x 0 - x 2) := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hW_entry]; ring
    have hB1 : (B *ᵥ x.ofLp) 1 = 0 := by
      simp [B, Matrix.mulVec, dotProduct, hW_entry]
    have hB2 : (B *ᵥ x.ofLp) 2 = -(1 / 3 : ℝ) * (x 0 - x 2) := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hW_entry]; ring
    have hBx : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) B x‖ ^ 2 =
        (2 / 9 : ℝ) * (x 0 - x 2) ^ 2 := by
      change ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ x.ofLp)‖ ^ 2 = _
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (B *ᵥ x.ofLp) 0 ^ 2 + (B *ᵥ x.ofLp) 1 ^ 2 + (B *ᵥ x.ofLp) 2 ^ 2 = _
      rw [hB0, hB1, hB2]
      ring
    have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hBx, mul_pow, hx]
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1)]
  have hge : 2 / 3 ≤ ‖B‖ := by
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, -1]
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [u]
      norm_num
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by
      have : ‖u‖ ^ 2 = 0 := by simp [h0]
      linarith
    have hBu : (EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ u.ofLp) = (2 / 3 : ℝ) • u := by
      ext i
      fin_cases i <;>
        simp [B, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hW_entry]; norm_num
    have hmul := B.l2_opNorm_mulVec u
    rw [hBu, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmul
    exact le_of_mul_le_mul_right hmul hu_pos
  exact le_antisymm hle hge

/-- `metropolisWeight pathGraph3` satisfies `IsStaticWeightMatrix pathGraph3 _ (2 / 3)`. -/
theorem isStaticWeightMatrix_metropolisWeight_pathGraph3 :
    IsStaticWeightMatrix pathGraph3 (metropolisWeight pathGraph3) (2 / 3) := by
  have h := isStaticWeightMatrix_metropolisWeight_of_connected pathGraph3_connected
  refine ⟨h.isDecentralized, h.mem_doublyStochastic, by norm_num, by norm_num, ?_⟩
  rw [l2OpNorm_metropolisWeight_pathGraph3_sub_completeConsensus]

/-- Time-varying 3-vertex graph alternating between edge `{0, 1}` and edge `{1, 2}`:
disconnected at every time step, yet jointly `2`-connected. -/
def tvGraph3 (k : ℕ) : SimpleGraph (Fin 3) where
  Adj i j :=
    if k % 2 = 0 then (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    else (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by split_ifs at h ⊢ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun i h ↦ by split_ifs at h <;> fin_cases i <;> simp at h⟩

/-- Every single graph snapshot `tvGraph3 k` is disconnected. -/
theorem not_connected_tvGraph3 (k : ℕ) : ¬ (tvGraph3 k).Connected := by
  intro hconn
  by_cases hk : k % 2 = 0
  · have hreach := hconn.preconnected 0 2
    have hnot : ∀ y : Fin 3, (tvGraph3 k).Adj 2 y → False := fun y hy ↦ by
      fin_cases y <;> simp [tvGraph3, hk] at hy
    have heq : (2 : Fin 3) = 0 := by
      have hrt := (SimpleGraph.reachable_iff_reflTransGen 2 0).mp hreach.symm
      cases hrt using Relation.ReflTransGen.head_induction_on with
      | head h2y _ => exact absurd h2y (hnot _)
    exact absurd heq (by decide)
  · have hreach := hconn.preconnected 0 2
    have hnot : ∀ y : Fin 3, (tvGraph3 k).Adj 0 y → False := fun y hy ↦ by
      fin_cases y <;> simp [tvGraph3, hk] at hy
    have heq : (0 : Fin 3) = 2 := by
      have hrt := (SimpleGraph.reachable_iff_reflTransGen 0 2).mp hreach
      cases hrt using Relation.ReflTransGen.head_induction_on with
      | head h0y _ => exact absurd h0y (hnot _)
    exact absurd heq (by decide)

/-- `tvGraph3` satisfies `IsGammaConnected tvGraph3 2`. -/
theorem tvGraph3_isGammaConnected : IsGammaConnected tvGraph3 2 := by
  refine ⟨by norm_num, fun k ↦ ⟨fun i j ↦ ?_⟩⟩
  have h01 : (⨆ r : Fin 2, tvGraph3 (k + r)).Adj 0 1 := by
    rw [SimpleGraph.iSup_adj]
    by_cases hk : k % 2 = 0
    · refine ⟨0, ?_⟩
      simp [tvGraph3, hk]
    · refine ⟨1, ?_⟩
      have hk1 : (k + 1) % 2 = 0 := by omega
      simp [tvGraph3, hk1]
  have h12 : (⨆ r : Fin 2, tvGraph3 (k + r)).Adj 1 2 := by
    rw [SimpleGraph.iSup_adj]
    by_cases hk : k % 2 = 0
    · refine ⟨1, ?_⟩
      have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [tvGraph3, hk1]
    · refine ⟨0, ?_⟩
      simp [tvGraph3, hk]
  have h0 : ∀ u : Fin 3, (⨆ r : Fin 2, tvGraph3 (k + r)).Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0 i).symm.trans (h0 j)

end NetworkWitnesses

/-! ### 3. Concrete Heterogeneous Convex Objectives on `EuclideanSpace ℝ (Fin 2)` -/

section ObjectiveWitnesses

private def nonstrongBias : Fin 3 → ℝ := ![1, 0, -1]

/-- Nonstrongly convex (`μ = 0`), `1`-smooth, heterogeneous local objective family on
`EuclideanSpace ℝ (Fin 2)` (flat along coordinate `1`, with heterogeneous minimizers). -/
def witnessNonstrongObj (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 - nonstrongBias i) ^ 2

/-- Gradient map of `witnessNonstrongObj`. -/
def witnessNonstrongGrad (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (x 0 - nonstrongBias i) • EuclideanSpace.single 0 (1 : ℝ)

/-- Global average objective `aggregateObj witnessNonstrongObj x = (1 / 2) * x 0 ^ 2 + 1 / 3`. -/
theorem aggregateObj_witnessNonstrongObj (x : EuclideanSpace ℝ (Fin 2)) :
    aggregateObj witnessNonstrongObj x = (1 / 2 : ℝ) * x 0 ^ 2 + 1 / 3 := by
  simp only [aggregateObj_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three,
    witnessNonstrongObj, nonstrongBias, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- `0 : EuclideanSpace ℝ (Fin 2)` minimizes `aggregateObj witnessNonstrongObj`. -/
theorem isMinOn_aggregateObj_witnessNonstrongObj :
    IsMinOn (aggregateObj witnessNonstrongObj) Set.univ 0 := by
  intro x _
  change aggregateObj witnessNonstrongObj 0 ≤ aggregateObj witnessNonstrongObj x
  rw [aggregateObj_witnessNonstrongObj 0, aggregateObj_witnessNonstrongObj x]
  simp only [PiLp.zero_apply]
  nlinarith [sq_nonneg (x 0)]

/-- At `x₀ = 0`, `consensusProj (aggregateGrad witnessNonstrongGrad 0) ≠ 0`, confirming
nontrivial initial gradient heterogeneity. -/
theorem consensusProj_aggregateGrad_witnessNonstrong_zero_ne :
    consensusProj (aggregateGrad witnessNonstrongGrad (0 : PiLp 2 fun _ : Fin 3 ↦
      EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  intro h0
  rw [consensusProj_eq_zero_iff] at h0
  have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h0 0 1)
  simp [aggregateGrad_apply, witnessNonstrongGrad, nonstrongBias, EuclideanSpace.single] at heq

/-- `witnessNonstrongObj` / `witnessNonstrongGrad` satisfies `IsSmoothStrongConvexFamily 0 1`,
while failing `StrongConvexOn Set.univ μ` for every `μ > 0`. -/
theorem isSmoothStrongConvexFamily_witnessNonstrong :
    IsSmoothStrongConvexFamily 0 1 witnessNonstrongObj witnessNonstrongGrad ∧
      ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ (witnessNonstrongObj 0) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪e₀, x⟫_ℝ = x 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hconv : ∀ i : Fin 3, StrongConvexOn Set.univ 0 (witnessNonstrongObj i) := fun i ↦ by
    rw [strongConvexOn_zero]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change (1 / 2 : ℝ) * ((a • x + b • y) 0 - nonstrongBias i) ^ 2 ≤
      a * ((1 / 2 : ℝ) * (x 0 - nonstrongBias i) ^ 2) +
        b * ((1 / 2 : ℝ) * (y 0 - nonstrongBias i) ^ 2)
    have hlin : (a • x + b • y) 0 - nonstrongBias i =
        a * (x 0 - nonstrongBias i) + b * (y 0 - nonstrongBias i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * x 0 + b * y 0 - nonstrongBias i
          = a * x 0 + b * y 0 - (a + b) * nonstrongBias i := by rw [hab, one_mul]
        _ = a * (x 0 - nonstrongBias i) + b * (y 0 - nonstrongBias i) := by ring
    rw [hlin]
    have hdiff : a * ((1 / 2 : ℝ) * (x 0 - nonstrongBias i) ^ 2) +
          b * ((1 / 2 : ℝ) * (y 0 - nonstrongBias i) ^ 2) -
          (1 / 2 : ℝ) * (a * (x 0 - nonstrongBias i) + b * (y 0 - nonstrongBias i)) ^ 2 =
        (1 / 2 : ℝ) * a * b * (x 0 - y 0) ^ 2 := by
      calc _ = (a + b) * (a * ((1 / 2 : ℝ) * (x 0 - nonstrongBias i) ^ 2) +
            b * ((1 / 2 : ℝ) * (y 0 - nonstrongBias i) ^ 2)) -
            (1 / 2 : ℝ) * (a * (x 0 - nonstrongBias i) + b * (y 0 - nonstrongBias i)) ^ 2 := by
            rw [hab, one_mul]
        _ = (1 / 2 : ℝ) * a * b * (x 0 - y 0) ^ 2 := by ring
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  have hsmooth : ∀ i : Fin 3,
      TauCeti.HasLipschitzGrad 1 (witnessNonstrongObj i) (witnessNonstrongGrad i) := fun i ↦ by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, w⟫_ℝ - nonstrongBias i)
          (innerSL ℝ e₀) x := (innerSL ℝ e₀).hasFDerivAt.sub_const (nonstrongBias i)
      have hd2 := (hd1.pow 2).const_smul (1 / 2 : ℝ)
      have hfn : ((1 / 2 : ℝ) • fun w : EuclideanSpace ℝ (Fin 2) ↦
          (⟪e₀, w⟫_ℝ - nonstrongBias i) ^ 2) = witnessNonstrongObj i := by
        ext w
        simp [witnessNonstrongObj, he₀_inner w]
      rw [hfn] at hd2
      refine hd2.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply, real_inner_smul_left, witnessNonstrongGrad, e₀, he₀_inner]
      ring
    · have hsub : witnessNonstrongGrad i x - witnessNonstrongGrad i y =
          (x 0 - y 0) • e₀ := by
        simp [witnessNonstrongGrad, e₀, ← sub_smul]
      rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, one_mul]
      simpa using PiLp.norm_apply_le (x - y) 0
  refine ⟨⟨le_rfl, zero_lt_one, hconv, hsmooth⟩, fun μ hμ hsc ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [e₁, EuclideanSpace.single]
  have he₁0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have h1 := (hsc.mono (le_refl μ)).2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    (Set.mem_univ e₁) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid0 : ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • e₁) 0 = 0 := by
    simp [he₁0]
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  simp only [witnessNonstrongObj, hmid0, h00, he₁0, smul_eq_mul, zero_sub, norm_neg,
    he₁_norm, one_pow, mul_one] at h1
  linarith

private def strongShift (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![nonstrongBias i, 0]

/-- Strongly convex (`μ = 1`), `3`-smooth, heterogeneous local objective family on
`EuclideanSpace ℝ (Fin 2)`: `(i + 1) / 2 * ‖x‖ ^ 2 - ⟪strongShift i, x⟫`. -/
def witnessStrongObj (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((i.val : ℝ) + 1) / 2 * ‖x‖ ^ 2 - ⟪strongShift i, x⟫_ℝ

/-- Gradient map of `witnessStrongObj`. -/
def witnessStrongGrad (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((i.val : ℝ) + 1) • x - strongShift i

/-- Global average objective `aggregateObj witnessStrongObj x = ‖x‖ ^ 2`. -/
theorem aggregateObj_witnessStrongObj (x : EuclideanSpace ℝ (Fin 2)) :
    aggregateObj witnessStrongObj x = ‖x‖ ^ 2 := by
  have hsum_shift : ∑ i : Fin 3, strongShift i = 0 := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, strongShift, nonstrongBias]
  have hsum_inner : ∑ i : Fin 3, ⟪strongShift i, x⟫_ℝ = 0 := by
    rw [← sum_inner, hsum_shift, inner_zero_left]
  simp only [aggregateObj_apply, Fintype.card_fin, Nat.cast_ofNat, Finset.sum_sub_distrib,
    hsum_inner, sub_zero, witnessStrongObj, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  ring

/-- `0 : EuclideanSpace ℝ (Fin 2)` minimizes `aggregateObj witnessStrongObj`. -/
theorem isMinOn_aggregateObj_witnessStrongObj :
    IsMinOn (aggregateObj witnessStrongObj) Set.univ 0 := by
  intro x _
  change aggregateObj witnessStrongObj 0 ≤ aggregateObj witnessStrongObj x
  rw [aggregateObj_witnessStrongObj 0, aggregateObj_witnessStrongObj x]
  simp

/-- `witnessStrongObj` / `witnessStrongGrad` satisfies `IsSmoothStrongConvexFamily 1 3`. -/
theorem isSmoothStrongConvexFamily_witnessStrong :
    IsSmoothStrongConvexFamily 1 3 witnessStrongObj witnessStrongGrad := by
  refine ⟨zero_le_one, by norm_num, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hk : (0 : ℝ) ≤ (i.val : ℝ) / 2 := by positivity
    have hid_fn : ∀ w : EuclideanSpace ℝ (Fin 2),
        witnessStrongObj i w - 1 / 2 * ‖w‖ ^ 2 =
          (i.val : ℝ) / 2 * ‖w‖ ^ 2 - ⟪strongShift i, w⟫_ℝ := fun w ↦ by
      dsimp only [witnessStrongObj]; ring
    dsimp only
    simp only [smul_eq_mul]
    rw [hid_fn, hid_fn, hid_fn, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hnorm_id : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab
    have hquad : (i.val : ℝ) / 2 * ‖a • x + b • y‖ ^ 2 ≤
        a * ((i.val : ℝ) / 2 * ‖x‖ ^ 2) + b * ((i.val : ℝ) / 2 * ‖y‖ ^ 2) := by
      have hnn := mul_nonneg hk (mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖))
      have hmul : a * ((i.val : ℝ) / 2 * ‖x‖ ^ 2) + b * ((i.val : ℝ) / 2 * ‖y‖ ^ 2) =
          (i.val : ℝ) / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by ring
      have hmul2 : (i.val : ℝ) / 2 * (‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2) =
          (i.val : ℝ) / 2 * ‖a • x + b • y‖ ^ 2 +
            (i.val : ℝ) / 2 * (a * b * ‖x - y‖ ^ 2) := by ring
      rw [hmul, ← hnorm_id, hmul2]
      linarith [hnn]
    linarith
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_smul
        ((i.val : ℝ) + 1)).sub (innerSL ℝ (strongShift i)).hasFDerivAt
      have hfn : (((i.val : ℝ) + 1) • fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) -
          ⇑(innerSL ℝ (strongShift i)) = witnessStrongObj i := by
        ext w
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, witnessStrongObj]
        ring
      rw [hfn] at hd
      refine hd.congr_fderiv ?_
      ext v
      simp only [sub_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, id_eq, real_inner_smul_left, inner_sub_left, witnessStrongGrad]
    · have hsub : witnessStrongGrad i x - witnessStrongGrad i y =
          ((i.val : ℝ) + 1) • (x - y) := by
        simp only [witnessStrongGrad, smul_sub]
        abel
      have hci : (i.val : ℝ) + 1 ≤ 3 := by
        have : i.val ≤ 2 := Nat.le_of_lt_succ i.isLt
        exact_mod_cast (by omega : i.val + 1 ≤ 3)
      have hci₀ : (0 : ℝ) ≤ (i.val : ℝ) + 1 := by positivity
      rw [hsub, norm_smul, Real.norm_of_nonneg hci₀]
      exact mul_le_mul_of_nonneg_right hci (norm_nonneg _)

end ObjectiveWitnesses

/-! ### 4. Joint Non-Vacuity Instantiations of Main Convergence Theorems -/

section JointWitnesses

/-- Joint non-vacuity instantiation of static convergence Theorems 1 and 2 and Remark 1 on the
non-complete connected graph `pathGraph3` and heterogeneous objectives over
`EuclideanSpace ℝ (Fin 2)`. -/
theorem staticAccGT_joint_witness (K : ℕ) (hK : 1 ≤ K) (i : Fin 3) :
    let W := metropolisWeight pathGraph3
    let σ : ℝ := 2 / 3
    let α_ns : ℝ := (1 - σ) ^ 4 / (537 * 1)
    let α_sc : ℝ := (1 - σ) ^ 3 / (119 * 3)
    let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2) := 0
    let seq_ns := staticAccGTSeq witnessNonstrongGrad W 0 α_ns nesterovTheta x₀
    let θ_sc := Real.sqrt (1 * α_sc) / 2
    let seq_sc := staticAccGTSeq witnessStrongGrad W 1 α_sc (fun _ ↦ θ_sc) x₀
    aggregateObj witnessNonstrongObj (agentAvg (seq_ns (K + 1)).x) -
        aggregateObj witnessNonstrongObj 0 ≤
      1 / ((K : ℝ) + 1) ^ 2 *
        ((2 / α_ns) * ‖agentAvg (seq_ns 0).z - 0‖ ^ 2 +
          (1 - σ) / (2 * 1) * (1 / 3) * ∑ j : Fin 3, ‖(seq_ns 0).s j - agentAvg (seq_ns 0).s‖ ^ 2) ∧
    aggregateObj witnessNonstrongObj ((seq_ns K).x i) - aggregateObj witnessNonstrongObj 0 ≤
      (1 / (K : ℝ) ^ 2) * max (Real.sqrt 3 * (1 - σ) / (1 * α_ns)) (8 * 3) *
        ((2 / α_ns) * ‖agentAvg (seq_ns 0).z - 0‖ ^ 2 +
          (1 - σ) / (2 * 3 * 1) * ‖consensusProj (seq_ns 0).s‖ ^ 2) ∧
    aggregateObj witnessStrongObj (agentAvg (seq_sc (K + 1)).x) -
        aggregateObj witnessStrongObj 0 +
      (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc (K + 1)).z - 0‖ ^ 2 ≤
      (1 - θ_sc) ^ (K + 1) *
        (aggregateObj witnessStrongObj (agentAvg (seq_sc 0).x) - aggregateObj witnessStrongObj 0 +
          (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc 0).z - 0‖ ^ 2 +
          4 * (1 - σ) / (59 * 3 * (1 - θ_sc)) * (1 / 3) *
            ∑ j : Fin 3, ‖(seq_sc 0).s j - agentAvg (seq_sc 0).s‖ ^ 2) := by
  intro W σ α_ns α_sc x₀ seq_ns θ_sc seq_sc
  have hW := isStaticWeightMatrix_metropolisWeight_pathGraph3
  have hf_ns := isSmoothStrongConvexFamily_witnessNonstrong.1
  have hf_sc := isSmoothStrongConvexFamily_witnessStrong
  have h1 := staticAccGT_nonstrong_convergence hf_ns hW isMinOn_aggregateObj_witnessNonstrongObj
    isNesterovStepSeq_nesterovTheta (α := α_ns) (by norm_num [α_ns, σ])
    (by norm_num [α_ns, σ]) x₀ consensusProj_zero K
  have hr1 := staticAccGT_nonstrong_remark1 hf_ns hW isMinOn_aggregateObj_witnessNonstrongObj
    isNesterovStepSeq_nesterovTheta (α := α_ns) (by norm_num [α_ns, σ])
    (by norm_num [α_ns, σ]) x₀ consensusProj_zero hK i
  have h2 := staticAccGT_strong_convergence hf_sc zero_lt_one hW
    isMinOn_aggregateObj_witnessStrongObj (α := α_sc) (by norm_num [α_sc, σ])
    (by norm_num [α_sc, σ]) x₀ consensusProj_zero K
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h1 hr1 h2
  exact ⟨h1.1, hr1, h2.1⟩

/-- Joint non-vacuity instantiation of Chebyshev-accelerated static convergence for both nonstrongly
and strongly convex heterogeneous families on `pathGraph3`. -/
theorem chebyshevStaticAccGT_joint_witness (K : ℕ) :
    let W := metropolisWeight pathGraph3
    let σ := ‖W - Matrix.completeConsensus (Fin 3)‖
    let lam₁ := maxLaplacianEigenvalue W
    let t := chebyshevStepCount σ lam₁
    let W_cheb := chebyshevGossipMatrix W σ lam₁ t
    let α_ns : ℝ := (1 - (65 / 100 : ℝ)) ^ 4 / (537 * 1)
    let α_sc : ℝ := (1 - (65 / 100 : ℝ)) ^ 3 / (119 * 3)
    let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2) := 0
    let seq_ns := staticAccGTSeq witnessNonstrongGrad W_cheb 0 α_ns nesterovTheta x₀
    let θ_sc := Real.sqrt (1 * α_sc) / 2
    let seq_sc := staticAccGTSeq witnessStrongGrad W_cheb 1 α_sc (fun _ ↦ θ_sc) x₀
    let C_sc := aggregateObj witnessStrongObj (agentAvg (seq_sc 0).x) -
      aggregateObj witnessStrongObj 0 +
      (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc 0).z - 0‖ ^ 2 +
      4 * (35 / 100 : ℝ) / (59 * 3 * (1 - θ_sc)) * (1 / 3) *
        ∑ j : Fin 3, ‖(seq_sc 0).s j - agentAvg (seq_sc 0).s‖ ^ 2
    t ≤ Nat.ceil (Real.sqrt (2 / (1 - σ))) ∧
      aggregateObj witnessNonstrongObj (agentAvg (seq_ns (K + 1)).x) -
          aggregateObj witnessNonstrongObj 0 ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α_ns) * ‖agentAvg (seq_ns 0).z - 0‖ ^ 2 +
            (35 / 100 : ℝ) / (2 * 1) * (1 / 3) *
              ∑ j : Fin 3, ‖(seq_ns 0).s j - agentAvg (seq_ns 0).s‖ ^ 2) ∧
      aggregateObj witnessStrongObj (agentAvg (seq_sc (K + 1)).x) -
          aggregateObj witnessStrongObj 0 +
        (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc (K + 1)).z - 0‖ ^ 2 ≤
        (1 - θ_sc) ^ (K + 1) * C_sc := by
  intro W σ lam₁ t W_cheb α_ns α_sc x₀ seq_ns θ_sc seq_sc C_sc
  have hns := chebyshevStaticAccGT_nonstrong_convergence
    isSmoothStrongConvexFamily_witnessNonstrong.1 pathGraph3_connected (by norm_num)
    (metropolisWeight_symm _) (metropolisWeight_mem_doublyStochastic _)
    (isDecentralizedMatrix_metropolisWeight _) isMinOn_aggregateObj_witnessNonstrongObj
    isNesterovStepSeq_nesterovTheta (α := α_ns) (by norm_num [α_ns]) le_rfl x₀
    consensusProj_zero K
  have hsc := chebyshevStaticAccGT_strong_convergence
    isSmoothStrongConvexFamily_witnessStrong zero_lt_one pathGraph3_connected (by norm_num)
    (metropolisWeight_symm _) (metropolisWeight_mem_doublyStochastic _)
    (isDecentralizedMatrix_metropolisWeight _) isMinOn_aggregateObj_witnessStrongObj
    (α := α_sc) (by norm_num [α_sc]) le_rfl x₀ consensusProj_zero K
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hns hsc
  exact ⟨hns.1, hns.2.1, hsc.2.1⟩

/-- Joint non-vacuity instantiation of time-varying convergence Theorems 3 and 4 and nodewise
convergence on the per-step-disconnected `2`-connected graph sequence `tvGraph3`. -/
theorem tvAccGT_joint_witness (T : ℕ) (hT : 1 ≤ T) (i : Fin 3) :
    let W := fun k ↦ metropolisWeight (tvGraph3 k)
    let σγ := Real.sqrt (1 - 4 * (3 : ℝ)⁻¹ / (3 : ℝ) ^ 2)
    let α_ns : ℝ := (1 - σγ) ^ 4 / (21675 * 1 * (2 : ℝ) ^ 4)
    let α_sc : ℝ := (1 - σγ) ^ 3 / (4244 * 3 * (2 : ℝ) ^ 3)
    let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2) := 0
    let seq_ns := tvAccGTSeq witnessNonstrongGrad W W W 0 α_ns nesterovTheta x₀
    let θ_sc := Real.sqrt (1 * α_sc) / 2
    let seq_sc := tvAccGTSeq witnessStrongGrad W W W 1 α_sc (fun _ ↦ θ_sc) x₀
    aggregateObj witnessNonstrongObj (agentAvg (seq_ns (T * 2 + 1)).x) -
        aggregateObj witnessNonstrongObj 0 ≤
      1 / ((T : ℝ) * 2 + 1) ^ 2 *
        ((2 / α_ns) * ‖agentAvg (seq_ns 0).z - 0‖ ^ 2 +
          (1 - σγ) / (5 * 3 * 1 * 2) * tvInitMaxS seq_ns 2) ∧
    aggregateObj witnessNonstrongObj ((seq_ns (T * 2 - 2 + 1)).x i) -
        aggregateObj witnessNonstrongObj 0 ≤
      1 / ((T * 2 - 2 + 1 : ℕ) : ℝ) ^ 2 *
        max (Real.sqrt 3 * (1 - σγ) / (1 * α_ns * 2)) (8 * 3) *
          ((2 / α_ns) * ‖agentAvg (seq_ns 0).z - 0‖ ^ 2 +
            (1 - σγ) / (5 * 3 * 1 * 2) * tvInitMaxS seq_ns 2) ∧
    aggregateObj witnessStrongObj (agentAvg (seq_sc (T * 2 + 1)).x) -
        aggregateObj witnessStrongObj 0 +
      (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc (T * 2 + 1)).z - 0‖ ^ 2 ≤
      (1 - θ_sc) ^ (T * 2 + 1) *
        (aggregateObj witnessStrongObj (agentAvg (seq_sc 0).x) - aggregateObj witnessStrongObj 0 +
          (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc 0).z - 0‖ ^ 2 +
          (1 - σγ) / (49 * 3 * 3 * 2 * (1 - θ_sc)) * tvWindowMaxS seq_sc 2 2 +
          1459 * 3 * (2 : ℝ) ^ 3 / (3 * (1 - θ_sc) * (1 - σγ) ^ 3) *
            tvWindowMaxZ seq_sc (fun _ ↦ θ_sc) 2 2 +
          (66 / 10 : ℝ) * 3 * 2 / (3 * (1 - θ_sc) * (1 - σγ)) * tvWindowMaxX seq_sc 2 2) := by
  intro W σγ α_ns α_sc x₀ seq_ns θ_sc seq_sc
  have hW_seq : IsTimeVaryingWeightSeq tvGraph3 W 2 σγ := by
    simpa [W, σγ] using isTimeVaryingWeightSeq_metropolisWeight_of_isGammaConnected
      tvGraph3_isGammaConnected
  have hW : IsTimeVaryingWeightTriple tvGraph3 tvGraph3 tvGraph3 W W W 2 σγ :=
    ⟨hW_seq, hW_seq, hW_seq⟩
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hW_seq.sigma_lt_one
  have hα_ns : 0 < α_ns := by dsimp only [α_ns]; positivity
  have hα_sc : 0 < α_sc := by dsimp only [α_sc]; positivity
  have hf_ns := isSmoothStrongConvexFamily_witnessNonstrong.1
  have hf_sc := isSmoothStrongConvexFamily_witnessStrong
  have h3 := tvAccGT_nonstrong_convergence hf_ns hW isMinOn_aggregateObj_witnessNonstrongObj
    isNesterovStepSeq_nesterovTheta (α := α_ns) hα_ns le_rfl x₀ consensusProj_zero T
  have hnw := tvAccGT_nonstrong_nodewise_convergence hf_ns hW
    isMinOn_aggregateObj_witnessNonstrongObj isNesterovStepSeq_nesterovTheta (α := α_ns)
    hα_ns le_rfl x₀ consensusProj_zero hT i
  have h4 := tvAccGT_strong_convergence hf_sc zero_lt_one hW isMinOn_aggregateObj_witnessStrongObj
    (α := α_sc) hα_sc le_rfl x₀ consensusProj_zero T
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h3 hnw h4
  exact ⟨h3.1, hnw, h4.1⟩

/-- Joint non-vacuity instantiation of Section 3.2 multiple-consensus outer convergence on
`tvGraph3` for both nonstrongly and strongly convex heterogeneous families. -/
theorem mcTimeVaryingAccGT_joint_witness (K : ℕ) :
    let W := fun k ↦ metropolisWeight (tvGraph3 k)
    let σγ := Real.sqrt (1 - 4 * (3 : ℝ)⁻¹ / (3 : ℝ) ^ 2)
    let ζ := mcRepairedRounds 2 σγ
    let V := mcVirtualWeight W ζ
    let α_ns : ℝ := (1 - Real.exp (-1)) ^ 4 / (21675 * 1)
    let α_sc : ℝ := (1 - Real.exp (-1)) ^ 3 / (4244 * 3)
    let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2) := 0
    let seq_ns := tvAccGTSeq witnessNonstrongGrad V V V 0 α_ns nesterovTheta x₀
    let θ_sc := Real.sqrt (1 * α_sc) / 2
    let seq_sc := tvAccGTSeq witnessStrongGrad V V V 1 α_sc (fun _ ↦ θ_sc) x₀
    let C_sc := aggregateObj witnessStrongObj (agentAvg (seq_sc 0).x) -
      aggregateObj witnessStrongObj 0 +
      (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc 0).z - 0‖ ^ 2 +
      (1 - Real.exp (-1)) / (49 * 3 * 3 * (1 - θ_sc)) * tvWindowMaxS seq_sc 1 1 +
      1459 * 3 / (3 * (1 - θ_sc) * (1 - Real.exp (-1)) ^ 3) *
        tvWindowMaxZ seq_sc (fun _ ↦ θ_sc) 1 1 +
      (66 / 10 : ℝ) * 3 / (3 * (1 - θ_sc) * (1 - Real.exp (-1))) * tvWindowMaxX seq_sc 1 1
    1 ≤ ζ ∧ (ζ : ℝ) ≤ 2 * (2 : ℝ) / (1 - σγ) ∧
      aggregateObj witnessNonstrongObj (agentAvg (seq_ns (K + 1)).x) -
          aggregateObj witnessNonstrongObj 0 ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α_ns) * ‖agentAvg (seq_ns 0).z - 0‖ ^ 2 +
            (1 - Real.exp (-1)) / (5 * 3 * 1) * tvInitMaxS seq_ns 1) ∧
      aggregateObj witnessStrongObj (agentAvg (seq_sc (K + 1)).x) -
          aggregateObj witnessStrongObj 0 +
        (θ_sc ^ 2 / (2 * α_sc) + 1 * θ_sc / 2) * ‖agentAvg (seq_sc (K + 1)).z - 0‖ ^ 2 ≤
        (1 - θ_sc) ^ (K + 1) * C_sc := by
  intro W σγ ζ V α_ns α_sc x₀ seq_ns θ_sc seq_sc C_sc
  have hW_seq : IsTimeVaryingWeightSeq tvGraph3 W 2 σγ := by
    simpa [W, σγ] using isTimeVaryingWeightSeq_metropolisWeight_of_isGammaConnected
      tvGraph3_isGammaConnected
  have hW : IsTimeVaryingWeightTriple tvGraph3 tvGraph3 tvGraph3 W W W 2 σγ :=
    ⟨hW_seq, hW_seq, hW_seq⟩
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hα_ns : 0 < α_ns := by dsimp only [α_ns]; positivity
  have hα_sc : 0 < α_sc := by dsimp only [α_sc]; positivity
  have hns := mcTimeVaryingAccGT_nonstrong_convergence
    isSmoothStrongConvexFamily_witnessNonstrong.1 hW isMinOn_aggregateObj_witnessNonstrongObj
    isNesterovStepSeq_nesterovTheta (α := α_ns) hα_ns le_rfl x₀ consensusProj_zero K
  have hsc := mcTimeVaryingAccGT_strong_convergence
    isSmoothStrongConvexFamily_witnessStrong zero_lt_one hW isMinOn_aggregateObj_witnessStrongObj
    (α := α_sc) hα_sc le_rfl x₀ consensusProj_zero K
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hns hsc
  exact ⟨hns.1, hns.2.1, hns.2.2.2.1, hsc.2.2.2.1⟩

end JointWitnesses

end Papers.arxiv_2104_02596

end
