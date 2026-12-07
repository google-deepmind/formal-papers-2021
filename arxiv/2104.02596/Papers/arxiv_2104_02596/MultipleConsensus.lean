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

public import Papers.arxiv_2104_02596.TimeVaryingConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiple Consensus Subroutine and Improved Time-Varying Complexities

Multiple consensus inner subroutine, virtual weight matrices `mcVirtualWeight`, multi-block
spectral consensus contraction, repaired window count `mcRepairedRounds γ σγ`, Section 3.2
counterexample (`erratum_mc_window_counterexample`), and topology-independent outer convergence
rates (`mcTimeVaryingAccGT_nonstrong_convergence`, `mcTimeVaryingAccGT_strong_convergence`),
formalized in Lean under standard Lean axioms.

## Main declarations

* **Subroutine and virtual weight matrices**: `Papers.arxiv_2104_02596.mcSubroutineSeq`,
  `Papers.arxiv_2104_02596.mcSubroutineSeq_eq_kronIdMap_transitionProd`,
  `Papers.arxiv_2104_02596.mcSubroutineSeq_agentAvg_eq`,
  `Papers.arxiv_2104_02596.mcVirtualWeight`,
  `Papers.arxiv_2104_02596.mcVirtualWeight_eq_tvWindowProd`,
  `Papers.arxiv_2104_02596.mcVirtualWeight_mem_doublyStochastic`,
  `Papers.arxiv_2104_02596.mcSubroutineSeq_block_eq_mcVirtualWeight`.
* **Multi-block contraction and repaired round count**:
  `Papers.arxiv_2104_02596.l2OpNorm_transitionProd_mul_gamma_sub_completeConsensus_le`,
  `Papers.arxiv_2104_02596.l2OpNorm_transitionProd_sub_completeConsensus_le_of_mul_le`,
  `Papers.arxiv_2104_02596.pow_le_exp_neg_one_of_one_div_le`,
  `Papers.arxiv_2104_02596.mcRepairedRounds`,
  `Papers.arxiv_2104_02596.one_le_mcRepairedRounds`,
  `Papers.arxiv_2104_02596.mcRepairedRounds_le`,
  `Papers.arxiv_2104_02596.l2OpNorm_mcVirtualWeight_sub_completeConsensus_le`,
  `Papers.arxiv_2104_02596.norm_consensusProj_mcSubroutineSeq_le`,
  `Papers.arxiv_2104_02596.isTimeVaryingConsensusSeq_mcVirtualWeight`,
  `Papers.arxiv_2104_02596.isTimeVaryingConsensusTriple_mcVirtualWeight`.
* **Section 3.2 counterexample**:
  `Papers.arxiv_2104_02596.erratumMcGraph`,
  `Papers.arxiv_2104_02596.erratumMcW`,
  `Papers.arxiv_2104_02596.erratum_mc_window_counterexample`.
* **Section 3.2 outer convergence corollaries**:
  `mcTimeVaryingAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.mcTimeVaryingAccGT_nonstrong_convergence`,
  `Papers.arxiv_2104_02596.mcTimeVaryingAccGT_strong_convergence_of_isTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.mcTimeVaryingAccGT_strong_convergence`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Section 3.2:

* Section 3.2, lines 494–505: `mcSubroutineSeq`, `mcVirtualWeight`,
  `l2OpNorm_transitionProd_mul_gamma_sub_completeConsensus_le`, `mcRepairedRounds`,
  `l2OpNorm_mcVirtualWeight_sub_completeConsensus_le`, `isTimeVaryingConsensusSeq_mcVirtualWeight`,
  `mcTimeVaryingAccGT_nonstrong_convergence`, `mcTimeVaryingAccGT_strong_convergence`.

## Formalization Notes

* Section 3.2, lines 500–503 (`arXiv:2104.02596v5`): The paper sets `ζ = ⌈γ / (1 - σ_γ)⌉` and
  claims `‖Π W_r^{k,ζ} x‖ ≤ σ_γ ^ (1 / (1 - σ_γ)) ‖Π x‖ ≤ (1 / e) ‖Π x‖`. However,
  equation (11) yields contraction `σ_γ` only per complete `γ`-step block, so `ζ` steps contain
  only `⌊ζ / γ⌋` disjoint `γ`-blocks, which can be strictly smaller than `1 / (1 - σ_γ)`.
  Counterexample `erratum_mc_window_counterexample`: on `Fin 2` with `γ = 3` and `σ_3 = 2 / 5`,
  the paper's choice `ζ = ⌈3 / (1 - 2 / 5)⌉ = 5` has only `⌊5 / 3⌋ = 1` complete `3`-block and
  contraction factor `2 / 5 > exp (-1)`. Repair: taking `ζ = γ * ⌈1 / (1 - σ_γ)⌉`
  (`mcRepairedRounds`) guarantees `⌈1 / (1 - σ_γ)⌉` disjoint `γ`-blocks and `≤ exp (-1)`
  contraction with `ζ ≤ 2 * γ / (1 - σ_γ) = O(γ / (1 - σ_γ))` inner communications per outer
  step.
-/

public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Multiple Consensus Inner Subroutine and Virtual Weight Matrices -/

section SubroutineAndVirtualWeights

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner multiple-consensus subroutine `u^{t+1} = (W (t₀ + t) ⊗ I) u^t` starting at time `t₀`
from `u₀`. -/
@[expose] def mcSubroutineSeq (W : ℕ → Matrix ι ι ℝ) (t₀ : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) :
    ℕ → PiLp 2 fun _ : ι ↦ E
  | 0 => u₀
  | t + 1 => Matrix.kronIdMap (W (t₀ + t)) (mcSubroutineSeq W t₀ u₀ t)

theorem mcSubroutineSeq_def (W : ℕ → Matrix ι ι ℝ) (t₀ : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) :
    mcSubroutineSeq W t₀ u₀ =
      Nat.rec u₀ fun t cur ↦ Matrix.kronIdMap (W (t₀ + t)) cur := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [mcSubroutineSeq, ih]

@[simp, grind =]
theorem mcSubroutineSeq_zero (W : ℕ → Matrix ι ι ℝ) (t₀ : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) :
    mcSubroutineSeq W t₀ u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem mcSubroutineSeq_succ (W : ℕ → Matrix ι ι ℝ) (t₀ : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E)
    (t : ℕ) :
    mcSubroutineSeq W t₀ u₀ (t + 1) =
      Matrix.kronIdMap (W (t₀ + t)) (mcSubroutineSeq W t₀ u₀ t) := rfl

/-- Closed-form expression for `mcSubroutineSeq W t₀ u₀ t` via `Matrix.transitionProd`. -/
theorem mcSubroutineSeq_eq_kronIdMap_transitionProd [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (t₀ : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    mcSubroutineSeq W t₀ u₀ t = Matrix.kronIdMap (Matrix.transitionProd W t₀ t) u₀ := by
  induction t with
  | zero => simp [Matrix.kronIdMap_id]
  | succ t ih =>
    rw [mcSubroutineSeq_succ, ih, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      Matrix.transitionProd_succ]

/-- When all mixing matrices are doubly stochastic, `mcSubroutineSeq` preserves `agentAvg u₀`. -/
theorem mcSubroutineSeq_agentAvg_eq [DecidableEq ι] {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (t₀ : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    agentAvg (mcSubroutineSeq W t₀ u₀ t) = agentAvg u₀ := by
  rw [mcSubroutineSeq_eq_kronIdMap_transitionProd]
  exact agentAvg_kronIdMap_of_mem_doublyStochastic
    (Matrix.transitionProd_mem_doublyStochastic hW t₀ t) u₀

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Virtual `ζ`-step weight matrix `mcVirtualWeight W ζ k = W^{k,ζ} = transitionProd W (k * ζ) ζ`
for outer iteration `k`. -/
@[expose] def mcVirtualWeight [DecidableEq ι] (W : ℕ → Matrix ι ι ℝ) (ζ k : ℕ) : Matrix ι ι ℝ :=
  Matrix.transitionProd W (k * ζ) ζ

theorem mcVirtualWeight_def [DecidableEq ι] (W : ℕ → Matrix ι ι ℝ) (ζ k : ℕ) :
    mcVirtualWeight W ζ k = Matrix.transitionProd W (k * ζ) ζ := rfl

@[simp, grind =]
theorem mcVirtualWeight_apply [DecidableEq ι] (W : ℕ → Matrix ι ι ℝ) (ζ k : ℕ) :
    mcVirtualWeight W ζ k = Matrix.transitionProd W (k * ζ) ζ := rfl

/-- When `1 ≤ ζ`, `mcVirtualWeight W ζ k` coincides with the backward window product
`tvWindowProd W ((k + 1) * ζ - 1) ζ`. -/
theorem mcVirtualWeight_eq_tvWindowProd [DecidableEq ι] (W : ℕ → Matrix ι ι ℝ) {ζ : ℕ}
    (hζ : 1 ≤ ζ) (k : ℕ) :
    mcVirtualWeight W ζ k = tvWindowProd W ((k + 1) * ζ - 1) ζ := by
  have hle : ζ ≤ (k + 1) * ζ - 1 + 1 := by
    have hmul : ζ ≤ (k + 1) * ζ := Nat.le_mul_of_pos_left ζ (Nat.succ_pos k)
    have hk : 1 ≤ (k + 1) * ζ := le_trans hζ hmul
    omega
  rw [tvWindowProd_eq_transitionProd W hle]
  have hid : (k + 1) * ζ - 1 + 1 - ζ = k * ζ := by
    have hk : 1 ≤ (k + 1) * ζ := le_trans hζ (Nat.le_mul_of_pos_left ζ (Nat.succ_pos k))
    rw [Nat.sub_add_cancel hk, Nat.succ_mul, Nat.add_sub_cancel]
  rw [hid, mcVirtualWeight_def]

/-- `mcVirtualWeight W ζ k` is doubly stochastic whenever every `W t` is doubly stochastic. -/
theorem mcVirtualWeight_mem_doublyStochastic [DecidableEq ι] {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ t, W t ∈ doublyStochastic ℝ ι) (ζ k : ℕ) :
    mcVirtualWeight W ζ k ∈ doublyStochastic ℝ ι :=
  Matrix.transitionProd_mem_doublyStochastic hW (k * ζ) ζ

/-- Executing `ζ` inner rounds of `mcSubroutineSeq` starting at `k * ζ` equals applying
`kronIdMap (mcVirtualWeight W ζ k)`. -/
theorem mcSubroutineSeq_block_eq_mcVirtualWeight [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (ζ k : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) :
    mcSubroutineSeq W (k * ζ) u₀ ζ = Matrix.kronIdMap (mcVirtualWeight W ζ k) u₀ :=
  mcSubroutineSeq_eq_kronIdMap_transitionProd W (k * ζ) u₀ ζ

end SubroutineAndVirtualWeights

/-! ### 2. Multi-Block Spectral Contraction and Repaired Window Count -/

section MultiBlockContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sub_completeConsensus_mul {A B : Matrix ι ι ℝ}
    (hA : A ∈ doublyStochastic ℝ ι) (hB : B ∈ doublyStochastic ℝ ι) :
    (A - Matrix.completeConsensus ι) * (B - Matrix.completeConsensus ι) =
      A * B - Matrix.completeConsensus ι := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.completeConsensus_mul_of_mem_doublyStochastic hB,
    Matrix.mul_completeConsensus_of_mem_doublyStochastic hA, Matrix.completeConsensus_mul_self]
  abel

/-- Over `p` consecutive `γ`-blocks, `‖transitionProd W s (p * γ) - completeConsensus ι‖ ≤ σγ ^ p`
under `IsTimeVaryingConsensusSeq W γ σγ`. -/
theorem l2OpNorm_transitionProd_mul_gamma_sub_completeConsensus_le
    {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusSeq W γ σγ) (s p : ℕ) :
    ‖Matrix.transitionProd W s (p * γ) - Matrix.completeConsensus ι‖ ≤ σγ ^ p := by
  have hγ : 1 ≤ γ := hW.one_le
  induction p with
  | zero =>
    simpa using l2OpNorm_sub_completeConsensus_le_one (one_mem (doublyStochastic ℝ ι))
  | succ p ih =>
    have hsplit : Matrix.transitionProd W s ((p + 1) * γ) =
        Matrix.transitionProd W (s + p * γ) γ * Matrix.transitionProd W s (p * γ) := by
      rw [Nat.succ_mul, add_comm (p * γ) γ, Matrix.transitionProd_add]
    have hA : Matrix.transitionProd W (s + p * γ) γ ∈ doublyStochastic ℝ ι :=
      Matrix.transitionProd_mem_doublyStochastic hW.mem_doublyStochastic (s + p * γ) γ
    have hB : Matrix.transitionProd W s (p * γ) ∈ doublyStochastic ℝ ι :=
      Matrix.transitionProd_mem_doublyStochastic hW.mem_doublyStochastic s (p * γ)
    have hblock : ‖Matrix.transitionProd W (s + p * γ) γ - Matrix.completeConsensus ι‖ ≤ σγ := by
      have htv : Matrix.transitionProd W (s + p * γ) γ = tvWindowProd W (s + p * γ + γ - 1) γ := by
        rw [tvWindowProd_eq_transitionProd W (by omega)]
        congr 1
        omega
      rw [htv]
      exact hW.norm_sub_le (s + p * γ + γ - 1) (by omega)
    rw [hsplit, ← sub_completeConsensus_mul hA hB]
    calc ‖(Matrix.transitionProd W (s + p * γ) γ - Matrix.completeConsensus ι) *
            (Matrix.transitionProd W s (p * γ) - Matrix.completeConsensus ι)‖
        ≤ ‖Matrix.transitionProd W (s + p * γ) γ - Matrix.completeConsensus ι‖ *
            ‖Matrix.transitionProd W s (p * γ) - Matrix.completeConsensus ι‖ :=
          norm_mul_le _ _
      _ ≤ σγ * σγ ^ p := mul_le_mul hblock ih (norm_nonneg _) hW.nonneg_sigma
      _ = σγ ^ (p + 1) := (pow_succ' σγ p).symm

/-- For any transition length `d ≥ p * γ`,
`‖transitionProd W s d - completeConsensus ι‖ ≤ σγ ^ p`. -/
theorem l2OpNorm_transitionProd_sub_completeConsensus_le_of_mul_le
    {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusSeq W γ σγ) (s : ℕ) {p d : ℕ} (hpd : p * γ ≤ d) :
    ‖Matrix.transitionProd W s d - Matrix.completeConsensus ι‖ ≤ σγ ^ p := by
  have hsplit : Matrix.transitionProd W s d =
      Matrix.transitionProd W (s + p * γ) (d - p * γ) * Matrix.transitionProd W s (p * γ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd]
    exact Matrix.transitionProd_add W s (d - p * γ) (p * γ)
  have hA : Matrix.transitionProd W (s + p * γ) (d - p * γ) ∈ doublyStochastic ℝ ι :=
    Matrix.transitionProd_mem_doublyStochastic hW.mem_doublyStochastic (s + p * γ) (d - p * γ)
  have hB : Matrix.transitionProd W s (p * γ) ∈ doublyStochastic ℝ ι :=
    Matrix.transitionProd_mem_doublyStochastic hW.mem_doublyStochastic s (p * γ)
  have hA1 : ‖Matrix.transitionProd W (s + p * γ) (d - p * γ) - Matrix.completeConsensus ι‖ ≤ 1 :=
    l2OpNorm_sub_completeConsensus_le_one hA
  rw [hsplit, ← sub_completeConsensus_mul hA hB]
  calc ‖(Matrix.transitionProd W (s + p * γ) (d - p * γ) - Matrix.completeConsensus ι) *
          (Matrix.transitionProd W s (p * γ) - Matrix.completeConsensus ι)‖
      ≤ ‖Matrix.transitionProd W (s + p * γ) (d - p * γ) - Matrix.completeConsensus ι‖ *
          ‖Matrix.transitionProd W s (p * γ) - Matrix.completeConsensus ι‖ :=
        norm_mul_le _ _
    _ ≤ 1 * σγ ^ p :=
        mul_le_mul hA1 (l2OpNorm_transitionProd_mul_gamma_sub_completeConsensus_le hW s p)
          (norm_nonneg _) zero_le_one
    _ = σγ ^ p := one_mul _

/-- Elementary exponential bound: if `0 ≤ σ < 1` and `1 / (1 - σ) ≤ p`, then `σ ^ p ≤ exp (-1)`. -/
theorem pow_le_exp_neg_one_of_one_div_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {p : ℕ} (hp : 1 / (1 - σ) ≤ (p : ℝ)) :
    σ ^ p ≤ Real.exp (-1) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hσ_exp : σ ≤ Real.exp (-(1 - σ)) := by
    linarith [Real.add_one_le_exp (-(1 - σ))]
  have hpow : σ ^ p ≤ (Real.exp (-(1 - σ))) ^ p := pow_le_pow_left₀ hσ₀ hσ_exp p
  have hexp_mul : (Real.exp (-(1 - σ))) ^ p = Real.exp (-((p : ℝ) * (1 - σ))) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hle_neg1 : -((p : ℝ) * (1 - σ)) ≤ -1 := by
    have hprod : 1 ≤ (p : ℝ) * (1 - σ) := (div_le_iff₀ h1σ).mp hp
    linarith
  exact hpow.trans (hexp_mul ▸ Real.exp_le_exp.mpr hle_neg1)

/-- Repaired inner multiple-consensus round count `ζ = γ * ⌈1 / (1 - σ_γ)⌉`, ensuring
`⌈1 / (1 - σ_γ)⌉` complete `γ`-blocks per outer iteration (versus the paper's `⌈γ / (1 - σ_γ)⌉`
in `arXiv:2104.02596v5`, Section 3.2, lines 500–503). -/
@[expose] def mcRepairedRounds (γ : ℕ) (σγ : ℝ) : ℕ :=
  γ * Nat.ceil (1 / (1 - σγ))

theorem mcRepairedRounds_def (γ : ℕ) (σγ : ℝ) :
    mcRepairedRounds γ σγ = γ * Nat.ceil (1 / (1 - σγ)) := rfl

/-- Positivity of the repaired round count `1 ≤ mcRepairedRounds γ σγ` whenever `1 ≤ γ` and
`σγ < 1`. -/
theorem one_le_mcRepairedRounds {γ : ℕ} (hγ : 1 ≤ γ) {σγ : ℝ} (hσ₁ : σγ < 1) :
    1 ≤ mcRepairedRounds γ σγ := by
  have hceil : 1 ≤ Nat.ceil (1 / (1 - σγ)) :=
    Nat.one_le_ceil_iff.mpr (one_div_pos.mpr (sub_pos.mpr hσ₁))
  exact Nat.mul_pos hγ hceil

/-- Inner communication complexity bound `mcRepairedRounds γ σγ ≤ 2 * γ / (1 - σγ)`
(`O(γ / (1 - σ_γ))` rounds per outer step) whenever `0 ≤ σγ < 1`. -/
theorem mcRepairedRounds_le (γ : ℕ) {σγ : ℝ} (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) :
    (mcRepairedRounds γ σγ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) := by
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have h1_le_div : 1 ≤ 1 / (1 - σγ) := (one_le_div h1σ).mpr (by linarith)
  have hceil_lt : (Nat.ceil (1 / (1 - σγ)) : ℝ) < 1 / (1 - σγ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_le : (Nat.ceil (1 / (1 - σγ)) : ℝ) ≤ 2 / (1 - σγ) := by
    linarith [show (2 : ℝ) / (1 - σγ) = 1 / (1 - σγ) + 1 / (1 - σγ) by ring]
  calc (mcRepairedRounds γ σγ : ℝ)
      = (γ : ℝ) * (Nat.ceil (1 / (1 - σγ)) : ℝ) := by rw [mcRepairedRounds_def, Nat.cast_mul]
    _ ≤ (γ : ℝ) * (2 / (1 - σγ)) := mul_le_mul_of_nonneg_left hceil_le (Nat.cast_nonneg γ)
    _ = 2 * (γ : ℝ) / (1 - σγ) := by ring

/-- With `ζ = mcRepairedRounds γ σγ`, every virtual weight matrix `mcVirtualWeight W ζ k` has
spectral distance at most `exp (-1)` from `completeConsensus ι`. -/
theorem l2OpNorm_mcVirtualWeight_sub_completeConsensus_le
    {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusSeq W γ σγ) (k : ℕ) :
    ‖mcVirtualWeight W (mcRepairedRounds γ σγ) k - Matrix.completeConsensus ι‖ ≤
      Real.exp (-1) := by
  set p := Nat.ceil (1 / (1 - σγ))
  have hnorm : ‖mcVirtualWeight W (mcRepairedRounds γ σγ) k - Matrix.completeConsensus ι‖ ≤
      σγ ^ p := by
    rw [mcVirtualWeight_def, mcRepairedRounds_def, mul_comm γ p]
    exact l2OpNorm_transitionProd_mul_gamma_sub_completeConsensus_le hW (k * (p * γ)) p
  exact hnorm.trans (pow_le_exp_neg_one_of_one_div_le hW.nonneg_sigma hW.sigma_lt_one
    (Nat.le_ceil _))

/-- After `ζ = mcRepairedRounds γ σγ` inner iterations, `mcSubroutineSeq` contracts consensus
disagreement by at least `exp (-1)`. -/
theorem norm_consensusProj_mcSubroutineSeq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusSeq W γ σγ) (k : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) :
    let ζ := mcRepairedRounds γ σγ
    ‖consensusProj (mcSubroutineSeq W (k * ζ) u₀ ζ)‖ ≤
      Real.exp (-1) * ‖consensusProj u₀‖ := by
  intro ζ
  rw [mcSubroutineSeq_block_eq_mcVirtualWeight]
  exact (norm_consensusProj_kronIdMap_le
    (mcVirtualWeight_mem_doublyStochastic hW.mem_doublyStochastic ζ k) u₀).trans
    (mul_le_mul_of_nonneg_right (l2OpNorm_mcVirtualWeight_sub_completeConsensus_le hW k)
      (norm_nonneg _))

/-- The virtual weight matrix sequence `mcVirtualWeight W (mcRepairedRounds γ σγ)` satisfies
`IsTimeVaryingConsensusSeq _ 1 (exp (-1))` (period `1`, topology-independent rate `exp (-1)`). -/
theorem isTimeVaryingConsensusSeq_mcVirtualWeight
    {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusSeq W γ σγ) :
    IsTimeVaryingConsensusSeq (mcVirtualWeight W (mcRepairedRounds γ σγ)) 1 (Real.exp (-1)) := by
  refine ⟨le_rfl, fun k ↦ mcVirtualWeight_mem_doublyStochastic hW.mem_doublyStochastic _ k,
    (Real.exp_pos (-1)).le, Real.exp_lt_one_iff.mpr (by norm_num), fun k _ ↦ ?_⟩
  rw [tvWindowProd_one]
  exact l2OpNorm_mcVirtualWeight_sub_completeConsensus_le hW k

/-- Triple lifting of `isTimeVaryingConsensusSeq_mcVirtualWeight` for `(W₁, W₂, W₃)`. -/
theorem isTimeVaryingConsensusTriple_mcVirtualWeight
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ) :
    let ζ := mcRepairedRounds γ σγ
    IsTimeVaryingConsensusTriple
      (mcVirtualWeight W₁ ζ) (mcVirtualWeight W₂ ζ) (mcVirtualWeight W₃ ζ) 1 (Real.exp (-1)) :=
  ⟨isTimeVaryingConsensusSeq_mcVirtualWeight hW.seq₁,
    isTimeVaryingConsensusSeq_mcVirtualWeight hW.seq₂,
    isTimeVaryingConsensusSeq_mcVirtualWeight hW.seq₃⟩

end MultiBlockContraction

/-! ### 3. Section 3.2 Multiple Consensus Counterexample (`Erratum 2`) -/

section Counterexample

/-- Time-varying 2-vertex graph sequence taking `⊤` when `k % 3 = 2` and `⊥` otherwise. -/
@[expose] def erratumMcGraph (k : ℕ) : SimpleGraph (Fin 2) :=
  if k % 3 = 2 then ⊤ else ⊥

/-- Mixing matrix sequence for `erratumMcGraph`: lazy averaging matrix with entries `7 / 10` on
the diagonal and `3 / 10` off-diagonal when `k % 3 = 2`, and the identity matrix otherwise. -/
@[expose] def erratumMcW (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k % 3 = 2 then Matrix.of fun i j : Fin 2 ↦ if i = j then (7 / 10 : ℝ) else 3 / 10 else 1

private def erratumMcBlockMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (7 / 10 : ℝ) else 3 / 10

private lemma erratumMcW_mod_two {k : ℕ} (hk : k % 3 = 2) :
    erratumMcW k = erratumMcBlockMatrix := by
  simp [erratumMcW, erratumMcBlockMatrix, hk]

private lemma erratumMcW_mod_ne_two {k : ℕ} (hk : k % 3 ≠ 2) : erratumMcW k = 1 := by
  simp [erratumMcW, hk]

private lemma erratumMcW_mem_doublyStochastic (k : ℕ) :
    erratumMcW k ∈ doublyStochastic ℝ (Fin 2) := by
  by_cases hk : k % 3 = 2
  · rw [erratumMcW_mod_two hk, mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [erratumMcBlockMatrix] <;> norm_num
    · fin_cases i <;> simp [erratumMcBlockMatrix, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [erratumMcBlockMatrix, Fin.sum_univ_two] <;> norm_num
  · rw [erratumMcW_mod_ne_two hk]
    exact one_mem _

private lemma erratumMcBlockMatrix_tvWindowProd {k : ℕ} (hk : 2 ≤ k) :
    tvWindowProd erratumMcW k 3 = erratumMcBlockMatrix := by
  rw [tvWindowProd_eq_transitionProd erratumMcW (by omega : 3 ≤ k + 1)]
  set s : ℕ := k + 1 - 3
  have hs_mod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  have hprod : Matrix.transitionProd erratumMcW s 3 =
      erratumMcW (s + 2) * erratumMcW (s + 1) * erratumMcW s := by
    rw [Matrix.transitionProd_succ, Matrix.transitionProd_succ, Matrix.transitionProd_succ,
      Matrix.transitionProd_zero, Matrix.mul_one, Matrix.mul_assoc]
    simp only [add_zero]
  rw [hprod]
  rcases hs_mod with hm | hm | hm
  · rw [erratumMcW_mod_two (by omega), erratumMcW_mod_ne_two (by omega),
      erratumMcW_mod_ne_two (by omega), Matrix.mul_one, Matrix.mul_one]
  · rw [erratumMcW_mod_ne_two (by omega), erratumMcW_mod_two (by omega),
      erratumMcW_mod_ne_two (by omega), Matrix.one_mul, Matrix.mul_one]
  · rw [erratumMcW_mod_ne_two (by omega), erratumMcW_mod_ne_two (by omega),
      erratumMcW_mod_two (by omega), Matrix.one_mul, Matrix.one_mul]

private lemma l2OpNorm_erratumMcBlockMatrix_sub_completeConsensus :
    ‖erratumMcBlockMatrix - Matrix.completeConsensus (Fin 2)‖ = 2 / 5 := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := erratumMcBlockMatrix - Matrix.completeConsensus (Fin 2)
  have hB_entry : ∀ i j : Fin 2, B i j = if i = j then (1 / 5 : ℝ) else -1 / 5 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B, erratumMcBlockMatrix] <;> norm_num
  have hle : ‖B‖ ≤ 2 / 5 := by
    rw [Matrix.cstar_norm_def]
    refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B).opNorm_le_bound (by norm_num) fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg x))
    have hBx : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B x‖ ^ 2 =
        (2 / 25 : ℝ) * (x 0 - x 1) ^ 2 := by
      change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ x.ofLp)‖ ^ 2 = _
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (B *ᵥ x.ofLp) 0 ^ 2 + (B *ᵥ x.ofLp) 1 ^ 2 = _
      have h0 : (B *ᵥ x.ofLp) 0 = (1 / 5 : ℝ) * (x 0 - x 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB_entry]; ring
      have h1 : (B *ᵥ x.ofLp) 1 = -(1 / 5 : ℝ) * (x 0 - x 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB_entry]; ring
      rw [h0, h1]
      ring
    have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hBx, mul_pow, hx]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hge : 2 / 5 ≤ ‖B‖ := by
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [u]
      norm_num
    have hu_pos : 0 < ‖u‖ := by
      have : ‖u‖ ^ 2 ≠ 0 := by rw [hu_sq]; norm_num
      exact norm_pos_iff.mpr fun h0 ↦ this (by simp [h0])
    have hBu : (EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ u.ofLp) = (2 / 5 : ℝ) • u := by
      ext i
      fin_cases i <;>
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB_entry] <;> norm_num
    have hmul := B.l2_opNorm_mulVec u
    rw [hBu, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmul
    exact le_of_mul_le_mul_right hmul hu_pos
  exact le_antisymm hle hge

/-- Counterexample refuting the paper's inner round count `ζ = ⌈γ / (1 - σ_γ)⌉`
(`arXiv:2104.02596v5`, Section 3.2, lines 500–503): on `Fin 2` with `γ = 3` and `σ_3 = 2 / 5`,
the pair `(erratumMcGraph, erratumMcW)` satisfies `IsGammaConnected` and `IsTimeVaryingWeightSeq`,
yet the paper's `ζ = ⌈3 / (1 - 2 / 5)⌉ = 5` contains only `1` complete `3`-block and gives
`‖Π (u^{5})‖ = (2 / 5) * ‖Π x₀‖ > exp (-1) * ‖Π x₀‖`. By contrast, the repaired round count
`mcRepairedRounds 3 (2 / 5) = 6` achieves contraction `4 / 25 ≤ exp (-1)`. -/
theorem erratum_mc_window_counterexample :
    let G := erratumMcGraph
    let W := erratumMcW
    let γ : ℕ := 3
    let σγ : ℝ := 2 / 5
    let ζ_paper := Nat.ceil ((γ : ℝ) / (1 - σγ))
    let ζ_rep := mcRepairedRounds γ σγ
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 2 ![1, -1]
    IsGammaConnected G γ ∧
      IsTimeVaryingWeightSeq G W γ σγ ∧
      ζ_paper = 5 ∧
      mcSubroutineSeq W 0 x₀ ζ_paper = Matrix.kronIdMap (mcVirtualWeight W ζ_paper 0) x₀ ∧
      tvWindowProd W 4 ζ_paper = mcVirtualWeight W ζ_paper 0 ∧
      0 < ‖consensusProj x₀‖ ∧
      ‖consensusProj (mcSubroutineSeq W 0 x₀ ζ_paper)‖ = (2 / 5 : ℝ) * ‖consensusProj x₀‖ ∧
      Real.exp (-1) * ‖consensusProj x₀‖ < ‖consensusProj (mcSubroutineSeq W 0 x₀ ζ_paper)‖ ∧
      ζ_rep = 6 ∧
      ‖consensusProj (mcSubroutineSeq W 0 x₀ ζ_rep)‖ ≤ Real.exp (-1) * ‖consensusProj x₀‖ := by
  dsimp only
  set x₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 2 ![1, -1]
  have hG_conn : IsGammaConnected erratumMcGraph 3 := by
    refine ⟨by omega, fun k ↦ ⟨fun i j ↦ ?_⟩⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.iSup_adj]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hk | hk | hk
      · refine ⟨⟨2, by omega⟩, ?_⟩
        have hm : (k + (⟨2, by omega⟩ : Fin 3).val) % 3 = 2 := by dsimp; omega
        simp [erratumMcGraph, hm, hij]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have hm : (k + (⟨1, by omega⟩ : Fin 3).val) % 3 = 2 := by dsimp; omega
        simp [erratumMcGraph, hm, hij]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [erratumMcGraph, hk, hij]
  have hW_seq : IsTimeVaryingWeightSeq erratumMcGraph erratumMcW 3 (2 / 5) := by
    refine ⟨by omega, fun k ↦ ?_, erratumMcW_mem_doublyStochastic, by norm_num, by norm_num,
      fun k hk ↦ ?_⟩
    · rw [isDecentralizedMatrix_iff]
      by_cases hk : k % 3 = 2
      · refine ⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [erratumMcGraph, erratumMcW, hk]
        · fin_cases i <;> fin_cases j <;> simp [erratumMcGraph, hk] at hnot
      · refine ⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [erratumMcGraph, erratumMcW, hk]
        · fin_cases i <;> fin_cases j <;> simp [erratumMcGraph, erratumMcW, hk] at hnot ⊢
    · rw [erratumMcBlockMatrix_tvWindowProd (by omega),
        l2OpNorm_erratumMcBlockMatrix_sub_completeConsensus]
  have hζ5 : Nat.ceil ((3 : ℝ) / (1 - 2 / 5)) = 5 := by
    rw [show (3 : ℝ) / (1 - 2 / 5) = 5 by norm_num]
    exact Nat.ceil_natCast 5
  have hζ6 : mcRepairedRounds 3 (2 / 5) = 6 := by
    rw [mcRepairedRounds_def, show (1 : ℝ) / (1 - 2 / 5) = 5 / 3 by norm_num,
      show Nat.ceil (5 / 3 : ℝ) = 2 from
        (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩]
  have hsub5 : mcSubroutineSeq erratumMcW 0 x₀ 5 =
      Matrix.kronIdMap (mcVirtualWeight erratumMcW 5 0) x₀ :=
    mcSubroutineSeq_block_eq_mcVirtualWeight erratumMcW 5 0 x₀
  have hwin5 : tvWindowProd erratumMcW 4 5 = mcVirtualWeight erratumMcW 5 0 :=
    (mcVirtualWeight_eq_tvWindowProd erratumMcW (by omega : 1 ≤ 5) 0).symm
  have hV5_eq : mcVirtualWeight erratumMcW 5 0 = erratumMcBlockMatrix := by
    rw [mcVirtualWeight_def, zero_mul]
    simp only [Matrix.transitionProd_succ, Matrix.transitionProd_zero, Matrix.mul_one]
    rw [erratumMcW_mod_ne_two (by decide), erratumMcW_mod_ne_two (by decide),
      erratumMcW_mod_two (by decide), erratumMcW_mod_ne_two (by decide),
      erratumMcW_mod_ne_two (by decide), Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul]
  have havg0 : agentAvg x₀ = 0 := by
    norm_num [agentAvg_apply, x₀, Fin.sum_univ_two]
  have hproj0 : consensusProj x₀ = x₀ := by
    ext i
    rw [consensusProj_apply, havg0, sub_zero]
  have hproj0_pos : 0 < ‖consensusProj x₀‖ := by
    rw [hproj0]
    exact norm_pos_iff.mpr fun h0 ↦ by
      have hval := congrArg (fun v : PiLp 2 fun _ : Fin 2 ↦ ℝ ↦ v 0) h0
      simp [x₀] at hval
  have hkron : Matrix.kronIdMap erratumMcBlockMatrix x₀ = (2 / 5 : ℝ) • x₀ := by
    ext i
    fin_cases i <;>
      simp [Matrix.kronIdMap_apply, erratumMcBlockMatrix, x₀, Fin.sum_univ_two] <;> norm_num
  have hnorm5 : ‖consensusProj (mcSubroutineSeq erratumMcW 0 x₀ 5)‖ =
      (2 / 5 : ℝ) * ‖consensusProj x₀‖ := by
    rw [hsub5, hV5_eq, hkron, consensusProj_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hexp_lt : Real.exp (-1) < 2 / 5 := by
    have hgt : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ < (5 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
      _ = 2 / 5 := by norm_num
  have hstrict : Real.exp (-1) * ‖consensusProj x₀‖ <
      ‖consensusProj (mcSubroutineSeq erratumMcW 0 x₀ 5)‖ := by
    rw [hnorm5]
    exact mul_lt_mul_of_pos_right hexp_lt hproj0_pos
  have hrep : ‖consensusProj (mcSubroutineSeq erratumMcW 0 x₀ (mcRepairedRounds 3 (2 / 5)))‖ ≤
      Real.exp (-1) * ‖consensusProj x₀‖ := by
    simpa [zero_mul] using
      norm_consensusProj_mcSubroutineSeq_le hW_seq.isTimeVaryingConsensusSeq 0 x₀
  refine ⟨hG_conn, hW_seq, hζ5, hζ5 ▸ hsub5, hζ5 ▸ hwin5, hproj0_pos, hζ5 ▸ hnorm5, hζ5 ▸ hstrict,
    hζ6, hrep⟩

end Counterexample

/-! ### 4. Improved Outer Iteration Complexities via Multiple Consensus -/

section MultipleConsensusConvergence

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Topology-independent outer `O(1 / (K + 1)^2)` convergence rate for nonstrongly convex
time-varying accelerated gradient tracking with multiple consensus (`Section 3.2`, Theorem 3
with virtual weights `V_r = mcVirtualWeight W_r ζ` and `ζ = mcRepairedRounds γ σγ ≤ 2γ/(1-σγ)`),
under `IsTimeVaryingConsensusTriple`. -/
theorem mcTimeVaryingAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - Real.exp (-1)) ^ 4 / (21675 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let ζ := mcRepairedRounds γ σγ
    let V₁ := mcVirtualWeight W₁ ζ
    let V₂ := mcVirtualWeight W₂ ζ
    let V₃ := mcVirtualWeight W₃ ζ
    let seq := tvAccGTSeq g V₁ V₂ V₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    1 ≤ ζ ∧ (ζ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) ∧
      (K : ℝ) * (ζ : ℝ) ≤ 2 * (K : ℝ) * (γ : ℝ) / (1 - σγ) ∧
      aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - Real.exp (-1)) / (5 * m * L) * tvInitMaxS seq 1) ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤
        9 / (2 * L * ((K : ℝ) + 1) ^ 2) *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - Real.exp (-1)) / (5 * m * L) * tvInitMaxS seq 1) := by
  intro ζ V₁ V₂ V₃ seq m
  have hV := isTimeVaryingConsensusTriple_mcVirtualWeight hW
  have hζ_one : 1 ≤ ζ := one_le_mcRepairedRounds hW.seq₁.one_le hW.seq₁.sigma_lt_one
  have hζ_le : (ζ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) :=
    mcRepairedRounds_le γ hW.seq₁.nonneg_sigma hW.seq₁.sigma_lt_one
  have hKζ_le : (K : ℝ) * (ζ : ℝ) ≤ 2 * (K : ℝ) * (γ : ℝ) / (1 - σγ) :=
    (mul_le_mul_of_nonneg_left hζ_le (Nat.cast_nonneg K)).trans_eq (by ring)
  have hα₁' : α ≤ (1 - Real.exp (-1)) ^ 4 / (21675 * L * ((1 : ℕ) : ℝ) ^ 4) := by
    simpa using hα₁
  have hconv := tvAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple
    hf hV hxStar hθ hα₀ hα₁' x₀ hx₀ K
  simp only [mul_one, Nat.cast_one] at hconv
  exact ⟨hζ_one, hζ_le, hKζ_le, hconv.1, hconv.2⟩

/-- Topology-independent outer `O(1 / (K + 1)^2)` convergence rate for nonstrongly convex
time-varying accelerated gradient tracking with multiple consensus under
`IsTimeVaryingWeightTriple`, achieving `O(√(L / ε))` outer gradient evaluations and
`O((γ / (1 - σ_γ)) √(L / ε))` total communications. -/
theorem mcTimeVaryingAccGT_nonstrong_convergence
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - Real.exp (-1)) ^ 4 / (21675 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let ζ := mcRepairedRounds γ σγ
    let V₁ := mcVirtualWeight W₁ ζ
    let V₂ := mcVirtualWeight W₂ ζ
    let V₃ := mcVirtualWeight W₃ ζ
    let seq := tvAccGTSeq g V₁ V₂ V₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    1 ≤ ζ ∧ (ζ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) ∧
      (K : ℝ) * (ζ : ℝ) ≤ 2 * (K : ℝ) * (γ : ℝ) / (1 - σγ) ∧
      aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - Real.exp (-1)) / (5 * m * L) * tvInitMaxS seq 1) ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤
        9 / (2 * L * ((K : ℝ) + 1) ^ 2) *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - Real.exp (-1)) / (5 * m * L) * tvInitMaxS seq 1) :=
  mcTimeVaryingAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hxStar hθ hα₀ hα₁ x₀ hx₀ K

/-- Topology-independent outer linear convergence rate `(1 - √(μ α) / 2)^(K + 1)` for strongly
convex time-varying accelerated gradient tracking with multiple consensus (`Section 3.2`, Theorem 4
with virtual weights `V_r = mcVirtualWeight W_r ζ` and `ζ = mcRepairedRounds γ σγ ≤ 2γ/(1-σγ)`),
under `IsTimeVaryingConsensusTriple`. -/
theorem mcTimeVaryingAccGT_strong_convergence_of_isTimeVaryingConsensusTriple
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - Real.exp (-1)) ^ 3 / (4244 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let ζ := mcRepairedRounds γ σγ
    let V₁ := mcVirtualWeight W₁ ζ
    let V₂ := mcVirtualWeight W₂ ζ
    let V₃ := mcVirtualWeight W₃ ζ
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := tvAccGTSeq g V₁ V₂ V₃ μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - Real.exp (-1)) / (49 * m * L * (1 - θ)) * tvWindowMaxS seq 1 1 +
      1459 * L / (m * (1 - θ) * (1 - Real.exp (-1)) ^ 3) * tvWindowMaxZ seq (fun _ ↦ θ) 1 1 +
      (66 / 10 : ℝ) * L / (m * (1 - θ) * (1 - Real.exp (-1))) * tvWindowMaxX seq 1 1
    1 ≤ ζ ∧ (ζ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) ∧
      (K : ℝ) * (ζ : ℝ) ≤ 2 * (K : ℝ) * (γ : ℝ) / (1 - σγ) ∧
      aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
        (1 - θ) ^ (K + 1) * C ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤ (1 - θ) ^ (K + 1) * (4 * C / L) := by
  intro ζ V₁ V₂ V₃ θ seq m C
  have hV := isTimeVaryingConsensusTriple_mcVirtualWeight hW
  have hζ_one : 1 ≤ ζ := one_le_mcRepairedRounds hW.seq₁.one_le hW.seq₁.sigma_lt_one
  have hζ_le : (ζ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) :=
    mcRepairedRounds_le γ hW.seq₁.nonneg_sigma hW.seq₁.sigma_lt_one
  have hKζ_le : (K : ℝ) * (ζ : ℝ) ≤ 2 * (K : ℝ) * (γ : ℝ) / (1 - σγ) :=
    (mul_le_mul_of_nonneg_left hζ_le (Nat.cast_nonneg K)).trans_eq (by ring)
  have hα₁' : α ≤ (1 - Real.exp (-1)) ^ 3 / (4244 * L * ((1 : ℕ) : ℝ) ^ 3) := by
    simpa using hα₁
  have hconv := tvAccGT_strong_convergence_of_isTimeVaryingConsensusTriple
    hf hμ hV hxStar hα₀ hα₁' x₀ hx₀ K
  simp only [mul_one, Nat.cast_one, one_pow] at hconv
  exact ⟨hζ_one, hζ_le, hKζ_le, hconv.1, hconv.2⟩

/-- Topology-independent outer linear convergence rate for strongly convex time-varying accelerated
gradient tracking with multiple consensus under `IsTimeVaryingWeightTriple`, achieving
`O(√(L / μ) log(1 / ε))` outer gradient evaluations and
`O((γ / (1 - σ_γ)) √(L / μ) log(1 / ε))` total communications. -/
theorem mcTimeVaryingAccGT_strong_convergence
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - Real.exp (-1)) ^ 3 / (4244 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let ζ := mcRepairedRounds γ σγ
    let V₁ := mcVirtualWeight W₁ ζ
    let V₂ := mcVirtualWeight W₂ ζ
    let V₃ := mcVirtualWeight W₃ ζ
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := tvAccGTSeq g V₁ V₂ V₃ μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - Real.exp (-1)) / (49 * m * L * (1 - θ)) * tvWindowMaxS seq 1 1 +
      1459 * L / (m * (1 - θ) * (1 - Real.exp (-1)) ^ 3) * tvWindowMaxZ seq (fun _ ↦ θ) 1 1 +
      (66 / 10 : ℝ) * L / (m * (1 - θ) * (1 - Real.exp (-1))) * tvWindowMaxX seq 1 1
    1 ≤ ζ ∧ (ζ : ℝ) ≤ 2 * (γ : ℝ) / (1 - σγ) ∧
      (K : ℝ) * (ζ : ℝ) ≤ 2 * (K : ℝ) * (γ : ℝ) / (1 - σγ) ∧
      aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
        (1 - θ) ^ (K + 1) * C ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤ (1 - θ) ^ (K + 1) * (4 * C / L) :=
  mcTimeVaryingAccGT_strong_convergence_of_isTimeVaryingConsensusTriple
    hf hμ hW.isTimeVaryingConsensusTriple hxStar hα₀ hα₁ x₀ hx₀ K

end MultipleConsensusConvergence

end Papers.arxiv_2104_02596

end
