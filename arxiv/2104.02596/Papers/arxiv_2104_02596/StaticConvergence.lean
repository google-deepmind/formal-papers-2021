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

public import Papers.arxiv_2104_02596.Chebyshev
public import Papers.arxiv_2104_02596.StaticConsensus

/-!
# Static Graph Convergence and Chebyshev Acceleration for Accelerated Gradient Tracking

Nonstrongly convex and strongly convex global convergence rates, nodewise objective convergence,
consensus post-processing contraction, and Chebyshev-accelerated communication complexity bounds for
static accelerated gradient tracking, formalized in Lean under standard Lean axioms.

## Main declarations

* **Nonstrongly convex static convergence**:
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_energy_descent`,
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_phi_sum_le`,
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_convergence_of_isConsensusGossipMatrix`,
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_convergence`.
* **Strongly convex static convergence**:
  `Papers.arxiv_2104_02596.staticAccGT_strong_convergence_of_isConsensusGossipMatrix`,
  `Papers.arxiv_2104_02596.staticAccGT_strong_convergence`.
* **Nodewise convergence and consensus post-processing**:
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_nodewise_convergence`,
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_remark1`,
  `Papers.arxiv_2104_02596.staticAccGT_avg_postprocess_contraction`.
* **Chebyshev-accelerated static convergence**:
  `Papers.arxiv_2104_02596.isConsensusGossipMatrix_chebyshevGossipMatrix`,
  `Papers.arxiv_2104_02596.chebyshevStaticAccGT_nonstrong_convergence`,
  `Papers.arxiv_2104_02596.chebyshevStaticAccGT_strong_convergence`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Sections 2.2–2.3 and 4.2:

* Section 2.2, Theorem 1, and Section 4.2, equations–:
  `staticAccGT_nonstrong_energy_descent`, `staticAccGT_nonstrong_phi_sum_le`,
  `staticAccGT_nonstrong_convergence_of_isConsensusGossipMatrix`,
  `staticAccGT_nonstrong_convergence`.
* Section 2.2, Theorem 2:
  `staticAccGT_strong_convergence_of_isConsensusGossipMatrix`,
  `staticAccGT_strong_convergence`.
* Section 2.2, Remark 1, post-processing remark (line 400), and Section 4.2,
  Lemma 8:
  `staticAccGT_nonstrong_nodewise_convergence`, `staticAccGT_nonstrong_remark1`,
  `staticAccGT_avg_postprocess_contraction`.
* Section 2.3 (lines 417–430):
  `isConsensusGossipMatrix_chebyshevGossipMatrix`, `chebyshevStaticAccGT_nonstrong_convergence`,
  `chebyshevStaticAccGT_strong_convergence`.

## Formalization Notes

None in this module (see `Papers/arxiv_2104_02596/Chebyshev.lean` and
`README.md#formalization-notes` for Section 2.3 spectral notation).
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Nonstrongly Convex Static Global Convergence (`Theorem \ref{theorem1}`) -/

private lemma mul_consensusProj_s0_le {E : Type*} [NormedAddCommGroup E]
    {m L σ : ℝ} (hm_pos : 0 < m) (hL : 0 < L) (h1σ : 0 < 1 - σ) (s₀ : E) :
    (4 * (1 - (1 - σ) / 4) * (1 - σ)) / (33 * m * L) * ‖s₀‖ ^ 2 ≤
      (1 - σ) / (8 * m * L) * ‖s₀‖ ^ 2 := by
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hρ : 1 - (1 - σ) / 4 ≤ 1 := by linarith
  have h1 : 4 * (1 - (1 - σ) / 4) ≤ 4 := by linarith
  have hpos : 0 < (1 - σ) * (m * L) := mul_pos h1σ (mul_pos hm_pos hL)
  nlinarith

section NonstrongStaticConvergence

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma alpha_le_of_537 {σ L α : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hL : 0 < L)
    (hα : α ≤ (1 - σ) ^ 4 / (537 * L)) :
    α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / ((1 - σ) ^ 2 / 44))) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hsqrt_le : Real.sqrt (1 + 1 / ((1 - σ) ^ 2 / 44)) ≤ 537 / (80 * (1 - σ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hinv : 1 + 1 / ((1 - σ) ^ 2 / 44) = ((1 - σ) ^ 2 + 44) / (1 - σ) ^ 2 := by
      field_simp [h1σ.ne']
    have hnum : (1 - σ) ^ 2 + 44 ≤ 45 := by nlinarith
    have h1 := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ (1 - σ) ^ 2)
    have h2 : 45 / (1 - σ) ^ 2 ≤ (537 / (80 * (1 - σ))) ^ 2 := by
      rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 - σ)]
    linarith
  have hden : 80 * L * Real.sqrt (1 + 1 / ((1 - σ) ^ 2 / 44)) ≤ 537 * L / (1 - σ) := by
    refine (mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 80 * L)).trans_eq ?_
    field_simp [h1σ.ne']
  have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 - σ) ^ 3)
    (by positivity : 0 < 80 * L * Real.sqrt (1 + 1 / ((1 - σ) ^ 2 / 44))) hden
  have heq : (1 - σ) ^ 4 / (537 * L) = (1 - σ) ^ 3 / (537 * L / (1 - σ)) := by
    field_simp [h1σ.ne', hL.ne']
  linarith

/-- Energy descent inequality for nonstrongly convex static accelerated gradient tracking. -/
theorem staticAccGT_nonstrong_energy_descent
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (xStar : E) (K : ℕ) :
    let τ := (1 - σ) ^ 2 / 44
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar) / θ K ^ 2 +
        (1 / (2 * α)) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 +
        (1 / (5 * m * L)) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r ≤
      (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 := by
  intro τ seq m
  have hL : 0 < L := hf.pos_L
  have hσ₀ : 0 ≤ σ := hW.nonneg_sigma
  have hσ₁ : σ < 1 := hW.sigma_lt_one
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σ ≤ 1 := by linarith
  have h1σ_sq : (1 - σ) ^ 2 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
  have h1σ_four : (1 - σ) ^ 4 ≤ (1 - σ) ^ 2 :=
    pow_le_pow_of_le_one h1σ.le h1σ_le (by norm_num)
  have h1σ_four_one : (1 - σ) ^ 4 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hα' := alpha_le_of_537 hσ₀ hσ₁ hL hα
  have htele := inexactAccGT_nonstrong_telescope_static hW hα₀ hf hθ x₀ xStar K
  dsimp only at htele
  change (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar) / θ K ^ 2 +
      (1 / (2 * α)) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤ _ at htele
  have hcons := (le_max_left _ _).trans
    (staticAccGT_nonstrong_consensus_sum_tight hf hW hα₀ hα' hθ x₀ hx₀ K)
  have hs0_le := mul_consensusProj_s0_le hm_pos hL h1σ (consensusProj (seq 0).s)
  have hneg_split :
      ∑ r ∈ Finset.range K,
          ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
            (1 / θ r ^ 2) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y) ≤
        ∑ k ∈ Finset.range (K + 1),
          ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            thetaPrevInvSq θ k * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hz_le : ∑ r ∈ Finset.range K,
          (1 / (2 * α) - L / 2) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤
        ∑ k ∈ Finset.range (K + 1),
          (1 / (2 * α) - L / 2) * ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 := by
      rw [Finset.sum_range_succ]
      have h1α_ge : L / 2 ≤ 1 / (2 * α) := by
        have h1 : α ≤ 1 / (537 * L) :=
          hα.trans (div_le_div_of_nonneg_right h1σ_four_one (by positivity))
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [(le_div_iff₀ (by positivity)).mp h1]
      linarith [mul_nonneg (sub_nonneg.mpr h1α_ge)
        (sq_nonneg ‖agentAvg (seq (K + 1)).z - agentAvg (seq K).z‖)]
    have hb_le : ∑ r ∈ Finset.range K,
          (1 / θ r ^ 2) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y ≤
        ∑ k ∈ Finset.range (K + 1),
          thetaPrevInvSq θ k * bregmanDiv f g (agentAvg (seq k).x) (seq k).y := by
      rw [Finset.sum_range_succ', thetaPrevInvSq_zero, zero_mul, add_zero]
      refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [thetaPrevInvSq_succ, one_div, inv_pow]
    exact add_le_add hz_le hb_le
  have hphi_comb :
      (8 / (33 * m * L)) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r +
        (1 / (5 * m * L)) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r ≤
      ∑ r ∈ Finset.range K,
        ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
          (1 / θ r ^ 2) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y) := by
    rw [← add_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [accGTPhi_apply]
    have hθr_ne : θ r ≠ 0 := hθ.ne_zero r
    have hb_coeff : (8 / (33 * m * L) + 1 / (5 * m * L)) *
          (2 * m * L * (1 + τ) / θ r ^ 2) ≤ 1 / θ r ^ 2 := by
      have h1τ_le : 1 + τ ≤ 45 / 44 := by dsimp only [τ]; linarith
      have hmul_eq : (8 / (33 * m * L) + 1 / (5 * m * L)) *
            (2 * m * L * (1 + τ) / θ r ^ 2) =
          ((146 / 165) * (1 + τ)) * (1 / θ r ^ 2) := by
        field_simp [hm_pos.ne', hL.ne', hθr_ne]; ring
      rw [hmul_eq]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have hz_coeff : (8 / (33 * m * L) + 1 / (5 * m * L)) *
          (2 * m * L ^ 2 * (1 + 1 / τ)) ≤ 1 / (2 * α) - L / 2 := by
      have h1inv_le : 1 + 1 / τ ≤ 45 / (1 - σ) ^ 2 := by
        have hinv : 1 / τ = 44 / (1 - σ) ^ 2 := by dsimp only [τ]; rw [one_div_div]
        have h1 : (1 : ℝ) ≤ 1 / (1 - σ) ^ 2 := one_le_one_div (by positivity) h1σ_sq
        rw [hinv]
        calc (1 : ℝ) + 44 / (1 - σ) ^ 2
            ≤ 1 / (1 - σ) ^ 2 + 44 / (1 - σ) ^ 2 := by gcongr
          _ = 45 / (1 - σ) ^ 2 := by ring
      have hmul_eq : (8 / (33 * m * L) + 1 / (5 * m * L)) *
            (2 * m * L ^ 2 * (1 + 1 / τ)) = (146 / 165) * L * (1 + 1 / τ) := by
        field_simp [hm_pos.ne', hL.ne']; ring
      have hle1 : (146 / 165) * L * (1 + 1 / τ) ≤ (438 / 11) * L / (1 - σ) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left h1inv_le (by positivity : 0 ≤ (146 / 165) * L)
        have h2 : (146 / 165) * L * (45 / (1 - σ) ^ 2) = (438 / 11) * L / (1 - σ) ^ 2 := by ring
        have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (438 / 11) * L)
          (by positivity : 0 < (1 - σ) ^ 4) h1σ_four
        linarith
      have hle2 : L / 2 ≤ (1 / 2) * L / (1 - σ) ^ 4 := by
        rw [show L / 2 = (1 / 2) * L / 1 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1σ_four_one
      have hsum_div : (438 / 11) * L / (1 - σ) ^ 4 + (1 / 2) * L / (1 - σ) ^ 4 =
          (887 / 22) * L / (1 - σ) ^ 4 := by
        rw [← add_div]; congr 1; ring
      have hle3 : (887 / 22) * L / (1 - σ) ^ 4 ≤ 1 / (2 * α) := by
        have h1 : (537 / 2) * L / (1 - σ) ^ 4 ≤ 1 / (2 * α) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [(le_div_iff₀ (by positivity)).mp hα]
        have h2 := div_le_div_of_nonneg_right
          (by linarith : (887 / 22) * L ≤ (537 / 2) * L) (by positivity : 0 ≤ (1 - σ) ^ 4)
        linarith
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb_coeff
      (bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq (r + 1)).y)
    have h2 := mul_le_mul_of_nonneg_right hz_coeff
      (sq_nonneg ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖)
    rw [mul_add]; linarith
  linarith

/-- Cumulative Lyapunov energy bound for nonstrongly convex static accelerated gradient tracking. -/
theorem staticAccGT_nonstrong_phi_sum_le
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let τ := (1 - σ) ^ 2 / 44
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    (1 / (5 * m * L)) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r ≤
      (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 := by
  intro τ seq m
  have hdesc := staticAccGT_nonstrong_energy_descent hf hW hθ hα₀ hα x₀ hx₀ xStar K
  dsimp only at hdesc
  have hobj_nn : 0 ≤ (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar) /
      θ K ^ 2 := div_nonneg (sub_nonneg.mpr (hxStar (Set.mem_univ _))) (sq_nonneg (θ K))
  have hz_nn : 0 ≤ (1 / (2 * α)) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 := by positivity
  linarith

/-- Global convergence rate of nonstrongly convex static accelerated gradient tracking under
`IsConsensusGossipMatrix`. -/
theorem staticAccGT_nonstrong_convergence_of_isConsensusGossipMatrix
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σ) / (2 * L) * (1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          (5 / (L * α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            9 * (1 - σ) / (4 * L ^ 2) * (1 / m) *
              ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) := by
  intro seq m
  have hL : 0 < L := hf.pos_L
  have h1σ : 0 < 1 - σ := sub_pos.mpr hW.sigma_lt_one
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  set τ := (1 - σ) ^ 2 / 44
  have hτ : 0 < τ := by positivity
  set E₀ := (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
    (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2
  have hE₀_eq : E₀ = (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - σ) / (8 * L) * (1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 := by
    dsimp only [E₀]; rw [norm_consensusProj_sq_eq_sum]; ring
  have hdesc := staticAccGT_nonstrong_energy_descent hf hW hθ hα₀ hα x₀ hx₀ xStar K
  dsimp only at hdesc
  have hphi := staticAccGT_nonstrong_phi_sum_le hf hW hxStar hθ hα₀ hα x₀ hx₀ K
  have hθK_sq : θ K ^ 2 ≤ 4 / ((K : ℝ) + 1) ^ 2 := by
    have h2 := pow_le_pow_left₀ (hθ.nonneg K) (hθ.le_two_div_add_one K) 2
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    exact h2
  have hE₀_nn : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  refine ⟨?_, ?_⟩
  · have hz_nn : 0 ≤ (1 / (2 * α)) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 := by positivity
    have hphi_nn : 0 ≤ (1 / (5 * m * L)) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ accGTPhi_nonneg hf hτ θ seq r)
    have hdiv_le : (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar) / θ K ^ 2 ≤
        E₀ := by dsimp only [E₀]; linarith
    have hobj_le : aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar ≤
        θ K ^ 2 * E₀ := by
      rw [div_le_iff₀ (sq_pos_of_pos (hθ.pos K))] at hdiv_le; linarith
    have hmul := mul_le_mul_of_nonneg_right hθK_sq hE₀_nn
    refine (hobj_le.trans hmul).trans_eq ?_
    rw [hE₀_eq]; ring
  · have hα' := alpha_le_of_537 hW.nonneg_sigma hW.sigma_lt_one hL hα
    have hcons := (le_max_right _ _).trans
      (staticAccGT_nonstrong_consensus_sum_tight hf hW hα₀ hα' hθ x₀ hx₀ K)
    have hterm_le := Finset.single_le_sum (f := fun k ↦
        L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2)
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))
    have hs0_le := mul_consensusProj_s0_le hm_pos hL h1σ (consensusProj (seq 0).s)
    have hphi_le : 8 / (33 * m * L) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r ≤
        (40 / 33) * E₀ := by
      have h1 : 8 / (33 * m * L) = (40 / 33) * (1 / (5 * m * L)) := by ring
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left hphi (by norm_num)
    have hweighted : L / (2 * m * θ K ^ 2) * ‖consensusProj (seq K).x‖ ^ 2 ≤
        (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 + (40 / 33) * E₀ := by
      linarith only [hterm_le, hcons, hs0_le, hphi_le]
    have hS0_eq : (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 =
        (1 - σ) / (8 * L) * (1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 := by
      rw [norm_consensusProj_sq_eq_sum]; ring
    have hbound : (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 + (40 / 33) * E₀ ≤
        (5 / (8 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
          (9 * (1 - σ) / (32 * L)) * (1 / m) *
            ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 := by
      rw [hS0_eq, hE₀_eq]
      have hz_pos : 0 ≤ ‖agentAvg (seq 0).z - xStar‖ ^ 2 := sq_nonneg _
      have hs_pos : 0 ≤ (1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 := by
        positivity
      have h1 : (40 / 33 : ℝ) * (1 / (2 * α)) ≤ 5 / (8 * α) := by
        rw [show (40 / 33 : ℝ) * (1 / (2 * α)) = 20 / (33 * α) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (1 - σ) / (8 * L) + (40 / 33) * ((1 - σ) / (8 * L)) ≤ 9 * (1 - σ) / (32 * L) := by
        rw [show (1 - σ) / (8 * L) + (40 / 33) * ((1 - σ) / (8 * L)) =
            73 * (1 - σ) / (264 * L) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos h1σ hL]
      calc (1 - σ) / (8 * L) * (1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 +
            (40 / 33) * ((1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
              (1 - σ) / (8 * L) * (1 / m) *
                ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2)
          = (40 / 33 * (1 / (2 * α))) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
              ((1 - σ) / (8 * L) + (40 / 33) * ((1 - σ) / (8 * L))) *
                ((1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) := by ring
        _ ≤ (5 / (8 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
              (9 * (1 - σ) / (32 * L)) *
                ((1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right h1 hz_pos)
              (mul_le_mul_of_nonneg_right h2 hs_pos)
        _ = (5 / (8 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
              (9 * (1 - σ) / (32 * L)) * (1 / m) *
                ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 := by ring
    have hx_eq : (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 =
        (2 * θ K ^ 2 / L) * (L / (2 * m * θ K ^ 2) * ‖consensusProj (seq K).x‖ ^ 2) := by
      field_simp [hm_pos.ne', hL.ne', (hθ.pos K).ne']
    have h2θ_le : 2 * θ K ^ 2 / L ≤ 8 / (L * ((K : ℝ) + 1) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθK_sq zero_le_two) hL.le
      refine h1.trans_eq ?_
      field_simp [hL.ne', (by positivity : (K : ℝ) + 1 ≠ 0)]
      ring
    rw [hx_eq]
    refine (mul_le_mul h2θ_le (hweighted.trans hbound) (by positivity) (by positivity)).trans_eq
      ?_
    field_simp [hL.ne', (by positivity : (K : ℝ) + 1 ≠ 0), hα₀.ne', hm_pos.ne']
    ring

/-- Global convergence rate of nonstrongly convex static accelerated gradient tracking under
`IsStaticWeightMatrix`. -/
theorem staticAccGT_nonstrong_convergence
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsStaticWeightMatrix G W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σ) / (2 * L) * (1 / m) * ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          (5 / (L * α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            9 * (1 - σ) / (4 * L ^ 2) * (1 / m) *
              ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) :=
  staticAccGT_nonstrong_convergence_of_isConsensusGossipMatrix
    hf hW.isConsensusGossipMatrix hxStar hθ hα₀ hα x₀ hx₀ K

end NonstrongStaticConvergence

/-! ### 2. Strongly Convex Static Global Convergence -/

section StrongStaticConvergence

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global linear convergence rate of strongly convex static accelerated gradient tracking under
`IsConsensusGossipMatrix`. -/
theorem staticAccGT_strong_convergence_of_isConsensusGossipMatrix
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ) {W : Matrix ι ι ℝ} {σ : ℝ}
    (hW : IsConsensusGossipMatrix W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 3 / (119 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := staticAccGTSeq g W μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      4 * (1 - σ) / (59 * L * (1 - θ)) * (1 / m) *
        ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2
    aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
      (1 - θ) ^ (K + 1) * C ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤ (1 - θ) ^ (K + 1) * (4 * C / L) := by
  intro θ seq m C
  have hL : 0 < L := hf.pos_L
  have hσ₀ : 0 ≤ σ := hW.nonneg_sigma
  have hσ₁ : σ < 1 := hW.sigma_lt_one
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σ ≤ 1 := by linarith
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hE : ¬ Nontrivial E
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hsub : Subsingleton (PiLp 2 fun _ : ι ↦ E) :=
      ⟨fun a b ↦ PiLp.ext fun i ↦ Subsingleton.elim (a i) (b i)⟩
    have hx_eq : agentAvg (seq (K + 1)).x = xStar := Subsingleton.elim _ _
    have hz_eq : agentAvg (seq (K + 1)).z = xStar := Subsingleton.elim _ _
    have hx0_eq : agentAvg (seq 0).x = xStar := Subsingleton.elim _ _
    have hz0_eq : agentAvg (seq 0).z = xStar := Subsingleton.elim _ _
    have hs0_eq : ∀ i : ι, (seq 0).s i = agentAvg (seq 0).s := fun i ↦ Subsingleton.elim _ _
    have hproj_eq : consensusProj (seq K).x = 0 := @Subsingleton.elim _ hsub _ _
    have hf0 : aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar = 0 := by
      rw [hx0_eq, sub_self]
    have hsum0 : ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hs0_eq i, sub_self, norm_zero, sq, mul_zero]
    have hC0 : C = 0 := by
      dsimp only [C]
      rw [hf0, hz0_eq, sub_self, norm_zero, hsum0]
      ring
    refine ⟨?_, ?_⟩
    · rw [hx_eq, hz_eq, hC0]
      simp
    · rw [hproj_eq, hC0]
      simp
  · push Not at hE
    have hμL : μ ≤ L := hf.mu_le_L
    set τ : ℝ := 27 / 32
    have hτ : 0 < τ := by positivity
    have hα' : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ)) := by
      have hsqrt : Real.sqrt (1 + 1 / τ) ≤ 119 / 80 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        dsimp only [τ]; norm_num
      have hden : 80 * L * Real.sqrt (1 + 1 / τ) ≤ 119 * L := by
        calc 80 * L * Real.sqrt (1 + 1 / τ)
            ≤ 80 * L * (119 / 80) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = 119 * L := by ring
      exact hα.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hα_le_L : α ≤ 1 / (119 * L) :=
      hα.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1 - σ)]) (by positivity))
    have hαμ : α * μ ≤ 1 := by
      calc α * μ ≤ (1 / (119 * L)) * L := mul_le_mul hα_le_L hμL hμ.le (by positivity)
        _ = 1 / 119 := by field_simp [hL.ne']
        _ ≤ 1 := by norm_num
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ 1 / 2 := by
      dsimp only [θ]
      linarith [Real.sqrt_le_one.mpr (by linarith [mul_comm μ α] : μ * α ≤ 1)]
    have h1θ_pos : 0 < 1 - θ := by linarith
    have h1θ_ne : 1 - θ ≠ 0 := h1θ_pos.ne'
    have htele := inexactAccGT_strong_telescope_static hW hα₀ hf hμ hαμ x₀ xStar K
    dsimp only at htele
    simp only [mul_comm α μ] at htele
    change (1 / (1 - θ) ^ (K + 1)) *
        (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2) ≤
      aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range (K + 1),
          (L / (2 * m * (1 - θ) ^ (k + 1))) * ‖consensusProj (seq k).y‖ ^ 2 -
        ∑ k ∈ Finset.range (K + 1),
          ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
              ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) at htele
    have hcons := staticAccGT_strong_consensus_sum_le hf hμ hW hτ hα₀ hα' x₀ hx₀ K
    dsimp only at hcons
    have hs0_eq : 4 * (1 - σ) / (27 * m * L * (1 + 1 / τ) * (1 - θ)) *
          ‖consensusProj (seq 0).s‖ ^ 2 =
        4 * (1 - σ) / (59 * L * (1 - θ)) * (1 / m) *
          ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2 := by
      rw [norm_consensusProj_sq_eq_sum]
      dsimp only [τ]
      field_simp [hm_pos.ne', hL.ne', h1θ_ne]
      ring
    have hphi_coeff : 8 * θ ^ 2 / (27 * m * L * (1 + 1 / τ)) = 8 * θ ^ 2 / (59 * m * L) := by
      dsimp only [τ]
      field_simp [hm_pos.ne', hL.ne']
      ring
    rw [hs0_eq, hphi_coeff] at hcons
    set S₀ := 4 * (1 - σ) / (59 * L * (1 - θ)) * (1 / m) *
      ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2
    set SPhi := ∑ r ∈ Finset.range K,
      accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1)
    have hsub_le :
        (16 * θ ^ 2 / (59 * m * L)) * SPhi ≤
          ∑ k ∈ Finset.range (K + 1),
            ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
                ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
              (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
      rw [Finset.sum_add_distrib]
      have hz_le : ∑ r ∈ Finset.range K,
            (1 / (1 - θ) ^ (r + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
              ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤
          ∑ k ∈ Finset.range (K + 1),
            (1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
              ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 := by
        rw [Finset.sum_range_succ]
        have hα_inv : L / 2 ≤ 1 / (2 * α) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [(le_div_iff₀ (by positivity)).mp hα_le_L]
        have hterm_nn : 0 ≤ (1 / (1 - θ) ^ (K + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
            ‖agentAvg (seq (K + 1)).z - agentAvg (seq K).z‖ ^ 2 := by
          have hdiff : 0 ≤ θ ^ 2 / (2 * α) - L * θ ^ 2 / 2 := by
            have : θ ^ 2 / (2 * α) - L * θ ^ 2 / 2 = θ ^ 2 * (1 / (2 * α) - L / 2) := by ring
            rw [this]
            exact mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr hα_inv)
          positivity
        linarith
      have hb_le : ∑ r ∈ Finset.range K,
            (1 / (1 - θ) ^ (r + 1)) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y ≤
          ∑ k ∈ Finset.range (K + 1),
            (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y := by
        rw [Finset.sum_range_succ']
        have hb0_nn : 0 ≤ (1 / (1 - θ) ^ 0) * bregmanDiv f g (agentAvg (seq 0).x) (seq 0).y :=
          mul_nonneg (by positivity) (bregmanDiv_nonneg hf _ _)
        linarith
      have hcomb : (16 * θ ^ 2 / (59 * m * L)) * SPhi ≤
          ∑ r ∈ Finset.range K,
            ((1 / (1 - θ) ^ (r + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
                ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
              (1 / (1 - θ) ^ (r + 1)) *
                bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y) := by
        dsimp only [SPhi]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [accGTPhi_apply]
        have hb_coeff : (16 * θ ^ 2 / (59 * m * L)) *
              (2 * m * L * (1 + τ) / θ ^ 2) / (1 - θ) ^ (r + 1) ≤
            1 / (1 - θ) ^ (r + 1) := by
          refine le_of_eq ?_
          dsimp only [τ]
          field_simp [hm_pos.ne', hL.ne', hθ_pos.ne', h1θ_ne]
          ring
        have hz_coeff : (16 * θ ^ 2 / (59 * m * L)) *
              (2 * m * L ^ 2 * (1 + 1 / τ)) / (1 - θ) ^ (r + 1) ≤
            (1 / (1 - θ) ^ (r + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) := by
          have h1 : (16 * θ ^ 2 / (59 * m * L)) * (2 * m * L ^ 2 * (1 + 1 / τ)) =
              (32 / 27) * L * θ ^ 2 := by
            dsimp only [τ]
            field_simp [hm_pos.ne', hL.ne']
            ring
          have h2 : (32 / 27) * L * θ ^ 2 ≤ θ ^ 2 / (2 * α) - L * θ ^ 2 / 2 := by
            have hle_α : (91 / 54) * L ≤ 1 / (2 * α) := by
              have h119 : (91 / 54) * L ≤ (119 / 2) * L :=
                mul_le_mul_of_nonneg_right (by norm_num) hL.le
              have h2α : (119 / 2) * L ≤ 1 / (2 * α) := by
                rw [le_div_iff₀ (by positivity)]
                linarith [(le_div_iff₀ (by positivity)).mp hα_le_L]
              linarith
            have hmul := mul_le_mul_of_nonneg_right hle_α (sq_nonneg θ)
            linarith [show (91 / 54) * L * θ ^ 2 = (32 / 27) * L * θ ^ 2 + L * θ ^ 2 / 2 by ring,
              show 1 / (2 * α) * θ ^ 2 = θ ^ 2 / (2 * α) by ring]
          rw [h1, div_eq_mul_inv, mul_comm _ ((1 - θ) ^ (r + 1))⁻¹, ← one_div]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have hb_term := mul_le_mul_of_nonneg_right hb_coeff
          (bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq (r + 1)).y)
        have hz_term := mul_le_mul_of_nonneg_right hz_coeff
          (sq_nonneg ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖)
        have hid : (16 * θ ^ 2 / (59 * m * L)) *
              ((2 * m * L * (1 + τ) / θ ^ 2 *
                  bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
                2 * m * L ^ 2 * (1 + 1 / τ) *
                  ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) / (1 - θ) ^ (r + 1)) =
            ((16 * θ ^ 2 / (59 * m * L)) * (2 * m * L * (1 + τ) / θ ^ 2) / (1 - θ) ^ (r + 1)) *
                bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
              ((16 * θ ^ 2 / (59 * m * L)) * (2 * m * L ^ 2 * (1 + 1 / τ)) / (1 - θ) ^ (r + 1)) *
                ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := by ring
        linarith
      rw [Finset.sum_add_distrib] at hcomb
      linarith
    have hLyap :
        (1 / (1 - θ) ^ (K + 1)) *
            (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
              (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2) +
          (8 * θ ^ 2 / (59 * m * L)) * SPhi ≤ C := by
      have hcons1 : ∑ k ∈ Finset.range (K + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).y‖ ^ 2 ≤
          S₀ + (8 * θ ^ 2 / (59 * m * L)) * SPhi :=
        (le_max_left _ _).trans hcons
      have hC_eq : C = aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 + S₀ := rfl
      have h16_eq : (16 * θ ^ 2 / (59 * m * L)) * SPhi =
          2 * ((8 * θ ^ 2 / (59 * m * L)) * SPhi) := by ring
      linarith only [htele, hcons1, hsub_le, h16_eq, hC_eq]
    have hLHS_nn : 0 ≤ (1 / (1 - θ) ^ (K + 1)) *
        (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2) := by
      have hobj_nn : 0 ≤ aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar :=
        sub_nonneg.mpr (hxStar (Set.mem_univ _))
      positivity
    have hSPhi_nn : 0 ≤ (8 * θ ^ 2 / (59 * m * L)) * SPhi := by
      have h1 : 0 ≤ SPhi := Finset.sum_nonneg fun r _ ↦
        div_nonneg (accGTPhi_nonneg hf hτ (fun _ ↦ θ) seq r) (pow_nonneg h1θ_pos.le _)
      positivity
    refine ⟨?_, ?_⟩
    · have h1 : (1 / (1 - θ) ^ (K + 1)) *
          (aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
            (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2) ≤ C := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h1θ_pos.le (K + 1))
      refine h2.trans_eq' ?_
      field_simp [h1θ_ne]
    · have hcons2 : ∑ k ∈ Finset.range (K + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2 ≤
          S₀ + (8 * θ ^ 2 / (59 * m * L)) * SPhi :=
        (le_max_right _ _).trans hcons
      have hterm_le := Finset.single_le_sum (f := fun k ↦
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))
      have hS0_le : S₀ ≤ C := by
        have h0_nn : 0 ≤ aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
            (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 :=
          add_nonneg (sub_nonneg.mpr (hxStar (Set.mem_univ _))) (by positivity)
        dsimp only [C, S₀]
        linarith
      have hPhi_le : (8 * θ ^ 2 / (59 * m * L)) * SPhi ≤ C := by linarith
      have hweighted : L / (2 * m * (1 - θ) ^ (K + 1)) * ‖consensusProj (seq K).x‖ ^ 2 ≤
          2 * C := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hweighted
        (by positivity : 0 ≤ 2 * (1 - θ) ^ (K + 1) / L)
      calc (1 / m) * ‖consensusProj (seq K).x‖ ^ 2
          = (2 * (1 - θ) ^ (K + 1) / L) *
              (L / (2 * m * (1 - θ) ^ (K + 1)) * ‖consensusProj (seq K).x‖ ^ 2) := by
            field_simp [hL.ne', hm_pos.ne', h1θ_ne]
        _ ≤ (2 * (1 - θ) ^ (K + 1) / L) * (2 * C) := hmul
        _ = (1 - θ) ^ (K + 1) * (4 * C / L) := by
            field_simp [hL.ne']; ring

/-- Global linear convergence rate of strongly convex static accelerated gradient tracking under
`IsStaticWeightMatrix`. -/
theorem staticAccGT_strong_convergence
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ) {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ}
    (hW : IsStaticWeightMatrix G W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 3 / (119 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := staticAccGTSeq g W μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      4 * (1 - σ) / (59 * L * (1 - θ)) * (1 / m) *
        ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2
    aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
      (1 - θ) ^ (K + 1) * C ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤ (1 - θ) ^ (K + 1) * (4 * C / L) :=
  staticAccGT_strong_convergence_of_isConsensusGossipMatrix
    hf hμ hW.isConsensusGossipMatrix hxStar hα₀ hα x₀ hx₀ K

end StrongStaticConvergence

/-! ### 3. Nodewise Convergence and Post-Processing Contraction -/

section NodewiseAndPostProcessing

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma norm_add_sq_three_halves (u v : E) :
    ‖u + v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - 2 * ‖v‖)]

/-- Nodewise objective convergence rate for nonstrongly convex static accelerated gradient
tracking at any positive iteration `k ≥ 1` and any agent `i`. -/
theorem staticAccGT_nonstrong_nodewise_convergence
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsStaticWeightMatrix G W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0)
    {k : ℕ} (hk : 1 ≤ k) (i : ι) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f ((seq k).x i) - aggregateObj f xStar ≤
      (4 / (k : ℝ) ^ 2) * max (Real.sqrt m * (1 - σ) / (L * α)) (8 * m) *
        ((1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
          (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2) := by
  intro seq m
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hL : 0 < L := hf.pos_L
  have hσ₀ : 0 ≤ σ := hW.isConsensusGossipMatrix.nonneg_sigma
  have hσ₁ : σ < 1 := hW.isConsensusGossipMatrix.sigma_lt_one
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σ ≤ 1 := by linarith
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  set τ : ℝ := (1 - σ) ^ 2 / 44
  have hτ : 0 < τ := by positivity
  set E₀ : ℝ := (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
    (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2
  have hE₀_nn : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  set M : ℝ := max (Real.sqrt m * (1 - σ) / (L * α)) (8 * m)
  have hM_ge_8m : 8 * m ≤ M := le_max_right _ _
  have hM_ge_A : Real.sqrt m * (1 - σ) / (L * α) ≤ M := le_max_left _ _
  have hθr_pos : 0 < θ r := hθ.pos r
  have hθr_le : θ r ≤ 2 / ((r : ℝ) + 1) := hθ.le_two_div_add_one r
  have hθr_sq : θ r ^ 2 ≤ 4 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ hθr_pos.le hθr_le 2
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hdesc := staticAccGT_nonstrong_energy_descent hf hW.isConsensusGossipMatrix hθ
    hα₀ hα x₀ hx₀ xStar r
  dsimp only at hdesc
  set SPhi : ℝ := (1 / (5 * m * L)) * ∑ j ∈ Finset.range r, accGTPhi f g L τ θ seq j
  have hSPhi_nn : 0 ≤ SPhi := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ accGTPhi_nonneg hf hτ θ seq j)
  by_cases hm1 : Fintype.card ι = 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hm1.le
    have hx_eq : (seq (r + 1)).x i = agentAvg (seq (r + 1)).x := by
      rw [agentAvg_apply, hm1, Nat.cast_one, inv_one, one_smul]
      exact (Finset.sum_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).symm
    have hobj_le : aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar ≤
        θ r ^ 2 * E₀ := by
      have hdiv_le : (aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar) /
          θ r ^ 2 ≤ E₀ := by
        have hz_nn : 0 ≤ (1 / (2 * α)) * ‖agentAvg (seq (r + 1)).z - xStar‖ ^ 2 := by positivity
        dsimp only [E₀, SPhi] at *; linarith only [hdesc, hz_nn, hSPhi_nn]
      exact ((div_le_iff₀ (sq_pos_of_pos hθr_pos)).mp hdiv_le).trans_eq (mul_comm _ _)
    have h1_le_M : (1 : ℝ) ≤ M := by
      have hm_eq : m = 1 := by dsimp only [m]; rw [hm1, Nat.cast_one]
      linarith only [hM_ge_8m, hm_eq]
    calc aggregateObj f ((seq (r + 1)).x i) - aggregateObj f xStar
        = aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar := by rw [hx_eq]
      _ ≤ θ r ^ 2 * E₀ := hobj_le
      _ ≤ (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * E₀ := mul_le_mul_of_nonneg_right hθr_sq hE₀_nn
      _ = (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * 1 * E₀ := by ring
      _ ≤ (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * M * E₀ := by gcongr
  · have hm2 : (2 : ℝ) ≤ m := by
      dsimp only [m]
      exact_mod_cast (by have := Fintype.card_pos (α := ι); omega : 2 ≤ Fintype.card ι)
    have hdesc' := staticAccGT_nonstrong_energy_descent hf hW.isConsensusGossipMatrix hθ
      hα₀ hα x₀ hx₀ xStar (r + 1)
    dsimp only at hdesc'
    set SPhi1 : ℝ := (1 / (5 * m * L)) *
      ∑ j ∈ Finset.range (r + 1), accGTPhi f g L τ θ seq j
    have hSPhi1_nn : 0 ≤ SPhi1 := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ accGTPhi_nonneg hf hτ θ seq j)
    have hSPhi1_le : SPhi1 ≤ E₀ := by
      have hobj_nn : 0 ≤ (aggregateObj f (agentAvg (seq (r + 1 + 1)).x) - aggregateObj f xStar) /
          θ (r + 1) ^ 2 :=
        div_nonneg (sub_nonneg.mpr (hxStar (Set.mem_univ _))) (sq_nonneg _)
      have hz_nn : 0 ≤ (1 / (2 * α)) * ‖agentAvg (seq (r + 1 + 1)).z - xStar‖ ^ 2 := by
        positivity
      dsimp only [E₀, SPhi1] at *; linarith only [hdesc', hobj_nn, hz_nn]
    have hphi_r : accGTPhi f g L τ θ seq r ≤ 5 * m * L * SPhi1 := by
      have hsingle := Finset.single_le_sum
        (fun j (_ : j ∈ Finset.range (r + 1)) ↦ accGTPhi_nonneg hf hτ θ seq j)
        (Finset.mem_range.mpr (Nat.lt_succ_self r))
      dsimp only [SPhi1]
      rw [← mul_assoc, mul_one_div_cancel (by positivity : 5 * m * L ≠ 0), one_mul]
      exact hsingle
    have hz_diff_sq : ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤
        5 * (1 - σ) ^ 2 / (88 * L) * SPhi1 := by
      have h1inv : 44 / (1 - σ) ^ 2 ≤ 1 + 1 / τ := by
        have : 1 / τ = 44 / (1 - σ) ^ 2 := by dsimp only [τ]; rw [one_div_div]
        linarith only [this]
      have hterm1_nn : 0 ≤ 2 * m * L * (1 + τ) / θ r ^ 2 *
          bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y :=
        mul_nonneg (by positivity) (bregmanDiv_nonneg hf _ _)
      have hphi_ge : 2 * m * L ^ 2 * (44 / (1 - σ) ^ 2) *
            ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤
          accGTPhi f g L τ θ seq r := by
        rw [accGTPhi_apply]
        have h1 : 2 * m * L ^ 2 * (44 / (1 - σ) ^ 2) ≤ 2 * m * L ^ 2 * (1 + 1 / τ) :=
          mul_le_mul_of_nonneg_left h1inv (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1
          (sq_nonneg ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖)
        linarith only [h2, hterm1_nn]
      have hmul := mul_le_mul_of_nonneg_left (hphi_ge.trans hphi_r)
        (by positivity : 0 ≤ (1 - σ) ^ 2 / (88 * m * L ^ 2))
      calc ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2
          = ((1 - σ) ^ 2 / (88 * m * L ^ 2)) *
              (2 * m * L ^ 2 * (44 / (1 - σ) ^ 2) *
                ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) := by
              field_simp [hm_pos.ne', hL.ne', h1σ.ne']; ring
        _ ≤ ((1 - σ) ^ 2 / (88 * m * L ^ 2)) * (5 * m * L * SPhi1) := hmul
        _ = 5 * (1 - σ) ^ 2 / (88 * L) * SPhi1 := by
              field_simp [hm_pos.ne', hL.ne']
    have hα' := alpha_le_of_537 hσ₀ hσ₁ hL hα
    have hcons := staticAccGT_nonstrong_consensus_sum_tight hf hW.isConsensusGossipMatrix
      hα₀ hα' hθ x₀ hx₀ (r + 1)
    dsimp only at hcons
    have hcons_rhs : (4 * (1 - (1 - σ) / 4) * (1 - σ)) / (33 * m * L) *
          ‖consensusProj (seq 0).s‖ ^ 2 +
        8 / (33 * m * L) * ∑ j ∈ Finset.range (r + 1), accGTPhi f g L τ θ seq j ≤
        E₀ + (40 / 33) * SPhi1 := by
      have hs0_le := mul_consensusProj_s0_le hm_pos hL h1σ (consensusProj (seq 0).s)
      have hphi_eq : 8 / (33 * m * L) * ∑ j ∈ Finset.range (r + 1), accGTPhi f g L τ θ seq j =
          (40 / 33) * SPhi1 := by
        dsimp only [SPhi1]
        field_simp [hm_pos.ne', hL.ne']
        ring
      have hs0_E₀ : (1 - σ) / (8 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 ≤ E₀ := by
        dsimp only [E₀]
        linarith only [show (0 : ℝ) ≤ (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 by
          positivity]
      linarith only [hs0_le, hphi_eq, hs0_E₀]
    have hy_r_le : (L / (2 * m)) * ‖consensusProj (seq r).y‖ ^ 2 ≤
        θ r ^ 2 * (E₀ + (40 / 33) * SPhi1) := by
      have hsingle := Finset.single_le_sum (f := fun j ↦
          L / (2 * m * θ j ^ 2) * ‖consensusProj (seq j).y‖ ^ 2)
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : r < r + 1 + 1))
      have h1 := (hsingle.trans ((le_max_left _ _).trans hcons)).trans hcons_rhs
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (θ r))
      refine hmul.trans_eq' ?_
      field_simp [hm_pos.ne', hL.ne', hθr_pos.ne']
    have hx_k_le : ‖consensusProj (seq (r + 1)).x‖ ^ 2 ≤
        (2 * m / L) * θ r ^ 2 * (E₀ + (40 / 33) * SPhi1) := by
      have hsingle := Finset.single_le_sum (f := fun j ↦
          L / (2 * m * θ j ^ 2) * ‖consensusProj (seq j).x‖ ^ 2)
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (r + 1)))
      have h1 := (hsingle.trans ((le_max_right _ _).trans hcons)).trans hcons_rhs
      have hθ_succ_sq : θ (r + 1) ^ 2 ≤ θ r ^ 2 :=
        pow_le_pow_left₀ (hθ.nonneg (r + 1)) (hθ.succ_lt r).le 2
      have hmul := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ 2 * m * θ (r + 1) ^ 2 / L)
      have h2 : ‖consensusProj (seq (r + 1)).x‖ ^ 2 ≤
          (2 * m / L) * θ (r + 1) ^ 2 * (E₀ + (40 / 33) * SPhi1) := by
        calc ‖consensusProj (seq (r + 1)).x‖ ^ 2
            = (2 * m * θ (r + 1) ^ 2 / L) *
                (L / (2 * m * θ (r + 1) ^ 2) * ‖consensusProj (seq (r + 1)).x‖ ^ 2) := by
                field_simp [hm_pos.ne', hL.ne', (hθ.pos (r + 1)).ne']
          _ ≤ (2 * m * θ (r + 1) ^ 2 / L) * (E₀ + (40 / 33) * SPhi1) := hmul
          _ = (2 * m / L) * θ (r + 1) ^ 2 * (E₀ + (40 / 33) * SPhi1) := by ring
      have h3 : (2 * m / L) * θ (r + 1) ^ 2 * (E₀ + (40 / 33) * SPhi1) ≤
          (2 * m / L) * θ r ^ 2 * (E₀ + (40 / 33) * SPhi1) := by
        have hpos : 0 ≤ (2 * m / L) * (E₀ + (40 / 33) * SPhi1) := by positivity
        calc (2 * m / L) * θ (r + 1) ^ 2 * (E₀ + (40 / 33) * SPhi1)
            = θ (r + 1) ^ 2 * ((2 * m / L) * (E₀ + (40 / 33) * SPhi1)) := by ring
          _ ≤ θ r ^ 2 * ((2 * m / L) * (E₀ + (40 / 33) * SPhi1)) :=
              mul_le_mul_of_nonneg_right hθ_succ_sq hpos
          _ = (2 * m / L) * θ r ^ 2 * (E₀ + (40 / 33) * SPhi1) := by ring
      exact h2.trans h3
    have hsBar_norm : ‖agentAvg (seq r).s‖ =
        (θ r / α) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ := by
      have hz := agentAvg_tvAccGTSeq_z g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀
        (fun _ ↦ hW.isConsensusGossipMatrix.colSum_one) r
      dsimp only at hz
      dsimp only [seq]
      rw [staticAccGTSeq_def]
      rw [zero_mul, zero_div, add_zero, inv_one, one_smul, zero_smul, zero_add] at hz
      have hs_eq : agentAvg ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W)
          0 α θ x₀) r).s = -(θ r / α) •
          (agentAvg ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀) (r + 1)).z -
            agentAvg ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀) r).z) := by
        rw [hz]
        have hsub : agentAvg ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀) r).z -
            (α / θ r) • agentAvg
              ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀) r).s -
            agentAvg ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀) r).z =
            -((α / θ r) • agentAvg
              ((tvAccGTSeq g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀) r).s) := by
          abel
        rw [hsub, smul_neg, neg_smul, neg_neg, smul_smul,
          div_mul_div_cancel₀ hα₀.ne', div_self hθr_pos.ne', one_smul]
      rw [hs_eq, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr (by positivity)), neg_neg]
    have hcross : ‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖ ≤
        (502 / 1000 : ℝ) * θ r ^ 2 * E₀ * M := by
      have hsq_prod : (‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖) ^ 2 ≤
          ((502 / 1000 : ℝ) * θ r ^ 2 * E₀ * (Real.sqrt m * (1 - σ) / (L * α))) ^ 2 := by
        rw [mul_pow, hsBar_norm, mul_pow]
        have h1 : ((θ r / α) ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) *
              ‖consensusProj (seq (r + 1)).x‖ ^ 2 ≤
            ((θ r / α) ^ 2 * (5 * (1 - σ) ^ 2 / (88 * L) * SPhi1)) *
              ((2 * m / L) * θ r ^ 2 * (E₀ + (40 / 33) * SPhi1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_diff_sq (by positivity)) hx_k_le
            (sq_nonneg _) (by positivity)
        have hS_prod : SPhi1 * (E₀ + (40 / 33) * SPhi1) ≤ (73 / 33) * E₀ ^ 2 := by
          calc SPhi1 * (E₀ + (40 / 33) * SPhi1)
              ≤ E₀ * (E₀ + (40 / 33) * E₀) := by gcongr
            _ = (73 / 33) * E₀ ^ 2 := by ring
        have h2 : ((θ r / α) ^ 2 * (5 * (1 - σ) ^ 2 / (88 * L) * SPhi1)) *
              ((2 * m / L) * θ r ^ 2 * (E₀ + (40 / 33) * SPhi1)) =
            (5 / 44) * (SPhi1 * (E₀ + (40 / 33) * SPhi1)) *
              (θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) := by
          field_simp [hα₀.ne', hL.ne']; ring
        have h3 : (5 / 44) * (SPhi1 * (E₀ + (40 / 33) * SPhi1)) *
              (θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) ≤
            (5 / 44) * ((73 / 33) * E₀ ^ 2) *
              (θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) := by
          gcongr
        have h4 : (5 / 44) * ((73 / 33) * E₀ ^ 2) *
              (θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) ≤
            ((502 / 1000 : ℝ) * θ r ^ 2 * E₀ * (Real.sqrt m * (1 - σ) / (L * α))) ^ 2 := by
          have hpow_rhs : ((502 / 1000 : ℝ) * θ r ^ 2 * E₀ *
                (Real.sqrt m * (1 - σ) / (L * α))) ^ 2 =
              (502 / 1000 : ℝ) ^ 2 *
                (E₀ ^ 2 * θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) := by
            simp only [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
            ring
          rw [hpow_rhs]
          have hnum : (365 / 1452 : ℝ) ≤ (502 / 1000) ^ 2 := by norm_num
          have hpos : 0 ≤ E₀ ^ 2 * θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2) := by positivity
          calc (5 / 44) * ((73 / 33) * E₀ ^ 2) *
                (θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2))
              = (365 / 1452) * (E₀ ^ 2 * θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) := by ring
            _ ≤ (502 / 1000) ^ 2 * (E₀ ^ 2 * θ r ^ 4 * m * (1 - σ) ^ 2 / (L ^ 2 * α ^ 2)) :=
                mul_le_mul_of_nonneg_right hnum hpos
        exact h1.trans (h2 ▸ h3.trans h4)
      have h_abs := abs_le_of_sq_le_sq' hsq_prod (by positivity)
      have hA_M : (502 / 1000 : ℝ) * θ r ^ 2 * E₀ * (Real.sqrt m * (1 - σ) / (L * α)) ≤
          (502 / 1000 : ℝ) * θ r ^ 2 * E₀ * M := by gcongr
      exact h_abs.2.trans hA_M
    have hsmooth : aggregateObj f ((seq (r + 1)).x i) ≤
        aggregateObj f (agentAvg (seq (r + 1)).x) +
          ‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖ +
          (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
          (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) +
          (L / (2 * m)) * ‖consensusProj (seq r).y‖ ^ 2 := by
      have hsm_raw := inexact_smooth_upper hf (seq r).y ((seq (r + 1)).x i)
      dsimp only at hsm_raw
      have hsm : aggregateObj f ((seq (r + 1)).x i) ≤
          inexactLinearization f g (seq r).y (agentAvg (seq r).y) +
            ⟪agentAvg (aggregateGrad g (seq r).y), (seq (r + 1)).x i - agentAvg (seq r).y⟫_ℝ +
            L / 2 * ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 +
            L / (2 * m) * ‖consensusProj (seq r).y‖ ^ 2 := hsm_raw
      have hbreg := inexactLinearization_agentAvg_add_inner_eq_sub_bregmanDiv f g
        (agentAvg (seq (r + 1)).x) (seq r).y
      have hbreg_nn := bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq r).y
      have hs_eq : agentAvg (aggregateGrad g (seq r).y) = agentAvg (seq r).s :=
        (agentAvg_tvAccGTSeq_s g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀
          (fun _ ↦ hW.isConsensusGossipMatrix.colSum_one) r).symm
      rw [hs_eq] at hsm hbreg
      have hinner_split : ⟪agentAvg (seq r).s, (seq (r + 1)).x i - agentAvg (seq r).y⟫_ℝ =
          ⟪agentAvg (seq r).s, agentAvg (seq (r + 1)).x - agentAvg (seq r).y⟫_ℝ +
            ⟪agentAvg (seq r).s, (seq (r + 1)).x i - agentAvg (seq (r + 1)).x⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have hcs_inner : ⟪agentAvg (seq r).s, (seq (r + 1)).x i - agentAvg (seq (r + 1)).x⟫_ℝ ≤
          ‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_sub_agentAvg_le_norm_consensusProj _ i) (norm_nonneg _))
      have hxy_avg : agentAvg (seq (r + 1)).x - agentAvg (seq r).y =
          θ r • (agentAvg (seq (r + 1)).z - agentAvg (seq r).z) := by
        have hx := agentAvg_tvAccGTSeq_x g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀
          (fun _ ↦ hW.isConsensusGossipMatrix.colSum_one) r
        have hy := agentAvg_tvAccGTSeq_y g (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) 0 α θ x₀ r
        dsimp only at hx hy
        dsimp only [seq]
        rw [staticAccGTSeq_def]
        rw [hx, hy]; module
      have hnorm_split : (L / 2) * ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 ≤
          (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
            (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) := by
        have h1 : ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 ≤
            (3 / 2 : ℝ) * ‖(seq (r + 1)).x i - agentAvg (seq (r + 1)).x‖ ^ 2 +
              3 * ‖agentAvg (seq (r + 1)).x - agentAvg (seq r).y‖ ^ 2 := by
          simpa [sub_add_sub_cancel] using norm_add_sq_three_halves
            ((seq (r + 1)).x i - agentAvg (seq (r + 1)).x)
            (agentAvg (seq (r + 1)).x - agentAvg (seq r).y)
        have h2 : ‖(seq (r + 1)).x i - agentAvg (seq (r + 1)).x‖ ^ 2 ≤
            ‖consensusProj (seq (r + 1)).x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_agentAvg_le_norm_consensusProj _ i) 2
        have h3 : ‖agentAvg (seq (r + 1)).x - agentAvg (seq r).y‖ ^ 2 =
            θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := by
          rw [hxy_avg, norm_smul, Real.norm_of_nonneg hθr_pos.le, mul_pow]
        calc (L / 2) * ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2
            ≤ (L / 2) * ((3 / 2 : ℝ) * ‖(seq (r + 1)).x i - agentAvg (seq (r + 1)).x‖ ^ 2 +
                3 * ‖agentAvg (seq (r + 1)).x - agentAvg (seq r).y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (L / 2) * ((3 / 2 : ℝ) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
                3 * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2)) := by
              rw [h3]; gcongr
          _ = (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
                (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) := by
              ring
      linarith only [hsm, hbreg, hbreg_nn, hinner_split, hcs_inner, hnorm_split]
    have havg_obj : aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar ≤
        θ r ^ 2 * E₀ := by
      have hdiv_le : (aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar) /
          θ r ^ 2 ≤ E₀ := by
        have hz_nn : 0 ≤ (1 / (2 * α)) * ‖agentAvg (seq (r + 1)).z - xStar‖ ^ 2 := by positivity
        dsimp only [E₀] at *; linarith only [hdesc, hz_nn, hSPhi_nn]
      exact ((div_le_iff₀ (sq_pos_of_pos hθr_pos)).mp hdiv_le).trans_eq (mul_comm _ _)
    have hx_m_term : (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 ≤
        (219 / 66 : ℝ) * m * θ r ^ 2 * E₀ := by
      have h1 := mul_le_mul_of_nonneg_left hx_k_le (by positivity : 0 ≤ 3 * L / 4)
      have h2 : E₀ + (40 / 33) * SPhi1 ≤ (73 / 33) * E₀ := by linarith only [hSPhi1_le]
      have h3 : (3 * L / 4) * ((2 * m / L) * θ r ^ 2 * (E₀ + (40 / 33) * SPhi1)) ≤
          (3 * L / 4) * ((2 * m / L) * θ r ^ 2 * ((73 / 33) * E₀)) := by gcongr
      refine (h1.trans h3).trans_eq ?_
      field_simp [hL.ne']; ring
    have hz_m_term : (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) ≤
        (15 / 176 : ℝ) * θ r ^ 2 * E₀ := by
      have h1 := mul_le_mul_of_nonneg_left hz_diff_sq
        (by positivity : 0 ≤ (3 * L / 2) * θ r ^ 2)
      have hsq1 : (1 - σ) ^ 2 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
      have h2 : 5 * (1 - σ) ^ 2 / (88 * L) * SPhi1 ≤ 5 * 1 / (88 * L) * E₀ :=
        mul_le_mul
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by norm_num))
            (by positivity))
          hSPhi1_le hSPhi1_nn (by positivity)
      have h3 : (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) ≤
          (3 * L / 2) * θ r ^ 2 * (5 * 1 / (88 * L) * E₀) := by
        rw [← mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      refine h3.trans_eq ?_
      field_simp [hL.ne']; ring
    have hy_m_term : (L / (2 * m)) * ‖consensusProj (seq r).y‖ ^ 2 ≤
        (73 / 33 : ℝ) * θ r ^ 2 * E₀ := by
      have h1 : θ r ^ 2 * (E₀ + (40 / 33) * SPhi1) ≤ θ r ^ 2 * ((73 / 33) * E₀) :=
        mul_le_mul_of_nonneg_left (by linarith only [hSPhi1_le]) (sq_nonneg _)
      exact (hy_r_le.trans h1).trans_eq (by ring)
    have h1_le_M : (1 : ℝ) ≤ M / 537 := by
      have hm1_ge : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith only [hm2])
      have h1σ_cube : (1 - σ) ^ 3 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
      have h537 : (537 : ℝ) ≤ Real.sqrt m * (1 - σ) / (L * α) := by
        rw [le_div_iff₀ (by positivity)]
        calc 537 * (L * α)
            = 537 * L * α := by ring
          _ ≤ 537 * L * ((1 - σ) ^ 4 / (537 * L)) :=
              mul_le_mul_of_nonneg_left hα (by positivity)
          _ = (1 - σ) ^ 3 * (1 - σ) := by field_simp [hL.ne']
          _ ≤ 1 * (1 - σ) := mul_le_mul_of_nonneg_right h1σ_cube h1σ.le
          _ ≤ Real.sqrt m * (1 - σ) := mul_le_mul_of_nonneg_right hm1_ge h1σ.le
      linarith only [h537, hM_ge_A]
    have hnoncross : θ r ^ 2 * E₀ + (219 / 66 : ℝ) * m * θ r ^ 2 * E₀ +
        (15 / 176 : ℝ) * θ r ^ 2 * E₀ + (73 / 33 : ℝ) * θ r ^ 2 * E₀ ≤
        (498 / 1000 : ℝ) * θ r ^ 2 * E₀ * M := by
      have hm_M : m ≤ M / 8 := by linarith only [hM_ge_8m]
      have hcoef1 : (219 / 66 : ℝ) * m + (1741 / 528 : ℝ) * 1 ≤
          (219 / 66 : ℝ) * (M / 8) + (1741 / 528 : ℝ) * (M / 537) := by
        linarith only [hm_M, h1_le_M]
      have hM_nn : 0 ≤ M := by linarith only [hM_ge_8m, hm_pos]
      have hcoef : (219 / 528 + 1741 / (528 * 537) : ℝ) ≤ 498 / 1000 := by norm_num
      calc θ r ^ 2 * E₀ + (219 / 66 : ℝ) * m * θ r ^ 2 * E₀ +
            (15 / 176 : ℝ) * θ r ^ 2 * E₀ + (73 / 33 : ℝ) * θ r ^ 2 * E₀
          = θ r ^ 2 * E₀ * ((219 / 66 : ℝ) * m + (1741 / 528 : ℝ) * 1) := by ring
        _ ≤ θ r ^ 2 * E₀ * ((219 / 66 : ℝ) * (M / 8) + (1741 / 528 : ℝ) * (M / 537)) :=
            mul_le_mul_of_nonneg_left hcoef1 (by positivity)
        _ = (219 / 528 + 1741 / (528 * 537) : ℝ) * (θ r ^ 2 * E₀ * M) := by ring
        _ ≤ (498 / 1000 : ℝ) * (θ r ^ 2 * E₀ * M) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (498 / 1000 : ℝ) * θ r ^ 2 * E₀ * M := by ring
    have htotal : aggregateObj f ((seq (r + 1)).x i) - aggregateObj f xStar ≤
        θ r ^ 2 * E₀ * M := by
      linarith only [hsmooth, havg_obj, hcross, hx_m_term, hz_m_term, hy_m_term, hnoncross]
    have hM_nn : 0 ≤ M := by linarith only [hM_ge_8m, hm_pos]
    calc aggregateObj f ((seq (r + 1)).x i) - aggregateObj f xStar
        ≤ θ r ^ 2 * (E₀ * M) := htotal.trans_eq (mul_assoc _ _ _)
      _ ≤ (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * (E₀ * M) :=
          mul_le_mul_of_nonneg_right hθr_sq (mul_nonneg hE₀_nn hM_nn)
      _ = (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * M * E₀ := by ring

/-- Rescaled nodewise objective convergence rate at iteration `K ≥ 1` for nonstrongly convex
static accelerated gradient tracking. -/
theorem staticAccGT_nonstrong_remark1
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsStaticWeightMatrix G W σ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - σ) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0)
    {K : ℕ} (hK : 1 ≤ K) (i : ι) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f ((seq K).x i) - aggregateObj f xStar ≤
      (1 / (K : ℝ) ^ 2) * max (Real.sqrt m * (1 - σ) / (L * α)) (8 * m) *
        ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
          (1 - σ) / (2 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2) := by
  intro seq m
  have h1 := staticAccGT_nonstrong_nodewise_convergence hf hW hxStar hθ hα₀ hα x₀ hx₀ hK i
  dsimp only [seq, m] at h1 ⊢
  refine h1.trans_eq ?_
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set M := max (Real.sqrt (Fintype.card ι : ℝ) * (1 - σ) / (L * α))
    (8 * (Fintype.card ι : ℝ))
  field_simp [hα₀.ne', hm_ne, hf.pos_L.ne']
  ring

omit [Nonempty ι] in
/-- Consensus post-processing contraction: iterating `u^{t+1} = (W ⊗ I) u^t` preserves the global
agent average and contracts consensus error geometrically at rate `σ^t`. -/
theorem staticAccGT_avg_postprocess_contraction
    {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsStaticWeightMatrix G W σ)
    (u₀ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    agentAvg ((Matrix.kronIdMap W)^[t] u₀) = agentAvg u₀ ∧
      ‖consensusProj ((Matrix.kronIdMap W)^[t] u₀)‖ ≤ σ ^ t * ‖consensusProj u₀‖ ∧
      ∀ i : ι, ‖((Matrix.kronIdMap W)^[t] u₀) i - agentAvg u₀‖ ≤
        σ ^ t * ‖consensusProj u₀‖ := by
  have havg : ∀ s : ℕ, agentAvg ((Matrix.kronIdMap W)^[s] u₀) = agentAvg u₀ := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply',
        agentAvg_kronIdMap_of_mem_doublyStochastic hW.mem_doublyStochastic, ih]
  have hproj : ∀ s : ℕ, ‖consensusProj ((Matrix.kronIdMap W)^[s] u₀)‖ ≤
      σ ^ s * ‖consensusProj u₀‖ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      calc ‖consensusProj (Matrix.kronIdMap W ((Matrix.kronIdMap W)^[s] u₀))‖
          ≤ σ * ‖consensusProj ((Matrix.kronIdMap W)^[s] u₀)‖ :=
            norm_consensusProj_static_le hW _
        _ ≤ σ * (σ ^ s * ‖consensusProj u₀‖) :=
            mul_le_mul_of_nonneg_left ih hW.nonneg_sigma
        _ = σ ^ (s + 1) * ‖consensusProj u₀‖ := by ring
  refine ⟨havg t, hproj t, fun i ↦ ?_⟩
  rw [← havg t]
  exact (norm_sub_agentAvg_le_norm_consensusProj ((Matrix.kronIdMap W)^[t] u₀) i).trans (hproj t)

end NodewiseAndPostProcessing

/-! ### 4. Chebyshev-Accelerated Static Convergence -/

section ChebyshevStaticConvergence

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any symmetric doubly stochastic decentralized weight matrix `W` on a connected graph `G`
with `2 ≤ card ι`, after `t ≥ chebyshevStepCount ‖W - completeConsensus ι‖ λ_1` Chebyshev
inner steps, produces a consensus gossip matrix with contraction factor `65 / 100`
independent of `1 - σ`. -/
theorem isConsensusGossipMatrix_chebyshevGossipMatrix
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) {t : ℕ}
    (ht : chebyshevStepCount ‖W - Matrix.completeConsensus ι‖ (maxLaplacianEigenvalue W) ≤ t) :
    IsConsensusGossipMatrix
      (chebyshevGossipMatrix W ‖W - Matrix.completeConsensus ι‖ (maxLaplacianEigenvalue W) t)
      (65 / 100) := by
  have : Nonempty ι := hG.nonempty
  set σ := ‖W - Matrix.completeConsensus ι‖
  have hpos : 0 < 1 - σ :=
    sub_pos.mpr (static_spectral_lt_one_of_connected hG hW_ds hW_dec)
  have ht1 : 1 ≤ t := (one_le_chebyshevStepCount hpos).trans ht
  exact ⟨chebyshevGossipMatrix_rowSum_one (sum_row_of_mem_doublyStochastic hW_ds) hpos ht1,
    chebyshevGossipMatrix_colSum_one (sum_col_of_mem_doublyStochastic hW_ds) hpos ht1,
    by norm_num, by norm_num,
    l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le_65_div_100
      hG hcard hW_symm hW_ds hW_dec ht⟩

/-- Nonstrongly convex global convergence rate with Chebyshev acceleration: replacing `W` by
`W_cheb = chebyshevGossipMatrix W σ λ_1 t` with `t = chebyshevStepCount σ λ_1` allows step size
`α ≤ (35 / 100) ^ 4 / (537 * L)` independent of `1 - σ` and achieves `O(1 / (K + 1) ^ 2)` outer
iteration complexity with `t ≤ ⌈√(2 / (1 - σ))⌉` inner rounds per outer step. -/
theorem chebyshevStaticAccGT_nonstrong_convergence
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - (65 / 100 : ℝ)) ^ 4 / (537 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let σ := ‖W - Matrix.completeConsensus ι‖
    let lam₁ := maxLaplacianEigenvalue W
    let t := chebyshevStepCount σ lam₁
    let W_cheb := chebyshevGossipMatrix W σ lam₁ t
    let seq := staticAccGTSeq g W_cheb 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    t ≤ Nat.ceil (Real.sqrt (2 / (1 - σ))) ∧
      aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (35 / 100 : ℝ) / (2 * L) * (1 / m) *
              ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤
        1 / ((K : ℝ) + 1) ^ 2 *
          (5 / (L * α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            9 * (35 / 100 : ℝ) / (4 * L ^ 2) * (1 / m) *
              ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2) := by
  intro σ lam₁ t W_cheb seq m
  have : Nonempty ι := hG.nonempty
  have hW_cheb : IsConsensusGossipMatrix W_cheb (65 / 100) :=
    isConsensusGossipMatrix_chebyshevGossipMatrix hG hcard hW_symm hW_ds hW_dec le_rfl
  have hconv := staticAccGT_nonstrong_convergence_of_isConsensusGossipMatrix
    hf hW_cheb hxStar hθ hα₀ hα x₀ hx₀ K
  have h1σ : (1 - (65 / 100 : ℝ)) = 35 / 100 := by norm_num
  rw [h1σ] at hconv
  exact ⟨chebyshevStepCount_le_ceil_sqrt_two_div hG hcard hW_symm hW_ds hW_dec, hconv.1, hconv.2⟩

/-- Strongly convex global linear convergence rate with Chebyshev acceleration: replacing `W` by
`W_cheb = chebyshevGossipMatrix W σ λ_1 t` with `t = chebyshevStepCount σ λ_1` allows step size
`α ≤ (35 / 100) ^ 3 / (119 * L)` independent of `1 - σ` and achieves linear rate
`(1 - √(μ α) / 2) ^ (K + 1)` with `t ≤ ⌈√(2 / (1 - σ))⌉` inner rounds per outer step. -/
theorem chebyshevStaticAccGT_strong_convergence
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ (1 - (65 / 100 : ℝ)) ^ 3 / (119 * L))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let σ := ‖W - Matrix.completeConsensus ι‖
    let lam₁ := maxLaplacianEigenvalue W
    let t := chebyshevStepCount σ lam₁
    let W_cheb := chebyshevGossipMatrix W σ lam₁ t
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := staticAccGTSeq g W_cheb μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      4 * (35 / 100 : ℝ) / (59 * L * (1 - θ)) * (1 / m) *
        ∑ i : ι, ‖(seq 0).s i - agentAvg (seq 0).s‖ ^ 2
    t ≤ Nat.ceil (Real.sqrt (2 / (1 - σ))) ∧
      aggregateObj f (agentAvg (seq (K + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (K + 1)).z - xStar‖ ^ 2 ≤
        (1 - θ) ^ (K + 1) * C ∧
      (1 / m) * ‖consensusProj (seq K).x‖ ^ 2 ≤ (1 - θ) ^ (K + 1) * (4 * C / L) := by
  intro σ lam₁ t W_cheb θ seq m C
  have : Nonempty ι := hG.nonempty
  have hW_cheb : IsConsensusGossipMatrix W_cheb (65 / 100) :=
    isConsensusGossipMatrix_chebyshevGossipMatrix hG hcard hW_symm hW_ds hW_dec le_rfl
  have hconv := staticAccGT_strong_convergence_of_isConsensusGossipMatrix
    hf hμ hW_cheb hxStar hα₀ hα x₀ hx₀ K
  have h1σ : (1 - (65 / 100 : ℝ)) = 35 / 100 := by norm_num
  simp only [h1σ] at hconv
  exact ⟨chebyshevStepCount_le_ceil_sqrt_two_div hG hcard hW_symm hW_ds hW_dec, hconv.1, hconv.2⟩

end ChebyshevStaticConvergence

end Papers.arxiv_2104_02596

end
