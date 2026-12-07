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

public import Papers.arxiv_2104_02596.Algorithm

/-!
# Static Graph Consensus Error Analysis for Accelerated Gradient Tracking

Consensus Lyapunov energy, gradient difference bounds, geometric consensus error contraction,
and weighted consensus error summation bounds for nonstrongly and strongly convex accelerated
gradient tracking over static graphs, formalized in Lean under standard Lean axioms.

## Main declarations

* **Lyapunov energy and gradient difference bound**:
  `Papers.arxiv_2104_02596.accGTPhi`,
  `Papers.arxiv_2104_02596.accGTPhi_nonneg`,
  `Papers.arxiv_2104_02596.norm_aggregateGrad_sub_sq_le`,
  `Papers.arxiv_2104_02596.sq_mul_add_le`,
  `Papers.arxiv_2104_02596.sum_rpow_div_theta_sq_le`.
* **Static consensus geometric and weighted sum bounds**:
  `Papers.arxiv_2104_02596.staticAccGT_consensus_geometric_bound_of_isConsensusGossipMatrix`,
  `Papers.arxiv_2104_02596.staticAccGT_consensus_geometric_bound`,
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_consensus_sum_tight`,
  `Papers.arxiv_2104_02596.staticAccGT_nonstrong_consensus_sum_le`,
  `Papers.arxiv_2104_02596.staticAccGT_strong_consensus_sum_le`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Section 4.2:

* Section 4.2, equations,,:
  `accGTPhi`, `accGTPhi_nonneg`, `norm_aggregateGrad_sub_sq_le`, `sq_mul_add_le`,
  `sum_rpow_div_theta_sq_le`.
* Section 4.2, Lemma 2, equation:
  `staticAccGT_consensus_geometric_bound_of_isConsensusGossipMatrix`,
  `staticAccGT_consensus_geometric_bound`.
* Section 4.2, Lemma 6, equation:
  `staticAccGT_nonstrong_consensus_sum_tight`, `staticAccGT_nonstrong_consensus_sum_le`.
* Section 4.2, Lemma 7, equation:
  `staticAccGT_strong_consensus_sum_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Lyapunov Energy, Gradient Difference Bound, and Elementary Helpers -/

section EnergyAndHelpers

variable {ι E : Type*}

/-- Lyapunov consensus energy `Φ^r` combining the average Bregman divergence at
`(agentAvg (seq (r + 1)).x, (seq (r + 1)).y)` with the squared dual average increment
`‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2`. -/
def accGTPhi [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (g : ι → E → E) (L τ : ℝ) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ) : ℝ :=
  2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
      bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
    2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
      ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2

theorem accGTPhi_def [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (g : ι → E → E) (L τ : ℝ) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ) :
    accGTPhi f g L τ θ seq r =
      2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
          bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
        2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
          ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := rfl

@[simp, grind =]
theorem accGTPhi_apply [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (g : ι → E → E) (L τ : ℝ) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ) :
    accGTPhi f g L τ θ seq r =
      2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
          bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
        2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
          ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := rfl

/-- Nonnegativity of `accGTPhi` for `τ > 0` under smooth convex local objectives. -/
theorem accGTPhi_nonneg [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    {τ : ℝ} (hτ : 0 < τ) (θ : ℕ → ℝ) (seq : ℕ → AccGTIterate ι E) (r : ℕ) :
    0 ≤ accGTPhi f g L τ θ seq r := by
  rw [accGTPhi_apply]
  have hb := bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq (r + 1)).y
  positivity [hf.nonneg_L, hτ.le, hb]

private lemma norm_add_sq_young {E : Type*} [NormedAddCommGroup E]
    (u v : E) {τ : ℝ} (hτ : 0 < τ) :
    ‖u + v‖ ^ 2 ≤ (1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 := by
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hid : τ * ((1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) =
      (τ * ‖u‖ - ‖v‖) ^ 2 := by
    field_simp [hτ.ne']
    ring
  have hdiff : 0 ≤ (1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 := by
    by_contra! hlt
    linarith [mul_neg_of_pos_of_neg hτ hlt, sq_nonneg (τ * ‖u‖ - ‖v‖)]
  linarith

/-- Stacked gradient difference bound in terms of `accGTPhi` and consensus projection norms for
time-varying accelerated gradient tracking when `W₃ r` has column sums `1`, `0 < τ`, and
`0 < θ r ≤ 1`. -/
theorem norm_aggregateGrad_sub_sq_le [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (α : ℝ) (θ : ℕ → ℝ) (x₀ : PiLp 2 fun _ : ι ↦ E) (r : ℕ)
    (hW₃ : ∀ j, ∑ i, W₃ r i j = 1) {τ : ℝ} (hτ : 0 < τ) (hθ₀ : 0 < θ r) (hθ₁ : θ r ≤ 1) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ ^ 2 ≤
      θ r ^ 2 * accGTPhi f g L τ θ seq r +
        4 * L ^ 2 * (1 + 1 / τ) *
          (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
  intro seq
  set xBar := agentAvg (seq (r + 1)).x
  set yBar := agentAvg (seq r).y
  set zBarSucc := agentAvg (seq (r + 1)).z
  set zBar := agentAvg (seq r).z
  have hyBar : yBar = θ r • zBar + (1 - θ r) • agentAvg (seq r).x :=
    agentAvg_tvAccGTSeq_y g W₁ W₂ W₃ μ α θ x₀ r
  have hxBar : xBar = θ r • zBarSucc + (1 - θ r) • agentAvg (seq r).x := by
    simp only [xBar, zBarSucc, seq, tvAccGTSeq_succ_x, agentAvg_add, agentAvg_smul,
      agentAvg_kronIdMap_of_colSum_one hW₃]
  have hxy_norm : ‖xBar - yBar‖ ^ 2 = θ r ^ 2 * ‖zBarSucc - zBar‖ ^ 2 := by
    have hdiff : xBar - yBar = θ r • (zBarSucc - zBar) := by rw [hxBar, hyBar]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hθ₀.le, mul_pow]
  have hterm : ∀ i : ι, ‖g i ((seq (r + 1)).y i) - g i ((seq r).y i)‖ ^ 2 ≤
      (1 + τ) * ‖g i xBar - g i ((seq (r + 1)).y i)‖ ^ 2 +
        2 * L ^ 2 * (1 + 1 / τ) *
          (‖xBar - yBar‖ ^ 2 + ‖consensusProj (seq r).y i‖ ^ 2) := fun i ↦ by
    have h1 := norm_add_sq_young (g i ((seq (r + 1)).y i) - g i xBar)
      (g i xBar - g i ((seq r).y i)) hτ
    rw [show g i ((seq (r + 1)).y i) - g i xBar + (g i xBar - g i ((seq r).y i)) =
        g i ((seq (r + 1)).y i) - g i ((seq r).y i) by abel,
      norm_sub_rev (g i ((seq (r + 1)).y i)) (g i xBar)] at h1
    have h2 := norm_add_sq_young (g i xBar - g i yBar) (g i yBar - g i ((seq r).y i)) one_pos
    rw [show g i xBar - g i yBar + (g i yBar - g i ((seq r).y i)) =
        g i xBar - g i ((seq r).y i) by abel] at h2
    have hlip1 : ‖g i xBar - g i yBar‖ ^ 2 ≤ L ^ 2 * ‖xBar - yBar‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf.lipschitz_grad i xBar yBar) 2
    have hlip2 : ‖g i yBar - g i ((seq r).y i)‖ ^ 2 ≤ L ^ 2 * ‖consensusProj (seq r).y i‖ ^ 2 := by
      rw [← mul_pow, consensusProj_apply, norm_sub_rev ((seq r).y.ofLp i) yBar]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf.lipschitz_grad i yBar ((seq r).y i)) 2
    have h1τ_nn : 0 ≤ 1 + 1 / τ := by positivity [hτ.le]
    have h3 : ‖g i xBar - g i ((seq r).y i)‖ ^ 2 ≤
        2 * L ^ 2 * (‖xBar - yBar‖ ^ 2 + ‖consensusProj (seq r).y i‖ ^ 2) := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 h1τ_nn]
  have hsum_le : ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ ^ 2 ≤
      (1 + τ) * ∑ i : ι, ‖g i xBar - g i ((seq (r + 1)).y i)‖ ^ 2 +
        2 * L ^ 2 * (1 + 1 / τ) *
          ((Fintype.card ι : ℝ) * ‖xBar - yBar‖ ^ 2 + ‖consensusProj (seq r).y‖ ^ 2) := by
    rw [norm_aggregateGrad_sub_sq]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PiLp.norm_sq_eq_of_L2]
  have hbreg := sum_norm_grad_sub_le_bregmanDiv hf xBar (seq (r + 1)).y
  have hy_proj : ‖consensusProj (seq r).y‖ ^ 2 ≤
      2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
    have hyn := norm_consensusProj_tvAccGTSeq_y_le g W₁ W₂ W₃ μ α θ x₀ r hθ₀.le hθ₁
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
    have hsq2 : (θ r * ‖consensusProj (seq r).z‖ + ‖consensusProj (seq r).x‖) ^ 2 ≤
        2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
      nlinarith [sq_nonneg (θ r * ‖consensusProj (seq r).z‖ - ‖consensusProj (seq r).x‖)]
    exact hsq1.trans hsq2
  have hstep1 := mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 1 + τ)
  have hstep2 : 2 * L ^ 2 * (1 + 1 / τ) *
        ((Fintype.card ι : ℝ) * ‖xBar - yBar‖ ^ 2 + ‖consensusProj (seq r).y‖ ^ 2) ≤
      2 * L ^ 2 * (1 + 1 / τ) *
        ((Fintype.card ι : ℝ) * ‖xBar - yBar‖ ^ 2 +
          2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hy_proj)
      (by positivity : 0 ≤ 2 * L ^ 2 * (1 + 1 / τ))
  rw [hxy_norm] at hsum_le hstep2
  have hcomb : ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ ^ 2 ≤
      (1 + τ) * (2 * (Fintype.card ι : ℝ) * L * bregmanDiv f g xBar (seq (r + 1)).y) +
        2 * L ^ 2 * (1 + 1 / τ) *
          ((Fintype.card ι : ℝ) * (θ r ^ 2 * ‖zBarSucc - zBar‖ ^ 2) +
            2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2)) :=
    hsum_le.trans (add_le_add hstep1 hstep2)
  refine hcomb.trans_eq ?_
  rw [accGTPhi_apply]
  dsimp only [xBar, zBarSucc, zBar]
  field_simp [hθ₀.ne']
  ring

/-- Weighted Young squaring inequality for `0 ≤ σ < 1`:
`(σ * a + b) ^ 2 ≤ ((1 + σ) / 2) * a ^ 2 + ((1 + σ) / (1 - σ)) * b ^ 2`. -/
theorem sq_mul_add_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (a b : ℝ) :
    (σ * a + b) ^ 2 ≤ ((1 + σ) / 2) * a ^ 2 + ((1 + σ) / (1 - σ)) * b ^ 2 := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hid : 2 * (1 - σ) * (((1 + σ) / 2) * a ^ 2 + ((1 + σ) / (1 - σ)) * b ^ 2 -
      (σ * a + b) ^ 2) =
      2 * σ * ((1 - σ) * a - b) ^ 2 + (1 - σ) ^ 2 * a ^ 2 + 2 * σ * b ^ 2 := by
    field_simp [h1σ.ne']
    ring
  have hrhs : 0 ≤ 2 * σ * ((1 - σ) * a - b) ^ 2 + (1 - σ) ^ 2 * a ^ 2 + 2 * σ * b ^ 2 := by
    positivity
  have hdiff : 0 ≤ ((1 + σ) / 2) * a ^ 2 + ((1 + σ) / (1 - σ)) * b ^ 2 - (σ * a + b) ^ 2 := by
    by_contra! hlt
    linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * (1 - σ)) hlt]
  linarith

private lemma sum_Icc_shift_mul {f : ℕ → ℝ} {r K : ℕ} (hrK : r + 1 ≤ K) (ρ : ℝ) :
    ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * f (k - 1) =
      ρ * (∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * f k) + ρ ^ (r + 1) * f r -
        ρ ^ (K + 1) * f K := by
  have hbij : ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * f (k - 1) =
      ∑ m ∈ Finset.Icc r (K - 1), ρ ^ (m + 1) * f m := by
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega)])
  have hsplit1 : ∑ m ∈ Finset.Icc r K, ρ ^ m * f m =
      (∑ m ∈ Finset.Icc r (K - 1), ρ ^ m * f m) + ρ ^ K * f K := by
    rw [show K = (K - 1) + 1 by omega]
    exact Finset.sum_Icc_succ_top (by omega) (fun m ↦ ρ ^ m * f m)
  have hsplit2 : ∑ m ∈ Finset.Icc r K, ρ ^ m * f m =
      ρ ^ r * f r + ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * f k := by
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc]
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega : r < K + 1) (fun m ↦ ρ ^ m * f m)
  have hfactor : ∑ m ∈ Finset.Icc r (K - 1), ρ ^ (m + 1) * f m =
      ρ * ∑ m ∈ Finset.Icc r (K - 1), ρ ^ m * f m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hbij, hfactor]
  have hm_eq : ∑ m ∈ Finset.Icc r (K - 1), ρ ^ m * f m =
      (∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * f k) + ρ ^ r * f r - ρ ^ K * f K := by linarith
  rw [hm_eq]
  ring

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    ∑ d ∈ Finset.range n, q ^ d ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  rw [geom_sum_eq hq₁.ne]
  have hneg : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    have hne : q - 1 ≠ 0 := by linarith
    field_simp [h1q.ne', hne]
    ring
  rw [hneg, div_le_div_iff₀ h1q h1q]
  nlinarith [pow_nonneg hq₀ n]

/-- Geometric-weighted reciprocal squared Nesterov step-size sum bound: for `0 < ρ < 1` and any
`IsNesterovStepSeq θ`,
`∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k / θ k ^ 2 ≤ 3 * ρ ^ (r + 1) / ((1 - ρ) ^ 3 * θ r ^ 2)`. -/
theorem sum_rpow_div_theta_sq_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ) (r K : ℕ) :
    ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k / θ k ^ 2 ≤
      3 * ρ ^ (r + 1) / ((1 - ρ) ^ 3 * θ r ^ 2) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hθr_pos : 0 < θ r := hθ.pos r
  by_cases hrK : r + 1 ≤ K
  · set S : ℝ := ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k / θ k ^ 2
    set T : ℝ := ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k / θ k
    have hshiftS := sum_Icc_shift_mul (f := fun k ↦ 1 / θ k ^ 2) hrK ρ
    have hshiftT := sum_Icc_shift_mul (f := fun k ↦ 1 / θ k) hrK ρ
    have hdiffS : ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k ^ 2 - 1 / θ (k - 1) ^ 2) = T := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      have hrec := hθ.rec_eq j
      simp only [Nat.add_sub_cancel]
      rw [← hrec]
      field_simp [hθ.ne_zero (j + 1)]
      ring
    have hS_rel : (1 - ρ) * S = T + ρ ^ (r + 1) / θ r ^ 2 - ρ ^ (K + 1) / θ K ^ 2 := by
      have h1 : S - ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ (k - 1) ^ 2) =
          ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k ^ 2 - 1 / θ (k - 1) ^ 2) := by
        simp only [S, div_eq_mul_inv, one_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdiffS, hshiftS] at h1
      have hs_mul : ρ * ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k ^ 2) = ρ * S := by
        simp only [S, div_eq_mul_inv, one_mul]
      rw [hs_mul] at h1
      have hr_eq : ρ ^ (r + 1) * (1 / θ r ^ 2) = ρ ^ (r + 1) / θ r ^ 2 := by ring
      have hK_eq : ρ ^ (K + 1) * (1 / θ K ^ 2) = ρ ^ (K + 1) / θ K ^ 2 := by ring
      rw [hr_eq, hK_eq] at h1
      linarith
    have hT_rel : (1 - ρ) * T =
        ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k - 1 / θ (k - 1)) +
          ρ ^ (r + 1) / θ r - ρ ^ (K + 1) / θ K := by
      have h1 : T - ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ (k - 1)) =
          ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k - 1 / θ (k - 1)) := by
        simp only [T, div_eq_mul_inv, one_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hshiftT] at h1
      have ht_mul : ρ * ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k) = ρ * T := by
        simp only [T, div_eq_mul_inv, one_mul]
      rw [ht_mul] at h1
      have hr_eq : ρ ^ (r + 1) * (1 / θ r) = ρ ^ (r + 1) / θ r := by ring
      have hK_eq : ρ ^ (K + 1) * (1 / θ K) = ρ ^ (K + 1) / θ K := by ring
      rw [hr_eq, hK_eq] at h1
      linarith
    have hS_sq : (1 - ρ) ^ 2 * S =
        ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k - 1 / θ (k - 1)) +
          (1 - ρ) * ρ ^ (r + 1) / θ r ^ 2 - (1 - ρ) * ρ ^ (K + 1) / θ K ^ 2 +
          ρ ^ (r + 1) / θ r - ρ ^ (K + 1) / θ K := by
      calc (1 - ρ) ^ 2 * S = (1 - ρ) * ((1 - ρ) * S) := by ring
        _ = (1 - ρ) * T + (1 - ρ) * ρ ^ (r + 1) / θ r ^ 2 -
              (1 - ρ) * ρ ^ (K + 1) / θ K ^ 2 := by rw [hS_rel]; ring
        _ = _ := by rw [hT_rel]; ring
    have hsum_inv_diff : ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k * (1 / θ k - 1 / θ (k - 1)) ≤
        ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      exact mul_le_of_le_one_right (pow_nonneg hρ₀.le _) (hθ.inv_sub_inv_le_one j)
    have hgeom : ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k ≤ ρ ^ (r + 1) / (1 - ρ) := by
      have hsub : Finset.Icc (r + 1) K ⊆ Finset.Ico (r + 1) (K + 1) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact Finset.mem_Ico.mpr (by omega)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ pow_nonneg hρ₀.le k
      have h2 : ∑ k ∈ Finset.Ico (r + 1) (K + 1), ρ ^ k =
          ρ ^ (r + 1) * ∑ j ∈ Finset.range (K - r), ρ ^ j := by
        rw [Finset.sum_Ico_eq_sum_range, show K + 1 - (r + 1) = K - r by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
      have h3 := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hρ₀.le hρ₁ (K - r))
        (pow_nonneg hρ₀.le (r + 1))
      linarith [h1.trans_eq h2, show ρ ^ (r + 1) * (1 / (1 - ρ)) = ρ ^ (r + 1) / (1 - ρ) by ring]
    have hdrop1 : 0 ≤ (1 - ρ) * ρ ^ (K + 1) / θ K ^ 2 := by positivity
    have hdrop2 : 0 ≤ ρ ^ (K + 1) / θ K := by positivity [hθ.nonneg K]
    have hinv_r : 1 / θ r ≤ 1 / θ r ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hθr_pos) (by nlinarith [hθ.le_one r])
    have hr_term : ρ ^ (r + 1) / θ r ≤ ρ ^ (r + 1) / θ r ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hinv_r) (pow_nonneg hρ₀.le _)
    have h2ρ_eq : (1 - ρ) * ρ ^ (r + 1) / θ r ^ 2 + ρ ^ (r + 1) / θ r ^ 2 =
        (2 - ρ) * (ρ ^ (r + 1) / θ r ^ 2) := by ring
    have h2ρ : (1 - ρ) * ρ ^ (r + 1) / θ r ^ 2 + ρ ^ (r + 1) / θ r ^ 2 ≤
        2 * ρ ^ (r + 1) / θ r ^ 2 := by
      rw [h2ρ_eq]
      have h2m : 2 - ρ ≤ 2 := by linarith
      exact (mul_le_mul_of_nonneg_right h2m (by positivity)).trans_eq (by ring)
    have hS_sq_le : (1 - ρ) ^ 2 * S ≤ ρ ^ (r + 1) / (1 - ρ) + 2 * ρ ^ (r + 1) / θ r ^ 2 := by
      linarith
    have hden_pos : 0 < (1 - ρ) * θ r ^ 2 := mul_pos h1ρ (sq_pos_of_pos hθr_pos)
    have hgeom_comb : ρ ^ (r + 1) / (1 - ρ) + 2 * ρ ^ (r + 1) / θ r ^ 2 ≤
        3 * ρ ^ (r + 1) / ((1 - ρ) * θ r ^ 2) := by
      rw [div_add_div _ _ h1ρ.ne' (sq_pos_of_pos hθr_pos).ne', div_le_div_iff₀ hden_pos hden_pos]
      have h1 : ρ ^ (r + 1) * θ r ^ 2 ≤ ρ ^ (r + 1) := by
        simpa using mul_le_mul_of_nonneg_left (by nlinarith [hθ.le_one r] : θ r ^ 2 ≤ 1)
          (pow_nonneg hρ₀.le (r + 1))
      have h2 : (1 - ρ) * (2 * ρ ^ (r + 1)) ≤ 2 * ρ ^ (r + 1) := by
        simpa using mul_le_mul_of_nonneg_right (by linarith : 1 - ρ ≤ 1)
          (by positivity : 0 ≤ 2 * ρ ^ (r + 1))
      exact mul_le_mul_of_nonneg_right (by linarith) hden_pos.le
    have hfinal := (le_div_iff₀' (sq_pos_of_pos h1ρ)).mpr (hS_sq_le.trans hgeom_comb)
    refine hfinal.trans_eq ?_
    field_simp [h1ρ.ne', hθr_pos.ne']
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

end EnergyAndHelpers

/-! ### 2. Static Consensus Geometric Contraction (`Lemma \ref{lemma2}`) -/

section StaticConsensusGeometric

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma staticAccGT_weights_bounds
    {c₀ c₂ c₃ ρ σ μ α L τ : ℝ}
    (hc₀ : c₀ = 4 * L ^ 2 * (1 + 1 / τ))
    (hc₃ : c₃ = 9 * c₀ / (1 - σ) ^ 2)
    (hc₂ : c₂ = 80 * c₀ / (1 - σ) ^ 4)
    (hρ : ρ = (3 + σ) / 4)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hL : 0 < L) (hτ : 0 < τ)
    (hμ₀ : 0 ≤ μ) (hμL : μ ≤ L) (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ))) :
    (1 + σ) / 2 + (c₂ + 2 * c₃ / (1 - σ)) * (4 * α ^ 2 / (1 - σ)) ≤ ρ ∧
      2 * c₀ / (1 - σ) + (c₂ + 2 * c₃ / (1 - σ)) * ((1 + σ) / 2) ≤ c₂ * ρ ∧
      2 * c₀ / (1 - σ) + (c₂ + 2 * c₃ / (1 - σ)) * (4 * μ ^ 2 * α ^ 2 / (1 - σ)) +
        c₃ * ((1 + σ) / 2) ≤ c₃ * ρ ∧
      c₃ ≤ c₂ := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σ ≤ 1 := by linarith
  have hc₀_pos : 0 < c₀ := by rw [hc₀]; positivity
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; positivity
  have hc₂_pos : 0 < c₂ := by rw [hc₂]; positivity
  have hα_sq : α ^ 2 ≤ (1 - σ) ^ 6 / (1600 * c₀) := by
    refine (pow_le_pow_left₀ hα₀.le hα 2).trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hc₀]
    ring
  have hμα_sq : μ ^ 2 * α ^ 2 ≤ (1 - σ) ^ 6 / 6400 := by
    have h1 := mul_le_mul (pow_le_pow_left₀ hμ₀ hμL 2) hα_sq (sq_nonneg α) (sq_nonneg L)
    have h2 : L ^ 2 * ((1 - σ) ^ 6 / (1600 * c₀)) ≤ (1 - σ) ^ 6 / 6400 := by
      rw [hc₀, show L ^ 2 * ((1 - σ) ^ 6 / (1600 * (4 * L ^ 2 * (1 + 1 / τ)))) =
          (1 - σ) ^ 6 * L ^ 2 / (6400 * L ^ 2 * (1 + 1 / τ)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have hrad : 1 ≤ 1 + 1 / τ := by linarith [one_div_pos.mpr hτ]
      have hL2 : (1 - σ) ^ 6 * L ^ 2 * 6400 ≤
          (1 - σ) ^ 6 * L ^ 2 * (6400 * (1 + 1 / τ)) :=
        mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_left hrad (by norm_num : (0 : ℝ) ≤ 6400))
          (by positivity)
      exact hL2.trans_eq (by ring)
    exact h1.trans h2
  have h23_le : c₂ + 2 * c₃ / (1 - σ) ≤ 100 * c₀ / (1 - σ) ^ 4 := by
    have h3_eq : 2 * c₃ / (1 - σ) = 18 * c₀ * (1 - σ) / (1 - σ) ^ 4 := by
      rw [hc₃]; field_simp [h1σ.ne']; ring
    have h3_le : 2 * c₃ / (1 - σ) ≤ 18 * c₀ / (1 - σ) ^ 4 :=
      h3_eq ▸ div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hadd : c₂ + 18 * c₀ / (1 - σ) ^ 4 = 98 * c₀ / (1 - σ) ^ 4 := by
      rw [hc₂, ← add_div]; congr 1; ring
    have h98 : 98 * c₀ / (1 - σ) ^ 4 ≤ 100 * c₀ / (1 - σ) ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hc_s : (1 + σ) / 2 + (c₂ + 2 * c₃ / (1 - σ)) * (4 * α ^ 2 / (1 - σ)) ≤ ρ := by
    have h1 := mul_le_mul h23_le
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_sq (by norm_num : (0 : ℝ) ≤ 4)) h1σ.le)
      (by positivity) (by positivity)
    have h2 : (100 * c₀ / (1 - σ) ^ 4) * (4 * ((1 - σ) ^ 6 / (1600 * c₀)) / (1 - σ)) =
        (1 - σ) / 4 := by field_simp [h1σ.ne', hc₀_pos.ne']; ring
    rw [hρ]; linarith
  have hc_z : 2 * c₀ / (1 - σ) + (c₂ + 2 * c₃ / (1 - σ)) * ((1 + σ) / 2) ≤ c₂ * ρ := by
    have h12 : (2 * c₃ / (1 - σ)) * ((1 + σ) / 2) ≤ 2 * c₃ / (1 - σ) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have h1 : (c₂ + 2 * c₃ / (1 - σ)) * ((1 + σ) / 2) ≤
        c₂ * ((1 + σ) / 2) + 2 * c₃ / (1 - σ) :=
      (add_mul _ _ _).le.trans (add_le_add le_rfl h12)
    have h2c0 : 2 * c₀ / (1 - σ) ≤ 2 * c₀ / (1 - σ) ^ 3 := by
      rw [div_le_div_iff₀ h1σ (by positivity)]
      have hp : (1 - σ) ^ 3 ≤ 1 - σ := by nlinarith [sq_nonneg (1 - σ)]
      exact mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * c₀)
    have h2c3 : 2 * c₃ / (1 - σ) = 18 * c₀ / (1 - σ) ^ 3 := by
      rw [hc₃]; field_simp [h1σ.ne']; ring
    have hrhs : c₂ * ρ = c₂ * ((1 + σ) / 2) + 20 * c₀ / (1 - σ) ^ 3 := by
      rw [hρ, hc₂]; field_simp [h1σ.ne']; ring
    have h20 : 2 * c₀ / (1 - σ) ^ 3 + 18 * c₀ / (1 - σ) ^ 3 = 20 * c₀ / (1 - σ) ^ 3 := by ring
    linarith
  have hc_x : 2 * c₀ / (1 - σ) + (c₂ + 2 * c₃ / (1 - σ)) * (4 * μ ^ 2 * α ^ 2 / (1 - σ)) +
      c₃ * ((1 + σ) / 2) ≤ c₃ * ρ := by
    have h1 := mul_le_mul h23_le
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hμα_sq (by norm_num : (0 : ℝ) ≤ 4)) h1σ.le)
      (by positivity) (by positivity)
    have h2 : (100 * c₀ / (1 - σ) ^ 4) * (4 * ((1 - σ) ^ 6 / 6400) / (1 - σ)) =
        (1 - σ) * c₀ / 16 := by field_simp [h1σ.ne']; ring
    have h3 : (1 - σ) * c₀ / 16 ≤ c₀ / (4 * (1 - σ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hp : (1 - σ) ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp hc₀_pos.le]
    have hrhs : c₃ * ρ = c₃ * ((1 + σ) / 2) + 9 * c₀ / (4 * (1 - σ)) := by
      rw [hρ, hc₃]; field_simp [h1σ.ne']; ring
    have hsum : 2 * c₀ / (1 - σ) + c₀ / (4 * (1 - σ)) = 9 * c₀ / (4 * (1 - σ)) := by
      field_simp [h1σ.ne']; ring
    have hassoc : (c₂ + 2 * c₃ / (1 - σ)) * (4 * μ ^ 2 * α ^ 2 / (1 - σ)) =
        (c₂ + 2 * c₃ / (1 - σ)) * (4 * (μ ^ 2 * α ^ 2) / (1 - σ)) := by ring
    linarith
  have hc3_le_c2 : c₃ ≤ c₂ := by
    have hc3_eq : c₃ = 9 * c₀ * (1 - σ) ^ 2 / (1 - σ) ^ 4 := by
      rw [hc₃]; field_simp [h1σ.ne']
    rw [hc3_eq, hc₂]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsq1 : (1 - σ) ^ 2 ≤ 1 := by nlinarith [h1σ.le, h1σ_le]
    nlinarith [mul_le_mul_of_nonneg_left hsq1 hc₀_pos.le]
  exact ⟨hc_s, hc_z, hc_x, hc3_le_c2⟩

/-- Geometric consensus contraction bound for static accelerated gradient tracking under
`IsConsensusGossipMatrix`. -/
theorem staticAccGT_consensus_geometric_bound_of_isConsensusGossipMatrix
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ)))
    (θ : ℕ → ℝ) (hθ_pos : ∀ k, 0 < θ k) (hθ_mono : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0)
    (k : ℕ) :
    let seq := staticAccGTSeq g W μ α θ x₀
    let ρ := 1 - (1 - σ) / 4
    let C₁ := (1 - σ) ^ 2 / (18 * (1 + 1 / τ) * L ^ 2) * ‖consensusProj (seq 0).s‖ ^ 2
    let C₂ := (1 - σ) / (9 * (1 + 1 / τ) * L ^ 2)
    max (‖consensusProj (seq (k + 1)).y‖ ^ 2) (‖consensusProj (seq (k + 1)).x‖ ^ 2) ≤
      C₁ * ρ ^ (k + 1) +
        C₂ * ∑ r ∈ Finset.range (k + 1), ρ ^ (k - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r := by
  intro seq ρ C₁ C₂
  have hL : 0 < L := hf.pos_L
  have hσ₀ : 0 ≤ σ := hW.nonneg_sigma
  have hσ₁ : σ < 1 := hW.sigma_lt_one
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hρ_eq : ρ = (3 + σ) / 4 := by dsimp only [ρ]; ring
  have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; positivity
  by_cases hE : Nontrivial E
  · have hμL : μ ≤ L := hf.mu_le_L
    set c₀ : ℝ := 4 * L ^ 2 * (1 + 1 / τ)
    set c₃ : ℝ := 9 * c₀ / (1 - σ) ^ 2
    set c₂ : ℝ := 80 * c₀ / (1 - σ) ^ 4
    have hc₀_pos : 0 < c₀ := by positivity
    have hc₃_pos : 0 < c₃ := by positivity
    have hc₂_pos : 0 < c₂ := by positivity
    obtain ⟨hc_s, hc_z, hc_x, hc3_le_c2⟩ := staticAccGT_weights_bounds rfl rfl rfl hρ_eq
      hσ₀ hσ₁ hL hτ hf.nonneg_mu hμL hα₀ hα
    let V : ℕ → ℝ := fun n ↦
      ‖consensusProj (seq n).s‖ ^ 2 +
        c₂ * θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 +
        c₃ * ‖consensusProj (seq n).x‖ ^ 2
    have hstep : ∀ n : ℕ,
        V (n + 1) ≤ ρ * V n + (2 / (1 - σ)) * θ n ^ 2 * accGTPhi f g L τ θ seq n := by
      intro n
      have hs_norm := norm_consensusProj_staticAccGTSeq_s_succ g W μ α θ x₀ n hW
      have hz_norm := norm_consensusProj_staticAccGTSeq_z_succ g W hf.nonneg_mu hα₀.le θ x₀ n
        (hθ_pos n) (hθ_le n) hW
      have hx_norm := norm_consensusProj_staticAccGTSeq_x_succ g W μ α θ x₀ n
        (hθ_pos n).le (hθ_le n) hW
      dsimp only at hs_norm hz_norm hx_norm
      change ‖consensusProj (seq (n + 1)).s‖ ≤ _ at hs_norm
      change ‖consensusProj (seq (n + 1)).z‖ ≤ _ at hz_norm
      change ‖consensusProj (seq (n + 1)).x‖ ≤ _ at hx_norm
      have h1σ_2 : (1 + σ) / (1 - σ) ≤ 2 / (1 - σ) :=
        div_le_div_of_nonneg_right (by linarith) h1σ.le
      have hs_sq : ‖consensusProj (seq (n + 1)).s‖ ^ 2 ≤
          ((1 + σ) / 2) * ‖consensusProj (seq n).s‖ ^ 2 +
            (2 / (1 - σ)) * (θ n ^ 2 * accGTPhi f g L τ θ seq n +
              c₀ * θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 +
              c₀ * ‖consensusProj (seq n).x‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hs_norm 2
        have h2 := sq_mul_add_le hσ₀ hσ₁ ‖consensusProj (seq n).s‖
          ‖aggregateGrad g (seq (n + 1)).y - aggregateGrad g (seq n).y‖
        have hgrad := norm_aggregateGrad_sub_sq_le hf (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W)
          α θ x₀ n (fun j ↦ hW.colSum_one j) hτ (hθ_pos n) (hθ_le n)
        change ‖aggregateGrad g (seq (n + 1)).y - aggregateGrad g (seq n).y‖ ^ 2 ≤
          θ n ^ 2 * accGTPhi f g L τ θ seq n +
            4 * L ^ 2 * (1 + 1 / τ) *
              (θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 + ‖consensusProj (seq n).x‖ ^ 2) at hgrad
        have hgrad' : ‖aggregateGrad g (seq (n + 1)).y - aggregateGrad g (seq n).y‖ ^ 2 ≤
            θ n ^ 2 * accGTPhi f g L τ θ seq n +
              c₀ * θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 +
              c₀ * ‖consensusProj (seq n).x‖ ^ 2 :=
          hgrad.trans_eq (by dsimp only [c₀]; ring)
        have h3 := mul_le_mul_of_nonneg_left hgrad' (by positivity : 0 ≤ 2 / (1 - σ))
        have h4 := mul_le_mul_of_nonneg_right h1σ_2
          (sq_nonneg ‖aggregateGrad g (seq (n + 1)).y - aggregateGrad g (seq n).y‖)
        exact h1.trans (h2.trans (add_le_add le_rfl (h4.trans h3)))
      have hz_sq : ‖consensusProj (seq (n + 1)).z‖ ^ 2 ≤
          ((1 + σ) / 2) * ‖consensusProj (seq n).z‖ ^ 2 +
            (4 / (1 - σ)) * ((μ ^ 2 * α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).x‖ ^ 2 +
              (α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).s‖ ^ 2) := by
        have hz_norm' : ‖consensusProj (seq (n + 1)).z‖ ≤ σ * ‖consensusProj (seq n).z‖ +
            ((μ * α / θ n) * ‖consensusProj (seq n).x‖ + (α / θ n) * ‖consensusProj (seq n).s‖) :=
          hz_norm.trans_eq (by ring)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hz_norm' 2
        have h2 := sq_mul_add_le hσ₀ hσ₁ ‖consensusProj (seq n).z‖
          ((μ * α / θ n) * ‖consensusProj (seq n).x‖ + (α / θ n) * ‖consensusProj (seq n).s‖)
        have h3 : ((μ * α / θ n) * ‖consensusProj (seq n).x‖ +
              (α / θ n) * ‖consensusProj (seq n).s‖) ^ 2 ≤
            2 * ((μ ^ 2 * α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).x‖ ^ 2 +
              (α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).s‖ ^ 2) := by
          have hsqd := sq_nonneg ((μ * α / θ n) * ‖consensusProj (seq n).x‖ -
            (α / θ n) * ‖consensusProj (seq n).s‖)
          have htri : ((μ * α / θ n) * ‖consensusProj (seq n).x‖ +
                (α / θ n) * ‖consensusProj (seq n).s‖) ^ 2 +
              ((μ * α / θ n) * ‖consensusProj (seq n).x‖ -
                (α / θ n) * ‖consensusProj (seq n).s‖) ^ 2 =
              2 * ((μ ^ 2 * α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).x‖ ^ 2 +
                (α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).s‖ ^ 2) := by ring
          linarith
        have h4a := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + σ) / (1 - σ))
        have h4b : ((1 + σ) / (1 - σ)) *
              (2 * ((μ ^ 2 * α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).x‖ ^ 2 +
                (α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).s‖ ^ 2)) ≤
            (4 / (1 - σ)) * ((μ ^ 2 * α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).x‖ ^ 2 +
              (α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).s‖ ^ 2) :=
          (mul_le_mul_of_nonneg_right h1σ_2 (by positivity : 0 ≤ 2 *
            ((μ ^ 2 * α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).x‖ ^ 2 +
              (α ^ 2 / θ n ^ 2) * ‖consensusProj (seq n).s‖ ^ 2))).trans_eq (by ring)
        exact h1.trans (h2.trans (add_le_add le_rfl (h4a.trans h4b)))
      have hx_sq : ‖consensusProj (seq (n + 1)).x‖ ^ 2 ≤
          ((1 + σ) / 2) * ‖consensusProj (seq n).x‖ ^ 2 +
            (2 * θ n ^ 2 / (1 - σ)) * ‖consensusProj (seq (n + 1)).z‖ ^ 2 := by
        have hx_norm' : ‖consensusProj (seq (n + 1)).x‖ ≤
            σ * ‖consensusProj (seq n).x‖ + θ n * ‖consensusProj (seq (n + 1)).z‖ :=
          hx_norm.trans_eq (by ring)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hx_norm' 2
        have h2 := sq_mul_add_le hσ₀ hσ₁ ‖consensusProj (seq n).x‖
          (θ n * ‖consensusProj (seq (n + 1)).z‖)
        have h3 : ((1 + σ) / (1 - σ)) * (θ n * ‖consensusProj (seq (n + 1)).z‖) ^ 2 ≤
            (2 * θ n ^ 2 / (1 - σ)) * ‖consensusProj (seq (n + 1)).z‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right h1σ_2
            (sq_nonneg (θ n * ‖consensusProj (seq (n + 1)).z‖))).trans_eq (by ring)
        exact h1.trans (h2.trans (add_le_add le_rfl h3))
      have hθ_sq := pow_le_pow_left₀ (hθ_pos (n + 1)).le (hθ_mono n) 2
      have hV_z : c₂ * θ (n + 1) ^ 2 * ‖consensusProj (seq (n + 1)).z‖ ^ 2 +
            c₃ * ‖consensusProj (seq (n + 1)).x‖ ^ 2 ≤
          (c₂ + 2 * c₃ / (1 - σ)) * θ n ^ 2 * ‖consensusProj (seq (n + 1)).z‖ ^ 2 +
            c₃ * ((1 + σ) / 2) * ‖consensusProj (seq n).x‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_sq hc₂_pos.le)
          (sq_nonneg ‖consensusProj (seq (n + 1)).z‖)
        have h2 := mul_le_mul_of_nonneg_left hx_sq hc₃_pos.le
        exact (add_le_add h1 h2).trans_eq (by ring)
      have hz_mul : (c₂ + 2 * c₃ / (1 - σ)) * θ n ^ 2 * ‖consensusProj (seq (n + 1)).z‖ ^ 2 ≤
          (c₂ + 2 * c₃ / (1 - σ)) * ((1 + σ) / 2) * θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 +
            (c₂ + 2 * c₃ / (1 - σ)) * (4 * μ ^ 2 * α ^ 2 / (1 - σ)) *
              ‖consensusProj (seq n).x‖ ^ 2 +
            (c₂ + 2 * c₃ / (1 - σ)) * (4 * α ^ 2 / (1 - σ)) *
              ‖consensusProj (seq n).s‖ ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hz_sq (by positivity)).trans_eq ?_
        field_simp [(hθ_pos n).ne']
        ring
      have hs_term := mul_le_mul_of_nonneg_right hc_s (sq_nonneg ‖consensusProj (seq n).s‖)
      have hz_term := mul_le_mul_of_nonneg_right hc_z
        (mul_nonneg (sq_nonneg (θ n)) (sq_nonneg ‖consensusProj (seq n).z‖))
      have hx_term := mul_le_mul_of_nonneg_right hc_x (sq_nonneg ‖consensusProj (seq n).x‖)
      calc V (n + 1)
          = ‖consensusProj (seq (n + 1)).s‖ ^ 2 +
              (c₂ * θ (n + 1) ^ 2 * ‖consensusProj (seq (n + 1)).z‖ ^ 2 +
                c₃ * ‖consensusProj (seq (n + 1)).x‖ ^ 2) := by dsimp only [V]; ring
        _ ≤ (((1 + σ) / 2) * ‖consensusProj (seq n).s‖ ^ 2 +
              (2 / (1 - σ)) * (θ n ^ 2 * accGTPhi f g L τ θ seq n +
                c₀ * θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 +
                c₀ * ‖consensusProj (seq n).x‖ ^ 2)) +
              ((c₂ + 2 * c₃ / (1 - σ)) * ((1 + σ) / 2) * θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2 +
                (c₂ + 2 * c₃ / (1 - σ)) * (4 * μ ^ 2 * α ^ 2 / (1 - σ)) *
                  ‖consensusProj (seq n).x‖ ^ 2 +
                (c₂ + 2 * c₃ / (1 - σ)) * (4 * α ^ 2 / (1 - σ)) *
                  ‖consensusProj (seq n).s‖ ^ 2 +
                c₃ * ((1 + σ) / 2) * ‖consensusProj (seq n).x‖ ^ 2) :=
            add_le_add hs_sq (hV_z.trans (add_le_add hz_mul le_rfl))
        _ = ((1 + σ) / 2 + (c₂ + 2 * c₃ / (1 - σ)) * (4 * α ^ 2 / (1 - σ))) *
              ‖consensusProj (seq n).s‖ ^ 2 +
              (2 * c₀ / (1 - σ) + (c₂ + 2 * c₃ / (1 - σ)) * ((1 + σ) / 2)) *
                (θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2) +
              (2 * c₀ / (1 - σ) + (c₂ + 2 * c₃ / (1 - σ)) * (4 * μ ^ 2 * α ^ 2 / (1 - σ)) +
                c₃ * ((1 + σ) / 2)) * ‖consensusProj (seq n).x‖ ^ 2 +
              (2 / (1 - σ)) * θ n ^ 2 * accGTPhi f g L τ θ seq n := by ring
        _ ≤ ρ * ‖consensusProj (seq n).s‖ ^ 2 +
              (c₂ * ρ) * (θ n ^ 2 * ‖consensusProj (seq n).z‖ ^ 2) +
              (c₃ * ρ) * ‖consensusProj (seq n).x‖ ^ 2 +
              (2 / (1 - σ)) * θ n ^ 2 * accGTPhi f g L τ θ seq n :=
            add_le_add (add_le_add (add_le_add hs_term hz_term) hx_term) le_rfl
        _ = ρ * V n + (2 / (1 - σ)) * θ n ^ 2 * accGTPhi f g L τ θ seq n := by
            dsimp only [V]; ring
    have hV_rec : ∀ m : ℕ,
        V m ≤ ρ ^ m * V 0 +
          (2 / (1 - σ)) *
            ∑ r ∈ Finset.range m, ρ ^ (m - 1 - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hsum_eq :
            ρ * ∑ r ∈ Finset.range m, ρ ^ (m - 1 - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r +
              θ m ^ 2 * accGTPhi f g L τ θ seq m =
            ∑ r ∈ Finset.range (m + 1), ρ ^ (m - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r := by
          rw [Finset.sum_range_succ, Finset.mul_sum]
          simp only [Nat.sub_self, pow_zero, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rw [← mul_assoc, ← mul_assoc, ← pow_succ', show m - 1 - r + 1 = m - r by omega]
        have h1 : V (m + 1) ≤ ρ ^ (m + 1) * V 0 +
            (2 / (1 - σ)) *
              (ρ * ∑ r ∈ Finset.range m, ρ ^ (m - 1 - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r +
                θ m ^ 2 * accGTPhi f g L τ θ seq m) := by
          have hm1 := (hstep m).trans (add_le_add (mul_le_mul_of_nonneg_left ihm hρ_nn) le_rfl)
          refine hm1.trans_eq ?_
          rw [pow_succ']
          ring
        simpa only [Nat.add_sub_cancel, hsum_eq] using h1
    have hV0 : V 0 = ‖consensusProj (seq 0).s‖ ^ 2 := by
      have hx0' : consensusProj (seq 0).x = 0 := hx₀
      have hz0' : consensusProj (seq 0).z = 0 := hx₀
      dsimp only [V]
      simp [hx0', hz0']
    have hV_k := hV_rec (k + 1)
    rw [Nat.add_sub_cancel, hV0] at hV_k
    have h1τ_ne : 1 + 1 / τ ≠ 0 := by positivity
    have hc1_3 : 2 / c₃ = (1 - σ) ^ 2 / (18 * (1 + 1 / τ) * L ^ 2) := by
      change 2 / (9 * (4 * L ^ 2 * (1 + 1 / τ)) / (1 - σ) ^ 2) = _
      field_simp [h1σ.ne', hL.ne', h1τ_ne]
      ring
    have hc2_3 : (2 / c₃) * (2 / (1 - σ)) = (1 - σ) / (9 * (1 + 1 / τ) * L ^ 2) := by
      rw [hc1_3]
      field_simp [h1σ.ne', hL.ne', h1τ_ne]
      ring
    have hbound_V : (2 / c₃) * V (k + 1) ≤
        C₁ * ρ ^ (k + 1) +
          C₂ * ∑ r ∈ Finset.range (k + 1), ρ ^ (k - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r := by
      refine (mul_le_mul_of_nonneg_left hV_k (by positivity : 0 ≤ 2 / c₃)).trans_eq ?_
      dsimp only [C₁, C₂]
      rw [mul_add, ← mul_assoc (2 / c₃) (2 / (1 - σ)), hc2_3, ← mul_assoc, hc1_3]
      ring
    have hx_le : ‖consensusProj (seq (k + 1)).x‖ ^ 2 ≤ (2 / c₃) * V (k + 1) := by
      have hV_nn : 0 ≤ V (k + 1) := by dsimp only [V]; positivity
      have h1 : c₃ * ‖consensusProj (seq (k + 1)).x‖ ^ 2 ≤ V (k + 1) := by
        dsimp only [V]
        linarith [sq_nonneg ‖consensusProj (seq (k + 1)).s‖,
          mul_nonneg hc₂_pos.le
            (mul_nonneg (sq_nonneg (θ (k + 1))) (sq_nonneg ‖consensusProj (seq (k + 1)).z‖))]
      have h2 : ‖consensusProj (seq (k + 1)).x‖ ^ 2 ≤ (1 / c₃) * V (k + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc₃_pos]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hc₃_pos.le) hV_nn)
    have hy_le : ‖consensusProj (seq (k + 1)).y‖ ^ 2 ≤ (2 / c₃) * V (k + 1) := by
      have hyn := norm_consensusProj_staticAccGTSeq_y_le g W μ α θ x₀ (k + 1)
        (hθ_pos (k + 1)).le (hθ_le (k + 1))
      dsimp only at hyn
      change ‖consensusProj (seq (k + 1)).y‖ ≤ _ at hyn
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
      set u := θ (k + 1) * ‖consensusProj (seq (k + 1)).z‖
      set v := ‖consensusProj (seq (k + 1)).x‖
      have hsq2 : (u + v) ^ 2 ≤
          2 * (θ (k + 1) ^ 2 * ‖consensusProj (seq (k + 1)).z‖ ^ 2 +
            ‖consensusProj (seq (k + 1)).x‖ ^ 2) := by
        have huv : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        exact huv.trans_eq (by dsimp only [u, v]; ring)
      have h3 : c₃ * (θ (k + 1) ^ 2 * ‖consensusProj (seq (k + 1)).z‖ ^ 2 +
            ‖consensusProj (seq (k + 1)).x‖ ^ 2) ≤ V (k + 1) := by
        dsimp only [V]
        have hz_le := mul_le_mul_of_nonneg_right hc3_le_c2
          (mul_nonneg (sq_nonneg (θ (k + 1))) (sq_nonneg ‖consensusProj (seq (k + 1)).z‖))
        linarith [sq_nonneg ‖consensusProj (seq (k + 1)).s‖]
      have h4 : θ (k + 1) ^ 2 * ‖consensusProj (seq (k + 1)).z‖ ^ 2 +
            ‖consensusProj (seq (k + 1)).x‖ ^ 2 ≤ (1 / c₃) * V (k + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc₃_pos]; linarith
      exact hsq1.trans (hsq2.trans ((mul_le_mul_of_nonneg_left h4 zero_le_two).trans_eq (by ring)))
    exact max_le (hy_le.trans hbound_V) (hx_le.trans hbound_V)
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hsub : Subsingleton (PiLp 2 fun _ : ι ↦ E) :=
      ⟨fun a b ↦ PiLp.ext fun i ↦ Subsingleton.elim (a i) (b i)⟩
    have hy0 : consensusProj (seq (k + 1)).y = 0 := @Subsingleton.elim _ hsub _ _
    have hx0' : consensusProj (seq (k + 1)).x = 0 := @Subsingleton.elim _ hsub _ _
    rw [hy0, hx0', norm_zero, sq, mul_zero, max_self]
    refine add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ ?_))
    exact mul_nonneg (mul_nonneg (pow_nonneg hρ_nn _) (sq_nonneg _))
      (accGTPhi_nonneg hf hτ θ seq r)

/-- Geometric consensus contraction bound for static accelerated gradient tracking under
`IsStaticWeightMatrix`. -/
theorem staticAccGT_consensus_geometric_bound
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    {G : SimpleGraph ι} {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsStaticWeightMatrix G W σ)
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ)))
    (θ : ℕ → ℝ) (hθ_pos : ∀ k, 0 < θ k) (hθ_mono : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0)
    (k : ℕ) :
    let seq := staticAccGTSeq g W μ α θ x₀
    let ρ := 1 - (1 - σ) / 4
    let C₁ := (1 - σ) ^ 2 / (18 * (1 + 1 / τ) * L ^ 2) * ‖consensusProj (seq 0).s‖ ^ 2
    let C₂ := (1 - σ) / (9 * (1 + 1 / τ) * L ^ 2)
    max (‖consensusProj (seq (k + 1)).y‖ ^ 2) (‖consensusProj (seq (k + 1)).x‖ ^ 2) ≤
      C₁ * ρ ^ (k + 1) +
        C₂ * ∑ r ∈ Finset.range (k + 1), ρ ^ (k - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r :=
  staticAccGT_consensus_geometric_bound_of_isConsensusGossipMatrix
    hf hW.isConsensusGossipMatrix hτ hα₀ hα θ hθ_pos hθ_mono hθ_le x₀ hx₀ k

end StaticConsensusGeometric

/-! ### 3. Nonstrongly Convex Consensus Weighted Sum Bound (`Lemma \ref{lemma6}`) -/

section NonstrongConsensusSum

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_range_succ_range_comm (K : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1), f j r =
      ∑ r ∈ Finset.range K, ∑ d ∈ Finset.range (K - r), f (r + d) r := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun r ↦ f K r),
      Finset.sum_range_succ (fun r ↦ ∑ d ∈ Finset.range (K + 1 - r), f (r + d) r)]
    simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, add_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [show K + 1 - r = (K - r) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel' hr.le]

private lemma sum_Icc_succ_range_comm {K : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1), f j r =
      ∑ r ∈ Finset.range K, ∑ k ∈ Finset.Icc (r + 1) K, f (k - 1) r := by
  rw [sum_range_succ_range_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
  have hsub : K + 1 - (r + 1) = K - r := by omega
  rw [hsub]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show r + 1 + d - 1 = r + d by omega]

private lemma staticAccGT_nonstrong_consensus_sum_raw
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    let ρ := 1 - (1 - σ) / 4
    let m := (Fintype.card ι : ℝ)
    max (∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      (16 * ρ) / (3 * m * L * (1 + 1 / τ) * (1 - σ)) * ‖consensusProj (seq 0).s‖ ^ 2 +
        32 / (3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2) *
          ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r := by
  intro seq ρ m
  have hL : 0 < L := hf.pos_L
  have h1σ : 0 < 1 - σ := sub_pos.mpr hW.sigma_lt_one
  have hρ_pos : 0 < ρ := by
    have : ρ = (3 + σ) / 4 := by dsimp only [ρ]; ring
    rw [this]; positivity [hW.nonneg_sigma]
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  set C₁ := (1 - σ) ^ 2 / (18 * (1 + 1 / τ) * L ^ 2) * ‖consensusProj (seq 0).s‖ ^ 2
  set C₂ := (1 - σ) / (9 * (1 + 1 / τ) * L ^ 2)
  have hbound : ∀ (u : ℕ → ℝ), u 0 = 0 →
      (∀ j : ℕ, u (j + 1) ≤ C₁ * ρ ^ (j + 1) +
        C₂ * ∑ r ∈ Finset.range (j + 1), ρ ^ (j - r) * θ r ^ 2 * accGTPhi f g L τ θ seq r) →
      ∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * u k ≤
        (16 * ρ) / (3 * m * L * (1 + 1 / τ) * (1 - σ)) * ‖consensusProj (seq 0).s‖ ^ 2 +
          32 / (3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2) *
            ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r := by
    intro u hu0 hu_succ
    rw [Finset.sum_range_succ', hu0, mul_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range K,
        L / (2 * m * θ (j + 1) ^ 2) * u (j + 1) ≤
          (C₁ * L / (2 * m)) * (ρ ^ (j + 1) / θ (j + 1) ^ 2) +
            (C₂ * L / (2 * m * ρ)) *
              ∑ r ∈ Finset.range (j + 1),
                (ρ ^ (j + 1) / θ (j + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) *
                  accGTPhi f g L τ θ seq r := fun j _ ↦ by
      refine (mul_le_mul_of_nonneg_left (hu_succ j) (by positivity)).trans_eq ?_
      rw [mul_add]
      congr 1
      · ring
      · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun (r : ℕ) hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hpow : ρ ^ (j + 1) / ρ ^ r = ρ * ρ ^ (j - r) := by
          rw [show j + 1 = (j - r) + 1 + r by omega, pow_add, pow_succ',
            mul_div_cancel_right₀ _ (pow_ne_zero r hρ_pos.ne')]
        have h2 : (C₂ * L / (2 * m * ρ)) *
              ((ρ ^ (j + 1) / θ (j + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) *
                accGTPhi f g L τ θ seq r) =
            (C₂ * L / (2 * m)) * ((ρ ^ (j + 1) / ρ ^ r) / ρ) *
              (θ r ^ 2 / θ (j + 1) ^ 2) * accGTPhi f g L τ θ seq r := by
          field_simp [hm_pos.ne', hρ_pos.ne', (hθ.pos (j + 1)).ne']
        rw [h2, hpow, mul_div_cancel_left₀ _ hρ_pos.ne']
        ring
    have hsum1 : ∑ j ∈ Finset.range K, L / (2 * m * θ (j + 1) ^ 2) * u (j + 1) ≤
        (C₁ * L / (2 * m)) * ∑ j ∈ Finset.range K, ρ ^ (j + 1) / θ (j + 1) ^ 2 +
          (C₂ * L / (2 * m * ρ)) *
            ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1),
              (ρ ^ (j + 1) / θ (j + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) *
                accGTPhi f g L τ θ seq r := by
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hfirst_sum : ∑ j ∈ Finset.range K, ρ ^ (j + 1) / θ (j + 1) ^ 2 ≤
        3 * ρ / (1 - ρ) ^ 3 := by
      have hbij : ∑ j ∈ Finset.range K, ρ ^ (j + 1) / θ (j + 1) ^ 2 =
          ∑ k ∈ Finset.Icc (0 + 1) K, ρ ^ k / θ k ^ 2 :=
        Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a _ b _ h ↦ by omega)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun j _ ↦ rfl)
      rw [hbij]
      simpa [hθ.zero_eq] using sum_rpow_div_theta_sq_le hρ_pos hρ_lt hθ 0 K
    have hsecond_sum :
        ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1),
          (ρ ^ (j + 1) / θ (j + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) * accGTPhi f g L τ θ seq r ≤
        (3 * ρ / (1 - ρ) ^ 3) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r := by
      rw [sum_Icc_succ_range_comm (fun j r ↦
        (ρ ^ (j + 1) / θ (j + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) * accGTPhi f g L τ θ seq r),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hsub_eq : ∑ k ∈ Finset.Icc (r + 1) K,
            (ρ ^ (k - 1 + 1) / θ (k - 1 + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) *
              accGTPhi f g L τ θ seq r =
          (θ r ^ 2 / ρ ^ r) * accGTPhi f g L τ θ seq r *
            ∑ k ∈ Finset.Icc (r + 1) K, ρ ^ k / θ k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [Nat.sub_add_cancel (by omega)]; ring
      rw [hsub_eq]
      have hcoeff_nn : 0 ≤ (θ r ^ 2 / ρ ^ r) * accGTPhi f g L τ θ seq r :=
        mul_nonneg (by positivity) (accGTPhi_nonneg hf hτ θ seq r)
      have hmul := mul_le_mul_of_nonneg_left
        (sum_rpow_div_theta_sq_le hρ_pos hρ_lt hθ r K) hcoeff_nn
      refine hmul.trans_eq ?_
      rw [pow_succ']
      field_simp [hθ.ne_zero r, pow_ne_zero r hρ_pos.ne']
      ring
    have h1_mul : (C₁ * L / (2 * m)) * ∑ j ∈ Finset.range K, ρ ^ (j + 1) / θ (j + 1) ^ 2 ≤
        (16 * ρ) / (3 * m * L * (1 + 1 / τ) * (1 - σ)) * ‖consensusProj (seq 0).s‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hfirst_sum (by positivity : 0 ≤ C₁ * L / (2 * m))).trans_eq
        ?_
      have h1ρ_eq : 1 - ρ = (1 - σ) / 4 := by dsimp only [ρ]; ring
      dsimp only [C₁]; rw [h1ρ_eq]
      field_simp [h1σ.ne', hL.ne', hm_pos.ne', (by positivity : 1 + 1 / τ ≠ 0)]
      ring
    have h2_mul : (C₂ * L / (2 * m * ρ)) *
          ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1),
            (ρ ^ (j + 1) / θ (j + 1) ^ 2) * (θ r ^ 2 / ρ ^ r) * accGTPhi f g L τ θ seq r ≤
        32 / (3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2) *
          ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r := by
      refine (mul_le_mul_of_nonneg_left hsecond_sum
        (by positivity : 0 ≤ C₂ * L / (2 * m * ρ))).trans_eq ?_
      have h1ρ_eq : 1 - ρ = (1 - σ) / 4 := by dsimp only [ρ]; ring
      dsimp only [C₂]; rw [h1ρ_eq]
      field_simp [h1σ.ne', hL.ne', hm_pos.ne', (by positivity : 1 + 1 / τ ≠ 0), hρ_pos.ne']
      ring
    exact hsum1.trans (add_le_add h1_mul h2_mul)
  have hgeo := fun j : ℕ ↦
    staticAccGT_consensus_geometric_bound_of_isConsensusGossipMatrix hf hW hτ hα₀ hα
      θ hθ.pos (fun k ↦ hθ.antitone (Nat.le_succ k)) hθ.le_one x₀ hx₀ j
  dsimp only at hgeo
  have hy0 : ‖consensusProj (seq 0).y‖ ^ 2 = 0 := by
    have h0 : (seq 0).y = x₀ := rfl
    rw [h0, hx₀, norm_zero, sq, mul_zero]
  have hx0_sq : ‖consensusProj (seq 0).x‖ ^ 2 = 0 := by
    have h0 : (seq 0).x = x₀ := rfl
    rw [h0, hx₀, norm_zero, sq, mul_zero]
  refine max_le
    (hbound (fun k ↦ ‖consensusProj (seq k).y‖ ^ 2) hy0 fun j ↦ (le_max_left _ _).trans (hgeo j))
    (hbound (fun k ↦ ‖consensusProj (seq k).x‖ ^ 2) hx0_sq fun j ↦
      (le_max_right _ _).trans (hgeo j))

/-- Tight rational consensus weighted sum bound for nonstrongly convex static accelerated
gradient tracking with `τ = (1 - σ) ^ 2 / 44`, preserving `4 * ρ / 33` and `8 / 33`. -/
theorem staticAccGT_nonstrong_consensus_sum_tight
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / ((1 - σ) ^ 2 / 44))))
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let τ := (1 - σ) ^ 2 / 44
    let seq := staticAccGTSeq g W 0 α θ x₀
    let ρ := 1 - (1 - σ) / 4
    let m := (Fintype.card ι : ℝ)
    max (∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      (4 * ρ * (1 - σ)) / (33 * m * L) * ‖consensusProj (seq 0).s‖ ^ 2 +
        8 / (33 * m * L) * ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r := by
  intro τ seq ρ m
  have hL : 0 < L := hf.pos_L
  have h1σ : 0 < 1 - σ := sub_pos.mpr hW.sigma_lt_one
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_pos : 0 < ρ := by
    have : ρ = (3 + σ) / 4 := by dsimp only [ρ]; ring
    rw [this]; positivity [hW.nonneg_sigma]
  have hraw := staticAccGT_nonstrong_consensus_sum_raw hf hW hτ hα₀ hα hθ x₀ hx₀ K
  dsimp only at hraw
  have h44 : 44 / (1 - σ) ^ 2 ≤ 1 + 1 / τ := by
    have hinv : 1 / τ = 44 / (1 - σ) ^ 2 := by dsimp only [τ]; rw [one_div_div]
    linarith
  have hc1_le : (16 * ρ) / (3 * m * L * (1 + 1 / τ) * (1 - σ)) ≤
      (4 * ρ * (1 - σ)) / (33 * m * L) := by
    have h1 : (16 * ρ) / (3 * m * L * (1 + 1 / τ) * (1 - σ)) ≤
        (16 * ρ) / (3 * m * L * (44 / (1 - σ) ^ 2) * (1 - σ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      gcongr
    refine h1.trans_eq ?_
    field_simp [h1σ.ne', hm_pos.ne', hL.ne']
    ring
  have hc2_le : 32 / (3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2) ≤ 8 / (33 * m * L) := by
    have h1 : 32 / (3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2) ≤
        32 / (3 * m * L * (44 / (1 - σ) ^ 2) * (1 - σ) ^ 2) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      gcongr
    refine h1.trans_eq ?_
    field_simp [h1σ.ne', hm_pos.ne', hL.ne']
    ring
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r :=
    Finset.sum_nonneg fun r _ ↦ accGTPhi_nonneg hf hτ θ seq r
  have h1 := mul_le_mul_of_nonneg_right hc1_le (sq_nonneg ‖consensusProj (seq 0).s‖)
  have h2 := mul_le_mul_of_nonneg_right hc2_le hsum_nn
  linarith

/-- Consensus weighted sum bound for nonstrongly convex static accelerated gradient tracking. -/
theorem staticAccGT_nonstrong_consensus_sum_le
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let seq := staticAccGTSeq g W 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    max (∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (K + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      16 / (3 * m * L * (1 + 1 / τ) * (1 - σ)) * ‖consensusProj (seq 0).s‖ ^ 2 +
        11 / (m * L * (1 + 1 / τ) * (1 - σ) ^ 2) *
          ∑ r ∈ Finset.range K, accGTPhi f g L τ θ seq r := by
  intro seq m
  have hL : 0 < L := hf.pos_L
  have h1σ : 0 < 1 - σ := sub_pos.mpr hW.sigma_lt_one
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hraw := staticAccGT_nonstrong_consensus_sum_raw hf hW hτ hα₀ hα hθ x₀ hx₀ K
  dsimp only at hraw
  set ρ := 1 - (1 - σ) / 4
  have hρ_le : ρ ≤ 1 := by dsimp only [ρ]; linarith
  have hc1_le : (16 * ρ) / (3 * m * L * (1 + 1 / τ) * (1 - σ)) ≤
      16 / (3 * m * L * (1 + 1 / τ) * (1 - σ)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hc2_le : 32 / (3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2) ≤
      11 / (m * L * (1 + 1 / τ) * (1 - σ) ^ 2) := by
    rw [show 3 * m * L * (1 + 1 / τ) * (1 - σ) ^ 2 =
        3 * (m * L * (1 + 1 / τ) * (1 - σ) ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 < m * L * (1 + 1 / τ) * (1 - σ) ^ 2 := by positivity
    nlinarith
  have hsum_nn := Finset.sum_nonneg fun r (_ : r ∈ Finset.range K) ↦ accGTPhi_nonneg hf hτ θ seq r
  have h1 := mul_le_mul_of_nonneg_right hc1_le (sq_nonneg ‖consensusProj (seq 0).s‖)
  have h2 := mul_le_mul_of_nonneg_right hc2_le hsum_nn
  linarith

end NonstrongConsensusSum

/-! ### 4. Strongly Convex Consensus Weighted Sum Bound -/

section StrongConsensusSum

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Consensus weighted sum bound for strongly convex static accelerated gradient tracking. -/
theorem staticAccGT_strong_consensus_sum_le
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ) {W : Matrix ι ι ℝ} {σ : ℝ} (hW : IsConsensusGossipMatrix W σ)
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ (1 - σ) ^ 3 / (80 * L * Real.sqrt (1 + 1 / τ)))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := staticAccGTSeq g W μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    max (∑ k ∈ Finset.range (K + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (K + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      4 * (1 - σ) / (27 * m * L * (1 + 1 / τ) * (1 - θ)) * ‖consensusProj (seq 0).s‖ ^ 2 +
        8 * θ ^ 2 / (27 * m * L * (1 + 1 / τ)) *
          ∑ r ∈ Finset.range K, accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1) := by
  intro θ seq m
  have hL : 0 < L := hf.pos_L
  have h1σ : 0 < 1 - σ := sub_pos.mpr hW.sigma_lt_one
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hE : Nontrivial E
  · have hμL : μ ≤ L := hf.mu_le_L
    have h1σ_le : 1 - σ ≤ 1 := by linarith [hW.nonneg_sigma]
    have hrad_ge : 1 ≤ Real.sqrt (1 + 1 / τ) :=
      Real.one_le_sqrt.mpr (by linarith [one_div_pos.mpr hτ])
    have hμα_le : μ * α ≤ (1 - σ) ^ 2 / 64 := by
      have h1 : α ≤ (1 - σ) ^ 2 / (80 * L) :=
        hα.trans (div_le_div₀ (by positivity) (by nlinarith) (by positivity)
          (le_mul_of_one_le_right (by positivity) hrad_ge))
      have h2 := mul_le_mul hμL h1 hα₀.le hL.le
      have h3 : L * ((1 - σ) ^ 2 / (80 * L)) = (1 - σ) ^ 2 / 80 := by field_simp [hL.ne']
      have h4 : (1 - σ) ^ 2 / 80 ≤ (1 - σ) ^ 2 / 64 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      linarith
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ (1 - σ) / 16 := by
      have hsq : Real.sqrt (μ * α) ≤ (1 - σ) / 8 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        linarith [show ((1 - σ) / 8) ^ 2 = (1 - σ) ^ 2 / 64 by ring]
      dsimp only [θ]; linarith
    have hθ_lt : θ < 1 := by linarith
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
    set ρ := 1 - (1 - σ) / 4
    have hρ_nn : 0 ≤ ρ := by
      have : ρ = (3 + σ) / 4 := by dsimp only [ρ]; ring
      rw [this]; positivity [hW.nonneg_sigma]
    have hρ_lt_one : ρ < 1 := by dsimp only [ρ]; linarith
    have h1θρ_ge : 3 * (1 - σ) / 16 ≤ 1 - θ - ρ := by dsimp only [ρ]; linarith
    have h1θρ_pos : 0 < 1 - θ - ρ := lt_of_lt_of_le (by positivity) h1θρ_ge
    have hq_nn : 0 ≤ ρ / (1 - θ) := div_nonneg hρ_nn h1θ_pos.le
    have hq_lt : ρ / (1 - θ) < 1 := (div_lt_one h1θ_pos).mpr (by linarith)
    set C₁ := (1 - σ) ^ 2 / (18 * (1 + 1 / τ) * L ^ 2) * ‖consensusProj (seq 0).s‖ ^ 2
    set C₂ := (1 - σ) / (9 * (1 + 1 / τ) * L ^ 2)
    have hbound : ∀ (u : ℕ → ℝ), u 0 = 0 →
        (∀ j : ℕ, u (j + 1) ≤ C₁ * ρ ^ (j + 1) +
          C₂ * ∑ r ∈ Finset.range (j + 1),
            ρ ^ (j - r) * θ ^ 2 * accGTPhi f g L τ (fun _ ↦ θ) seq r) →
        ∑ k ∈ Finset.range (K + 1), L / (2 * m * (1 - θ) ^ (k + 1)) * u k ≤
          4 * (1 - σ) / (27 * m * L * (1 + 1 / τ) * (1 - θ)) * ‖consensusProj (seq 0).s‖ ^ 2 +
            8 * θ ^ 2 / (27 * m * L * (1 + 1 / τ)) *
              ∑ r ∈ Finset.range K,
                accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1) := by
      intro u hu0 hu_succ
      rw [Finset.sum_range_succ', hu0, mul_zero, add_zero]
      have hterm : ∀ j ∈ Finset.range K,
          L / (2 * m * (1 - θ) ^ (j + 2)) * u (j + 1) ≤
            (C₁ * L * ρ / (2 * m * (1 - θ) ^ 2)) * (ρ / (1 - θ)) ^ j +
              (C₂ * L * θ ^ 2 / (2 * m)) *
                ∑ r ∈ Finset.range (j + 1),
                  (ρ / (1 - θ)) ^ (j - r) / (1 - θ) ^ (r + 2) *
                    accGTPhi f g L τ (fun _ ↦ θ) seq r := fun j _ ↦ by
        refine (mul_le_mul_of_nonneg_left (hu_succ j) (by positivity)).trans_eq ?_
        rw [mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [div_pow, show j + 2 = 2 + j by omega, pow_add, show j + 1 = 1 + j by omega, pow_add]
          field_simp [h1θ_pos.ne']
        · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun (r : ℕ) hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hexp : (1 - θ) ^ (j + 2) = (1 - θ) ^ (j - r) * (1 - θ) ^ (r + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp, show (ρ / (1 - θ)) ^ (j - r) = ρ ^ (j - r) / (1 - θ) ^ (j - r) by rw [div_pow]]
          field_simp [hm_pos.ne', h1θ_pos.ne']
      have hsum1 : ∑ j ∈ Finset.range K, L / (2 * m * (1 - θ) ^ (j + 2)) * u (j + 1) ≤
          (C₁ * L * ρ / (2 * m * (1 - θ) ^ 2)) * ∑ j ∈ Finset.range K, (ρ / (1 - θ)) ^ j +
            (C₂ * L * θ ^ 2 / (2 * m)) *
              ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1),
                (ρ / (1 - θ)) ^ (j - r) / (1 - θ) ^ (r + 2) *
                  accGTPhi f g L τ (fun _ ↦ θ) seq r := by
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hfirst : (C₁ * L * ρ / (2 * m * (1 - θ) ^ 2)) *
            ∑ j ∈ Finset.range K, (ρ / (1 - θ)) ^ j ≤
          4 * (1 - σ) / (27 * m * L * (1 + 1 / τ) * (1 - θ)) *
            ‖consensusProj (seq 0).s‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hq_nn hq_lt K)
          (by positivity : 0 ≤ C₁ * L * ρ / (2 * m * (1 - θ) ^ 2))
        have h2 : (C₁ * L * ρ / (2 * m * (1 - θ) ^ 2)) * (1 / (1 - ρ / (1 - θ))) =
            (C₁ * L * ρ) / (2 * m * (1 - θ) * (1 - θ - ρ)) := by
          field_simp [h1θ_pos.ne', h1θρ_pos.ne']
        have h3 : (C₁ * L * ρ) / (2 * m * (1 - θ) * (1 - θ - ρ)) ≤
            (C₁ * L * 1) / (2 * m * (1 - θ) * (3 * (1 - σ) / 16)) :=
          div_le_div₀ (by positivity [hτ.le])
            (mul_le_mul_of_nonneg_left hρ_lt_one.le (by positivity [hτ.le]))
            (by positivity) (mul_le_mul_of_nonneg_left h1θρ_ge (by positivity))
        have h4 : (C₁ * L * 1) / (2 * m * (1 - θ) * (3 * (1 - σ) / 16)) =
            4 * (1 - σ) / (27 * m * L * (1 + 1 / τ) * (1 - θ)) *
              ‖consensusProj (seq 0).s‖ ^ 2 := by
          dsimp only [C₁]
          field_simp [h1σ.ne', hm_pos.ne', hL.ne', (by positivity : 1 + 1 / τ ≠ 0), h1θ_pos.ne']
          ring
        linarith
      have hsecond : (C₂ * L * θ ^ 2 / (2 * m)) *
            ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1),
              (ρ / (1 - θ)) ^ (j - r) / (1 - θ) ^ (r + 2) *
                accGTPhi f g L τ (fun _ ↦ θ) seq r ≤
          8 * θ ^ 2 / (27 * m * L * (1 + 1 / τ)) *
            ∑ r ∈ Finset.range K,
              accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1) := by
        rw [sum_range_succ_range_comm K (fun j r ↦
          (ρ / (1 - θ)) ^ (j - r) / (1 - θ) ^ (r + 2) *
            accGTPhi f g L τ (fun _ ↦ θ) seq r)]
        have hinner : ∀ r ∈ Finset.range K,
            ∑ d ∈ Finset.range (K - r),
              (ρ / (1 - θ)) ^ (r + d - r) / (1 - θ) ^ (r + 2) *
                accGTPhi f g L τ (fun _ ↦ θ) seq r ≤
            (16 / (3 * (1 - σ))) *
              (accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1)) := fun r _ ↦ by
          have hfactor : ∑ d ∈ Finset.range (K - r),
                (ρ / (1 - θ)) ^ (r + d - r) / (1 - θ) ^ (r + 2) *
                  accGTPhi f g L τ (fun _ ↦ θ) seq r =
              (accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 2)) *
                ∑ d ∈ Finset.range (K - r), (ρ / (1 - θ)) ^ d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Nat.add_sub_cancel_left]; ring
          have hphi_nn := accGTPhi_nonneg hf hτ (fun _ ↦ θ) seq r
          have h1 := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hq_nn hq_lt (K - r))
            (by positivity : 0 ≤ accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 2))
          have h2 : (accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 2)) *
                (1 / (1 - ρ / (1 - θ))) =
              (1 / (1 - θ - ρ)) *
                (accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1)) := by
            rw [pow_succ']
            field_simp [h1θ_pos.ne', h1θρ_pos.ne']
          have h3 : 1 / (1 - θ - ρ) ≤ 16 / (3 * (1 - σ)) := by
            rw [div_le_div_iff₀ h1θρ_pos (by positivity)]; linarith
          have h4 := mul_le_mul_of_nonneg_right h3
            (by positivity : 0 ≤ accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1))
          exact hfactor.le.trans ((h1.trans_eq h2).trans h4)
        have hsum_in : ∑ r ∈ Finset.range K, ∑ d ∈ Finset.range (K - r),
              (ρ / (1 - θ)) ^ (r + d - r) / (1 - θ) ^ (r + 2) *
                accGTPhi f g L τ (fun _ ↦ θ) seq r ≤
            (16 / (3 * (1 - σ))) * ∑ r ∈ Finset.range K,
              accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
        refine (mul_le_mul_of_nonneg_left hsum_in
          (by positivity : 0 ≤ C₂ * L * θ ^ 2 / (2 * m))).trans_eq ?_
        dsimp only [C₂]
        field_simp [h1σ.ne', hm_pos.ne', hL.ne', (by positivity : 1 + 1 / τ ≠ 0)]
        ring
      linarith
    have hgeo := fun j : ℕ ↦
      staticAccGT_consensus_geometric_bound_of_isConsensusGossipMatrix hf hW hτ hα₀ hα
        (fun _ ↦ θ) (fun _ ↦ hθ_pos) (fun _ ↦ le_rfl) (fun _ ↦ hθ_lt.le) x₀ hx₀ j
    dsimp only at hgeo
    have hy0 : ‖consensusProj (seq 0).y‖ ^ 2 = 0 := by
      have h0 : (seq 0).y = x₀ := rfl
      rw [h0, hx₀, norm_zero, sq, mul_zero]
    have hx0_sq : ‖consensusProj (seq 0).x‖ ^ 2 = 0 := by
      have h0 : (seq 0).x = x₀ := rfl
      rw [h0, hx₀, norm_zero, sq, mul_zero]
    refine max_le
      (hbound (fun k ↦ ‖consensusProj (seq k).y‖ ^ 2) hy0 fun j ↦
        (le_max_left _ _).trans (hgeo j))
      (hbound (fun k ↦ ‖consensusProj (seq k).x‖ ^ 2) hx0_sq fun j ↦
        (le_max_right _ _).trans (hgeo j))
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hsub : Subsingleton (PiLp 2 fun _ : ι ↦ E) :=
      ⟨fun a b ↦ PiLp.ext fun i ↦ Subsingleton.elim (a i) (b i)⟩
    have hs0 : consensusProj (seq 0).s = 0 := @Subsingleton.elim _ hsub _ _
    have hphi0 : ∀ r, accGTPhi f g L τ (fun _ ↦ θ) seq r = 0 := fun r ↦ by
      rw [accGTPhi_apply]
      have hb : bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y = 0 := by
        rw [bregmanDiv_apply, Finset.sum_eq_zero (fun i _ ↦ ?_), mul_zero]
        simp only [Subsingleton.elim (agentAvg (seq (r + 1)).x) ((seq (r + 1)).y i),
          sub_self, inner_zero_right]
      have hz : agentAvg (seq (r + 1)).z - agentAvg (seq r).z = 0 := Subsingleton.elim _ _
      rw [hb, hz, norm_zero]; ring
    have hy_sum : ∑ k ∈ Finset.range (K + 1),
        L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).y‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [@Subsingleton.elim _ hsub (consensusProj (seq k).y) 0,
          norm_zero, sq, mul_zero, mul_zero]
    have hx_sum : ∑ k ∈ Finset.range (K + 1),
        L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [@Subsingleton.elim _ hsub (consensusProj (seq k).x) 0,
          norm_zero, sq, mul_zero, mul_zero]
    rw [hy_sum, hx_sum, max_self, hs0, norm_zero, sq, mul_zero, mul_zero, zero_add]
    have hr_sum : ∑ r ∈ Finset.range K,
        accGTPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hphi0 r, zero_div]
    rw [hr_sum, mul_zero]

end StrongConsensusSum

end Papers.arxiv_2104_02596

end
