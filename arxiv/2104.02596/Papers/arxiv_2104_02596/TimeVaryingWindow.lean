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
# Windowed Consensus Error Analysis over Time-Varying Graphs

Consensus Lyapunov energy `tvPhi`, stacked gradient difference bounds, abstract time-varying
consensus weight sequences, and `γ`-step windowed Duhamel consensus norm bounds
(`Lemma \ref{lemma1}`) for accelerated gradient tracking over time-varying graphs,
formalized in Lean under standard Lean axioms.

## Main declarations

* **Consensus energy and gradient difference bound**: `Papers.arxiv_2104_02596.tvPhi`,
  `Papers.arxiv_2104_02596.tvPhi_nonneg`,
  `Papers.arxiv_2104_02596.norm_aggregateGrad_tv_sub_sq_le`.
* **Abstract time-varying consensus sequences**:
  `Papers.arxiv_2104_02596.IsTimeVaryingConsensusSeq`,
  `Papers.arxiv_2104_02596.IsTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.IsTimeVaryingWeightSeq.isTimeVaryingConsensusSeq`,
  `Papers.arxiv_2104_02596.IsTimeVaryingWeightTriple.isTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.norm_consensusProj_tvWindowProd_le_of_isTimeVaryingConsensusSeq`.
* **Windowed Duhamel consensus bounds**:
  `Papers.arxiv_2104_02596.consensusProj_tvAccGTSeq_s_window`,
  `Papers.arxiv_2104_02596.consensusProj_tvAccGTSeq_x_window`,
  `Papers.arxiv_2104_02596.consensusProj_tvAccGTSeq_z_window`,
  `Papers.arxiv_2104_02596.tvAccGT_window_consensus_bounds_of_isTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.tvAccGT_window_consensus_bounds`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Section 4.3:

* Section 4.3, Lemma 1, equations–:
  `tvPhi`, `norm_aggregateGrad_tv_sub_sq_le`, `consensusProj_tvAccGTSeq_s_window`,
  `consensusProj_tvAccGTSeq_x_window`, `consensusProj_tvAccGTSeq_z_window`,
  `tvAccGT_window_consensus_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Elementary Algebraic and Transition Product Helpers -/

section Helpers

private lemma norm_add_sq_le_tau {E : Type*} [NormedAddCommGroup E]
    {τ : ℝ} (hτ : 0 < τ) (u v : E) :
    ‖u + v‖ ^ 2 ≤ (1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hsq : 0 ≤ (τ * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ τ * ((1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) := by
    have heq : τ * ((1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) =
        (τ * ‖u‖ - ‖v‖) ^ 2 := by
      field_simp [hτ.ne']
      ring
    linarith
  have hdiff : 0 ≤ (1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 :=
    nonneg_of_mul_nonneg_right hmul hτ
  linarith

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 := norm_add_sq_le_tau zero_lt_one u v
  linarith

private lemma sq_add_mul_le_of_lt_one {σ b S : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) :
    (σ * b + S) ^ 2 ≤ ((1 + σ) / 2) * b ^ 2 + (2 / (1 - σ)) * S ^ 2 := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have h1σ2 : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hterm1 : 0 ≤ σ ^ 2 * (1 - σ) ^ 2 * b ^ 2 := by positivity
  have hterm2 : 0 ≤ 2 * σ * ((1 - σ) * b - S) ^ 2 := by positivity
  have hterm3 : 0 ≤ (1 - σ ^ 2) * ((1 - σ) * b) ^ 2 := by positivity
  have hterm4 : 0 ≤ 2 * S ^ 2 := by positivity
  have hmul : 0 ≤ 2 * (1 - σ) * (((1 + σ) / 2) * b ^ 2 + (2 / (1 - σ)) * S ^ 2 -
      (σ * b + S) ^ 2) := by
    have hid : 2 * (1 - σ) * (((1 + σ) / 2) * b ^ 2 + (2 / (1 - σ)) * S ^ 2 -
        (σ * b + S) ^ 2) =
        σ ^ 2 * (1 - σ) ^ 2 * b ^ 2 + 2 * σ * ((1 - σ) * b - S) ^ 2 +
          (1 - σ ^ 2) * ((1 - σ) * b) ^ 2 + 2 * S ^ 2 := by
      field_simp [h1σ.ne']
      ring
    linarith
  have hdiff : 0 ≤ ((1 + σ) / 2) * b ^ 2 + (2 / (1 - σ)) * S ^ 2 - (σ * b + S) ^ 2 :=
    nonneg_of_mul_nonneg_right hmul (by linarith)
  linarith

private lemma transitionProd_shift_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (s d : ℕ) :
    Matrix.transitionProd (fun t ↦ W (t + 1)) s d = Matrix.transitionProd W (s + 1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Matrix.transitionProd_succ, Matrix.transitionProd_succ, ih, Nat.add_right_comm]

private lemma timeVaryingTransition_shift_succ_eq_tvWindowProd {ι : Type*} [Fintype ι]
    [DecidableEq ι] (W : ℕ → Matrix ι ι ℝ) {k s : ℕ} (hs : s ≤ k + 1) :
    Matrix.timeVaryingTransition (fun t ↦ W (t + 1)) k s =
      tvWindowProd W (k + 1) (k + 1 - s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · simp
  · have hle : s ≤ k := Nat.lt_succ_iff.mp hs_lt
    rw [Matrix.timeVaryingTransition_of_le _ hle, transitionProd_shift_succ,
      tvWindowProd_eq_transitionProd W (by omega : k + 1 - s ≤ k + 2)]
    congr 1
    omega

private lemma transitionProd_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℕ → ℝ) (W : ℕ → Matrix ι ι ℝ) (s d : ℕ) :
    Matrix.transitionProd (fun t ↦ c t • W t) s d =
      (∏ t ∈ Finset.Ico s (s + d), c t) • Matrix.transitionProd W s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Matrix.transitionProd_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right s d), mul_comm (c (s + d)),
      Matrix.transitionProd_succ]

private lemma timeVaryingTransition_smul_eq_tvWindowProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℕ → ℝ) (W : ℕ → Matrix ι ι ℝ) {k s : ℕ} (hs : s ≤ k + 1) :
    Matrix.timeVaryingTransition (fun t ↦ c t • W t) k s =
      (∏ t ∈ Finset.Ico s (k + 1), c t) • tvWindowProd W k (k + 1 - s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · simp
  · have hle : s ≤ k := Nat.lt_succ_iff.mp hs_lt
    have htw := tvWindowProd_eq_transitionProd W (Nat.sub_le (k + 1) s)
    rw [show k + 1 - (k + 1 - s) = s by omega] at htw
    rw [Matrix.timeVaryingTransition_of_le _ hle, transitionProd_smul,
      show s + (k + 1 - s) = k + 1 by omega, htw]

private lemma prod_Ico_le_one_of_nonneg {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1)
    (a b : ℕ) : ∏ t ∈ Finset.Ico a b, c t ≤ 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases le_or_gt a b with hab | hab
    · rw [Finset.prod_Ico_succ_top hab]
      calc (∏ t ∈ Finset.Ico a b, c t) * c b
          ≤ 1 * 1 := mul_le_mul ih (hc₁ b) (hc₀ b) zero_le_one
        _ = 1 := one_mul 1
    · rw [Finset.Ico_eq_empty (by omega)]
      simp

private lemma norm_consensusProj_kronIdMap_smul_tvWindowProd_le
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ t, W t ∈ doublyStochastic ℝ ι)
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1)
    {k s : ℕ} (hs : s ≤ k + 1) (v : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap
        (Matrix.timeVaryingTransition (fun t ↦ c t • W t) k s) v)‖ ≤
      ‖consensusProj v‖ := by
  rw [timeVaryingTransition_smul_eq_tvWindowProd c W hs, Matrix.kronIdMap_smul,
    LinearMap.smul_apply, consensusProj_smul, norm_smul]
  have hp₀ : 0 ≤ ∏ t ∈ Finset.Ico s (k + 1), c t :=
    Finset.prod_nonneg fun t _ ↦ hc₀ t
  have hp₁ : ∏ t ∈ Finset.Ico s (k + 1), c t ≤ 1 :=
    prod_Ico_le_one_of_nonneg hc₀ hc₁ s (k + 1)
  rw [Real.norm_of_nonneg hp₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp₁).trans
    (norm_consensusProj_tvWindowProd_nonexpansive hW (by omega : k + 1 - s ≤ k + 1) v)

private lemma consensusProj_sum {ι E α : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Finset α)
    (f : α → PiLp 2 fun _ : ι ↦ E) :
    consensusProj (∑ x ∈ s, f x) = ∑ x ∈ s, consensusProj (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, consensusProj_add, ih, Finset.sum_insert ha]

lemma norm_consensusProj_eq_zero_of_isEmpty_or_subsingleton
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : IsEmpty ι ∨ Subsingleton E) (v : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj v‖ = 0 := by
  have hsub : Subsingleton (PiLp 2 fun _ : ι ↦ E) := by
    rcases h with hι | hE
    · exact ⟨fun a b ↦ by ext i; exact isEmptyElim i⟩
    · exact ⟨fun a b ↦ by ext i; exact Subsingleton.elim _ _⟩
  rw [Subsingleton.elim (consensusProj v) 0, norm_zero]

lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using h

end Helpers

/-! ### 2. Consensus Energy and Gradient Difference Bound -/

section ConsensusEnergy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Windowed consensus energy term `\Phi^r` from the time-varying consensus analysis. -/
def tvPhi (f : ι → E → ℝ) (g : ι → E → E) (L τ : ℝ) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ) : ℝ :=
  2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
      bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
    2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
      ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2

theorem tvPhi_def (f : ι → E → ℝ) (g : ι → E → E) (L τ : ℝ) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ) :
    tvPhi f g L τ θ seq r =
      2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
          bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
        2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
          ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := rfl

@[simp, grind =]
theorem tvPhi_apply (f : ι → E → ℝ) (g : ι → E → E) (L τ : ℝ) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ) :
    tvPhi f g L τ θ seq r =
      2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
          bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y +
        2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
          ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := rfl

/-- Nonnegativity of `tvPhi` for convex `L`-smooth objectives and positive `τ`. -/
theorem tvPhi_nonneg {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g) {τ : ℝ} (hτ : 0 < τ)
    (θ : ℕ → ℝ) (seq : ℕ → AccGTIterate ι E) (r : ℕ) :
    0 ≤ tvPhi f g L τ θ seq r := by
  have hb := bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq (r + 1)).y
  have hL := hf.nonneg_L
  have h1 : 0 ≤ 1 + τ := by positivity
  have h2 : 0 ≤ 1 + 1 / τ := by positivity
  have ht1 : 0 ≤ 2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
      bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y := by positivity
  have ht2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ) *
      ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := by positivity
  exact add_nonneg ht1 ht2

/-- Upper bound on the squared aggregate gradient difference `‖∇f(y^{r+1}) - ∇f(y^r)‖^2` in
terms of `tvPhi` and the consensus disagreement norms at iteration `r`. -/
theorem norm_aggregateGrad_tv_sub_sq_le [DecidableEq ι]
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g)
    (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (r : ℕ) (hW₃ : ∀ j, ∑ i, W₃ r i j = 1)
    {τ : ℝ} (hτ : 0 < τ) (α : ℝ) {θ : ℕ → ℝ} (hθ₀ : 0 < θ r) (hθ₁ : θ r ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ ^ 2 ≤
      θ r ^ 2 * tvPhi f g L τ θ seq r +
        4 * L ^ 2 * (1 + 1 / τ) *
          (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
  intro seq
  set xBar1 := agentAvg (seq (r + 1)).x
  set yBar0 := agentAvg (seq r).y
  have hpoint : ∀ i : ι, ‖g i ((seq (r + 1)).y i) - g i ((seq r).y i)‖ ^ 2 ≤
      (1 + τ) * ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
        2 * L ^ 2 * (1 + 1 / τ) *
          (‖xBar1 - yBar0‖ ^ 2 + ‖(seq r).y i - yBar0‖ ^ 2) := fun i ↦ by
    have hsplit : g i ((seq (r + 1)).y i) - g i ((seq r).y i) =
        (g i ((seq (r + 1)).y i) - g i xBar1) + (g i xBar1 - g i ((seq r).y i)) := by abel
    have h1 := norm_add_sq_le_tau hτ
      (g i ((seq (r + 1)).y i) - g i xBar1) (g i xBar1 - g i ((seq r).y i))
    rw [← hsplit] at h1
    rw [norm_sub_rev (g i ((seq (r + 1)).y i)) (g i xBar1)] at h1
    have hlip : ‖g i xBar1 - g i ((seq r).y i)‖ ^ 2 ≤
        L ^ 2 * ‖xBar1 - (seq r).y i‖ ^ 2 := by
      have hL := hf.lipschitz_grad i xBar1 ((seq r).y i)
      calc ‖g i xBar1 - g i ((seq r).y i)‖ ^ 2
          ≤ (L * ‖xBar1 - (seq r).y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
        _ = L ^ 2 * ‖xBar1 - (seq r).y i‖ ^ 2 := by ring
    have h2 : ‖xBar1 - (seq r).y i‖ ^ 2 ≤
        2 * (‖xBar1 - yBar0‖ ^ 2 + ‖(seq r).y i - yBar0‖ ^ 2) := by
      have hsp : xBar1 - (seq r).y i = (xBar1 - yBar0) + (yBar0 - (seq r).y i) := by abel
      have hnr : ‖yBar0 - (seq r).y i‖ = ‖(seq r).y i - yBar0‖ := norm_sub_rev _ _
      calc ‖xBar1 - (seq r).y i‖ ^ 2
          = ‖(xBar1 - yBar0) + (yBar0 - (seq r).y i)‖ ^ 2 := by rw [hsp]
        _ ≤ 2 * (‖xBar1 - yBar0‖ ^ 2 + ‖yBar0 - (seq r).y i‖ ^ 2) := norm_add_sq_le_two _ _
        _ = 2 * (‖xBar1 - yBar0‖ ^ 2 + ‖(seq r).y i - yBar0‖ ^ 2) := by rw [hnr]
    have h1τ : 0 ≤ 1 + 1 / τ := by positivity
    calc ‖g i ((seq (r + 1)).y i) - g i ((seq r).y i)‖ ^ 2
        ≤ (1 + τ) * ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
            (1 + 1 / τ) * ‖g i xBar1 - g i ((seq r).y i)‖ ^ 2 := h1
      _ ≤ (1 + τ) * ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
            (1 + 1 / τ) * (L ^ 2 * ‖xBar1 - (seq r).y i‖ ^ 2) := by gcongr
      _ ≤ (1 + τ) * ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
            (1 + 1 / τ) * (L ^ 2 * (2 * (‖xBar1 - yBar0‖ ^ 2 + ‖(seq r).y i - yBar0‖ ^ 2))) := by
          gcongr
      _ = (1 + τ) * ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
            2 * L ^ 2 * (1 + 1 / τ) * (‖xBar1 - yBar0‖ ^ 2 + ‖(seq r).y i - yBar0‖ ^ 2) := by
          ring
  have hsum : ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ ^ 2 ≤
      (1 + τ) * ∑ i : ι, ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
        2 * L ^ 2 * (1 + 1 / τ) *
          ((Fintype.card ι : ℝ) * ‖xBar1 - yBar0‖ ^ 2 +
            ∑ i : ι, ‖(seq r).y i - yBar0‖ ^ 2) := by
    rw [norm_aggregateGrad_sub_sq]
    calc ∑ i : ι, ‖g i ((seq (r + 1)).y i) - g i ((seq r).y i)‖ ^ 2
        ≤ ∑ i : ι, ((1 + τ) * ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
            2 * L ^ 2 * (1 + 1 / τ) * (‖xBar1 - yBar0‖ ^ 2 + ‖(seq r).y i - yBar0‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = (1 + τ) * ∑ i : ι, ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
            2 * L ^ 2 * (1 + 1 / τ) *
              ((Fintype.card ι : ℝ) * ‖xBar1 - yBar0‖ ^ 2 +
                ∑ i : ι, ‖(seq r).y i - yBar0‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
  have hbreg : (1 + τ) * ∑ i : ι, ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 ≤
      θ r ^ 2 * (2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
        bregmanDiv f g xBar1 (seq (r + 1)).y) := by
    have hbd := sum_norm_grad_sub_le_bregmanDiv hf xBar1 (seq (r + 1)).y
    have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 1 + τ)
    have hθ_ne : θ r ≠ 0 := hθ₀.ne'
    calc (1 + τ) * ∑ i : ι, ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2
        ≤ (1 + τ) * (2 * (Fintype.card ι : ℝ) * L * bregmanDiv f g xBar1 (seq (r + 1)).y) := hmul
      _ = θ r ^ 2 * (2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
            bregmanDiv f g xBar1 (seq (r + 1)).y) := by
          field_simp [hθ_ne]
  have hx_sub_y : xBar1 - yBar0 = θ r • (agentAvg (seq (r + 1)).z - agentAvg (seq r).z) := by
    have hx1 : xBar1 = θ r • agentAvg (seq (r + 1)).z + (1 - θ r) • agentAvg (seq r).x := by
      simp only [xBar1, seq, tvAccGTSeq_succ_x, agentAvg_add, agentAvg_smul,
        agentAvg_kronIdMap_of_colSum_one hW₃]
    have hy0 : yBar0 = θ r • agentAvg (seq r).z + (1 - θ r) • agentAvg (seq r).x :=
      agentAvg_tvAccGTSeq_y g W₁ W₂ W₃ μ α θ x₀ r
    rw [hx1, hy0]
    module
  have hnorm_xy : (Fintype.card ι : ℝ) * ‖xBar1 - yBar0‖ ^ 2 =
      θ r ^ 2 * ((Fintype.card ι : ℝ) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) := by
    rw [hx_sub_y, norm_smul, Real.norm_of_nonneg hθ₀.le]
    ring
  have hy_proj : ∑ i : ι, ‖(seq r).y i - yBar0‖ ^ 2 ≤
      2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
    rw [← norm_consensusProj_sq_eq_sum]
    have hyc := norm_consensusProj_tvAccGTSeq_y_le g W₁ W₂ W₃ μ α θ x₀ r hθ₀.le hθ₁
    have h2 : (θ r * ‖consensusProj (seq r).z‖ + ‖consensusProj (seq r).x‖) ^ 2 ≤
        2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
      nlinarith [sq_nonneg (θ r * ‖consensusProj (seq r).z‖ - ‖consensusProj (seq r).x‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hyc 2).trans h2
  have hL2τ : 0 ≤ 2 * L ^ 2 * (1 + 1 / τ) := by positivity
  rw [hnorm_xy] at hsum
  calc ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ ^ 2
      ≤ (1 + τ) * ∑ i : ι, ‖g i xBar1 - g i ((seq (r + 1)).y i)‖ ^ 2 +
          2 * L ^ 2 * (1 + 1 / τ) *
            (θ r ^ 2 * ((Fintype.card ι : ℝ) *
                ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) +
              ∑ i : ι, ‖(seq r).y i - yBar0‖ ^ 2) := hsum
    _ ≤ θ r ^ 2 * (2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2 *
            bregmanDiv f g xBar1 (seq (r + 1)).y) +
          2 * L ^ 2 * (1 + 1 / τ) *
            (θ r ^ 2 * ((Fintype.card ι : ℝ) *
                ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) +
              2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 +
                ‖consensusProj (seq r).x‖ ^ 2)) := by
          gcongr
    _ = θ r ^ 2 * tvPhi f g L τ θ seq r +
          4 * L ^ 2 * (1 + 1 / τ) *
            (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
          simp only [tvPhi_apply, xBar1]
          ring

end ConsensusEnergy

/-! ### 3. Abstract Time-Varying Consensus Sequences -/

section ConsensusSeq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Abstract time-varying consensus weight sequence: doubly stochastic matrices whose
`γ`-step backward window products contract toward `Matrix.completeConsensus ι` by `σγ < 1`. -/
def IsTimeVaryingConsensusSeq (W : ℕ → Matrix ι ι ℝ) (γ : ℕ) (σγ : ℝ) : Prop :=
  1 ≤ γ ∧ (∀ k, W k ∈ doublyStochastic ℝ ι) ∧ 0 ≤ σγ ∧ σγ < 1 ∧
    (∀ k, γ - 1 ≤ k → ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ)

theorem isTimeVaryingConsensusSeq_def (W : ℕ → Matrix ι ι ℝ) (γ : ℕ) (σγ : ℝ) :
    IsTimeVaryingConsensusSeq W γ σγ =
      (1 ≤ γ ∧ (∀ k, W k ∈ doublyStochastic ℝ ι) ∧ 0 ≤ σγ ∧ σγ < 1 ∧
        (∀ k, γ - 1 ≤ k → ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ)) := rfl

@[simp, grind =]
theorem isTimeVaryingConsensusSeq_iff {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ} :
    IsTimeVaryingConsensusSeq W γ σγ ↔
      1 ≤ γ ∧ (∀ k, W k ∈ doublyStochastic ℝ ι) ∧ 0 ≤ σγ ∧ σγ < 1 ∧
        (∀ k, γ - 1 ≤ k → ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ) := Iff.rfl

namespace IsTimeVaryingConsensusSeq

theorem one_le {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusSeq W γ σγ) : 1 ≤ γ := h.1

theorem mem_doublyStochastic {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusSeq W γ σγ) (k : ℕ) : W k ∈ doublyStochastic ℝ ι := h.2.1 k

theorem nonneg_sigma {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusSeq W γ σγ) : 0 ≤ σγ := h.2.2.1

theorem sigma_lt_one {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusSeq W γ σγ) : σγ < 1 := h.2.2.2.1

theorem norm_sub_le {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusSeq W γ σγ) (k : ℕ) (hk : γ - 1 ≤ k) :
    ‖tvWindowProd W k γ - Matrix.completeConsensus ι‖ ≤ σγ := h.2.2.2.2 k hk

end IsTimeVaryingConsensusSeq

/-- Every `IsTimeVaryingWeightSeq` is an `IsTimeVaryingConsensusSeq`. -/
theorem IsTimeVaryingWeightSeq.isTimeVaryingConsensusSeq
    {G : ℕ → SimpleGraph ι} {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightSeq G W γ σγ) :
    IsTimeVaryingConsensusSeq W γ σγ :=
  ⟨hW.one_le, hW.mem_doublyStochastic, hW.nonneg_sigma, hW.sigma_lt_one, hW.norm_sub_le⟩

/-- Triple of time-varying consensus weight sequences `(W₁, W₂, W₃)` with shared period `γ`
and contraction factor `σγ`. -/
def IsTimeVaryingConsensusTriple (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (γ : ℕ) (σγ : ℝ) : Prop :=
  IsTimeVaryingConsensusSeq W₁ γ σγ ∧ IsTimeVaryingConsensusSeq W₂ γ σγ ∧
    IsTimeVaryingConsensusSeq W₃ γ σγ

theorem isTimeVaryingConsensusTriple_def (W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ) (γ : ℕ) (σγ : ℝ) :
    IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ =
      (IsTimeVaryingConsensusSeq W₁ γ σγ ∧ IsTimeVaryingConsensusSeq W₂ γ σγ ∧
        IsTimeVaryingConsensusSeq W₃ γ σγ) := rfl

@[simp, grind =]
theorem isTimeVaryingConsensusTriple_iff {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ} :
    IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ ↔
      IsTimeVaryingConsensusSeq W₁ γ σγ ∧ IsTimeVaryingConsensusSeq W₂ γ σγ ∧
        IsTimeVaryingConsensusSeq W₃ γ σγ := Iff.rfl

namespace IsTimeVaryingConsensusTriple

theorem seq₁ {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingConsensusSeq W₁ γ σγ := h.1

theorem seq₂ {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingConsensusSeq W₂ γ σγ := h.2.1

theorem seq₃ {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (h : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingConsensusSeq W₃ γ σγ := h.2.2

end IsTimeVaryingConsensusTriple

/-- Every `IsTimeVaryingWeightTriple` is an `IsTimeVaryingConsensusTriple`. -/
theorem IsTimeVaryingWeightTriple.isTimeVaryingConsensusTriple
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ) :
    IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ :=
  ⟨hW.seq₁.isTimeVaryingConsensusSeq, hW.seq₂.isTimeVaryingConsensusSeq,
    hW.seq₃.isTimeVaryingConsensusSeq⟩

/-- `γ`-step window consensus contraction for `IsTimeVaryingConsensusSeq`. -/
theorem norm_consensusProj_tvWindowProd_le_of_isTimeVaryingConsensusSeq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ} (hW : IsTimeVaryingConsensusSeq W γ σγ)
    {k : ℕ} (hk : γ - 1 ≤ k) (v : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap (tvWindowProd W k γ) v)‖ ≤ σγ * ‖consensusProj v‖ :=
  (norm_consensusProj_kronIdMap_le
    (tvWindowProd_mem_doublyStochastic hW.mem_doublyStochastic k γ) v).trans
    (mul_le_mul_of_nonneg_right (hW.norm_sub_le k hk) (norm_nonneg _))

end ConsensusSeq

section WindowedConsensus

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem consensusProj_tvAccGTSeq_s_window_of_isTimeVaryingConsensusSeq
    {W₁ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW₁ : IsTimeVaryingConsensusSeq W₁ γ σγ)
    (g : ι → E → E) (W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).s‖ ≤
      σγ * ‖consensusProj (seq (k + 1 - γ)).s‖ +
        ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ := by
  intro seq
  have hγ := hW₁.one_le
  have hsk : k + 1 - γ ≤ k + 1 := by omega
  let W₁' : ℕ → Matrix ι ι ℝ := fun t ↦ W₁ (t + 1)
  let u : ℕ → PiLp 2 fun _ : ι ↦ E := fun t ↦
    aggregateGrad g (seq (t + 1)).y - aggregateGrad g (seq t).y
  have hrec : ∀ t, (seq (t + 1)).s = Matrix.kronIdMap (W₁' t) (seq t).s + u t := fun t ↦ by
    simp only [seq, tvAccGTSeq_succ_s, W₁', u]
    abel
  have hduh := Matrix.kronIdMap_recurrence_eq_timeVaryingTransition W₁' (fun t ↦ (seq t).s) u
    hrec hsk
  rw [hduh, consensusProj_add, consensusProj_sum]
  have h1 : ‖consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₁' k (k + 1 - γ))
      (seq (k + 1 - γ)).s)‖ ≤ σγ * ‖consensusProj (seq (k + 1 - γ)).s‖ := by
    rw [timeVaryingTransition_shift_succ_eq_tvWindowProd W₁ hsk,
      show k + 1 - (k + 1 - γ) = γ by omega]
    exact norm_consensusProj_tvWindowProd_le_of_isTimeVaryingConsensusSeq
      hW₁ (by omega : γ - 1 ≤ k + 1) _
  have h2 : ‖∑ r ∈ Finset.Ico (k + 1 - γ) (k + 1),
      consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₁' k (r + 1)) (u r))‖ ≤
      ∑ r ∈ Finset.Icc (k + 1 - γ) k, ‖u r‖ := by
    rw [← Finset.Ico_succ_right_eq_Icc (k + 1 - γ) k]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_le : r + 1 ≤ k + 1 := (Finset.mem_Ico.mp hr).2
    rw [timeVaryingTransition_shift_succ_eq_tvWindowProd W₁ hr_le]
    exact (norm_consensusProj_tvWindowProd_nonexpansive hW₁.mem_doublyStochastic
      (by omega : k + 1 - (r + 1) ≤ k + 1 + 1) _).trans (norm_consensusProj_le _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- `γ`-step windowed consensus norm bound for `x^{k+1}` when `γ - 1 ≤ k`. -/
theorem consensusProj_tvAccGTSeq_x_window_of_isTimeVaryingConsensusSeq
    {W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW₃ : IsTimeVaryingConsensusSeq W₃ γ σγ)
    (g : ι → E → E) (W₁ W₂ : ℕ → Matrix ι ι ℝ) (μ α : ℝ)
    {θ : ℕ → ℝ} (hθ₀ : ∀ t, 0 ≤ θ t) (hθ₁ : ∀ t, θ t ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).x‖ ≤
      σγ * ‖consensusProj (seq (k + 1 - γ)).x‖ +
        ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ (r - 1) * ‖consensusProj (seq r).z‖ := by
  intro seq
  have hγ := hW₃.one_le
  have hsk : k + 1 - γ ≤ k + 1 := by omega
  let c : ℕ → ℝ := fun t ↦ 1 - θ t
  let W₃' : ℕ → Matrix ι ι ℝ := fun t ↦ c t • W₃ t
  let u : ℕ → PiLp 2 fun _ : ι ↦ E := fun t ↦ θ t • (seq (t + 1)).z
  have hrec : ∀ t, (seq (t + 1)).x = Matrix.kronIdMap (W₃' t) (seq t).x + u t := fun t ↦ by
    simp only [seq, tvAccGTSeq_succ_x, W₃', c, u, Matrix.kronIdMap_smul, LinearMap.smul_apply]
    abel
  have hduh := Matrix.kronIdMap_recurrence_eq_timeVaryingTransition W₃' (fun t ↦ (seq t).x) u
    hrec hsk
  rw [hduh, consensusProj_add, consensusProj_sum]
  have hc₀ : ∀ t, 0 ≤ c t := fun t ↦ sub_nonneg.mpr (hθ₁ t)
  have hc₁ : ∀ t, c t ≤ 1 := fun t ↦ sub_le_self 1 (hθ₀ t)
  have h1 : ‖consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₃' k (k + 1 - γ))
      (seq (k + 1 - γ)).x)‖ ≤ σγ * ‖consensusProj (seq (k + 1 - γ)).x‖ := by
    rw [timeVaryingTransition_smul_eq_tvWindowProd c W₃ hsk,
      show k + 1 - (k + 1 - γ) = γ by omega, Matrix.kronIdMap_smul, LinearMap.smul_apply,
      consensusProj_smul, norm_smul]
    have hp₀ : 0 ≤ ∏ t ∈ Finset.Ico (k + 1 - γ) (k + 1), c t :=
      Finset.prod_nonneg fun t _ ↦ hc₀ t
    have hp₁ : ∏ t ∈ Finset.Ico (k + 1 - γ) (k + 1), c t ≤ 1 :=
      prod_Ico_le_one_of_nonneg hc₀ hc₁ (k + 1 - γ) (k + 1)
    rw [Real.norm_of_nonneg hp₀]
    calc (∏ t ∈ Finset.Ico (k + 1 - γ) (k + 1), c t) *
          ‖consensusProj (Matrix.kronIdMap (tvWindowProd W₃ k γ) (seq (k + 1 - γ)).x)‖
        ≤ 1 * ‖consensusProj (Matrix.kronIdMap (tvWindowProd W₃ k γ) (seq (k + 1 - γ)).x)‖ :=
          mul_le_mul_of_nonneg_right hp₁ (norm_nonneg _)
      _ = ‖consensusProj (Matrix.kronIdMap (tvWindowProd W₃ k γ) (seq (k + 1 - γ)).x)‖ :=
          one_mul _
      _ ≤ σγ * ‖consensusProj (seq (k + 1 - γ)).x‖ :=
          norm_consensusProj_tvWindowProd_le_of_isTimeVaryingConsensusSeq hW₃ hk _
  have h2 : ‖∑ t ∈ Finset.Ico (k + 1 - γ) (k + 1),
      consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₃' k (t + 1)) (u t))‖ ≤
      ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ (r - 1) * ‖consensusProj (seq r).z‖ := by
    have htri : ‖∑ t ∈ Finset.Ico (k + 1 - γ) (k + 1),
        consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₃' k (t + 1)) (u t))‖ ≤
        ∑ t ∈ Finset.Ico (k + 1 - γ) (k + 1), θ t * ‖consensusProj (seq (t + 1)).z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
      have ht_le : t + 1 ≤ k + 1 := (Finset.mem_Ico.mp ht).2
      refine (norm_consensusProj_kronIdMap_smul_tvWindowProd_le hW₃.mem_doublyStochastic
        hc₀ hc₁ ht_le (u t)).trans_eq ?_
      simp only [u, consensusProj_smul, norm_smul, Real.norm_of_nonneg (hθ₀ t)]
    refine htri.trans_eq ?_
    refine Finset.sum_bij (fun t _ ↦ t + 1)
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨by simp at ht; omega, by simp at ht; omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun r hr ↦ ⟨r - 1, Finset.mem_Ico.mpr ⟨by simp at hr; omega, by simp at hr; omega⟩,
        by simp at hr; omega⟩)
      (fun _ _ ↦ rfl)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- `γ`-step windowed consensus norm bound for `z^{k+1}` when `γ - 1 ≤ k`. -/
theorem consensusProj_tvAccGTSeq_z_window_of_isTimeVaryingConsensusSeq
    {W₂ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW₂ : IsTimeVaryingConsensusSeq W₂ γ σγ)
    (g : ι → E → E) (W₁ W₃ : ℕ → Matrix ι ι ℝ) {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α)
    {θ : ℕ → ℝ} (hθ₀ : ∀ t, 0 < θ t) (hθ₁ : ∀ t, θ t ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).z‖ ≤
      σγ * ‖consensusProj (seq (k + 1 - γ)).z‖ +
        ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
            (α / θ r) * ‖consensusProj (seq r).s‖) := by
  intro seq
  have hγ := hW₂.one_le
  have hsk : k + 1 - γ ≤ k + 1 := by omega
  let c : ℕ → ℝ := fun t ↦ θ t * (1 + μ * α) / (θ t + μ * α)
  let W₂' : ℕ → Matrix ι ι ℝ := fun t ↦ c t • W₂ t
  let u : ℕ → PiLp 2 fun _ : ι ↦ E := fun t ↦
    (μ * α * (1 - θ t) / (θ t + μ * α)) • Matrix.kronIdMap (W₂ t) (seq t).x -
      (α / (θ t + μ * α)) • (seq t).s
  have hrec : ∀ t, (seq (t + 1)).z = Matrix.kronIdMap (W₂' t) (seq t).z + u t := fun t ↦ by
    have hθ_ne : θ t ≠ 0 := (hθ₀ t).ne'
    have hden_pos : 0 < θ t + μ * α := by positivity [hθ₀ t]
    have h1den : (1 + μ * α / θ t)⁻¹ = θ t / (θ t + μ * α) := by
      field_simp [hθ_ne, hden_pos.ne']
    rw [tvAccGTSeq_succ_z, tvAccGTSeq_y, h1den]
    simp only [W₂', c, u, Matrix.kronIdMap_smul, map_add, LinearMap.map_smul,
      LinearMap.smul_apply, smul_add, smul_sub, smul_smul]
    have hc1 : θ t / (θ t + μ * α) * (μ * α / θ t * θ t) + θ t / (θ t + μ * α) =
        θ t * (1 + μ * α) / (θ t + μ * α) := by
      calc θ t / (θ t + μ * α) * (μ * α / θ t * θ t) + θ t / (θ t + μ * α)
          = θ t / (θ t + μ * α) * (μ * α) + θ t / (θ t + μ * α) := by
              rw [div_mul_cancel₀ _ hθ_ne]
        _ = θ t * (1 + μ * α) / (θ t + μ * α) := by ring
    have hc2 : θ t / (θ t + μ * α) * (μ * α / θ t * (1 - θ t)) =
        μ * α * (1 - θ t) / (θ t + μ * α) := by
      calc θ t / (θ t + μ * α) * (μ * α / θ t * (1 - θ t))
          = (θ t * (μ * α / θ t)) * (1 - θ t) / (θ t + μ * α) := by ring
        _ = μ * α * (1 - θ t) / (θ t + μ * α) := by rw [mul_div_cancel₀ _ hθ_ne]
    have hc3 : θ t / (θ t + μ * α) * (α / θ t) = α / (θ t + μ * α) := by
      calc θ t / (θ t + μ * α) * (α / θ t)
          = (θ t * (α / θ t)) / (θ t + μ * α) := by ring
        _ = α / (θ t + μ * α) := by rw [mul_div_cancel₀ _ hθ_ne]
    simp only [div_eq_mul_inv] at hc1 hc2 hc3 ⊢
    rw [← hc1, ← hc2, ← hc3, add_smul]
    dsimp only [seq]
    module
  have hduh := Matrix.kronIdMap_recurrence_eq_timeVaryingTransition W₂' (fun t ↦ (seq t).z) u
    hrec hsk
  rw [hduh, consensusProj_add, consensusProj_sum]
  have hc₀ : ∀ t, 0 ≤ c t := fun t ↦ by
    have hden : 0 < θ t + μ * α := by positivity [hθ₀ t]
    exact div_nonneg (mul_nonneg (hθ₀ t).le (by positivity)) hden.le
  have hc₁ : ∀ t, c t ≤ 1 := fun t ↦ by
    have hden : 0 < θ t + μ * α := by positivity [hθ₀ t]
    rw [div_le_one hden]
    nlinarith [hθ₁ t, mul_nonneg hμ hα]
  have h1 : ‖consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₂' k (k + 1 - γ))
      (seq (k + 1 - γ)).z)‖ ≤ σγ * ‖consensusProj (seq (k + 1 - γ)).z‖ := by
    rw [timeVaryingTransition_smul_eq_tvWindowProd c W₂ hsk,
      show k + 1 - (k + 1 - γ) = γ by omega, Matrix.kronIdMap_smul, LinearMap.smul_apply,
      consensusProj_smul, norm_smul]
    have hp₀ : 0 ≤ ∏ t ∈ Finset.Ico (k + 1 - γ) (k + 1), c t :=
      Finset.prod_nonneg fun t _ ↦ hc₀ t
    have hp₁ : ∏ t ∈ Finset.Ico (k + 1 - γ) (k + 1), c t ≤ 1 :=
      prod_Ico_le_one_of_nonneg hc₀ hc₁ (k + 1 - γ) (k + 1)
    rw [Real.norm_of_nonneg hp₀]
    calc (∏ t ∈ Finset.Ico (k + 1 - γ) (k + 1), c t) *
          ‖consensusProj (Matrix.kronIdMap (tvWindowProd W₂ k γ) (seq (k + 1 - γ)).z)‖
        ≤ 1 * ‖consensusProj (Matrix.kronIdMap (tvWindowProd W₂ k γ) (seq (k + 1 - γ)).z)‖ :=
          mul_le_mul_of_nonneg_right hp₁ (norm_nonneg _)
      _ = ‖consensusProj (Matrix.kronIdMap (tvWindowProd W₂ k γ) (seq (k + 1 - γ)).z)‖ :=
          one_mul _
      _ ≤ σγ * ‖consensusProj (seq (k + 1 - γ)).z‖ :=
          norm_consensusProj_tvWindowProd_le_of_isTimeVaryingConsensusSeq hW₂ hk _
  have h2 : ‖∑ r ∈ Finset.Ico (k + 1 - γ) (k + 1),
      consensusProj (Matrix.kronIdMap (Matrix.timeVaryingTransition W₂' k (r + 1)) (u r))‖ ≤
      ∑ r ∈ Finset.Icc (k + 1 - γ) k,
        ((μ * α / θ r) * ‖consensusProj (seq r).x‖ + (α / θ r) * ‖consensusProj (seq r).s‖) := by
    rw [← Finset.Ico_succ_right_eq_Icc (k + 1 - γ) k]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_le : r + 1 ≤ k + 1 := (Finset.mem_Ico.mp hr).2
    have hrk : r ≤ k := Nat.lt_succ_iff.mp hr_le
    dsimp only [u]
    rw [map_sub, map_smul, map_smul, consensusProj_sub, consensusProj_smul, consensusProj_smul]
    have ha1_nn : 0 ≤ μ * α * (1 - θ r) / (θ r + μ * α) := by
      have hden : 0 < θ r + μ * α := by positivity [hθ₀ r]
      exact div_nonneg (mul_nonneg (mul_nonneg hμ hα) (sub_nonneg.mpr (hθ₁ r))) hden.le
    have ha2_nn : 0 ≤ α / (θ r + μ * α) := by
      have hden : 0 < θ r + μ * α := by positivity [hθ₀ r]
      exact div_nonneg hα hden.le
    have hx_term : ‖consensusProj (Matrix.kronIdMap
        (Matrix.timeVaryingTransition W₂' k (r + 1)) (Matrix.kronIdMap (W₂ r) (seq r).x))‖ ≤
        ‖consensusProj (seq r).x‖ := by
      rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
        timeVaryingTransition_smul_eq_tvWindowProd c W₂ hr_le, Matrix.smul_mul]
      have htw := tvWindowProd_succ W₂ (Nat.sub_le k r)
      rw [show k - (k - r) = r by omega] at htw
      rw [show k + 1 - (r + 1) = k - r by omega, ← htw,
        Matrix.kronIdMap_smul, LinearMap.smul_apply, consensusProj_smul, norm_smul]
      have hp₀ : 0 ≤ ∏ t ∈ Finset.Ico (r + 1) (k + 1), c t :=
        Finset.prod_nonneg fun t _ ↦ hc₀ t
      have hp₁ : ∏ t ∈ Finset.Ico (r + 1) (k + 1), c t ≤ 1 :=
        prod_Ico_le_one_of_nonneg hc₀ hc₁ (r + 1) (k + 1)
      rw [Real.norm_of_nonneg hp₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp₁).trans
        (norm_consensusProj_tvWindowProd_nonexpansive hW₂.mem_doublyStochastic
          (by omega : k - r + 1 ≤ k + 1) _)
    have hs_term : ‖consensusProj (Matrix.kronIdMap
        (Matrix.timeVaryingTransition W₂' k (r + 1)) (seq r).s)‖ ≤
        ‖consensusProj (seq r).s‖ :=
      norm_consensusProj_kronIdMap_smul_tvWindowProd_le hW₂.mem_doublyStochastic
        hc₀ hc₁ hr_le (seq r).s
    have ha1_le : μ * α * (1 - θ r) / (θ r + μ * α) ≤ μ * α / θ r := by
      have hden : 0 < θ r + μ * α := by positivity [hθ₀ r]
      rw [div_le_div_iff₀ hden (hθ₀ r)]
      nlinarith [mul_nonneg hμ hα, hθ₀ r, hθ₁ r, sq_nonneg (θ r)]
    have ha2_le : α / (θ r + μ * α) ≤ α / θ r :=
      div_le_div_of_nonneg_left hα (hθ₀ r) (by linarith [mul_nonneg hμ hα])
    have hb1_nn : 0 ≤ μ * α / θ r := div_nonneg (mul_nonneg hμ hα) (hθ₀ r).le
    have hb2_nn : 0 ≤ α / θ r := div_nonneg hα (hθ₀ r).le
    calc ‖(μ * α * (1 - θ r) / (θ r + μ * α)) • consensusProj (Matrix.kronIdMap
            (Matrix.timeVaryingTransition W₂' k (r + 1)) (Matrix.kronIdMap (W₂ r) (seq r).x)) -
          (α / (θ r + μ * α)) • consensusProj (Matrix.kronIdMap
            (Matrix.timeVaryingTransition W₂' k (r + 1)) (seq r).s)‖
        ≤ (μ * α * (1 - θ r) / (θ r + μ * α)) * ‖consensusProj (Matrix.kronIdMap
            (Matrix.timeVaryingTransition W₂' k (r + 1)) (Matrix.kronIdMap (W₂ r) (seq r).x))‖ +
          (α / (θ r + μ * α)) * ‖consensusProj (Matrix.kronIdMap
            (Matrix.timeVaryingTransition W₂' k (r + 1)) (seq r).s)‖ := by
          refine (norm_sub_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha1_nn, Real.norm_of_nonneg ha2_nn]
      _ ≤ (μ * α / θ r) * ‖consensusProj (seq r).x‖ +
          (α / θ r) * ‖consensusProj (seq r).s‖ := by
          exact add_le_add (mul_le_mul ha1_le hx_term (norm_nonneg _) hb1_nn)
            (mul_le_mul ha2_le hs_term (norm_nonneg _) hb2_nn)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Windowed squared consensus norm bounds over any `γ`-step horizon `k ≥ γ - 1`. -/
theorem tvAccGT_window_consensus_bounds_of_isTimeVaryingConsensusTriple
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα : 0 ≤ α)
    {θ : ℕ → ℝ} (hθ_pos : ∀ k, 0 < θ k) (hθ_anti : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (hθ_ratio : ∀ k, θ k ≤ (162 / 100) * θ (k + 1))
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    let c₀ := 4 * L ^ 2 * (1 + 1 / τ)
    ‖consensusProj (seq (k + 1)).s‖ ^ 2 ≤
        ((1 + σγ) / 2) * ‖consensusProj (seq (k + 1 - γ)).s‖ ^ 2 +
          (2 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
            (θ r ^ 2 * tvPhi f g L τ θ seq r +
              c₀ * θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 +
              c₀ * ‖consensusProj (seq r).x‖ ^ 2) ∧
      ‖consensusProj (seq (k + 1)).x‖ ^ 2 ≤
        ((1 + σγ) / 2) * ‖consensusProj (seq (k + 1 - γ)).x‖ ^ 2 +
          ((55 / 10) * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1),
            θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 ∧
      θ (k + 1) ^ 2 * ‖consensusProj (seq (k + 1)).z‖ ^ 2 ≤
        ((1 + σγ) / 2) * θ (k + 1 - γ) ^ 2 * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2 +
          (4 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
            (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
              α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2) := by
  intro seq c₀
  have hγ := hW.seq₁.one_le
  have hσ₀ := hW.seq₁.nonneg_sigma
  have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hcard1 : ((Finset.Icc (k + 1 - γ) k).card : ℝ) = γ := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : k + 1 - (k + 1 - γ) = γ)
  have hcard2 : ((Finset.Icc (k + 2 - γ) (k + 1)).card : ℝ) = γ := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : k + 1 + 1 - (k + 2 - γ) = γ)
  refine ⟨?_, ?_, ?_⟩
  · have hs := consensusProj_tvAccGTSeq_s_window_of_isTimeVaryingConsensusSeq
      hW.seq₁ g W₂ W₃ μ α θ x₀ hk
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
      (sq_add_mul_le_of_lt_one hσ₀ hσ₁)
    have hcs : (∑ r ∈ Finset.Icc (k + 1 - γ) k,
        ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖) ^ 2 ≤
        (γ : ℝ) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          (θ r ^ 2 * tvPhi f g L τ θ seq r +
            c₀ * θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 +
            c₀ * ‖consensusProj (seq r).x‖ ^ 2) := by
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.Icc (k + 1 - γ) k)
        (fun r ↦ ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖)
      rw [hcard1] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
        (Nat.cast_nonneg γ))
      have hg := norm_aggregateGrad_tv_sub_sq_le hf W₁ W₂ W₃ r
        (sum_col_of_mem_doublyStochastic (hW.seq₃.mem_doublyStochastic r))
        hτ α (hθ_pos r) (hθ_le r) x₀
      dsimp only [c₀]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 / (1 - σγ))
    have hcoef : 2 / (1 - σγ) * ((γ : ℝ) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
        (θ r ^ 2 * tvPhi f g L τ θ seq r +
          c₀ * θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 +
          c₀ * ‖consensusProj (seq r).x‖ ^ 2)) =
        (2 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          (θ r ^ 2 * tvPhi f g L τ θ seq r +
            c₀ * θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 +
            c₀ * ‖consensusProj (seq r).x‖ ^ 2) := by ring
    linarith
  · have hx := consensusProj_tvAccGTSeq_x_window_of_isTimeVaryingConsensusSeq
      hW.seq₃ g W₁ W₂ μ α
      (fun t ↦ (hθ_pos t).le) hθ_le x₀ hk
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
      (sq_add_mul_le_of_lt_one hσ₀ hσ₁)
    have hcs : (∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1),
        θ (r - 1) * ‖consensusProj (seq r).z‖) ^ 2 ≤
        (γ : ℝ) * ((162 / 100 : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1),
          θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2) := by
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.Icc (k + 2 - γ) (k + 1))
        (fun r ↦ θ (r - 1) * ‖consensusProj (seq r).z‖)
      rw [hcard2] at h1
      rw [Finset.mul_sum]
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_)
        (Nat.cast_nonneg γ))
      have hr1 : 1 ≤ r := by simp only [Finset.mem_Icc] at hr; omega
      have hrat : θ (r - 1) ≤ (162 / 100) * θ r := by
        simpa only [Nat.sub_add_cancel hr1] using hθ_ratio (r - 1)
      have hsq_r : θ (r - 1) ^ 2 ≤ (162 / 100 : ℝ) ^ 2 * θ r ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hθ_pos (r - 1)).le hrat 2
      calc (θ (r - 1) * ‖consensusProj (seq r).z‖) ^ 2
          = θ (r - 1) ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 := by ring
        _ ≤ ((162 / 100 : ℝ) ^ 2 * θ r ^ 2) * ‖consensusProj (seq r).z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_r (sq_nonneg _)
        _ = (162 / 100 : ℝ) ^ 2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2) := by ring
    have hnum : 2 / (1 - σγ) * ((γ : ℝ) * ((162 / 100 : ℝ) ^ 2 *
        ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2)) ≤
        ((55 / 10) * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1),
          θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 := by
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1),
          θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 :=
        Finset.sum_nonneg fun r _ ↦ by positivity
      have hcoef_le : 2 * (γ : ℝ) / (1 - σγ) * (162 / 100 : ℝ) ^ 2 ≤
          (55 / 10) * (γ : ℝ) / (1 - σγ) := by
        calc 2 * (γ : ℝ) / (1 - σγ) * (162 / 100 : ℝ) ^ 2
            = (2 * (162 / 100 : ℝ) ^ 2) * ((γ : ℝ) / (1 - σγ)) := by ring
          _ ≤ (55 / 10) * ((γ : ℝ) / (1 - σγ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (55 / 10) * (γ : ℝ) / (1 - σγ) := by ring
      calc 2 / (1 - σγ) * ((γ : ℝ) * ((162 / 100 : ℝ) ^ 2 *
            ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2))
          = (2 * (γ : ℝ) / (1 - σγ) * (162 / 100 : ℝ) ^ 2) *
              ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 := by
            ring
        _ ≤ ((55 / 10) * (γ : ℝ) / (1 - σγ)) *
              ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_le hsum_nn
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 / (1 - σγ))
    dsimp only [seq] at hx hsq ⊢
    linarith
  · have hz := consensusProj_tvAccGTSeq_z_window_of_isTimeVaryingConsensusSeq
      hW.seq₂ g W₁ W₃
      hf.nonneg_mu hα hθ_pos hθ_le x₀ hk
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
      (sq_add_mul_le_of_lt_one hσ₀ hσ₁)
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (θ (k + 1)))
    have hanti_nat : ∀ a b : ℕ, a ≤ b → θ b ≤ θ a :=
      antitone_nat_of_succ_le hθ_anti
    have hfirst : θ (k + 1) ^ 2 * (((1 + σγ) / 2) * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2) ≤
        ((1 + σγ) / 2) * θ (k + 1 - γ) ^ 2 * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2 := by
      have hle := hanti_nat (k + 1 - γ) (k + 1) (Nat.sub_le (k + 1) γ)
      have hsq_le : θ (k + 1) ^ 2 ≤ θ (k + 1 - γ) ^ 2 :=
        pow_le_pow_left₀ (hθ_pos (k + 1)).le hle 2
      have hpos1 : 0 ≤ (1 + σγ) / 2 := by linarith
      calc θ (k + 1) ^ 2 * (((1 + σγ) / 2) * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2)
          = ((1 + σγ) / 2) * θ (k + 1) ^ 2 * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2 := by ring
        _ ≤ ((1 + σγ) / 2) * θ (k + 1 - γ) ^ 2 * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2 := by
            gcongr
    have hsecond : θ (k + 1) ^ 2 * ((2 / (1 - σγ)) *
        (∑ r ∈ Finset.Icc (k + 1 - γ) k,
          ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
            (α / θ r) * ‖consensusProj (seq r).s‖)) ^ 2) ≤
        (4 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
            α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2) := by
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.Icc (k + 1 - γ) k)
        (fun r ↦ (μ * α / θ r) * ‖consensusProj (seq r).x‖ +
          (α / θ r) * ‖consensusProj (seq r).s‖)
      rw [hcard1] at h1
      have h2 : θ (k + 1) ^ 2 * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
            (α / θ r) * ‖consensusProj (seq r).s‖) ^ 2 ≤
          2 * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
            (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
              α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ k + 1 := by simp only [Finset.mem_Icc] at hr; omega
        have hθ_le_r : θ (k + 1) ≤ θ r := hanti_nat r (k + 1) hr_le
        have hθ_ne : θ r ≠ 0 := (hθ_pos r).ne'
        have hrat_sq : θ (k + 1) ^ 2 / θ r ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (hθ_pos r))]
          exact pow_le_pow_left₀ (hθ_pos (k + 1)).le hθ_le_r 2
        have htwo := norm_add_sq_le_two ((μ * α / θ r) * ‖consensusProj (seq r).x‖)
          ((α / θ r) * ‖consensusProj (seq r).s‖)
        simp only [Real.norm_eq_abs, sq_abs] at htwo
        have heq : θ (k + 1) ^ 2 * (2 * (((μ * α / θ r) * ‖consensusProj (seq r).x‖) ^ 2 +
            ((α / θ r) * ‖consensusProj (seq r).s‖) ^ 2)) =
            (θ (k + 1) ^ 2 / θ r ^ 2) * (2 * (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
              α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2)) := by
          field_simp [hθ_ne]
        calc θ (k + 1) ^ 2 * ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
              (α / θ r) * ‖consensusProj (seq r).s‖) ^ 2
            ≤ θ (k + 1) ^ 2 * (2 * (((μ * α / θ r) * ‖consensusProj (seq r).x‖) ^ 2 +
                ((α / θ r) * ‖consensusProj (seq r).s‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left htwo (sq_nonneg _)
          _ = (θ (k + 1) ^ 2 / θ r ^ 2) * (2 * (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
                α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2)) := heq
          _ ≤ 2 * (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
                α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2) := by
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right hrat_sq (by positivity)
      calc θ (k + 1) ^ 2 * ((2 / (1 - σγ)) *
            (∑ r ∈ Finset.Icc (k + 1 - γ) k,
              ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
                (α / θ r) * ‖consensusProj (seq r).s‖)) ^ 2)
          ≤ θ (k + 1) ^ 2 * ((2 / (1 - σγ)) * ((γ : ℝ) *
              ∑ r ∈ Finset.Icc (k + 1 - γ) k,
                ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
                  (α / θ r) * ‖consensusProj (seq r).s‖) ^ 2)) := by
            gcongr
        _ = (2 * (γ : ℝ) / (1 - σγ)) * (θ (k + 1) ^ 2 *
              ∑ r ∈ Finset.Icc (k + 1 - γ) k,
                ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
                  (α / θ r) * ‖consensusProj (seq r).s‖) ^ 2) := by ring
        _ ≤ (2 * (γ : ℝ) / (1 - σγ)) * (2 * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
              (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
                α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (4 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
              (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
                α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2) := by ring
    linarith

end WindowedConsensus

section WeightSeqWrappers

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `γ`-step windowed consensus norm bound for `s^{k+1}` under `IsTimeVaryingWeightSeq`. -/
theorem consensusProj_tvAccGTSeq_s_window
    {G₁ : ℕ → SimpleGraph ι} {W₁ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW₁ : IsTimeVaryingWeightSeq G₁ W₁ γ σγ)
    (g : ι → E → E) (W₂ W₃ : ℕ → Matrix ι ι ℝ) (μ α : ℝ) (θ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).s‖ ≤
      σγ * ‖consensusProj (seq (k + 1 - γ)).s‖ +
        ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          ‖aggregateGrad g (seq (r + 1)).y - aggregateGrad g (seq r).y‖ :=
  consensusProj_tvAccGTSeq_s_window_of_isTimeVaryingConsensusSeq
    hW₁.isTimeVaryingConsensusSeq g W₂ W₃ μ α θ x₀ hk

/-- `γ`-step windowed consensus norm bound for `x^{k+1}` under `IsTimeVaryingWeightSeq`. -/
theorem consensusProj_tvAccGTSeq_x_window
    {G₃ : ℕ → SimpleGraph ι} {W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW₃ : IsTimeVaryingWeightSeq G₃ W₃ γ σγ)
    (g : ι → E → E) (W₁ W₂ : ℕ → Matrix ι ι ℝ) (μ α : ℝ)
    {θ : ℕ → ℝ} (hθ₀ : ∀ t, 0 ≤ θ t) (hθ₁ : ∀ t, θ t ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).x‖ ≤
      σγ * ‖consensusProj (seq (k + 1 - γ)).x‖ +
        ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1), θ (r - 1) * ‖consensusProj (seq r).z‖ :=
  consensusProj_tvAccGTSeq_x_window_of_isTimeVaryingConsensusSeq
    hW₃.isTimeVaryingConsensusSeq g W₁ W₂ μ α hθ₀ hθ₁ x₀ hk

/-- `γ`-step windowed consensus norm bound for `z^{k+1}` under `IsTimeVaryingWeightSeq`. -/
theorem consensusProj_tvAccGTSeq_z_window
    {G₂ : ℕ → SimpleGraph ι} {W₂ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW₂ : IsTimeVaryingWeightSeq G₂ W₂ γ σγ)
    (g : ι → E → E) (W₁ W₃ : ℕ → Matrix ι ι ℝ) {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α)
    {θ : ℕ → ℝ} (hθ₀ : ∀ t, 0 < θ t) (hθ₁ : ∀ t, θ t ≤ 1)
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    ‖consensusProj (seq (k + 1)).z‖ ≤
      σγ * ‖consensusProj (seq (k + 1 - γ)).z‖ +
        ∑ r ∈ Finset.Icc (k + 1 - γ) k,
          ((μ * α / θ r) * ‖consensusProj (seq r).x‖ +
            (α / θ r) * ‖consensusProj (seq r).s‖) :=
  consensusProj_tvAccGTSeq_z_window_of_isTimeVaryingConsensusSeq
    hW₂.isTimeVaryingConsensusSeq g W₁ W₃ hμ hα hθ₀ hθ₁ x₀ hk

/-- Windowed squared consensus norm bounds over any `γ`-step horizon `k ≥ γ - 1` under
`IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_window_consensus_bounds {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα : 0 ≤ α)
    {θ : ℕ → ℝ} (hθ_pos : ∀ k, 0 < θ k) (hθ_anti : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (hθ_ratio : ∀ k, θ k ≤ (162 / 100) * θ (k + 1))
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ - 1 ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    let c₀ := 4 * L ^ 2 * (1 + 1 / τ)
    ‖consensusProj (seq (k + 1)).s‖ ^ 2 ≤
        ((1 + σγ) / 2) * ‖consensusProj (seq (k + 1 - γ)).s‖ ^ 2 +
          (2 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
            (θ r ^ 2 * tvPhi f g L τ θ seq r +
              c₀ * θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 +
              c₀ * ‖consensusProj (seq r).x‖ ^ 2) ∧
      ‖consensusProj (seq (k + 1)).x‖ ^ 2 ≤
        ((1 + σγ) / 2) * ‖consensusProj (seq (k + 1 - γ)).x‖ ^ 2 +
          ((55 / 10) * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 2 - γ) (k + 1),
            θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 ∧
      θ (k + 1) ^ 2 * ‖consensusProj (seq (k + 1)).z‖ ^ 2 ≤
        ((1 + σγ) / 2) * θ (k + 1 - γ) ^ 2 * ‖consensusProj (seq (k + 1 - γ)).z‖ ^ 2 +
          (4 * (γ : ℝ) / (1 - σγ)) * ∑ r ∈ Finset.Icc (k + 1 - γ) k,
            (μ ^ 2 * α ^ 2 * ‖consensusProj (seq r).x‖ ^ 2 +
              α ^ 2 * ‖consensusProj (seq r).s‖ ^ 2) :=
  tvAccGT_window_consensus_bounds_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hτ hα hθ_pos hθ_anti hθ_le hθ_ratio x₀ hk

end WeightSeqWrappers

end Papers.arxiv_2104_02596

end
