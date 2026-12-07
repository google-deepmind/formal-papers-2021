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

public import Papers.arxiv_2104_02596.StaticConsensus
public import Papers.arxiv_2104_02596.TimeVaryingBlockConsensus

/-!
# Cumulative Consensus Error Bounds over Time-Varying Graphs

Block-to-step index reindexing, contraction-rate bounds for `tvRho`, and weighted cumulative
consensus summation bounds for nonstrongly convex (`Lemma \ref{lemma9}`) and strongly convex
(`Theorem`, equation `\label{cont31}`) time-varying accelerated gradient tracking, formalized in
Lean under standard Lean axioms.

## Main declarations

* **Contraction rate and double-sum reindexing helpers**:
  `Papers.arxiv_2104_02596.tvRho_pow_gamma_ge`,
  `Papers.arxiv_2104_02596.tvRho_le_one_sub_div`,
  `Papers.arxiv_2104_02596.inv_one_sub_tvRho_cube_le`,
  `Papers.arxiv_2104_02596.sum_block_double_sum_le`.
* **Nonstrongly convex time-varying consensus sum bound**:
  `Papers.arxiv_2104_02596.tvAccGT_nonstrong_consensus_sum_le_of_isTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.tvAccGT_nonstrong_consensus_sum_le`.
* **Strongly convex time-varying consensus sum bound**:
  `Papers.arxiv_2104_02596.tvAccGT_strong_consensus_sum_le_of_isTimeVaryingConsensusTriple`,
  `Papers.arxiv_2104_02596.tvAccGT_strong_consensus_sum_le`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Section 4.3:

* Section 4.3, equation:
  `tvRho_pow_gamma_ge`, `tvRho_le_one_sub_div`, `inv_one_sub_tvRho_cube_le`.
* Section 4.3, equations–:
  `sum_block_double_sum_le`.
* Section 4.3, Lemma 9, equation:
  `tvAccGT_nonstrong_consensus_sum_le_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_nonstrong_consensus_sum_le`.
* Section 4.3, Theorem (line 1110), equation:
  `tvAccGT_strong_consensus_sum_le_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_strong_consensus_sum_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Contraction Rate Bounds and Block-to-Step Double-Sum Reindexing -/

section Helpers

/-- Lower bound `(4 / 5 : ℝ) ≤ tvRho γ σγ ^ γ` for `1 ≤ γ` and `0 ≤ σγ`. -/
theorem tvRho_pow_gamma_ge {γ : ℕ} (hγ : 1 ≤ γ) {σγ : ℝ} (hσ₀ : 0 ≤ σγ) :
    (4 / 5 : ℝ) ≤ tvRho γ σγ ^ γ := by
  rw [tvRho_pow_gamma hγ hσ₀]
  linarith

/-- Bernoulli upper bound `tvRho γ σγ ≤ 1 - (1 - σγ) / (5 * γ)` for `1 ≤ γ` and `0 ≤ σγ < 1`. -/
theorem tvRho_le_one_sub_div {γ : ℕ} (hγ : 1 ≤ γ) {σγ : ℝ} (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) :
    tvRho γ σγ ≤ 1 - (1 - σγ) / (5 * (γ : ℝ)) := by
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hγ_ge : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
  have h1σ_le : 1 - σγ ≤ 1 := by linarith
  have hx_le : (1 - σγ) / (5 * (γ : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hneg2 : (-2 : ℝ) ≤ -((1 - σγ) / (5 * (γ : ℝ))) := by linarith
  have hbern := one_add_mul_le_pow hneg2 γ
  have hpow_le : tvRho γ σγ ^ γ ≤ (1 - (1 - σγ) / (5 * (γ : ℝ))) ^ γ := by
    rw [tvRho_pow_gamma hγ hσ₀]
    have heq1 : 1 + (γ : ℝ) * -((1 - σγ) / (5 * (γ : ℝ))) = 1 - (1 - σγ) / 5 := by
      field_simp [hγ_pos.ne']
      ring
    have heq2 : 1 + -((1 - σγ) / (5 * (γ : ℝ))) = 1 - (1 - σγ) / (5 * (γ : ℝ)) := by ring
    rw [heq1, heq2] at hbern
    exact hbern
  exact le_of_pow_le_pow_left₀ (by omega : γ ≠ 0) (sub_nonneg.mpr hx_le) hpow_le

/-- Cubic spectral gap bound `1 / (1 - tvRho γ σγ) ^ 3 ≤ 125 * γ ^ 3 / (1 - σγ) ^ 3`. -/
theorem inv_one_sub_tvRho_cube_le {γ : ℕ} (hγ : 1 ≤ γ) {σγ : ℝ} (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) :
    1 / (1 - tvRho γ σγ) ^ 3 ≤ 125 * (γ : ℝ) ^ 3 / (1 - σγ) ^ 3 := by
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hgap : (1 - σγ) / (5 * (γ : ℝ)) ≤ 1 - tvRho γ σγ := by
    linarith [tvRho_le_one_sub_div hγ hσ₀ hσ₁]
  have hcube : ((1 - σγ) / (5 * (γ : ℝ))) ^ 3 ≤ (1 - tvRho γ σγ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hgap 3
  have hdiv := one_div_le_one_div_of_le (by positivity) hcube
  refine hdiv.trans_eq ?_
  field_simp [h1σ.ne', hγ_pos.ne']
  ring

private lemma sum_block_Icc {F : ℕ → ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ, F (t * γ + r) =
      ∑ k ∈ Finset.Icc 1 (T * γ), F k := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    have hsplit : ∑ k ∈ Finset.Icc 1 (T * γ + γ), F k =
        (∑ k ∈ Finset.Icc 1 (T * γ), F k) +
          ∑ k ∈ Finset.Icc (T * γ + 1) (T * γ + γ), F k := by
      rw [← Finset.Ico_succ_right_eq_Icc 1 (T * γ + γ),
        ← Finset.Ico_succ_right_eq_Icc 1 (T * γ),
        ← Finset.Ico_succ_right_eq_Icc (T * γ + 1) (T * γ + γ)]
      exact (Finset.sum_Ico_consecutive F (by omega : 1 ≤ T * γ + 1)
        (by omega : T * γ + 1 ≤ T * γ + γ + 1)).symm
    have hbij : ∑ r ∈ Finset.Icc 1 γ, F (T * γ + r) =
        ∑ k ∈ Finset.Icc (T * γ + 1) (T * γ + γ), F k :=
      Finset.sum_bij (fun r _ ↦ T * γ + r)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨k - T * γ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, hbij]

/-- Block-to-step double-sum reindexing inequality for nonnegative sequences `g` and `h`. -/
theorem sum_block_double_sum_le {T γ : ℕ} (hT : 1 ≤ T) (hγ : 1 ≤ γ)
    {g h : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hh : ∀ s, 0 ≤ h s) :
    ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
        g (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), h s ≤
      (∑ s ∈ Finset.range γ, h s) * (∑ k ∈ Finset.Icc 1 (T * γ), g k) +
        ∑ s ∈ Finset.Ico γ (T * γ), h s * ∑ k ∈ Finset.Icc (s - γ + 1) (T * γ), g k := by
  have hinner : ∀ t ∈ Finset.range T, ∀ r ∈ Finset.Icc 1 γ,
      g (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), h s ≤
        g (t * γ + r) *
          ∑ s ∈ (Finset.range (T * γ)).filter (fun s ↦ s < (t * γ + r) + γ), h s := by
    intro t ht r hr
    rw [Finset.mem_range] at ht
    rw [Finset.mem_Icc] at hr
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun s _ _ ↦ hh s)) (hg _)
    intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : (t + 1) * γ ≤ T * γ := Nat.mul_le_mul_right γ ht
      omega
    · have : (t + 1) * γ = t * γ + γ := Nat.succ_mul t γ
      omega
  have h1 : ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
        g (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), h s ≤
      ∑ k ∈ Finset.Icc 1 (T * γ),
        g k * ∑ s ∈ (Finset.range (T * γ)).filter (fun s ↦ s < k + γ), h s := by
    refine (Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun r hr ↦
      hinner t ht r hr).trans_eq ?_
    exact sum_block_Icc (F := fun k ↦
      g k * ∑ s ∈ (Finset.range (T * γ)).filter (fun s ↦ s < k + γ), h s) hγ T
  have h2 : ∑ k ∈ Finset.Icc 1 (T * γ),
        g k * ∑ s ∈ (Finset.range (T * γ)).filter (fun s ↦ s < k + γ), h s =
      ∑ s ∈ Finset.range (T * γ),
        h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k := by
    have ha : ∑ k ∈ Finset.Icc 1 (T * γ),
          g k * ∑ s ∈ (Finset.range (T * γ)).filter (fun s ↦ s < k + γ), h s =
        ∑ k ∈ Finset.Icc 1 (T * γ), ∑ s ∈ Finset.range (T * γ),
          if s < k + γ then g k * h s else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    have hb : ∑ s ∈ Finset.range (T * γ),
          h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k =
        ∑ s ∈ Finset.range (T * γ), ∑ k ∈ Finset.Icc 1 (T * γ),
          if s < k + γ then g k * h s else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [ha, hb, Finset.sum_comm]
  have hγ_le_T : γ ≤ T * γ := Nat.le_mul_of_pos_left γ hT
  have hsplit : ∑ s ∈ Finset.range (T * γ),
        h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k =
      (∑ s ∈ Finset.range γ,
        h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k) +
      (∑ s ∈ Finset.Ico γ (T * γ),
        h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le γ) hγ_le_T).symm
  have hlow : ∑ s ∈ Finset.range γ,
        h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k =
      (∑ s ∈ Finset.range γ, h s) * (∑ k ∈ Finset.Icc 1 (T * γ), g k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    congr 2
    exact Finset.filter_true_of_mem fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
  have hhigh : ∑ s ∈ Finset.Ico γ (T * γ),
        h s * ∑ k ∈ (Finset.Icc 1 (T * γ)).filter (fun k ↦ s < k + γ), g k =
      ∑ s ∈ Finset.Ico γ (T * γ), h s * ∑ k ∈ Finset.Icc (s - γ + 1) (T * γ), g k := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  linarith

private lemma tvRho_rpow_le_div_two_gamma {γ : ℕ} {σγ : ℝ} (hσ₀ : 0 ≤ σγ)
    (hσ₁ : σγ < 1) (t r s : ℕ) (hr : r ≤ γ) :
    tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) ≤
      tvRho γ σγ ^ (t * γ + r) / (tvRho γ σγ ^ (2 * γ) * tvRho γ σγ ^ s) := by
  have hρ_pos : 0 < tvRho γ σγ := tvRho_pos hσ₀
  have hρ_le : tvRho γ σγ ≤ 1 := tvRho_le_one hσ₀ hσ₁
  have hle : ((t * γ + r : ℕ) : ℝ) - ((2 * γ : ℕ) : ℝ) - (s : ℝ) ≤
      ((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ) := by
    have hr' : (r : ℝ) ≤ (γ : ℝ) := Nat.cast_le.mpr hr
    push_cast
    linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le hle
  refine hrpow.trans_eq ?_
  rw [Real.rpow_sub hρ_pos, Real.rpow_sub hρ_pos, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_natCast, div_div]

end Helpers

/-! ### 2. Nonstrongly Convex Time-Varying Consensus Sum Bound -/

section NonstrongTVConsensusSum

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative consensus weighted sum bound for nonstrongly convex time-varying accelerated
gradient tracking under `IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_nonstrong_consensus_sum_le_of_isTimeVaryingConsensusTriple
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 < α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ +
      2 * tvWindowMaxX seq γ γ
    max (∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) +
        10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) *
          ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s := by
  intro seq m C₃
  have hγ := hW.seq₁.one_le
  have hσ₀ := hW.seq₁.nonneg_sigma
  have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hL : 0 < L := hf.pos_L
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hC3_nn : 0 ≤ C₃ := by
    have h1 := tvWindowMaxS_nonneg seq γ γ
    have h2 := tvWindowMaxZ_nonneg seq θ γ γ
    have h3 := tvWindowMaxX_nonneg seq γ γ
    dsimp only [C₃]
    positivity
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hy0 : (seq 0).y = x₀ := rfl
    have hx0' : (seq 0).x = x₀ := rfl
    simp only [Nat.zero_mul, zero_add, Finset.range_one, Finset.sum_singleton, hy0, hx0', hx₀,
      norm_zero, sq, mul_zero, max_self, Finset.range_zero, Finset.sum_empty, add_zero]
    positivity
  · set ρ := tvRho γ σγ
    have hρ_pos : 0 < ρ := tvRho_pos hσ₀
    have hρ_lt : ρ < 1 := by
      have h1 : 1 - (1 - σγ) / (5 * (γ : ℝ)) < 1 := by
        linarith [show 0 < (1 - σγ) / (5 * (γ : ℝ)) by positivity]
      exact (tvRho_le_one_sub_div hγ hσ₀ hσ₁).trans_lt h1
    have hρ_le : ρ ≤ 1 := hρ_lt.le
    set C₄ := (1 - σγ) / (38 * L ^ 2 * (γ : ℝ) * (1 + 1 / τ))
    have hC4_nn : 0 ≤ C₄ := by positivity
    have hbound : ∀ (u : ℕ → ℝ), u 0 = 0 →
        (∀ t ∈ Finset.range T, ∀ r ∈ Finset.Icc 1 γ,
          u (t * γ + r) ≤ C₃ * ρ ^ (t * γ) +
            C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
              ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ s ^ 2 * tvPhi f g L τ θ seq s) →
        ∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * u k ≤
          235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) +
            10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) *
              ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s := by
      intro u hu0 hu_block
      have hIcc_eq : ∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * u k =
          ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
            L / (2 * m * θ (t * γ + r) ^ 2) * u (t * γ + r) := by
        rw [Finset.sum_range_succ', hu0, mul_zero, add_zero]
        have hbij : ∑ k ∈ Finset.range (T * γ), L / (2 * m * θ (k + 1) ^ 2) * u (k + 1) =
            ∑ k ∈ Finset.Icc 1 (T * γ), L / (2 * m * θ k ^ 2) * u k :=
          Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ by
              rw [Finset.mem_range] at hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]
        exact (sum_block_Icc (F := fun k ↦ L / (2 * m * θ k ^ 2) * u k) hγ T).symm
      have hterm : ∀ t ∈ Finset.range T, ∀ r ∈ Finset.Icc 1 γ,
          L / (2 * m * θ (t * γ + r) ^ 2) * u (t * γ + r) ≤
            (C₃ * L / (2 * m * ρ ^ γ)) * (ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) +
              (C₄ * L / (2 * m * ρ ^ (2 * γ))) *
                ((ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) *
                  ∑ s ∈ Finset.range ((t + 1) * γ),
                    (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s) := by
        intro t ht r hr
        have hr' := Finset.mem_Icc.mp hr
        have hub := hu_block t ht r hr
        have hmul := mul_le_mul_of_nonneg_left hub
          (by positivity : 0 ≤ L / (2 * m * θ (t * γ + r) ^ 2))
        have hpow1 : ρ ^ (t * γ) ≤ ρ ^ (t * γ + r) / ρ ^ γ := by
          rw [le_div_iff₀ (pow_pos hρ_pos γ)]
          calc ρ ^ (t * γ) * ρ ^ γ
              = ρ ^ (t * γ + γ) := (pow_add ρ (t * γ) γ).symm
            _ ≤ ρ ^ (t * γ + r) :=
                pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega : t * γ + r ≤ t * γ + γ)
        have hsum2 : ∑ s ∈ Finset.range ((t + 1) * γ),
              ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ s ^ 2 * tvPhi f g L τ θ seq s ≤
            (ρ ^ (t * γ + r) / ρ ^ (2 * γ)) *
              ∑ s ∈ Finset.range ((t + 1) * γ), (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hphi_nn := tvPhi_nonneg hf hτ θ seq s
          have hrp := tvRho_rpow_le_div_two_gamma hσ₀ hσ₁ t r s hr'.2
          have h1 := mul_le_mul_of_nonneg_right hrp (mul_nonneg (sq_nonneg (θ s)) hphi_nn)
          exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
        have hpart1 : L / (2 * m * θ (t * γ + r) ^ 2) * (C₃ * ρ ^ (t * γ)) ≤
            (C₃ * L / (2 * m * ρ ^ γ)) * (ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hpow1
            (by positivity : 0 ≤ L / (2 * m * θ (t * γ + r) ^ 2) * C₃)
          refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
          field_simp [hm_pos.ne', (hθ.ne_zero (t * γ + r)), (pow_ne_zero γ hρ_pos.ne')]
        have hpart2 : L / (2 * m * θ (t * γ + r) ^ 2) *
              (C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
                ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ s ^ 2 * tvPhi f g L τ θ seq s) ≤
            (C₄ * L / (2 * m * ρ ^ (2 * γ))) *
              ((ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) *
                ∑ s ∈ Finset.range ((t + 1) * γ),
                  (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s) := by
          set S := ∑ s ∈ Finset.range ((t + 1) * γ),
            (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s
          have hsum2' : ∑ s ∈ Finset.range ((t + 1) * γ),
                ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ s ^ 2 * tvPhi f g L τ θ seq s ≤
              (ρ ^ (t * γ + r) / ρ ^ (2 * γ)) * S := hsum2
          have h1 := mul_le_mul_of_nonneg_left hsum2'
            (by positivity : 0 ≤ L / (2 * m * θ (t * γ + r) ^ 2) * C₄)
          change L / (2 * m * θ (t * γ + r) ^ 2) * _ ≤
            (C₄ * L / (2 * m * ρ ^ (2 * γ))) * ((ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) * S)
          refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
          field_simp [hm_pos.ne', (hθ.ne_zero (t * γ + r)), (pow_ne_zero (2 * γ) hρ_pos.ne')]
        rw [mul_add] at hmul
        linarith
      have hsum_split : ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
            L / (2 * m * θ (t * γ + r) ^ 2) * u (t * γ + r) ≤
          (C₃ * L / (2 * m * ρ ^ γ)) *
            ∑ k ∈ Finset.Icc 1 (T * γ), ρ ^ k / θ k ^ 2 +
          (C₄ * L / (2 * m * ρ ^ (2 * γ))) *
            ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
              (ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) *
                ∑ s ∈ Finset.range ((t + 1) * γ),
                  (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s := by
        have hs := Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun r hr ↦ hterm t ht r hr
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
        rw [sum_block_Icc (F := fun k ↦ ρ ^ k / θ k ^ 2) hγ T] at hs
        exact hs
      have hfirst_sum : ∑ k ∈ Finset.Icc 1 (T * γ), ρ ^ k / θ k ^ 2 ≤
          3 * ρ / (1 - ρ) ^ 3 := by
        simpa [hθ.zero_eq] using sum_rpow_div_theta_sq_le hρ_pos hρ_lt hθ 0 (T * γ)
      have hdouble_sum :
          ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
            (ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) *
              ∑ s ∈ Finset.range ((t + 1) * γ),
                (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s ≤
          (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
            ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s := by
        have hdb := sum_block_double_sum_le hT hγ
          (g := fun k ↦ ρ ^ k / θ k ^ 2)
          (h := fun s ↦ (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s)
          (fun k ↦ by positivity)
          (fun s ↦ mul_nonneg (by positivity) (tvPhi_nonneg hf hτ θ seq s))
        have hlow : (∑ s ∈ Finset.range γ, (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s) *
              (∑ k ∈ Finset.Icc 1 (T * γ), ρ ^ k / θ k ^ 2) ≤
            (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
              ∑ s ∈ Finset.range γ, tvPhi f g L τ θ seq s := by
          have hsum_nn : 0 ≤ ∑ s ∈ Finset.range γ,
              (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s :=
            Finset.sum_nonneg fun s _ ↦
              mul_nonneg (by positivity) (tvPhi_nonneg hf hτ θ seq s)
          have h1 := mul_le_mul_of_nonneg_left hfirst_sum hsum_nn
          have h2 : (∑ s ∈ Finset.range γ, (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s) *
                (3 * ρ / (1 - ρ) ^ 3) ≤
              (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
                ∑ s ∈ Finset.range γ, tvPhi f g L τ θ seq s := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.mem_range] at hs
            have hphi_nn := tvPhi_nonneg hf hτ θ seq s
            have hθ_sq : θ s ^ 2 ≤ 1 := by nlinarith [hθ.nonneg s, hθ.le_one s]
            have hρ_pow : ρ ^ (γ - 1) ≤ ρ ^ s :=
              pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega : s ≤ γ - 1)
            have hcoef : (θ s ^ 2 / ρ ^ s) * (3 * ρ / (1 - ρ) ^ 3) ≤
                3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              have ha : θ s ^ 2 * (3 * ρ) * (ρ ^ (γ - 1) * (1 - ρ) ^ 3) ≤
                  1 * (3 * ρ) * (ρ ^ s * (1 - ρ) ^ 3) := by
                have hp1 : θ s ^ 2 * (3 * ρ) ≤ 1 * (3 * ρ) :=
                  mul_le_mul_of_nonneg_right hθ_sq (by positivity)
                have hp2 : ρ ^ (γ - 1) * (1 - ρ) ^ 3 ≤ ρ ^ s * (1 - ρ) ^ 3 :=
                  mul_le_mul_of_nonneg_right hρ_pow (by positivity)
                exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
              have hb : 1 * (3 * ρ) * (ρ ^ s * (1 - ρ) ^ 3) ≤
                  3 * (ρ ^ s * (1 - ρ) ^ 3) := by
                have h3ρ : 3 * ρ ≤ 3 := by linarith
                calc 1 * (3 * ρ) * (ρ ^ s * (1 - ρ) ^ 3)
                    = (3 * ρ) * (ρ ^ s * (1 - ρ) ^ 3) := by ring
                  _ ≤ 3 * (ρ ^ s * (1 - ρ) ^ 3) :=
                      mul_le_mul_of_nonneg_right h3ρ (by positivity)
              exact ha.trans hb
            calc (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s * (3 * ρ / (1 - ρ) ^ 3)
                = ((θ s ^ 2 / ρ ^ s) * (3 * ρ / (1 - ρ) ^ 3)) * tvPhi f g L τ θ seq s := by ring
              _ ≤ (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) * tvPhi f g L τ θ seq s :=
                  mul_le_mul_of_nonneg_right hcoef hphi_nn
          exact h1.trans h2
        have hhigh : ∑ s ∈ Finset.Ico γ (T * γ),
              (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s *
                ∑ k ∈ Finset.Icc (s - γ + 1) (T * γ), ρ ^ k / θ k ^ 2 ≤
            (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
              ∑ s ∈ Finset.Ico γ (T * γ), tvPhi f g L τ θ seq s := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Ico] at hs
          have hphi_nn := tvPhi_nonneg hf hτ θ seq s
          have hsr := sum_rpow_div_theta_sq_le hρ_pos hρ_lt hθ (s - γ) (T * γ)
          have h1 := mul_le_mul_of_nonneg_left hsr
            (mul_nonneg (div_nonneg (sq_nonneg (θ s)) (pow_nonneg hρ_pos.le s)) hphi_nn)
          have hθ_anti : θ s ≤ θ (s - γ) := hθ.antitone (Nat.sub_le s γ)
          have hθ_sq : θ s ^ 2 / θ (s - γ) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos (hθ.pos (s - γ)))]
            exact pow_le_pow_left₀ (hθ.nonneg s) hθ_anti 2
          have hρ_eq : ρ ^ (s - γ + 1) / ρ ^ s = 1 / ρ ^ (γ - 1) := by
            have h1 : ρ ^ s = ρ ^ (s - γ + 1) * ρ ^ (γ - 1) := by
              rw [← pow_add]; congr 1; omega
            rw [h1]
            field_simp [pow_ne_zero (s - γ + 1) hρ_pos.ne', pow_ne_zero (γ - 1) hρ_pos.ne']
          have h2 : (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s *
                (3 * ρ ^ (s - γ + 1) / ((1 - ρ) ^ 3 * θ (s - γ) ^ 2)) ≤
              (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) * tvPhi f g L τ θ seq s := by
            have heq : (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s *
                  (3 * ρ ^ (s - γ + 1) / ((1 - ρ) ^ 3 * θ (s - γ) ^ 2)) =
                (θ s ^ 2 / θ (s - γ) ^ 2) * (ρ ^ (s - γ + 1) / ρ ^ s) *
                  (3 / (1 - ρ) ^ 3) * tvPhi f g L τ θ seq s := by
              field_simp [hρ_pos.ne', (sub_pos.mpr hρ_lt).ne', (hθ.ne_zero (s - γ))]
            rw [heq, hρ_eq]
            have h3 : (θ s ^ 2 / θ (s - γ) ^ 2) * (1 / ρ ^ (γ - 1)) * (3 / (1 - ρ) ^ 3) ≤
                1 * (1 / ρ ^ (γ - 1)) * (3 / (1 - ρ) ^ 3) := by
              gcongr
            refine (mul_le_mul_of_nonneg_right h3 hphi_nn).trans_eq ?_
            field_simp [hρ_pos.ne', (sub_pos.mpr hρ_lt).ne']
          exact h1.trans h2
        have hsum_full : (∑ s ∈ Finset.range γ, tvPhi f g L τ θ seq s) +
              (∑ s ∈ Finset.Ico γ (T * γ), tvPhi f g L τ θ seq s) =
            ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
          exact Finset.sum_Ico_consecutive _ (Nat.zero_le γ) (Nat.le_mul_of_pos_left γ hT)
        calc ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
              (ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) *
                ∑ s ∈ Finset.range ((t + 1) * γ),
                  (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s
            ≤ (∑ s ∈ Finset.range γ, (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s) *
                  (∑ k ∈ Finset.Icc 1 (T * γ), ρ ^ k / θ k ^ 2) +
                ∑ s ∈ Finset.Ico γ (T * γ),
                  (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s *
                    ∑ k ∈ Finset.Icc (s - γ + 1) (T * γ), ρ ^ k / θ k ^ 2 := hdb
          _ ≤ (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
                  ∑ s ∈ Finset.range γ, tvPhi f g L τ θ seq s +
                (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
                  ∑ s ∈ Finset.Ico γ (T * γ), tvPhi f g L τ θ seq s :=
              add_le_add hlow hhigh
          _ = (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) *
                ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s := by
              rw [← mul_add, hsum_full]
      have hρ_g1 : (4 / 5 : ℝ) ≤ ρ ^ (γ - 1) := by
        have h1 : ρ ^ γ ≤ ρ ^ (γ - 1) :=
          pow_le_pow_of_le_one hρ_pos.le hρ_le (Nat.sub_le γ 1)
        exact (tvRho_pow_gamma_ge hγ hσ₀).trans h1
      have hρ_3g : (64 / 125 : ℝ) ≤ ρ ^ (2 * γ + (γ - 1)) := by
        have h1 : ρ ^ (3 * γ) ≤ ρ ^ (2 * γ + (γ - 1)) :=
          pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega)
        have h2 : (64 / 125 : ℝ) ≤ ρ ^ (3 * γ) := by
          rw [mul_comm 3 γ, pow_mul]
          calc (64 / 125 : ℝ) = (4 / 5 : ℝ) ^ 3 := by norm_num
            _ ≤ (ρ ^ γ) ^ 3 := pow_le_pow_left₀ (by norm_num) (tvRho_pow_gamma_ge hγ hσ₀) 3
        exact h2.trans h1
      have hcube_le := inv_one_sub_tvRho_cube_le hγ hσ₀ hσ₁
      have hc1_le : (C₃ * L / (2 * m * ρ ^ γ)) * (3 * ρ / (1 - ρ) ^ 3) ≤
          235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) := by
        have h1 : (C₃ * L / (2 * m * ρ ^ γ)) * (3 * ρ / (1 - ρ) ^ 3) ≤
            (C₃ * L / (2 * m * (4 / 5))) * (3 * 1 * (125 * (γ : ℝ) ^ 3 / (1 - σγ) ^ 3)) := by
          have hA : C₃ * L / (2 * m * ρ ^ γ) ≤ C₃ * L / (2 * m * (4 / 5)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (tvRho_pow_gamma_ge hγ hσ₀) (by positivity))
          have hB : 3 * ρ / (1 - ρ) ^ 3 ≤ 3 * 1 * (125 * (γ : ℝ) ^ 3 / (1 - σγ) ^ 3) := by
            rw [div_eq_mul_inv (3 * ρ) ((1 - ρ) ^ 3), ← one_div]
            exact mul_le_mul (by linarith) hcube_le (by positivity) (by positivity)
          exact mul_le_mul hA hB (by positivity) (by positivity)
        refine h1.trans ?_
        have hnum : (1875 / 8 : ℝ) ≤ 235 := by norm_num
        have hpos : 0 ≤ (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) := by positivity
        calc (C₃ * L / (2 * m * (4 / 5))) * (3 * 1 * (125 * (γ : ℝ) ^ 3 / (1 - σγ) ^ 3))
            = (1875 / 8) * ((γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3)) := by
              field_simp [hm_pos.ne', h1σ.ne']
              ring
          _ ≤ 235 * ((γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3)) :=
              mul_le_mul_of_nonneg_right hnum hpos
          _ = 235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) := by ring
      have hc2_le : (C₄ * L / (2 * m * ρ ^ (2 * γ))) * (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) ≤
          10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) := by
        have heq : (C₄ * L / (2 * m * ρ ^ (2 * γ))) * (3 / (ρ ^ (γ - 1) * (1 - ρ) ^ 3)) =
            (3 * C₄ * L / (2 * m * ρ ^ (2 * γ + (γ - 1)))) * (1 / (1 - ρ) ^ 3) := by
          rw [pow_add]
          field_simp [hm_pos.ne', hρ_pos.ne', (sub_pos.mpr hρ_lt).ne']
        rw [heq]
        have h1 : (3 * C₄ * L / (2 * m * ρ ^ (2 * γ + (γ - 1)))) * (1 / (1 - ρ) ^ 3) ≤
            (3 * C₄ * L / (2 * m * (64 / 125))) * (125 * (γ : ℝ) ^ 3 / (1 - σγ) ^ 3) := by
          have hA : 3 * C₄ * L / (2 * m * ρ ^ (2 * γ + (γ - 1))) ≤
              3 * C₄ * L / (2 * m * (64 / 125)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hρ_3g (by positivity))
          exact mul_le_mul hA hcube_le (by positivity) (by positivity)
        refine h1.trans ?_
        have hnum : (46875 / 4864 : ℝ) ≤ 10 := by norm_num
        have hpos : 0 ≤ (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) := by positivity
        calc (3 * C₄ * L / (2 * m * (64 / 125))) * (125 * (γ : ℝ) ^ 3 / (1 - σγ) ^ 3)
            = (46875 / 4864) * ((γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2)) := by
              dsimp only [C₄]
              field_simp [hm_pos.ne', hL.ne', hγ_pos.ne', (by positivity : 1 + 1 / τ ≠ 0),
                h1σ.ne']
              ring
          _ ≤ 10 * ((γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hnum hpos
          _ = 10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) := by ring
      have hphi_sum_nn : 0 ≤ ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s :=
        Finset.sum_nonneg fun s _ ↦ tvPhi_nonneg hf hτ θ seq s
      have hp1 : (C₃ * L / (2 * m * ρ ^ γ)) * ∑ k ∈ Finset.Icc 1 (T * γ), ρ ^ k / θ k ^ 2 ≤
          235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) :=
        (mul_le_mul_of_nonneg_left hfirst_sum (by positivity)).trans hc1_le
      have hp2 : (C₄ * L / (2 * m * ρ ^ (2 * γ))) *
            ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
              (ρ ^ (t * γ + r) / θ (t * γ + r) ^ 2) *
                ∑ s ∈ Finset.range ((t + 1) * γ),
                  (θ s ^ 2 / ρ ^ s) * tvPhi f g L τ θ seq s ≤
          10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) *
            ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s := by
        have ha := mul_le_mul_of_nonneg_left hdouble_sum
          (by positivity : 0 ≤ C₄ * L / (2 * m * ρ ^ (2 * γ)))
        have hb := mul_le_mul_of_nonneg_right hc2_le hphi_sum_nn
        linarith
      linarith
    have hθ_ratio : ∀ k, θ k ≤ (162 / 100) * θ (k + 1) := fun k ↦ hθ.le_mul_succ k
    have hgeo := fun t : ℕ ↦
      tvAccGT_block_consensus_geometric_bound_of_isTimeVaryingConsensusTriple
        hf hW hτ hα₀.le hα₁ hθ.pos (fun k ↦ hθ.antitone (Nat.le_succ k)) hθ.le_one hθ_ratio x₀ t
    dsimp only at hgeo
    have hy0 : ‖consensusProj (seq 0).y‖ ^ 2 = 0 := by
      have h0 : (seq 0).y = x₀ := rfl
      rw [h0, hx₀, norm_zero, sq, mul_zero]
    have hx0' : ‖consensusProj (seq 0).x‖ ^ 2 = 0 := by
      have h0 : (seq 0).x = x₀ := rfl
      rw [h0, hx₀, norm_zero, sq, mul_zero]
    refine max_le (hbound (fun k ↦ ‖consensusProj (seq k).y‖ ^ 2) hy0 fun t _ r hr ↦ ?_)
      (hbound (fun k ↦ ‖consensusProj (seq k).x‖ ^ 2) hx0' fun t _ r hr ↦ ?_)
    · have hmem : t * γ + r ∈ Finset.Icc ((t + 1) * γ + 1 - γ) ((t + 1) * γ) := by
        rw [Finset.mem_Icc] at hr ⊢
        refine ⟨?_, ?_⟩
        · have : (t + 1) * γ + 1 - γ = t * γ + 1 := by
            rw [Nat.add_mul, one_mul]; omega
          omega
        · rw [Nat.add_mul, one_mul]; omega
      have hle_max : ‖consensusProj (seq (t * γ + r)).y‖ ^ 2 ≤
          tvWindowMaxY seq ((t + 1) * γ) γ := by
        rw [tvWindowMaxY_def]
        exact le_tvWindowMax (g := fun r ↦ ‖consensusProj (seq r).y‖ ^ 2) hγ hmem
      exact hle_max.trans ((le_max_left _ _).trans (hgeo t))
    · have hmem : t * γ + r ∈ Finset.Icc ((t + 1) * γ + 1 - γ) ((t + 1) * γ) := by
        rw [Finset.mem_Icc] at hr ⊢
        refine ⟨?_, ?_⟩
        · have : (t + 1) * γ + 1 - γ = t * γ + 1 := by
            rw [Nat.add_mul, one_mul]; omega
          omega
        · rw [Nat.add_mul, one_mul]; omega
      have hle_max : ‖consensusProj (seq (t * γ + r)).x‖ ^ 2 ≤
          tvWindowMaxX seq ((t + 1) * γ) γ := by
        rw [tvWindowMaxX_def]
        exact le_tvWindowMax (g := fun r ↦ ‖consensusProj (seq r).x‖ ^ 2) hγ hmem
      exact hle_max.trans ((le_max_right _ _).trans (hgeo t))

/-- Cumulative consensus weighted sum bound for nonstrongly convex time-varying accelerated
gradient tracking under `IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_nonstrong_consensus_sum_le
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 < α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ +
      2 * tvWindowMaxX seq γ γ
    max (∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) +
        10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) *
          ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ θ seq s :=
  tvAccGT_nonstrong_consensus_sum_le_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hτ hα₀ hα₁ hθ x₀ hx₀ T

end NonstrongTVConsensusSum

/-! ### 3. Strongly Convex Time-Varying Consensus Sum Bound -/

private lemma strong_consensus_sum_bound
    {T γ : ℕ} (hT : 1 ≤ T) (hγ : 1 ≤ γ)
    {m L τ σγ θ C₃ : ℝ} (hm_pos : 0 < m) (hL : 0 < L) (hτ : 0 < τ)
    (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) (hC3_nn : 0 ≤ C₃)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ (1 - σγ) / (116 * (γ : ℝ)))
    {Phi u : ℕ → ℝ} (hPhi : ∀ s, 0 ≤ Phi s) (hu0 : u 0 = 0)
    (hu_block : ∀ t ∈ Finset.range T, ∀ r ∈ Finset.Icc 1 γ,
      u (t * γ + r) ≤ C₃ * tvRho γ σγ ^ (t * γ) +
        (1 - σγ) / (38 * L ^ 2 * (γ : ℝ) * (1 + 1 / τ)) *
          ∑ s ∈ Finset.range ((t + 1) * γ),
            tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ ^ 2 * Phi s) :
    ∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * (1 - θ) ^ (k + 1)) * u k ≤
      33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) +
        θ ^ 2 / (7 * m * L * (1 + 1 / τ)) *
          ∑ s ∈ Finset.range (T * γ), Phi s / (1 - θ) ^ (s + 1) := by
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σγ ≤ 1 := by linarith
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hγ_ge : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
  have hθ_lt_one : θ < 1 := by
    have h1 : (1 - σγ) / (116 * (γ : ℝ)) ≤ 1 / 116 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  have h1θ_ne : 1 - θ ≠ 0 := h1θ_pos.ne'
  have h1θ_le : (1 - θ) ^ γ ≤ 1 := pow_le_one₀ h1θ_pos.le (by linarith)
  set ρ := tvRho γ σγ
  have hρ_pos : 0 < ρ := tvRho_pos hσ₀
  have h1ρθ_ge : (19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ) ≤ 1 - θ - ρ := by
    have hρ_le_sub := tvRho_le_one_sub_div hγ hσ₀ hσ₁
    have h1 : (1 / 5 - 1 / 116 : ℝ) * ((1 - σγ) / (γ : ℝ)) ≤ 1 - θ - ρ := by
      linarith [show (1 - σγ) / (5 * (γ : ℝ)) = (1 / 5 : ℝ) * ((1 - σγ) / (γ : ℝ)) by ring,
        show (1 - σγ) / (116 * (γ : ℝ)) = (1 / 116 : ℝ) * ((1 - σγ) / (γ : ℝ)) by ring]
    have h2 : (19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ) ≤
        (1 / 5 - 1 / 116 : ℝ) * ((1 - σγ) / (γ : ℝ)) := by
      have hpos : 0 ≤ (1 - σγ) / (γ : ℝ) := by positivity
      calc (19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ)
          = (19 / 100 : ℝ) * ((1 - σγ) / (γ : ℝ)) := by ring
        _ ≤ (1 / 5 - 1 / 116 : ℝ) * ((1 - σγ) / (γ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
    exact h2.trans h1
  have h1ρθ_pos : 0 < 1 - θ - ρ := lt_of_lt_of_le (by positivity) h1ρθ_ge
  have hρ_lt_1θ : ρ < 1 - θ := by linarith
  have hρ_le : ρ ≤ 1 := hρ_lt_1θ.le.trans (by linarith)
  set q : ℝ := ρ / (1 - θ)
  have hq_pos : 0 < q := div_pos hρ_pos h1θ_pos
  have hq_lt : q < 1 := (div_lt_one h1θ_pos).mpr hρ_lt_1θ
  have hgeom_sum : ∀ a K : ℕ,
      ∑ k ∈ Finset.Icc (a + 1) K, q ^ k ≤ q ^ a * (q / (1 - q)) := by
    intro a K
    by_cases haK : a + 1 ≤ K
    · have hsub : Finset.Icc (a + 1) K ⊆ Finset.Ico (a + 1) (K + 1) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact Finset.mem_Ico.mpr (by omega)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ pow_nonneg hq_pos.le k
      have h2 : ∑ k ∈ Finset.Ico (a + 1) (K + 1), q ^ k =
          q ^ (a + 1) * ∑ d ∈ Finset.range (K - a), q ^ d := by
        rw [Finset.sum_Ico_eq_sum_range, show K + 1 - (a + 1) = K - a by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by rw [pow_add]
      have h3 : ∑ d ∈ Finset.range (K - a), q ^ d ≤ 1 / (1 - q) := by
        rw [geom_sum_eq hq_lt.ne]
        have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
        have hneg : (q ^ (K - a) - 1) / (q - 1) = (1 - q ^ (K - a)) / (1 - q) := by
          have hne : q - 1 ≠ 0 := by linarith
          field_simp [h1q.ne', hne]; ring
        rw [hneg]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le (K - a)]) h1q.le
      have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hq_pos.le (a + 1))
      refine (h1.trans_eq h2).trans (h4.trans_eq ?_)
      rw [pow_succ]; ring
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
      positivity
  have hq_div_eq : q / (1 - q) = ρ / (1 - θ - ρ) := by
    dsimp only [q]
    field_simp [h1θ_ne, h1ρθ_pos.ne']
  set C₄ := (1 - σγ) / (38 * L ^ 2 * (γ : ℝ) * (1 + 1 / τ))
  have hC4_nn : 0 ≤ C₄ := by positivity
  have hIcc_eq : ∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * (1 - θ) ^ (k + 1)) * u k =
      ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
        L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * u (t * γ + r) := by
    rw [Finset.sum_range_succ', hu0, mul_zero, add_zero]
    have hbij : ∑ k ∈ Finset.range (T * γ),
          L / (2 * m * (1 - θ) ^ (k + 1 + 1)) * u (k + 1) =
        ∑ k ∈ Finset.Icc 1 (T * γ),
          L / (2 * m * (1 - θ) ^ (k + 1)) * u k :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact (sum_block_Icc (F := fun k ↦ L / (2 * m * (1 - θ) ^ (k + 1)) * u k) hγ T).symm
  have hterm : ∀ t ∈ Finset.range T, ∀ r ∈ Finset.Icc 1 γ,
      L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * u (t * γ + r) ≤
        (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) * q ^ (t * γ + r) +
          (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) *
            (q ^ (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s) := by
    intro t ht r hr
    have hr' := Finset.mem_Icc.mp hr
    have hub := hu_block t ht r hr
    have hmul := mul_le_mul_of_nonneg_left hub
      (by positivity : 0 ≤ L / (2 * m * (1 - θ) ^ (t * γ + r + 1)))
    have hpow1 : ρ ^ (t * γ) ≤ ρ ^ (t * γ + r) / ρ ^ γ := by
      rw [le_div_iff₀ (pow_pos hρ_pos γ)]
      calc ρ ^ (t * γ) * ρ ^ γ
          = ρ ^ (t * γ + γ) := (pow_add ρ (t * γ) γ).symm
        _ ≤ ρ ^ (t * γ + r) :=
            pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega : t * γ + r ≤ t * γ + γ)
    have hsum2 : ∑ s ∈ Finset.range ((t + 1) * γ),
          ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ ^ 2 * Phi s ≤
        (ρ ^ (t * γ + r) * θ ^ 2 / ρ ^ (2 * γ)) *
          ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hrp := tvRho_rpow_le_div_two_gamma hσ₀ hσ₁ t r s hr'.2
      have h1 := mul_le_mul_of_nonneg_right hrp (mul_nonneg (sq_nonneg θ) (hPhi s))
      exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    have hpow_q : q ^ (t * γ + r) = ρ ^ (t * γ + r) / (1 - θ) ^ (t * γ + r) := div_pow _ _ _
    have hpart1 : L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * (C₃ * ρ ^ (t * γ)) ≤
        (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) * q ^ (t * γ + r) := by
      have h1 := mul_le_mul_of_nonneg_left hpow1
        (by positivity : 0 ≤ L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * C₃)
      have hid : L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * C₃ * (ρ ^ (t * γ + r) / ρ ^ γ) =
          (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) * q ^ (t * γ + r) := by
        rw [hpow_q, pow_succ]
        field_simp [hm_pos.ne', h1θ_ne, pow_ne_zero γ hρ_pos.ne']
      exact (le_of_eq (by ring)).trans (h1.trans_eq hid)
    have hpart2 : L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) *
          (C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
            ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ ^ 2 * Phi s) ≤
        (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) *
          (q ^ (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s) := by
      set S := ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s
      have hsum2' : ∑ s ∈ Finset.range ((t + 1) * γ),
            ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ ^ 2 * Phi s ≤
          (ρ ^ (t * γ + r) * θ ^ 2 / ρ ^ (2 * γ)) * S := hsum2
      have h1 := mul_le_mul_of_nonneg_left hsum2'
        (by positivity : 0 ≤ L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * C₄)
      have hid : L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * C₄ *
            ((ρ ^ (t * γ + r) * θ ^ 2 / ρ ^ (2 * γ)) * S) =
          (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) * (q ^ (t * γ + r) * S) := by
        rw [hpow_q, pow_succ]
        field_simp [hm_pos.ne', h1θ_ne, pow_ne_zero (2 * γ) hρ_pos.ne']
      exact (le_of_eq (by ring)).trans (h1.trans_eq hid)
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add hpart1 hpart2)
  have hsum_split : ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
        L / (2 * m * (1 - θ) ^ (t * γ + r + 1)) * u (t * γ + r) ≤
      (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) *
        ∑ k ∈ Finset.Icc 1 (T * γ), q ^ k +
      (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) *
        ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
          q ^ (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s := by
    have hs := Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun r hr ↦ hterm t ht r hr
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [sum_block_Icc (F := fun k ↦ q ^ k) hγ T] at hs
    exact hs
  have hfirst_sum : ∑ k ∈ Finset.Icc 1 (T * γ), q ^ k ≤ ρ / (1 - θ - ρ) := by
    have h1 := hgeom_sum 0 (T * γ)
    simpa [hq_div_eq] using h1
  have hdouble_sum :
      ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
        q ^ (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s ≤
      ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
        ∑ s ∈ Finset.range (T * γ), Phi s / (1 - θ) ^ (s + 1) := by
    have hdb := sum_block_double_sum_le hT hγ
      (g := fun k ↦ q ^ k) (h := fun s ↦ Phi s / ρ ^ s)
      (fun k ↦ pow_nonneg hq_pos.le k)
      (fun s ↦ div_nonneg (hPhi s) (pow_nonneg hρ_pos.le s))
    have hlow : (∑ s ∈ Finset.range γ, Phi s / ρ ^ s) *
          (∑ k ∈ Finset.Icc 1 (T * γ), q ^ k) ≤
        ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
          ∑ s ∈ Finset.range γ, Phi s / (1 - θ) ^ (s + 1) := by
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range γ, Phi s / ρ ^ s :=
        Finset.sum_nonneg fun s _ ↦ div_nonneg (hPhi s) (pow_nonneg hρ_pos.le s)
      have h1 := mul_le_mul_of_nonneg_left hfirst_sum hsum_nn
      have h2 : (∑ s ∈ Finset.range γ, Phi s / ρ ^ s) * (ρ / (1 - θ - ρ)) ≤
          ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
            ∑ s ∈ Finset.range γ, Phi s / (1 - θ) ^ (s + 1) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have h1θ_pow : (1 - θ) ^ s ≤ 1 := pow_le_one₀ h1θ_pos.le (by linarith)
        have hρ_pow : ρ ^ (γ - 1) ≤ ρ ^ s :=
          pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega : s ≤ γ - 1)
        have hcoef : (1 / ρ ^ s) * (ρ / (1 - θ - ρ)) ≤
            ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (1 / (1 - θ) ^ (s + 1)) := by
          have h1 : (1 - θ) ^ s * ρ ^ (γ - 1) * ρ ≤ 1 * ρ ^ s * 1 := by
            have ha : (1 - θ) ^ s * ρ ^ (γ - 1) ≤ 1 * ρ ^ s :=
              mul_le_mul h1θ_pow hρ_pow (pow_nonneg hρ_pos.le _) zero_le_one
            exact mul_le_mul ha hρ_le hρ_pos.le (by positivity)
          rw [div_mul_div_comm, div_mul_div_comm, one_mul, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity), pow_succ']
          have hmul_c := mul_le_mul_of_nonneg_right h1 (mul_nonneg h1θ_pos.le h1ρθ_pos.le)
          exact (le_of_eq (by ring)).trans (hmul_c.trans_eq (by ring))
        calc Phi s / ρ ^ s * (ρ / (1 - θ - ρ))
            = ((1 / ρ ^ s) * (ρ / (1 - θ - ρ))) * Phi s := by ring
          _ ≤ (((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (1 / (1 - θ) ^ (s + 1))) * Phi s :=
              mul_le_mul_of_nonneg_right hcoef (hPhi s)
          _ = ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (Phi s / (1 - θ) ^ (s + 1)) := by ring
      exact h1.trans h2
    have hhigh : ∑ s ∈ Finset.Ico γ (T * γ),
          (Phi s / ρ ^ s) * ∑ k ∈ Finset.Icc (s - γ + 1) (T * γ), q ^ k ≤
        ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
          ∑ s ∈ Finset.Ico γ (T * γ), Phi s / (1 - θ) ^ (s + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      have h1 := mul_le_mul_of_nonneg_left (hgeom_sum (s - γ) (T * γ))
        (div_nonneg (hPhi s) (pow_nonneg hρ_pos.le s))
      rw [hq_div_eq] at h1
      have hpow_eq : q ^ (s - γ) * ρ / ρ ^ s = 1 / (ρ ^ (γ - 1) * (1 - θ) ^ (s - γ)) := by
        dsimp only [q]
        rw [div_pow]
        have hρs : ρ ^ s = ρ ^ (s - γ) * ρ * ρ ^ (γ - 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hρs]
        field_simp [hρ_pos.ne', h1θ_ne]
      have hcoef : (1 / ρ ^ s) * (q ^ (s - γ) * (ρ / (1 - θ - ρ))) ≤
          ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (1 / (1 - θ) ^ (s + 1)) := by
        have hlhs : (1 / ρ ^ s) * (q ^ (s - γ) * (ρ / (1 - θ - ρ))) =
            (q ^ (s - γ) * ρ / ρ ^ s) / (1 - θ - ρ) := by ring
        rw [hlhs, hpow_eq]
        have hexp : s + 1 = (s - γ) + γ + 1 := by omega
        have hrhs_eq : ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (1 / (1 - θ) ^ (s + 1)) =
            1 / (ρ ^ (γ - 1) * (1 - θ) ^ (s - γ) * (1 - θ) ^ γ * (1 - θ - ρ)) := by
          rw [hexp, pow_add, pow_add, pow_one]
          field_simp [hρ_pos.ne', h1θ_ne, h1ρθ_pos.ne']
        rw [hrhs_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        calc ρ ^ (γ - 1) * (1 - θ) ^ (s - γ) * (1 - θ) ^ γ * (1 - θ - ρ)
            ≤ ρ ^ (γ - 1) * (1 - θ) ^ (s - γ) * 1 * (1 - θ - ρ) := by gcongr
          _ = ρ ^ (γ - 1) * (1 - θ) ^ (s - γ) * (1 - θ - ρ) := by ring
      have h2 : (Phi s / ρ ^ s) * (q ^ (s - γ) * (ρ / (1 - θ - ρ))) ≤
          ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (Phi s / (1 - θ) ^ (s + 1)) := by
        calc (Phi s / ρ ^ s) * (q ^ (s - γ) * (ρ / (1 - θ - ρ)))
            = ((1 / ρ ^ s) * (q ^ (s - γ) * (ρ / (1 - θ - ρ)))) * Phi s := by ring
          _ ≤ (((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (1 / (1 - θ) ^ (s + 1))) * Phi s :=
              mul_le_mul_of_nonneg_right hcoef (hPhi s)
          _ = ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) * (Phi s / (1 - θ) ^ (s + 1)) := by ring
      exact h1.trans h2
    have hsum_full : (∑ s ∈ Finset.range γ, Phi s / (1 - θ) ^ (s + 1)) +
          (∑ s ∈ Finset.Ico γ (T * γ), Phi s / (1 - θ) ^ (s + 1)) =
        ∑ s ∈ Finset.range (T * γ), Phi s / (1 - θ) ^ (s + 1) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact Finset.sum_Ico_consecutive _ (Nat.zero_le γ) (Nat.le_mul_of_pos_left γ hT)
    calc ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
          q ^ (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s
        ≤ (∑ s ∈ Finset.range γ, Phi s / ρ ^ s) * (∑ k ∈ Finset.Icc 1 (T * γ), q ^ k) +
            ∑ s ∈ Finset.Ico γ (T * γ),
              (Phi s / ρ ^ s) * ∑ k ∈ Finset.Icc (s - γ + 1) (T * γ), q ^ k := hdb
      _ ≤ ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
              ∑ s ∈ Finset.range γ, Phi s / (1 - θ) ^ (s + 1) +
            ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
              ∑ s ∈ Finset.Ico γ (T * γ), Phi s / (1 - θ) ^ (s + 1) :=
          add_le_add hlow hhigh
      _ = ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) *
            ∑ s ∈ Finset.range (T * γ), Phi s / (1 - θ) ^ (s + 1) := by
          rw [← mul_add, hsum_full]
  have hρ_g1 : (4 / 5 : ℝ) ≤ ρ ^ (γ - 1) :=
    (tvRho_pow_gamma_ge hγ hσ₀).trans (pow_le_pow_of_le_one hρ_pos.le hρ_le (Nat.sub_le γ 1))
  have hρ_3g : (64 / 125 : ℝ) ≤ ρ ^ (2 * γ + (γ - 1)) := by
    have h1 : ρ ^ (3 * γ) ≤ ρ ^ (2 * γ + (γ - 1)) :=
      pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega)
    have h2 : (64 / 125 : ℝ) ≤ ρ ^ (3 * γ) := by
      rw [mul_comm 3 γ, pow_mul]
      calc (64 / 125 : ℝ) = (4 / 5 : ℝ) ^ 3 := by norm_num
        _ ≤ (ρ ^ γ) ^ 3 := pow_le_pow_left₀ (by norm_num) (tvRho_pow_gamma_ge hγ hσ₀) 3
    exact h2.trans h1
  have hc1_le : (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) * (ρ / (1 - θ - ρ)) ≤
      33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) := by
    have h1 : (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) * (ρ / (1 - θ - ρ)) ≤
        (C₃ * L / (2 * m * (4 / 5) * (1 - θ))) *
          (1 / ((19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ))) := by
      have hA : C₃ * L / (2 * m * ρ ^ γ * (1 - θ)) ≤
          C₃ * L / (2 * m * (4 / 5) * (1 - θ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (tvRho_pow_gamma_ge hγ hσ₀) (by positivity)) h1θ_pos.le)
      have hB : ρ / (1 - θ - ρ) ≤ 1 / ((19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ)) :=
        div_le_div₀ zero_le_one hρ_le (by positivity) h1ρθ_ge
      exact mul_le_mul hA hB (by positivity) (by positivity)
    refine h1.trans ?_
    have hnum : (125 / 38 : ℝ) ≤ 33 / 10 := by norm_num
    have hpos : 0 ≤ C₃ * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ)) := by positivity
    calc (C₃ * L / (2 * m * (4 / 5) * (1 - θ))) *
          (1 / ((19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ)))
        = (125 / 38) * (C₃ * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ))) := by
          field_simp [hm_pos.ne', h1θ_ne, h1σ.ne', hγ_pos.ne']; ring
      _ ≤ (33 / 10) * (C₃ * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ))) :=
          mul_le_mul_of_nonneg_right hnum hpos
      _ = 33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) := by
          rw [div_mul_div_comm]; ring
  have hc2_le : (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) *
        ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) ≤
      θ ^ 2 / (7 * m * L * (1 + 1 / τ)) := by
    have heq : (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) *
          ((1 - θ) / (ρ ^ (γ - 1) * (1 - θ - ρ))) =
        (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ + (γ - 1)))) * (1 / (1 - θ - ρ)) := by
      rw [pow_add]
      field_simp [hm_pos.ne', hρ_pos.ne', h1θ_ne, h1ρθ_pos.ne']
    rw [heq]
    have h1 : (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ + (γ - 1)))) * (1 / (1 - θ - ρ)) ≤
        (C₄ * L * θ ^ 2 / (2 * m * (64 / 125))) *
          (1 / ((19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ))) := by
      have hA : C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ + (γ - 1))) ≤
          C₄ * L * θ ^ 2 / (2 * m * (64 / 125)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hρ_3g (by positivity))
      have hB : 1 / (1 - θ - ρ) ≤ 1 / ((19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) h1ρθ_ge
      exact mul_le_mul hA hB (by positivity) (by positivity)
    refine h1.trans ?_
    have hnum : (3125 / 23104 : ℝ) ≤ 1 / 7 := by norm_num
    have hpos : 0 ≤ θ ^ 2 / (m * L * (1 + 1 / τ)) := by positivity
    calc (C₄ * L * θ ^ 2 / (2 * m * (64 / 125))) *
          (1 / ((19 / 100 : ℝ) * (1 - σγ) / (γ : ℝ)))
        = (3125 / 23104) * (θ ^ 2 / (m * L * (1 + 1 / τ))) := by
          dsimp only [C₄]
          field_simp [hm_pos.ne', hL.ne', hγ_pos.ne', (by positivity : 1 + 1 / τ ≠ 0), h1σ.ne']
          ring
      _ ≤ (1 / 7) * (θ ^ 2 / (m * L * (1 + 1 / τ))) :=
          mul_le_mul_of_nonneg_right hnum hpos
      _ = θ ^ 2 / (7 * m * L * (1 + 1 / τ)) := by
          rw [div_mul_div_comm, one_mul]; ring
  have hphi_sum_nn : 0 ≤ ∑ s ∈ Finset.range (T * γ), Phi s / (1 - θ) ^ (s + 1) :=
    Finset.sum_nonneg fun s _ ↦ div_nonneg (hPhi s) (pow_nonneg h1θ_pos.le _)
  have hp1 : (C₃ * L / (2 * m * ρ ^ γ * (1 - θ))) * ∑ k ∈ Finset.Icc 1 (T * γ), q ^ k ≤
      33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) :=
    (mul_le_mul_of_nonneg_left hfirst_sum (by positivity)).trans hc1_le
  have hp2 : (C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ))) *
        ∑ t ∈ Finset.range T, ∑ r ∈ Finset.Icc 1 γ,
          q ^ (t * γ + r) * ∑ s ∈ Finset.range ((t + 1) * γ), Phi s / ρ ^ s ≤
      θ ^ 2 / (7 * m * L * (1 + 1 / τ)) *
        ∑ s ∈ Finset.range (T * γ), Phi s / (1 - θ) ^ (s + 1) := by
    have ha := mul_le_mul_of_nonneg_left hdouble_sum
      (by positivity : 0 ≤ C₄ * L * θ ^ 2 / (2 * m * ρ ^ (2 * γ) * (1 - θ)))
    have hb := mul_le_mul_of_nonneg_right hc2_le hphi_sum_nn
    exact (ha.trans_eq (mul_assoc _ _ _).symm).trans hb
  exact hIcc_eq.le.trans (hsum_split.trans (add_le_add hp1 hp2))

section StrongTVConsensusSum

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative consensus weighted sum bound for strongly convex time-varying accelerated
gradient tracking under `IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_strong_consensus_sum_le_of_isTimeVaryingConsensusTriple
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 < α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq (fun _ ↦ θ) γ γ +
      2 * tvWindowMaxX seq γ γ
    max (∑ k ∈ Finset.range (T * γ + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (T * γ + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) +
        θ ^ 2 / (7 * m * L * (1 + 1 / τ)) *
          ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ (fun _ ↦ θ) seq s / (1 - θ) ^ (s + 1) := by
  intro θ seq m C₃
  have hγ := hW.seq₁.one_le
  have hσ₀ := hW.seq₁.nonneg_sigma
  have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σγ ≤ 1 := by linarith
  have hL : 0 < L := hf.pos_L
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hγ_ge : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
  by_cases hE_neg : ¬ Nontrivial E
  · rw [not_nontrivial_iff_subsingleton] at hE_neg
    have hsub : Subsingleton (PiLp 2 fun _ : ι ↦ E) :=
      ⟨fun a b ↦ PiLp.ext fun i ↦ Subsingleton.elim (a i) (b i)⟩
    have hy0 : ∀ k, consensusProj (seq k).y = 0 := fun k ↦ @Subsingleton.elim _ hsub _ _
    have hx0' : ∀ k, consensusProj (seq k).x = 0 := fun k ↦ @Subsingleton.elim _ hsub _ _
    have hC3_0 : C₃ = 0 := by
      have hs_z : tvWindowMaxS seq γ γ = 0 :=
        le_antisymm (tvWindowMax_le le_rfl fun r _ ↦ by
          have h0 : consensusProj (seq r).s = 0 := @Subsingleton.elim _ hsub _ _
          simp [h0]) (tvWindowMaxS_nonneg seq γ γ)
      have hz_z : tvWindowMaxZ seq (fun _ ↦ θ) γ γ = 0 :=
        le_antisymm (tvWindowMax_le le_rfl fun r _ ↦ by
          have h0 : consensusProj (seq r).z = 0 := @Subsingleton.elim _ hsub _ _
          simp [h0]) (tvWindowMaxZ_nonneg seq (fun _ ↦ θ) γ γ)
      have hx_z : tvWindowMaxX seq γ γ = 0 :=
        le_antisymm (tvWindowMax_le le_rfl fun r _ ↦ by simp [hx0' r])
          (tvWindowMaxX_nonneg seq γ γ)
      dsimp only [C₃]; simp [hs_z, hz_z, hx_z]
    have hphi_0 : ∀ s, tvPhi f g L τ (fun _ ↦ θ) seq s = 0 := fun s ↦ by
      have hb0 : bregmanDiv f g (agentAvg (seq (s + 1)).x) (seq (s + 1)).y = 0 := by
        rw [bregmanDiv_apply]
        have hsum0 : ∑ i : ι, (f i (agentAvg (seq (s + 1)).x) - f i ((seq (s + 1)).y i) -
            ⟪g i ((seq (s + 1)).y i), agentAvg (seq (s + 1)).x - (seq (s + 1)).y i⟫_ℝ) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have heq : agentAvg (seq (s + 1)).x = (seq (s + 1)).y i := Subsingleton.elim _ _
            rw [heq, sub_self, sub_self, inner_zero_right, sub_zero]
        rw [hsum0, mul_zero]
      have hz0 : agentAvg (seq (s + 1)).z = agentAvg (seq s).z := Subsingleton.elim _ _
      rw [tvPhi_apply, hb0, hz0, sub_self, norm_zero, sq]
      ring
    simp_rw [hy0, hx0', hC3_0, hphi_0]
    simp
  have : Nontrivial E := not_not.mp hE_neg
  have hμL : μ ≤ L := hf.mu_le_L
  have hrad_ge : 1 ≤ Real.sqrt (1 + 1 / τ) :=
    Real.one_le_sqrt.mpr (by linarith [one_div_pos.mpr hτ])
  have hμα_le : μ * α ≤ (1 - σγ) ^ 2 / (3385 * (γ : ℝ) ^ 2) := by
    have h1 : α ≤ (1 - σγ) ^ 2 / (3385 * L * (γ : ℝ) ^ 2) := by
      have hnum : (1 - σγ) ^ 3 ≤ (1 - σγ) ^ 2 := by nlinarith [sq_nonneg (1 - σγ)]
      have hden : 3385 * L * (γ : ℝ) ^ 2 ≤ 3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ) := by
        calc 3385 * L * (γ : ℝ) ^ 2
            = 3385 * L * (γ : ℝ) ^ 2 * 1 * 1 := by ring
          _ ≤ 3385 * L * (γ : ℝ) ^ 2 * (γ : ℝ) * Real.sqrt (1 + 1 / τ) := by gcongr
          _ = 3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ) := by ring
      exact hα₁.trans (div_le_div₀ (by positivity) hnum (by positivity) hden)
    have h2 := mul_le_mul hμL h1 hα₀.le hL.le
    refine h2.trans_eq ?_
    field_simp [hL.ne', hγ_pos.ne']
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ (1 - σγ) / (116 * (γ : ℝ)) := by
    have hsq : Real.sqrt (μ * α) ≤ (1 - σγ) / (58 * (γ : ℝ)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : ((1 - σγ) / (58 * (γ : ℝ))) ^ 2 = (1 - σγ) ^ 2 / (3364 * (γ : ℝ) ^ 2) := by ring
      have h2 : (1 - σγ) ^ 2 / (3385 * (γ : ℝ) ^ 2) ≤
          (1 - σγ) ^ 2 / (3364 * (γ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; norm_num)
      linarith
    calc θ = Real.sqrt (μ * α) / 2 := rfl
      _ ≤ ((1 - σγ) / (58 * (γ : ℝ))) / 2 := by gcongr
      _ = (1 - σγ) / (116 * (γ : ℝ)) := by ring
  have hθ_lt_one : θ < 1 := by
    have h1 : (1 - σγ) / (116 * (γ : ℝ)) ≤ 1 / 116 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  have hC3_nn : 0 ≤ C₃ := by
    have h1 := tvWindowMaxS_nonneg seq γ γ
    have h2 := tvWindowMaxZ_nonneg seq (fun _ ↦ θ) γ γ
    have h3 := tvWindowMaxX_nonneg seq γ γ
    dsimp only [C₃]
    positivity
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hy0 : (seq 0).y = x₀ := rfl
    have hx0' : (seq 0).x = x₀ := rfl
    simp only [Nat.zero_mul, zero_add, Finset.range_one, Finset.sum_singleton, hy0, hx0', hx₀,
      norm_zero, sq, mul_zero, max_self, Finset.range_zero, Finset.sum_empty, add_zero]
    positivity
  · have hgeo := fun t : ℕ ↦
      tvAccGT_block_consensus_geometric_bound_of_isTimeVaryingConsensusTriple
        hf hW hτ hα₀.le hα₁ (fun _ ↦ hθ_pos) (fun _ ↦ le_rfl) (fun _ ↦ hθ_lt_one.le)
        (fun _ ↦ by linarith) x₀ t
    dsimp only at hgeo
    have hy0 : ‖consensusProj (seq 0).y‖ ^ 2 = 0 := by
      have h0 : (seq 0).y = x₀ := rfl
      rw [h0, hx₀, norm_zero, sq, mul_zero]
    have hx0' : ‖consensusProj (seq 0).x‖ ^ 2 = 0 := by
      have h0 : (seq 0).x = x₀ := rfl
      rw [h0, hx₀, norm_zero, sq, mul_zero]
    refine max_le
      (strong_consensus_sum_bound (u := fun k ↦ ‖consensusProj (seq k).y‖ ^ 2)
        hT hγ hm_pos hL hτ hσ₀ hσ₁ hC3_nn hθ_pos hθ_le
        (fun s ↦ tvPhi_nonneg hf hτ (fun _ ↦ θ) seq s) hy0 fun t _ r hr ↦ ?_)
      (strong_consensus_sum_bound (u := fun k ↦ ‖consensusProj (seq k).x‖ ^ 2)
        hT hγ hm_pos hL hτ hσ₀ hσ₁ hC3_nn hθ_pos hθ_le
        (fun s ↦ tvPhi_nonneg hf hτ (fun _ ↦ θ) seq s) hx0' fun t _ r hr ↦ ?_)
    · have hmem : t * γ + r ∈ Finset.Icc ((t + 1) * γ + 1 - γ) ((t + 1) * γ) := by
        rw [Finset.mem_Icc] at hr ⊢
        refine ⟨?_, ?_⟩
        · have : (t + 1) * γ + 1 - γ = t * γ + 1 := by rw [Nat.add_mul, one_mul]; omega
          omega
        · rw [Nat.add_mul, one_mul]; omega
      have hle_max : ‖consensusProj (seq (t * γ + r)).y‖ ^ 2 ≤
          tvWindowMaxY seq ((t + 1) * γ) γ := by
        rw [tvWindowMaxY_def]
        exact le_tvWindowMax (g := fun r ↦ ‖consensusProj (seq r).y‖ ^ 2) hγ hmem
      exact hle_max.trans ((le_max_left _ _).trans (hgeo t))
    · have hmem : t * γ + r ∈ Finset.Icc ((t + 1) * γ + 1 - γ) ((t + 1) * γ) := by
        rw [Finset.mem_Icc] at hr ⊢
        refine ⟨?_, ?_⟩
        · have : (t + 1) * γ + 1 - γ = t * γ + 1 := by rw [Nat.add_mul, one_mul]; omega
          omega
        · rw [Nat.add_mul, one_mul]; omega
      have hle_max : ‖consensusProj (seq (t * γ + r)).x‖ ^ 2 ≤
          tvWindowMaxX seq ((t + 1) * γ) γ := by
        rw [tvWindowMaxX_def]
        exact le_tvWindowMax (g := fun r ↦ ‖consensusProj (seq r).x‖ ^ 2) hγ hmem
      exact hle_max.trans ((le_max_right _ _).trans (hgeo t))

/-- Cumulative consensus weighted sum bound for strongly convex time-varying accelerated
gradient tracking under `IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_strong_consensus_sum_le
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 < α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq (fun _ ↦ θ) γ γ +
      2 * tvWindowMaxX seq γ γ
    max (∑ k ∈ Finset.range (T * γ + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (T * γ + 1),
          L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) +
        θ ^ 2 / (7 * m * L * (1 + 1 / τ)) *
          ∑ s ∈ Finset.range (T * γ), tvPhi f g L τ (fun _ ↦ θ) seq s / (1 - θ) ^ (s + 1) :=
  tvAccGT_strong_consensus_sum_le_of_isTimeVaryingConsensusTriple
    hf hμ hW.isTimeVaryingConsensusTriple hτ hα₀ hα₁ x₀ hx₀ T

end StrongTVConsensusSum

end Papers.arxiv_2104_02596

end
