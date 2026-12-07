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

public import Papers.arxiv_2104_02596.TimeVaryingConsensusSums

/-!
# Convergence of Accelerated Gradient Tracking over Time-Varying Graphs

Initial consensus bound (`Lemma \ref{lemma5}`), nonstrongly convex convergence rate
(`Theorem \ref{theorem3}`), strongly convex linear convergence rate (`Theorem \ref{theorem4}`),
nonstrongly convex nodewise convergence, and multi-step consensus post-processing contraction
(Section 3.1 remarks) for accelerated gradient tracking over time-varying graphs, formalized in
Lean under standard Lean axioms.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Sections 3.1 and 4.3:
* Lemma 5 (`\label{lemma5}`, L1186–1221): `tvInitMaxS`,
  `tvAccGT_nonstrong_init_consensus_bound_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_nonstrong_init_consensus_bound`.
* Theorem 3 (`\label{theorem3}`, L443–452, L1150–1183):
  `tvAccGT_nonstrong_energy_descent_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_nonstrong_convergence`.
* Theorem 4 (`\label{theorem4}`, L454–464, L1224–1249):
  `tvAccGT_strong_convergence_of_isTimeVaryingConsensusTriple`, `tvAccGT_strong_convergence`.
* Section 3.1 remarks (L468–476):
  `tvAccGT_nonstrong_nodewise_convergence_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_nonstrong_nodewise_convergence`,
  `tvAccGT_avg_postprocess_contraction_of_isTimeVaryingConsensusSeq`,
  `tvAccGT_avg_postprocess_contraction`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Initial Gradient Consensus Maximum Helper -/

section InitMaxS

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum squared gradient-tracking consensus error `max_{0 ≤ r ≤ γ} ‖Π s^r‖^2` over the
initial `γ + 1` iterations. -/
@[expose] def tvInitMaxS (seq : ℕ → AccGTIterate ι E) (γ : ℕ) : ℝ :=
  (Finset.range (γ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos γ)⟩
    fun r ↦ ‖consensusProj (seq r).s‖ ^ 2

theorem tvInitMaxS_def (seq : ℕ → AccGTIterate ι E) (γ : ℕ) :
    tvInitMaxS seq γ = (Finset.range (γ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos γ)⟩
      fun r ↦ ‖consensusProj (seq r).s‖ ^ 2 := rfl

@[simp, grind =]
theorem tvInitMaxS_apply (seq : ℕ → AccGTIterate ι E) (γ : ℕ) :
    tvInitMaxS seq γ = (Finset.range (γ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos γ)⟩
      fun r ↦ ‖consensusProj (seq r).s‖ ^ 2 := rfl

/-- Nonnegativity of `tvInitMaxS`. -/
theorem tvInitMaxS_nonneg (seq : ℕ → AccGTIterate ι E) (γ : ℕ) : 0 ≤ tvInitMaxS seq γ :=
  le_trans (sq_nonneg _) (Finset.le_sup' (fun r ↦ ‖consensusProj (seq r).s‖ ^ 2)
    (Finset.mem_range.mpr (Nat.succ_pos γ)))

/-- Pointwise bound `‖consensusProj (seq r).s‖ ^ 2 ≤ tvInitMaxS seq γ` for `r ≤ γ`. -/
theorem le_tvInitMaxS {seq : ℕ → AccGTIterate ι E} {γ r : ℕ} (hr : r ≤ γ) :
    ‖consensusProj (seq r).s‖ ^ 2 ≤ tvInitMaxS seq γ :=
  Finset.le_sup' (fun t ↦ ‖consensusProj (seq t).s‖ ^ 2)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

/-- Comparison `tvWindowMaxS seq γ γ ≤ tvInitMaxS seq γ` between `{1, ..., γ}` and `{0, ..., γ}`. -/
theorem tvWindowMaxS_le_tvInitMaxS (seq : ℕ → AccGTIterate ι E) (γ : ℕ) :
    tvWindowMaxS seq γ γ ≤ tvInitMaxS seq γ :=
  (tvWindowMaxS_def seq γ γ).symm ▸
    tvWindowMax_le (tvInitMaxS_nonneg seq γ) fun _ hr ↦ le_tvInitMaxS (Finset.mem_Icc.mp hr).2

/-- Initial step bound `‖consensusProj (seq 0).s‖ ^ 2 ≤ tvInitMaxS seq γ`. -/
theorem norm_consensusProj_s0_sq_le_tvInitMaxS (seq : ℕ → AccGTIterate ι E) (γ : ℕ) :
    ‖consensusProj (seq 0).s‖ ^ 2 ≤ tvInitMaxS seq γ := le_tvInitMaxS (Nat.zero_le γ)

end InitMaxS

/-! ### 2. Initial Consensus Bound (`Lemma \ref{lemma5}`) -/

section Lemma5

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_kronId_proj_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (v : PiLp 2 fun _ : ι ↦ E) : ‖consensusProj (Matrix.kronIdMap W v)‖ ≤ ‖consensusProj v‖ :=
  (norm_consensusProj_kronIdMap_le hW v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2OpNorm_sub_completeConsensus_le_one hW))

private lemma nonstrong_tv_theta_norm_z_le
    {g : ι → E → E} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ) {α : ℝ} (hα₀ : 0 < α)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    θ k * ‖consensusProj (seq k).z‖ ≤ α * ∑ t ∈ Finset.range k, ‖consensusProj (seq t).s‖ := by
  intro seq; induction k with
  | zero => have hz0 : (seq 0).z = x₀ := rfl; simp [hz0, hx₀]
  | succ k ih =>
    have hstep : consensusProj (seq (k + 1)).z =
        consensusProj (Matrix.kronIdMap (W₂ k) (seq k).z) -
          (α / θ k) • consensusProj (seq k).s := by
      dsimp only [seq]; rw [tvAccGTSeq_succ_z, zero_mul, zero_div, add_zero, inv_one, one_smul,
        zero_smul, zero_add, consensusProj_sub, consensusProj_smul]
    have hnorm : ‖consensusProj (seq (k + 1)).z‖ ≤
        ‖consensusProj (seq k).z‖ + (α / θ k) * ‖consensusProj (seq k).s‖ :=
      calc ‖consensusProj (seq (k + 1)).z‖
          = ‖consensusProj (Matrix.kronIdMap (W₂ k) (seq k).z) -
              (α / θ k) • consensusProj (seq k).s‖ := by rw [hstep]
        _ ≤ ‖consensusProj (Matrix.kronIdMap (W₂ k) (seq k).z)‖ +
              ‖(α / θ k) • consensusProj (seq k).s‖ := norm_sub_le _ _
        _ = ‖consensusProj (Matrix.kronIdMap (W₂ k) (seq k).z)‖ +
              (α / θ k) * ‖consensusProj (seq k).s‖ := by
              rw [norm_smul, Real.norm_of_nonneg (div_pos hα₀ (hθ.pos k)).le]
        _ ≤ ‖consensusProj (seq k).z‖ + (α / θ k) * ‖consensusProj (seq k).s‖ :=
              add_le_add (norm_kronId_proj_le (hW.seq₂.mem_doublyStochastic k) (seq k).z) le_rfl
    have h1 := mul_le_mul_of_nonneg_right (hθ.succ_lt k).le
      (norm_nonneg (consensusProj (seq (k + 1)).z))
    have h2 := (mul_le_mul_of_nonneg_left hnorm (hθ.nonneg k)).trans_eq
      (by rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hθ.ne_zero k)])
    rw [Finset.sum_range_succ, mul_add]; linarith

private lemma nonstrong_tv_norm_x_le
    {g : ι → E → E} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ) (α : ℝ)
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (k : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    ‖consensusProj (seq k).x‖ ≤
      (162 / 100 : ℝ) * ∑ t ∈ Finset.range k, θ (t + 1) * ‖consensusProj (seq (t + 1)).z‖ := by
  intro seq
  have hrec : ∀ n, ‖consensusProj (seq n).x‖ ≤
      ∑ t ∈ Finset.range n, θ t * ‖consensusProj (seq (t + 1)).z‖ := by
    intro n; induction n with
    | zero => have hx0' : (seq 0).x = x₀ := rfl; simp [hx0', hx₀]
    | succ n ihn =>
      have hstep : consensusProj (seq (n + 1)).x = θ n • consensusProj (seq (n + 1)).z +
          (1 - θ n) • consensusProj (Matrix.kronIdMap (W₃ n) (seq n).x) := by
        dsimp only [seq]
        rw [tvAccGTSeq_succ_x, consensusProj_add, consensusProj_smul, consensusProj_smul]
      have h1 : (1 - θ n) * ‖consensusProj (Matrix.kronIdMap (W₃ n) (seq n).x)‖ ≤
          ‖consensusProj (seq n).x‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.nonneg n])).trans
          (norm_kronId_proj_le (hW.seq₃.mem_doublyStochastic n) _)
      have hnorm : ‖consensusProj (seq (n + 1)).x‖ ≤
          θ n * ‖consensusProj (seq (n + 1)).z‖ + ‖consensusProj (seq n).x‖ := by
        rw [hstep]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hθ.nonneg n),
          Real.norm_of_nonneg (sub_nonneg.mpr (hθ.le_one n))]; linarith
      rw [Finset.sum_range_succ]; linarith
  refine (hrec k).trans ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hθ.le_mul_succ t)
      (norm_nonneg (consensusProj (seq (t + 1)).z))

variable [Nonempty ι]

/-- Initial gradient consensus bound (`Lemma \ref{lemma5}`) under
`IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_nonstrong_init_consensus_bound_of_isTimeVaryingConsensusTriple
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) :
    let τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ +
      2 * tvWindowMaxX seq γ γ
    235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) ≤
      (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ := by
  intro τ seq m C₃
  have hγ := hW.seq₁.one_le; have h1σ : 0 < 1 - σγ := sub_pos.mpr hW.seq₁.sigma_lt_one
  have h1σ_le : 1 - σγ ≤ 1 := by linarith [hW.seq₁.nonneg_sigma]
  have hL : 0 < L := hf.pos_L; have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  set S₀ : ℝ := tvInitMaxS seq γ; have hS₀_nn : 0 ≤ S₀ := tvInitMaxS_nonneg seq γ
  have hα_sq : α ^ 2 ≤ (1 - σγ) ^ 8 / (21675 ^ 2 * L ^ 2 * (γ : ℝ) ^ 8) :=
    (pow_le_pow_left₀ hα₀.le hα₁ 2).trans_eq (by ring)
  have hz_win : ∀ r ∈ Finset.Icc 1 γ,
      θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 ≤ α ^ 2 * (γ : ℝ) ^ 2 * S₀ := fun r hr ↦ by
    have hsub : ∑ t ∈ Finset.range r, ‖consensusProj (seq t).s‖ ≤
        ∑ t ∈ Finset.range γ, ‖consensusProj (seq t).s‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Finset.mem_Icc.mp hr).2) (fun _ _ _ ↦ norm_nonneg _)
    have hsq : θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 ≤
        α ^ 2 * (∑ t ∈ Finset.range γ, ‖consensusProj (seq t).s‖) ^ 2 := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (hθ.nonneg r) (norm_nonneg _))
        ((nonstrong_tv_theta_norm_z_le (g := g) hW hθ hα₀ x₀ hx₀ r).trans
          (mul_le_mul_of_nonneg_left hsub hα₀.le)) 2
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.range γ) fun t ↦ ‖consensusProj (seq t).s‖
    have hs : ∑ t ∈ Finset.range γ, ‖consensusProj (seq t).s‖ ^ 2 ≤ (γ : ℝ) * S₀ :=
      (Finset.sum_le_sum fun t ht ↦ le_tvInitMaxS (γ := γ) (Finset.mem_range.mp ht).le).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [Finset.card_range] at hcs
    exact (hsq.trans (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hs hγ_pos.le)) (sq_nonneg α))).trans_eq (by ring)
  have hMz_le : tvWindowMaxZ seq θ γ γ ≤ α ^ 2 * (γ : ℝ) ^ 2 * S₀ :=
    (tvWindowMaxZ_def seq θ γ γ).symm ▸ tvWindowMax_le (mul_nonneg (by positivity) hS₀_nn)
      fun r hr ↦ hz_win r (by rwa [show γ + 1 - γ = 1 by omega] at hr)
  have hx_win : ∀ r ∈ Finset.Icc 1 γ,
      ‖consensusProj (seq r).x‖ ^ 2 ≤ (263 / 100 : ℝ) * α ^ 2 * (γ : ℝ) ^ 4 * S₀ := fun r hr ↦ by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_Icc.mp hr).2)
      fun t _ _ ↦ mul_nonneg (hθ.nonneg (t + 1)) (norm_nonneg (consensusProj (seq (t + 1)).z))
    have hsq : ‖consensusProj (seq r).x‖ ^ 2 ≤ (263 / 100 : ℝ) *
        (∑ t ∈ Finset.range γ, θ (t + 1) * ‖consensusProj (seq (t + 1)).z‖) ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) ((nonstrong_tv_norm_x_le (g := g)
        hW hθ α x₀ hx₀ r).trans (mul_le_mul_of_nonneg_left hsub (by norm_num))) 2
      rw [mul_pow] at hp; exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.range γ)
      fun t ↦ θ (t + 1) * ‖consensusProj (seq (t + 1)).z‖
    simp only [Finset.card_range, mul_pow] at hcs
    have hz : ∑ t ∈ Finset.range γ, θ (t + 1) ^ 2 * ‖consensusProj (seq (t + 1)).z‖ ^ 2 ≤
        (γ : ℝ) * (α ^ 2 * (γ : ℝ) ^ 2 * S₀) :=
      (Finset.sum_le_sum fun t ht ↦ hz_win (t + 1) (Finset.mem_Icc.mpr
        ⟨Nat.succ_pos t, Nat.succ_le_of_lt (Finset.mem_range.mp ht)⟩)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    exact (hsq.trans (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hz hγ_pos.le)) (by norm_num))).trans_eq (by ring)
  have hMx_le : tvWindowMaxX seq γ γ ≤ (263 / 100 : ℝ) * α ^ 2 * (γ : ℝ) ^ 4 * S₀ :=
    (tvWindowMaxX_def seq γ γ).symm ▸ tvWindowMax_le (mul_nonneg (by positivity) hS₀_nn)
      fun r hr ↦ hx_win r (by rwa [show γ + 1 - γ = 1 by omega] at hr)
  set B : ℝ := (1 - σγ) / (m * L * (γ : ℝ)) * S₀
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) hS₀_nn
  set K : ℝ := 235 * (γ : ℝ) ^ 3 * L / (m * (1 - σγ) ^ 3); have hK_nn : 0 ≤ K := by positivity
  have h1τ : 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 ≤ 1 + 1 / τ := by
    dsimp only [τ]; rw [one_div_div]; linarith
  have hinvτ := (one_div_le_one_div_of_le (by positivity) h1τ).trans_eq (one_div_div _ _)
  have hS_term : K * ((1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) *
      tvWindowMaxS seq γ γ) ≤ (1 / 27 : ℝ) * B :=
    calc _ ≤ K * ((1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2) * (1 / (1 + 1 / τ)) * S₀) := by
          rw [show (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) =
              (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2) * (1 / (1 + 1 / τ)) by
            rw [← div_div, div_eq_mul_one_div]]
          gcongr
          exact tvWindowMaxS_le_tvInitMaxS seq γ
      _ ≤ K * ((1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2) *
            ((1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)) * S₀) := by gcongr
      _ = (47 / 1296 : ℝ) * B := by
          dsimp only [K, B]; field_simp [hm_pos.ne', h1σ.ne', hL.ne', hγ_pos.ne']; ring
      _ ≤ (1 / 27 : ℝ) * B := mul_le_mul_of_nonneg_right (by norm_num) hB_nn
  have h1σ5 : (1 - σγ) ^ 5 ≤ 1 - σγ :=
    (pow_le_pow_of_le_one h1σ.le h1σ_le (by norm_num : 1 ≤ 5)).trans_eq (pow_one _)
  have h1σ3 : (1 - σγ) ^ 3 ≤ 1 - σγ :=
    (pow_le_pow_of_le_one h1σ.le h1σ_le (by norm_num : 1 ≤ 3)).trans_eq (pow_one _)
  have hZ_term : K * (442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ) ≤
      (1 / 4523 : ℝ) * B :=
    calc _ ≤ K * (442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 *
          ((1 - σγ) ^ 8 / (21675 ^ 2 * L ^ 2 * (γ : ℝ) ^ 8) * (γ : ℝ) ^ 2 * S₀)) := by
          gcongr; exact hMz_le.trans (by gcongr)
      _ = (103870 / 21675 ^ 2 : ℝ) * ((1 - σγ) ^ 3 / (m * L * (γ : ℝ)) * S₀) := by
          dsimp only [K]; field_simp [hm_pos.ne', h1σ.ne', hL.ne', hγ_pos.ne']; ring
      _ ≤ (1 / 4523 : ℝ) * B :=
          mul_le_mul (by norm_num) (by dsimp only [B]; gcongr) (by positivity) (by norm_num)
  have hX_term : K * (2 * tvWindowMaxX seq γ γ) ≤ (1 / 380070 : ℝ) * B :=
    calc _ ≤ K * (2 * ((263 / 100 : ℝ) * ((1 - σγ) ^ 8 / (21675 ^ 2 * L ^ 2 * (γ : ℝ) ^ 8)) *
          (γ : ℝ) ^ 4 * S₀)) := by gcongr; exact hMx_le.trans (by gcongr)
      _ = (12361 / (10 * 21675 ^ 2) : ℝ) * ((1 - σγ) ^ 5 / (m * L * (γ : ℝ)) * S₀) := by
          dsimp only [K]; field_simp [hm_pos.ne', h1σ.ne', hL.ne', hγ_pos.ne']; ring
      _ ≤ (1 / 380070 : ℝ) * B :=
          mul_le_mul (by norm_num) (by dsimp only [B]; gcongr) (by positivity) (by norm_num)
  calc 235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3)
      = K * ((1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ) +
        K * (442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ) +
        K * (2 * tvWindowMaxX seq γ γ) := by dsimp only [K, C₃]; ring
    _ ≤ (1 / 27 + 1 / 4523 + 1 / 380070 : ℝ) * B := by linarith only [hS_term, hZ_term, hX_term]
    _ ≤ (1 / 20 : ℝ) * B := mul_le_mul_of_nonneg_right (by norm_num) hB_nn
    _ = (1 - σγ) / (20 * m * L * (γ : ℝ)) * S₀ := by dsimp only [B]; ring

/-- Initial gradient consensus bound (`Lemma \ref{lemma5}`) under `IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_nonstrong_init_consensus_bound
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) :
    let τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ +
      2 * tvWindowMaxX seq γ γ
    235 * (γ : ℝ) ^ 3 * C₃ * L / (m * (1 - σγ) ^ 3) ≤
      (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ :=
  tvAccGT_nonstrong_init_consensus_bound_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hθ hα₀ hα₁ x₀ hx₀

end Lemma5

/-! ### 3. Nonstrongly Convex Time-Varying Convergence (`Theorem \ref{theorem3}`) -/

private lemma coeff_mul_tvPhi_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ L τ A cb cz : ℝ}
    {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g) (θ : ℕ → ℝ)
    (seq : ℕ → AccGTIterate ι E) (r : ℕ)
    (hb : A * (2 * (Fintype.card ι : ℝ) * L * (1 + τ) / θ r ^ 2) ≤ cb)
    (hz : A * (2 * (Fintype.card ι : ℝ) * L ^ 2 * (1 + 1 / τ)) ≤ cz) :
    A * tvPhi f g L τ θ seq r ≤
      cz * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
        cb * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y := by
  rw [tvPhi_apply]
  have h1 := mul_le_mul_of_nonneg_right hb
    (bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq (r + 1)).y)
  have h2 := mul_le_mul_of_nonneg_right hz
    (sq_nonneg ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖)
  rw [mul_add, ← mul_assoc, ← mul_assoc]; linarith only [h1, h2]

section Theorem3

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma alpha_le_of_21675 {γ : ℕ} (hγ : 1 ≤ γ) {σγ L α : ℝ} (hσ₀ : 0 ≤ σγ)
    (hσ₁ : σγ < 1) (hL : 0 < L) (hα : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4)) :
    let τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)
    α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)) := by
  intro τ; have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hsqrt : Real.sqrt (1 + 1 / τ) ≤ (21675 / 3385 : ℝ) * (γ : ℝ) / (1 - σγ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have h1 : (1 : ℝ) ≤ (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 :=
      (one_le_div (by positivity)).mpr
        ((pow_le_one₀ h1σ.le (by linarith)).trans (one_le_pow₀ (Nat.one_le_cast.mpr hγ)))
    have hinv : 1 / τ = 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 := by dsimp only [τ]; rw [one_div_div]
    calc 1 + 1 / τ ≤ (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 + 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 := by
          linarith only [h1, hinv]
      _ = 41 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 := by ring
      _ ≤ ((21675 / 3385 : ℝ) * (γ : ℝ) / (1 - σγ)) ^ 2 := by
          rw [div_pow, mul_pow]; gcongr; norm_num
  have hden : 3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ) ≤ 21675 * L * (γ : ℝ) ^ 4 / (1 - σγ) :=
    (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by field_simp [h1σ.ne'])
  exact hα.trans ((div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 - σγ) ^ 3)
    (by positivity) hden).trans_eq' (by field_simp [h1σ.ne', hL.ne', hγ_pos.ne']))

private lemma ten_gamma_sq_div_le {γ : ℕ} (hγ : 1 ≤ γ) {σγ m L : ℝ} (hσ₁ : σγ < 1)
    (hm_pos : 0 < m) (hL : 0 < L) :
    let τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)
    10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) ≤ 1 / (4 * m * L) := by
  intro τ; have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have h1τ : 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 ≤ 1 + 1 / τ := by
    dsimp only [τ]; rw [one_div_div]; linarith
  have hinv := (one_div_le_one_div_of_le (by positivity) h1τ).trans_eq (one_div_div _ _)
  calc 10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2)
      = 10 * (γ : ℝ) ^ 2 / (m * L * (1 - σγ) ^ 2) * (1 / (1 + 1 / τ)) := by
          rw [show m * L * (1 + 1 / τ) * (1 - σγ) ^ 2 =
              m * L * (1 - σγ) ^ 2 * (1 + 1 / τ) by ring, ← div_div, div_eq_mul_one_div]
    _ ≤ 10 * (γ : ℝ) ^ 2 / (m * L * (1 - σγ) ^ 2) *
        ((1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)) := by gcongr
    _ = 1 / (4 * m * L) := by field_simp [h1σ.ne', hm_pos.ne', hL.ne', hγ_pos.ne']; ring

/-- Energy descent inequality for nonstrongly convex time-varying accelerated gradient tracking. -/
theorem tvAccGT_nonstrong_energy_descent_of_isTimeVaryingConsensusTriple
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (xStar : E) (T : ℕ) :
    let τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    (aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar) / θ (T * γ) ^ 2 +
        (1 / (2 * α)) * ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2 +
        (1 / (5 * m * L)) * ∑ r ∈ Finset.range (T * γ), tvPhi f g L τ θ seq r ≤
      (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
        (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ := by
  intro τ seq m
  have hγ := hW.seq₁.one_le; have hσ₀ := hW.seq₁.nonneg_sigma; have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁; have h1σ_le : 1 - σγ ≤ 1 := by linarith
  have hL : 0 < L := hf.pos_L; have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_ge : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have htele := inexactAccGT_nonstrong_telescope hf W₁ W₂ W₃
    (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₁.mem_doublyStochastic k))
    (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₂.mem_doublyStochastic k))
    (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₃.mem_doublyStochastic k))
    hα₀ hθ x₀ xStar (T * γ)
  have hcons := (le_max_left _ _).trans
    (tvAccGT_nonstrong_consensus_sum_le_of_isTimeVaryingConsensusTriple
      hf hW hτ hα₀ (alpha_le_of_21675 hγ hσ₀ hσ₁ hL hα₁) hθ x₀ hx₀ T)
  have hinit := tvAccGT_nonstrong_init_consensus_bound_of_isTimeVaryingConsensusTriple
    hf hW hθ hα₀ hα₁ x₀ hx₀
  have h1σ4 : (1 - σγ) ^ 4 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
  have hγ4 : (1 : ℝ) ≤ (γ : ℝ) ^ 4 := one_le_pow₀ hγ_ge
  have hα_le_L : α ≤ 1 / (21675 * L) :=
    hα₁.trans (div_le_div₀ (by positivity) h1σ4 (by positivity)
      (by simpa using mul_le_mul_of_nonneg_left hγ4 (by positivity : 0 ≤ 21675 * L)))
  have h1α_ge : L / 2 ≤ 1 / (2 * α) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [(le_div_iff₀ (by positivity)).mp hα_le_L]
  have hneg_split :
      ∑ r ∈ Finset.range (T * γ),
          ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
            (1 / θ r ^ 2) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y) ≤
        ∑ k ∈ Finset.range (T * γ + 1),
          ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            thetaPrevInvSq θ k * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; refine add_le_add ?_ ?_
    · rw [Finset.sum_range_succ]; linarith [mul_nonneg (sub_nonneg.mpr h1α_ge)
        (sq_nonneg ‖agentAvg (seq (T * γ + 1)).z - agentAvg (seq (T * γ)).z‖)]
    · rw [Finset.sum_range_succ', thetaPrevInvSq_zero, zero_mul, add_zero]
      exact le_of_eq (Finset.sum_congr rfl fun r _ ↦ by rw [thetaPrevInvSq_succ, one_div, inv_pow])
  set A : ℝ := 10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) + 1 / (5 * m * L)
  have hA_le : A ≤ 9 / (20 * m * L) := by
    have hc := ten_gamma_sq_div_le hγ hσ₁ hm_pos hL; dsimp only [A, τ] at hc ⊢
    linarith only [hc, show 1 / (4 * m * L) + 1 / (5 * m * L) = 9 / (20 * m * L) by ring]
  have hτ_le : τ ≤ 1 / 40 := by
    dsimp only [τ]
    refine div_le_div₀ (by positivity) (pow_le_one₀ h1σ.le h1σ_le) (by positivity) ?_
    nlinarith [(one_le_pow₀ hγ_ge : (1 : ℝ) ≤ (γ : ℝ) ^ 2)]
  have hsq : (1 - σγ) ^ 2 ≤ (γ : ℝ) ^ 2 := (pow_le_one₀ h1σ.le h1σ_le).trans (one_le_pow₀ hγ_ge)
  have hinv : 1 + 1 / τ ≤ 41 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 := (one_le_div (by positivity)).mpr hsq
    have h2 : 1 / τ = 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 := by dsimp only [τ]; rw [one_div_div]
    linarith only [h1, h2, show 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 +
      (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 = 41 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 by ring]
  have hdiv_le : (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 ≤ (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 :=
    (le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr hsq)).trans_eq
      (by field_simp [h1σ.ne'])
  have h2α : (21675 / 2 : ℝ) * L * (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 ≤ 1 / (2 * α) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(le_div_iff₀ (by positivity)).mp hα₁]
  have hL2 : L / 2 ≤ (1 / 2 : ℝ) * L * (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (h1σ4.trans hγ4) (by positivity : 0 ≤ L / 2)]
  have hphi_comb : A * ∑ r ∈ Finset.range (T * γ), tvPhi f g L τ θ seq r ≤
      ∑ r ∈ Finset.range (T * γ),
        ((1 / (2 * α) - L / 2) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
          (1 / θ r ^ 2) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ coeff_mul_tvPhi_le hf θ seq r ?_ ?_
    · calc _ ≤ (9 / (20 * m * L)) * (2 * m * L * (1 + τ) / θ r ^ 2) := by gcongr
        _ = (9 / 10) * (1 + τ) * (1 / θ r ^ 2) := by
            field_simp [hm_pos.ne', hL.ne', hθ.ne_zero r]; ring
        _ ≤ 1 * (1 / θ r ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hτ_le]) (by positivity)
        _ = 1 / θ r ^ 2 := one_mul _
    · calc _ ≤ (9 / (20 * m * L)) * (2 * m * L ^ 2 * (1 + 1 / τ)) := by gcongr
        _ = (9 / 10) * L * (1 + 1 / τ) := by field_simp [hm_pos.ne', hL.ne']; ring
        _ ≤ (9 / 10) * L * (41 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2) := by gcongr
        _ = (369 / 10 : ℝ) * L * ((γ : ℝ) ^ 2 / (1 - σγ) ^ 2) := by ring
        _ ≤ (369 / 10 : ℝ) * L * ((γ : ℝ) ^ 4 / (1 - σγ) ^ 4) := by gcongr
        _ ≤ 10837 * L * (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 := by rw [mul_div_assoc']; gcongr; norm_num
        _ ≤ 1 / (2 * α) - L / 2 := by
            linarith only [hL2, h2α, show (10837 : ℝ) * L * (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 +
              (1 / 2 : ℝ) * L * (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 =
              (21675 / 2 : ℝ) * L * (γ : ℝ) ^ 4 / (1 - σγ) ^ 4 by ring]
  dsimp only [A] at hphi_comb; rw [add_mul] at hphi_comb
  dsimp only [τ, seq, m] at htele hcons hinit hneg_split hphi_comb ⊢
  linarith only [htele, hcons, hinit, hneg_split, hphi_comb]

private lemma tvAccGT_nonstrong_obj_and_phi_le
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (K : ℕ) :
    let τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2)
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    let E₀ := (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ
    aggregateObj f (agentAvg (seq (K * γ + 1)).x) - aggregateObj f xStar ≤ θ (K * γ) ^ 2 * E₀ ∧
      (1 / (5 * m * L)) * ∑ r ∈ Finset.range (K * γ), tvPhi f g L τ θ seq r ≤ E₀ := by
  intro τ seq m E₀
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hW.seq₁.sigma_lt_one; have hL : 0 < L := hf.pos_L
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hW.seq₁.one_le
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hdesc := tvAccGT_nonstrong_energy_descent_of_isTimeVaryingConsensusTriple
    hf hW hθ hα₀ hα₁ x₀ hx₀ xStar K
  have hobj_nn : 0 ≤ (aggregateObj f (agentAvg (seq (K * γ + 1)).x) - aggregateObj f xStar) /
      θ (K * γ) ^ 2 := div_nonneg (sub_nonneg.mpr (hxStar (Set.mem_univ _))) (sq_nonneg _)
  have hz_nn : 0 ≤ (1 / (2 * α)) * ‖agentAvg (seq (K * γ + 1)).z - xStar‖ ^ 2 := by positivity
  have hphi_nn : 0 ≤ (1 / (5 * m * L)) * ∑ r ∈ Finset.range (K * γ), tvPhi f g L τ θ seq r :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ tvPhi_nonneg hf hτ θ seq r)
  have hdiv : (aggregateObj f (agentAvg (seq (K * γ + 1)).x) - aggregateObj f xStar) /
      θ (K * γ) ^ 2 ≤ E₀ := by linarith only [hdesc, hz_nn, hphi_nn]
  exact ⟨((div_le_iff₀ (sq_pos_of_pos (hθ.pos (K * γ)))).mp hdiv).trans_eq (mul_comm _ _),
    by linarith only [hdesc, hobj_nn, hz_nn]⟩

private lemma tvAccGT_nonstrong_consensus_le_nine_fourths
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    let E₀ := (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ
    max (∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).y‖ ^ 2)
        (∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * θ k ^ 2) * ‖consensusProj (seq k).x‖ ^ 2) ≤
      (9 / 4 : ℝ) * E₀ := by
  intro seq m E₀
  have hγ := hW.seq₁.one_le; have hσ₀ := hW.seq₁.nonneg_sigma; have hσ₁ := hW.seq₁.sigma_lt_one
  have hL : 0 < L := hf.pos_L; have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁; have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  set τ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2); have hτ : 0 < τ := by positivity
  have hSPhi_le := (tvAccGT_nonstrong_obj_and_phi_le hf hW hxStar hθ hα₀ hα₁ x₀ hx₀ T).2
  have hcons := tvAccGT_nonstrong_consensus_sum_le_of_isTimeVaryingConsensusTriple
    hf hW hτ hα₀ (alpha_le_of_21675 hγ hσ₀ hσ₁ hL hα₁) hθ x₀ hx₀ T
  have hinit := tvAccGT_nonstrong_init_consensus_bound_of_isTimeVaryingConsensusTriple
    hf hW hθ hα₀ hα₁ x₀ hx₀
  have hphi_le : 10 * (γ : ℝ) ^ 2 / (m * L * (1 + 1 / τ) * (1 - σγ) ^ 2) *
      ∑ r ∈ Finset.range (T * γ), tvPhi f g L τ θ seq r ≤ (5 / 4) * E₀ := by
    have h1 := mul_le_mul_of_nonneg_right (ten_gamma_sq_div_le hγ hσ₁ hm_pos hL)
      (Finset.sum_nonneg (s := Finset.range (T * γ)) fun r _ ↦ tvPhi_nonneg hf hτ θ seq r)
    dsimp only [τ, seq, m, E₀] at hSPhi_le ⊢
    linarith only [h1, hSPhi_le, show 1 / (4 * m * L) * ∑ r ∈ Finset.range (T * γ),
      tvPhi f g L τ θ seq r = (5 / 4) * ((1 / (5 * m * L)) *
      ∑ r ∈ Finset.range (T * γ), tvPhi f g L τ θ seq r) by ring]
  have hinit_le : (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ ≤ E₀ := by
    dsimp only [E₀]
    linarith only [show 0 ≤ 1 / (2 * α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 by positivity]
  dsimp only [τ, seq, m, E₀] at hcons hinit hphi_le hinit_le ⊢
  linarith only [hcons, hinit, hphi_le, hinit_le]

/-- Global convergence rate of nonstrongly convex time-varying accelerated gradient tracking
(`Theorem \ref{theorem3}`) under `IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar ≤
        1 / ((T : ℝ) * γ + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) ∧
      (1 / m) * ‖consensusProj (seq (T * γ)).x‖ ^ 2 ≤
        9 / (2 * L * ((T : ℝ) * γ + 1) ^ 2) *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) := by
  intro seq m
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hW.seq₁.sigma_lt_one; have hL : 0 < L := hf.pos_L
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hW.seq₁.one_le
  set E₀ := (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
    (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ
  have hE₀_nn : 0 ≤ E₀ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (tvInitMaxS_nonneg seq γ))
  have hθK_sq : θ (T * γ) ^ 2 ≤ 4 / ((T : ℝ) * γ + 1) ^ 2 := by
    have h2 := pow_le_pow_left₀ (hθ.nonneg (T * γ)) (hθ.le_two_div_add_one (T * γ)) 2
    rw [Nat.cast_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2; exact h2
  refine ⟨?_, ?_⟩
  · have hobj := (tvAccGT_nonstrong_obj_and_phi_le hf hW hxStar hθ hα₀ hα₁ x₀ hx₀ T).1
    exact (hobj.trans (mul_le_mul_of_nonneg_right hθK_sq hE₀_nn)).trans_eq (by ring)
  · have h9 := (le_max_right _ _).trans
      (tvAccGT_nonstrong_consensus_le_nine_fourths hf hW hxStar hθ hα₀ hα₁ x₀ hx₀ T)
    have hweighted := (Finset.single_le_sum (f := fun k ↦ L / (2 * m * θ k ^ 2) *
      ‖consensusProj (seq k).x‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self (T * γ)))).trans h9
    have hx_eq : (1 / m) * ‖consensusProj (seq (T * γ)).x‖ ^ 2 = (2 * θ (T * γ) ^ 2 / L) *
        (L / (2 * m * θ (T * γ) ^ 2) * ‖consensusProj (seq (T * γ)).x‖ ^ 2) := by
      field_simp [hm_pos.ne', hL.ne', (hθ.pos (T * γ)).ne']
    have h2θ_le : 2 * θ (T * γ) ^ 2 / L ≤ 8 / (L * ((T : ℝ) * γ + 1) ^ 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθK_sq zero_le_two) hL.le).trans_eq
        (by field_simp [hL.ne', (by positivity : (T : ℝ) * γ + 1 ≠ 0)]; ring)
    rw [hx_eq]; refine (mul_le_mul h2θ_le hweighted (by positivity) (by positivity)).trans_eq ?_
    field_simp [hL.ne', (by positivity : (T : ℝ) * γ + 1 ≠ 0)]; ring

/-- Global convergence rate of nonstrongly convex time-varying accelerated gradient tracking
(`Theorem \ref{theorem3}`) under `IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_nonstrong_convergence
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar ≤
        1 / ((T : ℝ) * γ + 1) ^ 2 *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) ∧
      (1 / m) * ‖consensusProj (seq (T * γ)).x‖ ^ 2 ≤
        9 / (2 * L * ((T : ℝ) * γ + 1) ^ 2) *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) :=
  tvAccGT_nonstrong_convergence_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hxStar hθ hα₀ hα₁ x₀ hx₀ T

end Theorem3

/-! ### 4. Strongly Convex Time-Varying Convergence (`Theorem \ref{theorem4}`) -/

section Theorem4

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma alpha_le_of_4244 {γ : ℕ} (hγ : 1 ≤ γ) {σγ L α : ℝ}
    (hσ₁ : σγ < 1) (hL : 0 < L) (hα : α ≤ (1 - σγ) ^ 3 / (4244 * L * (γ : ℝ) ^ 3)) :
    α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / (7 / 4 : ℝ))) := by
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁; have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hsqrt : Real.sqrt (1 + 1 / (7 / 4 : ℝ)) ≤ 4244 / 3385 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have hden : 3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / (7 / 4 : ℝ)) ≤ 4244 * L * (γ : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by ring)
  exact hα.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

/-- Global linear convergence rate of strongly convex time-varying accelerated gradient tracking
(`Theorem \ref{theorem4}`) under `IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_strong_convergence_of_isTimeVaryingConsensusTriple
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 3 / (4244 * L * (γ : ℝ) ^ 3))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - σγ) / (49 * m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ +
      1459 * L * (γ : ℝ) ^ 3 / (m * (1 - θ) * (1 - σγ) ^ 3) * tvWindowMaxZ seq (fun _ ↦ θ) γ γ +
      (66 / 10 : ℝ) * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ)) * tvWindowMaxX seq γ γ
    aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2 ≤
      (1 - θ) ^ (T * γ + 1) * C ∧
      (1 / m) * ‖consensusProj (seq (T * γ)).x‖ ^ 2 ≤ (1 - θ) ^ (T * γ + 1) * (4 * C / L) := by
  intro θ seq m C
  have hγ := hW.seq₁.one_le; have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hL : 0 < L := hf.pos_L; have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hγ_ge : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
  by_cases hE_neg : ¬ Nontrivial E
  · rw [not_nontrivial_iff_subsingleton] at hE_neg
    have hsp : ∀ v : PiLp 2 fun _ : ι ↦ E, consensusProj v = 0 := fun v ↦
      norm_eq_zero.mp (norm_consensusProj_eq_zero_of_isEmpty_or_subsingleton (Or.inr hE_neg) v)
    have hC0 : C = 0 := by
      have hMs0 : tvWindowMaxS seq γ γ = 0 :=
        le_antisymm (tvWindowMax_le le_rfl fun _ _ ↦ by simp [hsp]) (tvWindowMaxS_nonneg _ _ _)
      have hMz0 : tvWindowMaxZ seq (fun _ ↦ θ) γ γ = 0 :=
        le_antisymm (tvWindowMax_le le_rfl fun _ _ ↦ by simp [hsp]) (tvWindowMaxZ_nonneg _ _ _ _)
      have hMx0 : tvWindowMaxX seq γ γ = 0 :=
        le_antisymm (tvWindowMax_le le_rfl fun _ _ ↦ by simp [hsp]) (tvWindowMaxX_nonneg _ _ _)
      dsimp only [C]; rw [Subsingleton.elim (agentAvg (seq 0).x) xStar,
        Subsingleton.elim (agentAvg (seq 0).z) xStar, hMs0, hMz0, hMx0]; simp
    refine ⟨by rw [Subsingleton.elim (agentAvg (seq (T * γ + 1)).x) xStar,
      Subsingleton.elim (agentAvg (seq (T * γ + 1)).z) xStar, hC0]; simp, by rw [hsp, hC0]; simp⟩
  · have : Nontrivial E := not_not.mp hE_neg
    set τ : ℝ := 7 / 4; have hτ : 0 < τ := by positivity
    have h1σ3 : (1 - σγ) ^ 3 ≤ 1 := pow_le_one₀ h1σ.le (by linarith [hW.seq₁.nonneg_sigma])
    have hα_le_L : α ≤ 1 / (4244 * L) :=
      hα₁.trans (div_le_div₀ (by positivity) h1σ3 (by positivity) (by
        simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hγ_ge)
          (by positivity : 0 ≤ 4244 * L)))
    have hαμ : α * μ ≤ 1 :=
      calc α * μ ≤ (1 / (4244 * L)) * L := mul_le_mul hα_le_L hf.mu_le_L hμ.le (by positivity)
        _ = 1 / 4244 := by field_simp [hL.ne']
        _ ≤ 1 := by norm_num
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ 1 / 2 := by
      dsimp only [θ]; linarith [Real.sqrt_le_one.mpr (by linarith [mul_comm μ α] : μ * α ≤ 1)]
    have h1θ_pos : 0 < 1 - θ := by linarith
    have h1θ_ne : 1 - θ ≠ 0 := h1θ_pos.ne'
    have htele : (1 / (1 - θ) ^ (T * γ + 1)) *
          (aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar +
            (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2) ≤
        aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
          ∑ k ∈ Finset.range (T * γ + 1),
            (L / (2 * m * (1 - θ) ^ (k + 1))) * ‖consensusProj (seq k).y‖ ^ 2 -
          ∑ k ∈ Finset.range (T * γ + 1),
            ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
                ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
              (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
      have h := inexactAccGT_strong_telescope hf hμ W₁ W₂ W₃
        (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₁.mem_doublyStochastic k))
        (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₂.mem_doublyStochastic k))
        (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₃.mem_doublyStochastic k))
        hα₀ hαμ x₀ xStar (T * γ)
      dsimp only at h; simpa only [mul_comm α μ] using h
    set C₃ : ℝ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq (fun _ ↦ θ) γ γ + 2 * tvWindowMaxX seq γ γ
    set S₀ := (1 - σγ) / (49 * m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ +
      1459 * L * (γ : ℝ) ^ 3 / (m * (1 - θ) * (1 - σγ) ^ 3) * tvWindowMaxZ seq (fun _ ↦ θ) γ γ +
      (66 / 10 : ℝ) * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ)) * tvWindowMaxX seq γ γ
    set SPhi := ∑ r ∈ Finset.range (T * γ), tvPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1)
    have hcons : max (∑ k ∈ Finset.range (T * γ + 1),
            L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).y‖ ^ 2)
          (∑ k ∈ Finset.range (T * γ + 1),
            L / (2 * m * (1 - θ) ^ (k + 1)) * ‖consensusProj (seq k).x‖ ^ 2) ≤
        33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) +
          θ ^ 2 / (7 * m * L * (1 + 1 / τ)) * SPhi :=
      tvAccGT_strong_consensus_sum_le_of_isTimeVaryingConsensusTriple
        hf hμ hW hτ hα₀ (alpha_le_of_4244 hγ hσ₁ hL hα₁) x₀ hx₀ T
    set K : ℝ := 33 * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ))
    have hS₀_bound : 33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ)) ≤ S₀ := by
      have ht1 : K * ((1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) *
          tvWindowMaxS seq γ γ) ≤
          (1 - σγ) / (49 * m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ :=
        calc _ = (7 / 540 : ℝ) *
              ((1 - σγ) / (m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ) := by
              dsimp only [K, τ]; field_simp [hm_pos.ne', hL.ne', hγ_pos.ne', h1θ_ne, h1σ.ne']; ring
          _ ≤ (1 / 49 : ℝ) * ((1 - σγ) / (m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ) :=
              mul_le_mul_of_nonneg_right (by norm_num)
                (mul_nonneg (by positivity) (tvWindowMaxS_nonneg seq γ γ))
          _ = (1 - σγ) / (49 * m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ := by
              field_simp [hm_pos.ne', hL.ne', hγ_pos.ne', h1θ_ne]
      have ht2 : K * (442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq (fun _ ↦ θ) γ γ) ≤
          1459 * L * (γ : ℝ) ^ 3 / (m * (1 - θ) * (1 - σγ) ^ 3) *
            tvWindowMaxZ seq (fun _ ↦ θ) γ γ :=
        calc _ = (14586 / 10 : ℝ) * (L * (γ : ℝ) ^ 3 / (m * (1 - θ) * (1 - σγ) ^ 3) *
              tvWindowMaxZ seq (fun _ ↦ θ) γ γ) := by
              dsimp only [K]; field_simp [hm_pos.ne', h1θ_ne, h1σ.ne']; ring
          _ ≤ 1459 * (L * (γ : ℝ) ^ 3 / (m * (1 - θ) * (1 - σγ) ^ 3) *
              tvWindowMaxZ seq (fun _ ↦ θ) γ γ) :=
              mul_le_mul_of_nonneg_right (by norm_num)
                (mul_nonneg (by positivity) (tvWindowMaxZ_nonneg seq (fun _ ↦ θ) γ γ))
          _ = _ := by ring
      have ht3 : K * (2 * tvWindowMaxX seq γ γ) =
          (66 / 10 : ℝ) * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ)) * tvWindowMaxX seq γ γ := by
        dsimp only [K]; field_simp [hm_pos.ne', h1θ_ne, h1σ.ne']; ring
      calc 33 * C₃ * L * (γ : ℝ) / (10 * m * (1 - θ) * (1 - σγ))
          = K * ((1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ) +
            K * (442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq (fun _ ↦ θ) γ γ) +
            K * (2 * tvWindowMaxX seq γ γ) := by dsimp only [K, C₃]; ring
        _ ≤ S₀ := by dsimp only [S₀]; linarith only [ht1, ht2, ht3]
    have hphi_eq : θ ^ 2 / (7 * m * L * (1 + 1 / τ)) * SPhi = (θ ^ 2 / (11 * m * L)) * SPhi := by
      dsimp only [τ]; field_simp [hm_pos.ne', hL.ne']; ring
    have hα_inv : L / 2 ≤ 1 / (2 * α) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [(le_div_iff₀ (by positivity)).mp hα_le_L]
    have hsub_le : (2 * θ ^ 2 / (11 * m * L)) * SPhi ≤
        ∑ k ∈ Finset.range (T * γ + 1),
          ((1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
              ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 +
            (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y) := by
      rw [Finset.sum_add_distrib]
      have hz_le : ∑ r ∈ Finset.range (T * γ), (1 / (1 - θ) ^ (r + 1)) * (θ ^ 2 / (2 * α) -
            L * θ ^ 2 / 2) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤
          ∑ k ∈ Finset.range (T * γ + 1), (1 / (1 - θ) ^ (k + 1)) * (θ ^ 2 / (2 * α) -
            L * θ ^ 2 / 2) * ‖agentAvg (seq (k + 1)).z - agentAvg (seq k).z‖ ^ 2 := by
        rw [Finset.sum_range_succ]
        have hdiff : 0 ≤ θ ^ 2 / (2 * α) - L * θ ^ 2 / 2 :=
          (mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr hα_inv)).trans_eq (by ring)
        linarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 / (1 - θ) ^ (T * γ + 1))
          hdiff) (sq_nonneg ‖agentAvg (seq (T * γ + 1)).z - agentAvg (seq (T * γ)).z‖)]
      have hb_le : ∑ r ∈ Finset.range (T * γ),
            (1 / (1 - θ) ^ (r + 1)) * bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y ≤
          ∑ k ∈ Finset.range (T * γ + 1),
            (1 / (1 - θ) ^ k) * bregmanDiv f g (agentAvg (seq k).x) (seq k).y := by
        rw [Finset.sum_range_succ']
        linarith only [mul_nonneg (by positivity : 0 ≤ 1 / (1 - θ) ^ 0)
          (bregmanDiv_nonneg hf (agentAvg (seq 0).x) (seq 0).y)]
      have hcomb : (2 * θ ^ 2 / (11 * m * L)) * SPhi ≤
          ∑ r ∈ Finset.range (T * γ),
            ((1 / (1 - θ) ^ (r + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) *
                ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 +
              (1 / (1 - θ) ^ (r + 1)) *
                bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y) := by
        dsimp only [SPhi]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        calc (2 * θ ^ 2 / (11 * m * L)) * (tvPhi f g L τ (fun _ ↦ θ) seq r / (1 - θ) ^ (r + 1))
            = (2 * θ ^ 2 / (11 * m * L) / (1 - θ) ^ (r + 1)) *
                tvPhi f g L τ (fun _ ↦ θ) seq r := by ring
          _ ≤ _ := coeff_mul_tvPhi_le hf (fun _ ↦ θ) seq r
              (le_of_eq (by
                dsimp only [τ]
                field_simp [hm_pos.ne', hL.ne', hθ_pos.ne', h1θ_ne]; ring))
              (by
                have h2α : 2122 * L ≤ 1 / (2 * α) := by
                  rw [le_div_iff₀ (by positivity)]
                  linarith only [(le_div_iff₀ (by positivity)).mp hα_le_L]
                have h2 : (4 / 7) * L * θ ^ 2 ≤ θ ^ 2 / (2 * α) - L * θ ^ 2 / 2 := by
                  have hm := mul_le_mul_of_nonneg_right
                    ((mul_le_mul_of_nonneg_right (by norm_num : (15 / 14 : ℝ) ≤ 2122) hL.le).trans
                      h2α)
                    (sq_nonneg θ)
                  linarith only [hm, show (15 / 14 : ℝ) * L * θ ^ 2 =
                    (4 / 7) * L * θ ^ 2 + L * θ ^ 2 / 2 by ring,
                    show 1 / (2 * α) * θ ^ 2 = θ ^ 2 / (2 * α) by ring]
                calc (2 * θ ^ 2 / (11 * m * L) / (1 - θ) ^ (r + 1)) * (2 * m * L ^ 2 * (1 + 1 / τ))
                    = (1 / (1 - θ) ^ (r + 1)) * ((4 / 7) * L * θ ^ 2) := by
                      dsimp only [τ]; field_simp [hm_pos.ne', hL.ne', h1θ_ne]; ring
                  _ ≤ (1 / (1 - θ) ^ (r + 1)) * (θ ^ 2 / (2 * α) - L * θ ^ 2 / 2) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [Finset.sum_add_distrib] at hcomb; linarith only [hz_le, hb_le, hcomb]
    have hcons1 : ∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * (1 - θ) ^ (k + 1)) *
        ‖consensusProj (seq k).y‖ ^ 2 ≤ S₀ + (θ ^ 2 / (11 * m * L)) * SPhi := by
      have h1 := (le_max_left _ _).trans hcons; linarith only [h1, hS₀_bound, hphi_eq]
    have hC_eq : C = aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 + S₀ := by
      dsimp only [C, S₀]; ring
    have hLyap : (1 / (1 - θ) ^ (T * γ + 1)) * (aggregateObj f (agentAvg (seq (T * γ + 1)).x) -
        aggregateObj f xStar + (θ ^ 2 / (2 * α) + μ * θ / 2) *
        ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2) + (θ ^ 2 / (11 * m * L)) * SPhi ≤ C := by
      linarith only [htele, hcons1, hsub_le, hC_eq,
        show (2 * θ ^ 2 / (11 * m * L)) * SPhi = 2 * ((θ ^ 2 / (11 * m * L)) * SPhi) by ring]
    have hLHS_nn : 0 ≤ (1 / (1 - θ) ^ (T * γ + 1)) *
        (aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2) :=
      mul_nonneg (by positivity)
        (add_nonneg (sub_nonneg.mpr (hxStar (Set.mem_univ _))) (by positivity))
    have hSPhi_nn : 0 ≤ (θ ^ 2 / (11 * m * L)) * SPhi :=
      mul_nonneg (by positivity) (Finset.sum_nonneg
        fun r _ ↦ div_nonneg (tvPhi_nonneg hf hτ (fun _ ↦ θ) seq r) (pow_nonneg h1θ_pos.le _))
    have hfirst_le : (1 / (1 - θ) ^ (T * γ + 1)) *
        (aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2) ≤ C := by
      linarith only [hLyap, hSPhi_nn]
    have hfirst := mul_le_mul_of_nonneg_left hfirst_le (pow_nonneg h1θ_pos.le (T * γ + 1))
    rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero _ h1θ_ne), one_mul] at hfirst
    refine ⟨hfirst, ?_⟩
    have hcons2 : ∑ k ∈ Finset.range (T * γ + 1), L / (2 * m * (1 - θ) ^ (k + 1)) *
        ‖consensusProj (seq k).x‖ ^ 2 ≤ S₀ + (θ ^ 2 / (11 * m * L)) * SPhi := by
      have h1 := (le_max_right _ _).trans hcons; linarith only [h1, hS₀_bound, hphi_eq]
    have hterm := Finset.single_le_sum (f := fun k ↦ L / (2 * m * (1 - θ) ^ (k + 1)) *
      ‖consensusProj (seq k).x‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self (T * γ)))
    have hS0_le : S₀ ≤ C := by
      have h0_nn : 0 ≤ aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
          (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 :=
        add_nonneg (sub_nonneg.mpr (hxStar (Set.mem_univ _))) (by positivity)
      linarith only [h0_nn, hC_eq]
    have hPhi_le : (θ ^ 2 / (11 * m * L)) * SPhi ≤ C := by linarith only [hLyap, hLHS_nn]
    have hweighted : L / (2 * m * (1 - θ) ^ (T * γ + 1)) * ‖consensusProj (seq (T * γ)).x‖ ^ 2 ≤
        2 * C := by linarith only [hterm, hcons2, hS0_le, hPhi_le]
    calc (1 / m) * ‖consensusProj (seq (T * γ)).x‖ ^ 2
        = (2 * (1 - θ) ^ (T * γ + 1) / L) * (L / (2 * m * (1 - θ) ^ (T * γ + 1)) *
            ‖consensusProj (seq (T * γ)).x‖ ^ 2) := by field_simp [hL.ne', hm_pos.ne', h1θ_ne]
      _ ≤ (2 * (1 - θ) ^ (T * γ + 1) / L) * (2 * C) :=
          mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = (1 - θ) ^ (T * γ + 1) * (4 * C / L) := by field_simp [hL.ne']; ring

/-- Global linear convergence rate of strongly convex time-varying accelerated gradient tracking
(`Theorem \ref{theorem4}`) under `IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_strong_convergence
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily μ L f g)
    (hμ : 0 < μ)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 3 / (4244 * L * (γ : ℝ) ^ 3))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0) (T : ℕ) :
    let θ : ℝ := Real.sqrt (μ * α) / 2
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α (fun _ ↦ θ) x₀
    let m := (Fintype.card ι : ℝ)
    let C := aggregateObj f (agentAvg (seq 0).x) - aggregateObj f xStar +
      (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - σγ) / (49 * m * L * (γ : ℝ) * (1 - θ)) * tvWindowMaxS seq γ γ +
      1459 * L * (γ : ℝ) ^ 3 / (m * (1 - θ) * (1 - σγ) ^ 3) * tvWindowMaxZ seq (fun _ ↦ θ) γ γ +
      (66 / 10 : ℝ) * L * (γ : ℝ) / (m * (1 - θ) * (1 - σγ)) * tvWindowMaxX seq γ γ
    aggregateObj f (agentAvg (seq (T * γ + 1)).x) - aggregateObj f xStar +
        (θ ^ 2 / (2 * α) + μ * θ / 2) * ‖agentAvg (seq (T * γ + 1)).z - xStar‖ ^ 2 ≤
      (1 - θ) ^ (T * γ + 1) * C ∧
      (1 / m) * ‖consensusProj (seq (T * γ)).x‖ ^ 2 ≤ (1 - θ) ^ (T * γ + 1) * (4 * C / L) :=
  tvAccGT_strong_convergence_of_isTimeVaryingConsensusTriple
    hf hμ hW.isTimeVaryingConsensusTriple hxStar hα₀ hα₁ x₀ hx₀ T

end Theorem4

/-! ### 5. Nodewise Convergence and Post-Processing Contraction -/

section NodewiseAndPostProcessing

private lemma norm_add_sq_three_halves {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - 2 * ‖v‖)]

section Nodewise

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nodewise objective convergence rate for nonstrongly convex time-varying accelerated gradient
tracking at iteration `T * γ - γ + 1` (`1 ≤ T`) and any agent `i` under
`IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_nonstrong_nodewise_convergence_of_isTimeVaryingConsensusTriple
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0)
    {T : ℕ} (hT : 1 ≤ T) (i : ι) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f ((seq (T * γ - γ + 1)).x i) - aggregateObj f xStar ≤
      1 / ((T * γ - γ + 1 : ℕ) : ℝ) ^ 2 *
        max (Real.sqrt m * (1 - σγ) / (L * α * (γ : ℝ))) (8 * m) *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) := by
  intro seq m
  have hγ := hW.seq₁.one_le; set r : ℕ := (T - 1) * γ
  have hk_eq : T * γ - γ + 1 = r + 1 := by simp [r, Nat.sub_mul]
  have hr_lt : r < T * γ := by
    have hsum : r + γ = T * γ := by dsimp only [r]; rw [← Nat.add_one_mul, Nat.sub_add_cancel hT]
    omega
  rw [hk_eq]
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hW.seq₁.sigma_lt_one
  have h1σ_le : 1 - σγ ≤ 1 := by linarith [hW.seq₁.nonneg_sigma]
  have hL : 0 < L := hf.pos_L; have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hγ_ge : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
  set τ : ℝ := (1 - σγ) ^ 2 / (40 * (γ : ℝ) ^ 2); have hτ : 0 < τ := by positivity
  set E₀ : ℝ := (1 / (2 * α)) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
    (1 - σγ) / (20 * m * L * (γ : ℝ)) * tvInitMaxS seq γ
  have hE₀_nn : 0 ≤ E₀ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (tvInitMaxS_nonneg seq γ))
  set M : ℝ := max (Real.sqrt m * (1 - σγ) / (L * α * (γ : ℝ))) (8 * m)
  have hM_ge_8m : 8 * m ≤ M := le_max_right _ _
  have hM_ge_A : Real.sqrt m * (1 - σγ) / (L * α * (γ : ℝ)) ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith only [hM_ge_8m, hm_pos]
  have hθr_pos : 0 < θ r := hθ.pos r
  have hθr_sq : θ r ^ 2 ≤ 4 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ hθr_pos.le (hθ.le_two_div_add_one r) 2
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have havg_obj : aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar ≤
      θ r ^ 2 * E₀ := by
    have h := (tvAccGT_nonstrong_obj_and_phi_le hf hW hxStar hθ hα₀ hα₁ x₀ hx₀ (T - 1)).1
    dsimp only [r]; exact h
  rw [show 1 / ((r + 1 : ℕ) : ℝ) ^ 2 * M * ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
      (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) =
      (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * M * E₀ by dsimp only [E₀]; ring]
  by_cases hm1 : Fintype.card ι = 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hm1.le
    have hx_eq : (seq (r + 1)).x i = agentAvg (seq (r + 1)).x := by
      rw [agentAvg_apply, hm1, Nat.cast_one, inv_one, one_smul]
      exact (Finset.sum_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).symm
    have h1_le_M : (1 : ℝ) ≤ M := by
      have : m = 1 := by dsimp only [m]; rw [hm1, Nat.cast_one]
      linarith only [hM_ge_8m, this]
    calc aggregateObj f ((seq (r + 1)).x i) - aggregateObj f xStar
        = aggregateObj f (agentAvg (seq (r + 1)).x) - aggregateObj f xStar := by rw [hx_eq]
      _ ≤ θ r ^ 2 * E₀ := havg_obj
      _ ≤ (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * E₀ := mul_le_mul_of_nonneg_right hθr_sq hE₀_nn
      _ ≤ (4 / ((r + 1 : ℕ) : ℝ) ^ 2) * M * E₀ := by
          simpa using mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_le_M)
            hE₀_nn
  · have hm2 : (2 : ℝ) ≤ m := by
      dsimp only [m]
      exact_mod_cast (by have := Fintype.card_pos (α := ι); omega : 2 ≤ Fintype.card ι)
    have hSPhi_le := (tvAccGT_nonstrong_obj_and_phi_le hf hW hxStar hθ hα₀ hα₁ x₀ hx₀ T).2
    have hphi_r : tvPhi f g L τ θ seq r ≤ 5 * m * L * E₀ :=
      calc tvPhi f g L τ θ seq r ≤ ∑ j ∈ Finset.range (T * γ), tvPhi f g L τ θ seq j :=
            Finset.single_le_sum (fun j _ ↦ tvPhi_nonneg hf hτ θ seq j) (Finset.mem_range.mpr hr_lt)
        _ = (5 * m * L) * ((1 / (5 * m * L)) *
              ∑ j ∈ Finset.range (T * γ), tvPhi f g L τ θ seq j) := by
            field_simp [hm_pos.ne', hL.ne']
        _ ≤ 5 * m * L * E₀ := mul_le_mul_of_nonneg_left hSPhi_le (by positivity)
    have hz_diff_sq : ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤
        (1 - σγ) ^ 2 / (16 * L * (γ : ℝ) ^ 2) * E₀ := by
      have hinv : 40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 ≤ 1 + 1 / τ := by
        dsimp only [τ]; rw [one_div_div]; linarith
      have hphi_ge : 2 * m * L ^ 2 * (40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2) *
          ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 ≤ tvPhi f g L τ θ seq r := by
        rw [tvPhi_apply]
        have h1 : 0 ≤ 2 * m * L * (1 + τ) / θ r ^ 2 *
            bregmanDiv f g (agentAvg (seq (r + 1)).x) (seq (r + 1)).y :=
          mul_nonneg (by positivity) (bregmanDiv_nonneg hf _ _)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv
          (by positivity : 0 ≤ 2 * m * L ^ 2))
          (sq_nonneg ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖)
        linarith only [h1, h2]
      calc ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2
          = ((1 - σγ) ^ 2 / (80 * m * L ^ 2 * (γ : ℝ) ^ 2)) * (2 * m * L ^ 2 *
              (40 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2) *
              ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) := by
            field_simp [hm_pos.ne', hL.ne', hγ_pos.ne', h1σ.ne']; ring
        _ ≤ ((1 - σγ) ^ 2 / (80 * m * L ^ 2 * (γ : ℝ) ^ 2)) * (5 * m * L * E₀) :=
            mul_le_mul_of_nonneg_left (hphi_ge.trans hphi_r) (by positivity)
        _ = (1 - σγ) ^ 2 / (16 * L * (γ : ℝ) ^ 2) * E₀ := by
            field_simp [hm_pos.ne', hL.ne', hγ_pos.ne']; ring
    have h9 := tvAccGT_nonstrong_consensus_le_nine_fourths hf hW hxStar hθ hα₀ hα₁ x₀ hx₀ T
    have hy_r_le : (L / (2 * m)) * ‖consensusProj (seq r).y‖ ^ 2 ≤ (9 / 4 : ℝ) * θ r ^ 2 * E₀ := by
      have h1 := (Finset.single_le_sum (f := fun j ↦ L / (2 * m * θ j ^ 2) *
        ‖consensusProj (seq j).y‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (by omega : r < T * γ + 1))).trans ((le_max_left _ _).trans h9)
      calc (L / (2 * m)) * ‖consensusProj (seq r).y‖ ^ 2
          = θ r ^ 2 * (L / (2 * m * θ r ^ 2) * ‖consensusProj (seq r).y‖ ^ 2) := by
            field_simp [hm_pos.ne', hθr_pos.ne']
        _ ≤ (9 / 4 : ℝ) * θ r ^ 2 * E₀ :=
            (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)
    have hx_k_le : ‖consensusProj (seq (r + 1)).x‖ ^ 2 ≤ (9 * m / (2 * L)) * θ r ^ 2 * E₀ := by
      have h1 := (Finset.single_le_sum (f := fun j ↦ L / (2 * m * θ j ^ 2) *
        ‖consensusProj (seq j).x‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (by omega : r + 1 < T * γ + 1))).trans ((le_max_right _ _).trans h9)
      have hθ_sq : θ (r + 1) ^ 2 ≤ θ r ^ 2 :=
        pow_le_pow_left₀ (hθ.nonneg (r + 1)) (hθ.succ_lt r).le 2
      calc ‖consensusProj (seq (r + 1)).x‖ ^ 2
          = (2 * m * θ (r + 1) ^ 2 / L) *
              (L / (2 * m * θ (r + 1) ^ 2) * ‖consensusProj (seq (r + 1)).x‖ ^ 2) := by
            field_simp [hm_pos.ne', hL.ne', (hθ.pos (r + 1)).ne']
        _ ≤ (2 * m * θ (r + 1) ^ 2 / L) * ((9 / 4 : ℝ) * E₀) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = θ (r + 1) ^ 2 * ((9 * m / (2 * L)) * E₀) := by ring
        _ ≤ (9 * m / (2 * L)) * θ r ^ 2 * E₀ :=
            (mul_le_mul_of_nonneg_right hθ_sq (by positivity)).trans_eq (by ring)
    have hsBar_norm : ‖agentAvg (seq r).s‖ =
        (θ r / α) * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ := by
      have hz := agentAvg_tvAccGTSeq_z g W₁ W₂ W₃ 0 α θ x₀
        (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₂.mem_doublyStochastic k)) r
      change agentAvg (seq (r + 1)).z = _ at hz
      rw [zero_mul, zero_div, add_zero, inv_one, one_smul, zero_smul, zero_add] at hz
      have hs_eq : agentAvg (seq r).s =
          -(θ r / α) • (agentAvg (seq (r + 1)).z - agentAvg (seq r).z) := by
        rw [hz, show agentAvg (seq r).z - (α / θ r) • agentAvg (seq r).s - agentAvg (seq r).z =
          -((α / θ r) • agentAvg (seq r).s) by abel, smul_neg, neg_smul, neg_neg, smul_smul,
          div_mul_div_cancel₀ hα₀.ne', div_self hθr_pos.ne', one_smul]
      rw [hs_eq, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr (by positivity)), neg_neg]
    have hcross : ‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖ ≤
        (17 / 32 : ℝ) * θ r ^ 2 * E₀ * M := by
      have hsq_prod : (‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖) ^ 2 ≤
          ((17 / 32 : ℝ) * θ r ^ 2 * E₀ * (Real.sqrt m * (1 - σγ) / (L * α * (γ : ℝ)))) ^ 2 := by
        rw [mul_pow, hsBar_norm, mul_pow]
        calc _ ≤ ((θ r / α) ^ 2 * ((1 - σγ) ^ 2 / (16 * L * (γ : ℝ) ^ 2) * E₀)) *
              ((9 * m / (2 * L)) * θ r ^ 2 * E₀) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz_diff_sq (by positivity))
                hx_k_le (sq_nonneg _) (by positivity)
          _ = (9 / 32 : ℝ) * (E₀ ^ 2 * θ r ^ 4 * m * (1 - σγ) ^ 2 /
              (L ^ 2 * α ^ 2 * (γ : ℝ) ^ 2)) := by
              field_simp [hα₀.ne', hL.ne', hγ_pos.ne']; ring
          _ ≤ (17 / 32 : ℝ) ^ 2 * (E₀ ^ 2 * θ r ^ 4 * m * (1 - σγ) ^ 2 /
              (L ^ 2 * α ^ 2 * (γ : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := by simp only [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]; ring
      exact (abs_le_of_sq_le_sq' hsq_prod (by positivity)).2.trans (by gcongr)
    have hsmooth : aggregateObj f ((seq (r + 1)).x i) ≤ aggregateObj f (agentAvg (seq (r + 1)).x) +
        ‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖ +
        (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
        (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) +
        (L / (2 * m)) * ‖consensusProj (seq r).y‖ ^ 2 := by
      have hsm_raw := inexact_smooth_upper hf (seq r).y ((seq (r + 1)).x i); dsimp only at hsm_raw
      have hsm : aggregateObj f ((seq (r + 1)).x i) ≤
          inexactLinearization f g (seq r).y (agentAvg (seq r).y) +
            ⟪agentAvg (aggregateGrad g (seq r).y), (seq (r + 1)).x i - agentAvg (seq r).y⟫_ℝ +
            L / 2 * ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 +
            L / (2 * m) * ‖consensusProj (seq r).y‖ ^ 2 := hsm_raw
      have hbreg := inexactLinearization_agentAvg_add_inner_eq_sub_bregmanDiv
        f g (agentAvg (seq (r + 1)).x) (seq r).y
      have hbreg_nn := bregmanDiv_nonneg hf (agentAvg (seq (r + 1)).x) (seq r).y
      have hs_eq : agentAvg (aggregateGrad g (seq r).y) = agentAvg (seq r).s :=
        (agentAvg_tvAccGTSeq_s g W₁ W₂ W₃ 0 α θ x₀
          (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₁.mem_doublyStochastic k)) r).symm
      rw [hs_eq] at hsm hbreg
      have hinner_split : ⟪agentAvg (seq r).s, (seq (r + 1)).x i - agentAvg (seq r).y⟫_ℝ =
          ⟪agentAvg (seq r).s, agentAvg (seq (r + 1)).x - agentAvg (seq r).y⟫_ℝ +
            ⟪agentAvg (seq r).s, (seq (r + 1)).x i - agentAvg (seq (r + 1)).x⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have hcs_inner : ⟪agentAvg (seq r).s, (seq (r + 1)).x i - agentAvg (seq (r + 1)).x⟫_ℝ ≤
          ‖agentAvg (seq r).s‖ * ‖consensusProj (seq (r + 1)).x‖ := (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_agentAvg_le_norm_consensusProj _ i) (norm_nonneg _))
      have hxy_avg : agentAvg (seq (r + 1)).x - agentAvg (seq r).y =
          θ r • (agentAvg (seq (r + 1)).z - agentAvg (seq r).z) := by
        have hx := agentAvg_tvAccGTSeq_x g W₁ W₂ W₃ 0 α θ x₀
          (fun k ↦ sum_col_of_mem_doublyStochastic (hW.seq₃.mem_doublyStochastic k)) r
        have hy := agentAvg_tvAccGTSeq_y g W₁ W₂ W₃ 0 α θ x₀ r
        change agentAvg (seq (r + 1)).x = _ at hx; change agentAvg (seq r).y = _ at hy
        rw [hx, hy]; module
      have h1 : ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 ≤
          (3 / 2 : ℝ) * ‖(seq (r + 1)).x i - agentAvg (seq (r + 1)).x‖ ^ 2 +
            3 * ‖agentAvg (seq (r + 1)).x - agentAvg (seq r).y‖ ^ 2 := by
        simpa [sub_add_sub_cancel] using norm_add_sq_three_halves
          ((seq (r + 1)).x i - agentAvg (seq (r + 1)).x)
          (agentAvg (seq (r + 1)).x - agentAvg (seq r).y)
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_agentAvg_le_norm_consensusProj (seq (r + 1)).x i) 2
      have h3 : ‖agentAvg (seq (r + 1)).x - agentAvg (seq r).y‖ ^ 2 =
          θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2 := by
        rw [hxy_avg, norm_smul, Real.norm_of_nonneg hθr_pos.le, mul_pow]
      have h4 : ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 ≤
          (3 / 2 : ℝ) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
            3 * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) := by
        linarith only [h1, h2, h3]
      have hnorm_split : (L / 2) * ‖(seq (r + 1)).x i - agentAvg (seq r).y‖ ^ 2 ≤
          (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 +
            (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)
      linarith only [hsm, hbreg, hbreg_nn, hinner_split, hcs_inner, hnorm_split]
    have hx_m_term : (3 * L / 4) * ‖consensusProj (seq (r + 1)).x‖ ^ 2 ≤
        (27 / 8 : ℝ) * m * θ r ^ 2 * E₀ :=
      (mul_le_mul_of_nonneg_left hx_k_le (by positivity)).trans_eq (by field_simp [hL.ne']; ring)
    have hz_m_term : (3 * L / 2) * (θ r ^ 2 * ‖agentAvg (seq (r + 1)).z - agentAvg (seq r).z‖ ^ 2) ≤
        (3 / 32 : ℝ) * θ r ^ 2 * E₀ := by
      have h1σ_sq : (1 - σγ) ^ 2 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
      have hγ_sq : (1 : ℝ) ≤ (γ : ℝ) ^ 2 := one_le_pow₀ hγ_ge
      calc _ ≤ (3 * L / 2) * (θ r ^ 2 * ((1 - σγ) ^ 2 / (16 * L * (γ : ℝ) ^ 2) * E₀)) := by gcongr
        _ ≤ (3 * L / 2) * (θ r ^ 2 * (1 / (16 * L * 1) * E₀)) := by gcongr
        _ = (3 / 32 : ℝ) * θ r ^ 2 * E₀ := by field_simp [hL.ne']; ring
    have h1_le_M : (1 : ℝ) ≤ M / 21675 := by
      have hm1_ge : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith only [hm2])
      have h1σ_cube : (1 - σγ) ^ 3 ≤ 1 := pow_le_one₀ h1σ.le h1σ_le
      have hγ3 : (1 : ℝ) ≤ (γ : ℝ) ^ 3 := one_le_pow₀ hγ_ge
      have h21675 : (21675 : ℝ) ≤ Real.sqrt m * (1 - σγ) / (L * α * (γ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 21675 * (L * α * (γ : ℝ)) = 21675 * L * α * (γ : ℝ) := by ring
          _ ≤ 21675 * L * ((1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4)) * (γ : ℝ) := by gcongr
          _ = (1 - σγ) ^ 3 / (γ : ℝ) ^ 3 * (1 - σγ) := by field_simp [hL.ne', hγ_pos.ne']
          _ ≤ 1 / 1 * (1 - σγ) := by gcongr
          _ ≤ Real.sqrt m * (1 - σγ) := by simpa using mul_le_mul_of_nonneg_right hm1_ge h1σ.le
      linarith only [h21675, hM_ge_A]
    have hnoncross : θ r ^ 2 * E₀ + (27 / 8 : ℝ) * m * θ r ^ 2 * E₀ +
        (3 / 32 : ℝ) * θ r ^ 2 * E₀ + (9 / 4 : ℝ) * θ r ^ 2 * E₀ ≤
        (15 / 32 : ℝ) * θ r ^ 2 * E₀ * M :=
      calc _ = θ r ^ 2 * E₀ * ((27 / 8 : ℝ) * m + (107 / 32 : ℝ) * 1) := by ring
        _ ≤ θ r ^ 2 * E₀ * ((27 / 8 : ℝ) * (M / 8) + (107 / 32 : ℝ) * (M / 21675)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hM_ge_8m, h1_le_M]) (by positivity)
        _ = (27 / 64 + 107 / (32 * 21675) : ℝ) * (θ r ^ 2 * E₀ * M) := by ring
        _ ≤ (15 / 32 : ℝ) * (θ r ^ 2 * E₀ * M) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (15 / 32 : ℝ) * θ r ^ 2 * E₀ * M := by ring
    have htotal : aggregateObj f ((seq (r + 1)).x i) - aggregateObj f xStar ≤
        θ r ^ 2 * (E₀ * M) := by
      linarith only [hsmooth, havg_obj, hcross, hx_m_term, hz_m_term, hy_r_le, hnoncross]
    exact (htotal.trans (mul_le_mul_of_nonneg_right hθr_sq (mul_nonneg hE₀_nn hM_nn))).trans_eq
      (by ring)

/-- Nodewise objective convergence rate for nonstrongly convex time-varying accelerated gradient
tracking at iteration `T * γ - γ + 1` (`1 ≤ T`) and any agent `i` under
`IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_nonstrong_nodewise_convergence
    {L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (hf : IsSmoothStrongConvexFamily 0 L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {xStar : E} (hxStar : IsMinOn (aggregateObj f) Set.univ xStar)
    {θ : ℕ → ℝ} (hθ : IsNesterovStepSeq θ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (1 - σγ) ^ 4 / (21675 * L * (γ : ℝ) ^ 4))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (hx₀ : consensusProj x₀ = 0)
    {T : ℕ} (hT : 1 ≤ T) (i : ι) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ 0 α θ x₀
    let m := (Fintype.card ι : ℝ)
    aggregateObj f ((seq (T * γ - γ + 1)).x i) - aggregateObj f xStar ≤
      1 / ((T * γ - γ + 1 : ℕ) : ℝ) ^ 2 *
        max (Real.sqrt m * (1 - σγ) / (L * α * (γ : ℝ))) (8 * m) *
          ((2 / α) * ‖agentAvg (seq 0).z - xStar‖ ^ 2 +
            (1 - σγ) / (5 * m * L * (γ : ℝ)) * tvInitMaxS seq γ) :=
  tvAccGT_nonstrong_nodewise_convergence_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hxStar hθ hα₀ hα₁ x₀ hx₀ hT i

end Nodewise

section PostProcessing

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multi-step consensus post-processing contraction under `IsTimeVaryingConsensusSeq`:
`u s := kronIdMap (transitionProd W K s) u₀` preserves `agentAvg u₀`, contracts `‖Π (u (p * γ))‖`
by `σγ ^ p`, and reaches `ε`-consensus in `pε * γ` steps. -/
theorem tvAccGT_avg_postprocess_contraction_of_isTimeVaryingConsensusSeq
    {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ} (hW : IsTimeVaryingConsensusSeq W γ σγ)
    (K : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) (t p : ℕ) :
    let u := fun s ↦ Matrix.kronIdMap (Matrix.transitionProd W K s) u₀
    agentAvg (u t) = agentAvg u₀ ∧
      ‖consensusProj (u (p * γ))‖ ≤ σγ ^ p * ‖consensusProj u₀‖ ∧
      (∀ i : ι, ‖u (p * γ) i - agentAvg u₀‖ ≤ σγ ^ p * ‖consensusProj u₀‖) ∧
      ∀ ε : ℝ, 0 < ε →
        let pε := if ‖consensusProj u₀‖ ≤ ε then 0 else
          Nat.ceil (Real.log (‖consensusProj u₀‖ / ε) / (1 - σγ))
        ∀ i : ι, ‖u (pε * γ) i - agentAvg u₀‖ ≤ ε := by
  intro u; have hγ := hW.one_le
  have havg : ∀ s : ℕ, agentAvg (u s) = agentAvg u₀ := fun s ↦
    agentAvg_kronIdMap_of_mem_doublyStochastic
      (Matrix.transitionProd_mem_doublyStochastic hW.mem_doublyStochastic K s) u₀
  have hproj : ∀ q : ℕ, ‖consensusProj (u (q * γ))‖ ≤ σγ ^ q * ‖consensusProj u₀‖ := by
    intro q; induction q with
    | zero => simp [u, Matrix.kronIdMap_id]
    | succ q ih =>
      have hu : u ((q + 1) * γ) =
          Matrix.kronIdMap (tvWindowProd W (K + q * γ + γ - 1) γ) (u (q * γ)) := by
        dsimp only [u]; rw [Nat.succ_mul, add_comm (q * γ) γ, Matrix.transitionProd_add,
          ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
          tvWindowProd_eq_transitionProd W (by omega : γ ≤ _),
          show K + q * γ + γ - 1 + 1 - γ = K + q * γ by omega]
      rw [hu]; exact ((norm_consensusProj_tvWindowProd_le_of_isTimeVaryingConsensusSeq hW
        (by omega : γ - 1 ≤ K + q * γ + γ - 1) _).trans
        (mul_le_mul_of_nonneg_left ih hW.nonneg_sigma)).trans_eq (by ring)
  refine ⟨havg t, hproj p, fun i ↦ ?_, fun ε hε i ↦ ?_⟩
  · rw [← havg (p * γ)]
    exact (norm_sub_agentAvg_le_norm_consensusProj (u (p * γ)) i).trans (hproj p)
  · set pε := if ‖consensusProj u₀‖ ≤ ε then 0 else
      Nat.ceil (Real.log (‖consensusProj u₀‖ / ε) / (1 - σγ))
    refine ((havg (pε * γ) ▸ norm_sub_agentAvg_le_norm_consensusProj (u (pε * γ)) i).trans
      (hproj pε)).trans ?_
    by_cases h0 : ‖consensusProj u₀‖ ≤ ε
    · simp [pε, h0]
    · have hu₀_pos : 0 < ‖consensusProj u₀‖ := hε.trans (lt_of_not_ge h0)
      have h1σ : 0 < 1 - σγ := sub_pos.mpr hW.sigma_lt_one
      have hceil : Real.log (‖consensusProj u₀‖ / ε) ≤ (pε : ℝ) * (1 - σγ) := by
        dsimp only [pε]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        exact (div_le_iff₀ h1σ).mp (Nat.le_ceil _)
      have hpow_exp : σγ ^ pε ≤ Real.exp (-((pε : ℝ) * (1 - σγ))) :=
        calc σγ ^ pε ≤ (Real.exp (-(1 - σγ))) ^ pε := pow_le_pow_left₀ hW.nonneg_sigma
              (by linarith [Real.add_one_le_exp (-(1 - σγ))]) pε
          _ = Real.exp ((pε : ℝ) * -(1 - σγ)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-((pε : ℝ) * (1 - σγ))) := by ring_nf
      have hexp_le : Real.exp (-((pε : ℝ) * (1 - σγ))) ≤ ε / ‖consensusProj u₀‖ :=
        calc _ ≤ Real.exp (-Real.log (‖consensusProj u₀‖ / ε)) := Real.exp_le_exp.mpr (by linarith)
          _ = (‖consensusProj u₀‖ / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hu₀_pos hε)]
          _ = ε / ‖consensusProj u₀‖ := inv_div _ _
      exact (mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_le) hu₀_pos.le).trans_eq
        (div_mul_cancel₀ ε hu₀_pos.ne')

/-- Multi-step consensus post-processing contraction under `IsTimeVaryingWeightSeq`. -/
theorem tvAccGT_avg_postprocess_contraction
    {G : ℕ → SimpleGraph ι} {W : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightSeq G W γ σγ)
    (K : ℕ) (u₀ : PiLp 2 fun _ : ι ↦ E) (t p : ℕ) :
    let u := fun s ↦ Matrix.kronIdMap (Matrix.transitionProd W K s) u₀
    agentAvg (u t) = agentAvg u₀ ∧
      ‖consensusProj (u (p * γ))‖ ≤ σγ ^ p * ‖consensusProj u₀‖ ∧
      (∀ i : ι, ‖u (p * γ) i - agentAvg u₀‖ ≤ σγ ^ p * ‖consensusProj u₀‖) ∧
      ∀ ε : ℝ, 0 < ε →
        let pε := if ‖consensusProj u₀‖ ≤ ε then 0 else
          Nat.ceil (Real.log (‖consensusProj u₀‖ / ε) / (1 - σγ))
        ∀ i : ι, ‖u (pε * γ) i - agentAvg u₀‖ ≤ ε :=
  tvAccGT_avg_postprocess_contraction_of_isTimeVaryingConsensusSeq
    hW.isTimeVaryingConsensusSeq K u₀ t p

end PostProcessing

end NodewiseAndPostProcessing

end Papers.arxiv_2104_02596

end
