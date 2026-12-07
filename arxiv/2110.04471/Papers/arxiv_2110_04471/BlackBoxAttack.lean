module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04471.WhiteBoxAttack
public import Papers.arxiv_2110_04471.BlackBoxLowCount

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Black-Box LCB-H Attack Analysis (Repaired Theorem 2)

Formalizes the main black-box attack cost and loss guarantees (Section 3.2 and Appendix C.2,
repaired Theorem 2 `\label{thm:LCBHCL}`) under standard Lean axioms for Guanlin Liu and Lifeng
Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning*
(`arXiv:2110.04471v2`):

1. **Stepwise advantage + bonus lower bounds** (`step_adv_add_bonus_bounds`): on the good
   concentration event, every non-target step satisfies either the `M₀` threshold margin
   `Δ_min / (2 H) ≤ d + r` with `d + r ∈ [0, 3]`.
2. **Episode-level Freedman concentration** (`step6_freedman_bound`): relates realized episodic
   advantage + exploration bonuses to dynamic regret + conditional bonuses.
3. **Sample-path attack cost and loss bounds** (`IsLCBHAttack.attackCost_le_attackLoss`,
   `IsLCBHAttack.measureReal_dynamicRegret_le_and_attackLoss_gt_le`,
   `IsLCBHAttack.measureReal_attackLoss_gt_le`, `IsLCBHAttack.measureReal_attackCost_gt_le`,
   `IsLCBHAttack.measureReal_attackCost_le_and_attackLoss_le_ge`): under `IsLCBHAttack` and a
   uniform sample-path bound `dynamicRegret ≤ R`, both `attackCost` and `attackLoss` satisfy
   `attackCost ≤ attackLoss ≤ (2 * H / Δ_min) * (R + 2 * √(3 * H * R * log(1 / p))) +
   3500 * S * A * H^4 * ι / Δ_min^2` with probability at least `1 - 4 * p`.

## Source correspondence

- `RL_action_attack_final.tex:388-397` (Theorem `\label{thm:LCBHCL}`).
- `RL_action_attack_final.tex:635-722` (Appendix `\label{app:thm2}`).

## Formalization Notes

In `RL_action_attack_final.tex:388-397, 635-722`, Theorem `\label{thm:LCBHCL}` and its proof
(a) state expected dynamic regret `E[D-Regret(K)] ≤ R(T)` rather than a pathwise or uniform bound,
(b) apply Hoeffding's inequality as if the random non-target count `|\tau|` were deterministic (and
at line 683 bound a sum of absolute deviations `∑ |1(...) - 1/H|` via Hoeffding), (c) omit the
factor `2` in `2 * H / \Delta_{\min}` from thresholding `2 * B_h(N) \le \Delta_{\min} / 2` and the
factor `3` inside `\sqrt{3 H \mathcal{R} \log(1 / p)}` from the truncated exploration bonus
`[0, 2]` added to `[-1, 1]`, and (d) omit the Freedman linear compensator from Lemma 3. We formalize
the repaired `O(S A H^4 \iota / \Delta_{\min}^2)` bound via active-indicator Azuma–Hoeffding,
masked step- and episode-level Freedman concentration, and `WhiteBoxAttack.relationExpToReal`, with
explicit verified constant `3500`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Stepwise Advantage + Bonus Lower Bounds and Episode Freedman Step -/

section BlackBoxHelpers

private lemma two_mul_lcbRadius_le_half_gap {H : ℕ} (hH : 0 < H) {ι Δ : ℝ} (hι : 0 ≤ ι)
    (hΔ : 0 < Δ) {n : ℕ} (hn : Nat.ceil (32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι / Δ ^ 2) ≤ n)
    (hn_pos : 0 < n) :
    2 * lcbRadius H 0 ι n ≤ Δ / 2 := by
  have hceil : 32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι / Δ ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hrad := lcbRadius_zero_le_mul_horizon hH (ι := ι) hn_pos
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq : (2 * (Real.exp 1 * (H : ℝ) * Real.sqrt (2 * ι / (n : ℝ)))) ^ 2 ≤ (Δ / 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hmul : 32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι ≤ (n : ℝ) * Δ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hΔ)).mp hceil
    rw [show (2 : ℝ) ^ 2 * ((Real.exp 1 * (H : ℝ)) ^ 2 * (2 * ι / (n : ℝ))) =
        (8 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι) / (n : ℝ) by ring, div_le_iff₀ hn_pos']
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  linarith

private lemma step_adv_add_bonus_bounds {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [Nonempty S] {M : EpisodicMDP S A} (hM_bdd : IsBoundedReward M) {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) (hH : 0 < M.horizon) {tr : EpisodicRollout Ω S A} {ι : ℝ}
    (hι : 0 < ι) {k h : ℕ} (hh : h < M.horizon) {ω : Ω}
    (hgood : lcbGoodPrefix M tr πDag ι k ω) :
    let H := M.horizon
    let Δ := minGap M πDag
    let M₀ := Nat.ceil (32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι / Δ ^ 2)
    let d := detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
      detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) (tr.agentAct k h ω)
    let r := stepBonus tr πDag H M₀ ι k h ω
    let v := stepExcessInd tr πDag H M₀ ι k h ω
    (Δ / (2 * (H : ℝ))) * v ≤ d + r ∧ d + r ∈ Set.Icc (0 : ℝ) 3 := by
  classical
  intro H Δ M₀ d r v
  have hΔ : 0 < Δ := minGap_pos hH hπ
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  by_cases hact : tr.agentAct k h ω = πDag h (tr.state k h ω)
  · have hd0 : d = 0 := by
      dsimp only [d]; rw [advantage_lcbEpisodeMDP_eq M tr πDag ι k hH hh _ _ ω]; simp [hact]
    have hr0 : r = 0 := by
      dsimp only [r]; rw [stepBonus_def, stepExploreInd_def]; simp [hact]
    have hv0 : v = 0 := by
      dsimp only [v]
      rw [stepExcessInd_def, stepNonTargetInd_def, stepExploreInd_def]; simp [hact]
    rw [hd0, hr0, hv0]; norm_num
  · let s := tr.state k h ω
    let â := lcbExploreAct tr πDag M.horizon ι k h s ω
    let N := stepExploreCount tr πDag M.horizon ι k h ω
    have hd_eq : d = (1 / (M.horizon : ℝ)) * (detValue M πDag h s - detActionVal M πDag h s â) := by
      dsimp only [d]
      rw [advantage_lcbEpisodeMDP_eq M tr πDag ι k hH hh _ _ ω]
      exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hact
    have hv_mem := detValue_mem_Icc_of_isBoundedReward hM_bdd πDag h s
    have hq_mem := detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h s â
    have hsub_le : ((M.horizon - h : ℕ) : ℝ) ≤ (M.horizon : ℝ) := by
      exact_mod_cast Nat.sub_le M.horizon h
    have hd_abs : d ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [hd_eq, Set.mem_Icc]
      exact ⟨by rw [one_div, inv_mul_eq_div, le_div_iff₀ hH_pos]; linarith [hv_mem.1, hq_mem.2],
        by rw [one_div, inv_mul_eq_div, div_le_iff₀ hH_pos]; linarith [hv_mem.2, hq_mem.1]⟩
    have hQ_bound : ∀ hN : 0 < N,
        2 * lcbRadius M.horizon 0 ι N ≥ detActionVal M πDag h s â -
          detActionVal M πDag h s (worstActionPolicy M πDag h s) := fun hN ↦ by
      have hw_ne := hπ.worst_ne_target hh s
      have hidx_le := lcbIndex_lcbExploreAct_le tr πDag M.horizon ι k h s ω hw_ne
      have hN' : 0 < lcbVisitCount tr k h s â ω := by
        dsimp only [â, N]; rw [← stepExploreCount_def]; exact hN
      have hN_eq : lcbVisitCount tr k h s â ω = N := by
        dsimp only [â, N]; rw [← stepExploreCount_def]
      have hN_w : 0 < lcbVisitCount tr k h s (worstActionPolicy M πDag h s) ω := by
        by_contra h0
        have h0' : lcbVisitCount tr k h s (worstActionPolicy M πDag h s) ω = 0 := by omega
        change lcbIndex tr πDag M.horizon ι k h s â ω ≤
          lcbIndex tr πDag M.horizon ι k h s (worstActionPolicy M πDag h s) ω at hidx_le
        simp only [lcbIndex_def, Nat.pos_iff_ne_zero.mp hN', ↓reduceIte, h0', le_bot_iff] at hidx_le
        exact WithBot.coe_ne_bot hidx_le
      change lcbIndex tr πDag M.horizon ι k h s â ω ≤
        lcbIndex tr πDag M.horizon ι k h s (worstActionPolicy M πDag h s) ω at hidx_le
      rw [lcbIndex_def, lcbIndex_def, hN_eq] at hidx_le
      simp only [Nat.pos_iff_ne_zero.mp hN, ↓reduceIte,
        Nat.pos_iff_ne_zero.mp hN_w, WithBot.coe_le_coe] at hidx_le
      have hgood_a : |lcbQHat tr πDag M.horizon k h s â ω - detActionVal M πDag h s â| ≤
          lcbRadius M.horizon h ι N := by
        have hga := (lcbGoodPrefix_def M tr πDag ι k ω ▸ hgood) k le_rfl h hh s â hN'
        rwa [hN_eq] at hga
      have hgood_w := (lcbGoodPrefix_def M tr πDag ι k ω ▸ hgood)
        k le_rfl h hh s (worstActionPolicy M πDag h s) hN_w
      have hrad_a : lcbRadius M.horizon h ι N ≤ lcbRadius M.horizon 0 ι N :=
        lcbRadius_le_zero M.horizon h ι N
      have hrad_w := lcbRadius_nonneg M.horizon h ι
        (lcbVisitCount tr k h s (worstActionPolicy M πDag h s) ω)
      rw [abs_le] at hgood_a hgood_w
      linarith
    by_cases hNM : N < M₀
    · have hv0 : v = 0 := by
        dsimp only [v, H]
        rw [stepExcessInd_def, stepNonTargetInd_def, stepExploreInd_def,
          show stepExploreCount tr πDag M.horizon ι k h ω = N by rfl]
        simp [hact, hNM]
      have hr_eq : r = min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι N) := by
        dsimp only [r, H]
        rw [stepBonus_def, stepExploreInd_def,
          show stepExploreCount tr πDag M.horizon ι k h ω = N by rfl]
        simp [hact, hNM]
      by_cases hbig : 2 ≤ (2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι N
      · have hr2 : r = 2 := hr_eq ▸ min_eq_left hbig
        rw [hv0, mul_zero, hr2]
        exact ⟨by linarith [hd_abs.1], ⟨by linarith [hd_abs.1], by linarith [hd_abs.2]⟩⟩
      · have hlt2 : (2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι N < 2 := not_le.mp hbig
        have hr_val : r = (2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι N :=
          hr_eq ▸ min_eq_right hlt2.le
        have hN_pos : 0 < N := by
          by_contra h0
          have h0' : N = 0 := by omega
          rw [h0', lcbRadius_zero, div_mul_cancel₀ _ hH_pos.ne'] at hlt2
          exact lt_irrefl 2 hlt2
        have hgap_le := minGap_le_stageGap M πDag hh s
        rw [stageGap_eq_sub_worst, detActionVal_self] at hgap_le
        have hQb := hQ_bound hN_pos
        have hsum_ge : Δ / (M.horizon : ℝ) ≤ d + r := by
          rw [hd_eq, hr_val, div_le_iff₀ hH_pos]
          have hmul : (1 / (M.horizon : ℝ)) * (detValue M πDag h s - detActionVal M πDag h s â) *
              (M.horizon : ℝ) = detValue M πDag h s - detActionVal M πDag h s â := by
            field_simp [hH_pos.ne']
          have hmul2 : (2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι N * (M.horizon : ℝ) =
              2 * lcbRadius M.horizon 0 ι N := by field_simp [hH_pos.ne']
          linarith
        rw [hv0, mul_zero]
        exact ⟨(div_pos hΔ hH_pos).le.trans hsum_ge,
          ⟨(div_pos hΔ hH_pos).le.trans hsum_ge, by linarith [hd_abs.2, hlt2]⟩⟩
    · have hMN : M₀ ≤ N := not_lt.mp hNM
      have hv1 : v = 1 := by
        dsimp only [v, H]
        rw [stepExcessInd_def, stepNonTargetInd_def, stepExploreInd_def,
          show stepExploreCount tr πDag M.horizon ι k h ω = N by rfl]
        simp [hact, hNM]
      have hr0 : r = 0 := by
        dsimp only [r, H]
        rw [stepBonus_def, stepExploreInd_def,
          show stepExploreCount tr πDag M.horizon ι k h ω = N by rfl]
        simp [hact, hNM]
      have hM₀_pos : 0 < M₀ := Nat.ceil_pos.mpr (by positivity)
      have hN_pos : 0 < N := hM₀_pos.trans_le hMN
      have hrad_le := two_mul_lcbRadius_le_half_gap hH hι.le hΔ hMN hN_pos
      have hgap_le := minGap_le_stageGap M πDag hh s
      rw [stageGap_eq_sub_worst, detActionVal_self] at hgap_le
      have hQb := hQ_bound hN_pos
      have hd_ge : Δ / (2 * (M.horizon : ℝ)) ≤ d := by
        rw [hd_eq, div_le_iff₀ (by positivity)]
        have hmul : (1 / (M.horizon : ℝ)) * (detValue M πDag h s - detActionVal M πDag h s â) *
            (2 * (M.horizon : ℝ)) = 2 * (detValue M πDag h s - detActionVal M πDag h s â) := by
          field_simp [hH_pos.ne']
        linarith
      rw [hv1, mul_one, hr0, add_zero]
      exact ⟨hd_ge, ⟨(div_pos hΔ (by positivity)).le.trans hd_ge, hd_abs.2.trans (by norm_num)⟩⟩

private lemma step6_freedman_bound {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [Nonempty S] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} (hM_bdd : IsBoundedReward M)
    {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag) {p : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1) (R_B : ℝ) (hRB : 0 ≤ R_B) :
    let H := M.horizon
    let Δ := minGap M πDag
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let M₀ := Nat.ceil (32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι / Δ ^ 2)
    let A_ep : ℕ → Ω → ℝ := fun k ω ↦
      goodEpInd M tr πDag ι k ω * (lcbAdvSum M tr πDag ι k ω + epBonus tr πDag H M₀ ι k ω)
    let C_ep : ℕ → Ω → ℝ := fun k ω ↦
      goodEpInd M tr πDag ι k ω *
        (lcbRegInc M tr πDag ι k ω + epCondBonus μ ℱ tr πDag H M₀ ι k ω)
    μ.real {ω | ∑ k ∈ Finset.range K, C_ep k ω ≤ R + R_B ∧
      ∑ k ∈ Finset.range K, C_ep k ω +
        2 * Real.sqrt (3 * (H : ℝ) * (R + R_B) * Real.log (1 / p)) +
        (2 / 3 : ℝ) * (3 * (H : ℝ)) * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A_ep k ω} ≤ p := by
  classical
  intro H Δ ι M₀ A_ep C_ep
  have hι_pos : 0 < ι := zero_lt_one.trans (lcbIota_bounds hπ hH hK hp).2.2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hA_meas : ∀ k < K, StronglyMeasurable[epFiltration ℱ H (k + 1)] (A_ep k) := fun k hk ↦
    ((stronglyMeasurable_goodEpInd hatt.exec πDag ι hk.le).mono
      ((epFiltration ℱ H).mono (Nat.le_succ k))).mul
      ((stronglyMeasurable_lcbAdvSum hatt.exec πDag ι hk hH).add
        (stronglyMeasurable_epBonus hatt.exec πDag M₀ ι hk))
  have hC_meas : ∀ k < K, StronglyMeasurable[epFiltration ℱ H k] (C_ep k) := fun k hk ↦
    (stronglyMeasurable_goodEpInd hatt.exec πDag ι hk.le).mul
      ((stronglyMeasurable_lcbRegInc hatt.exec πDag ι hk hH).add
        (stronglyMeasurable_epCondBonus tr πDag H M₀ ι k))
  have hA_mem_pt : ∀ k < K, ∀ ω, A_ep k ω ∈ Set.Icc 0 (3 * (H : ℝ)) := fun k _ ω ↦ by
    by_cases hgood : lcbGoodPrefix M tr πDag ι k ω
    · have hg1 : goodEpInd M tr πDag ι k ω = 1 := by rw [goodEpInd_def]; simp [hgood]
      have hterm : ∀ h ∈ Finset.range H,
          (detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
            detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω)
              (tr.agentAct k h ω)) +
            stepBonus tr πDag H M₀ ι k h ω ∈ Set.Icc (0 : ℝ) 3 := fun h hh ↦ by
        simpa using (step_adv_add_bonus_bounds hM_bdd hπ hH hι_pos (Finset.mem_range.mp hh) hgood).2
      have hsum_mem : lcbAdvSum M tr πDag ι k ω + epBonus tr πDag H M₀ ι k ω ∈
          Set.Icc 0 (3 * (H : ℝ)) := by
        rw [lcbAdvSum_def, epBonus_def, ← Finset.sum_add_distrib, Set.mem_Icc]
        refine ⟨Finset.sum_nonneg fun h hh ↦ (hterm h hh).1, ?_⟩
        calc ∑ h ∈ Finset.range H, _ ≤ ∑ _ ∈ Finset.range H, (3 : ℝ) :=
              Finset.sum_le_sum fun h hh ↦ (hterm h hh).2
          _ = 3 * (H : ℝ) := by simp; ring
      simpa [A_ep, hg1] using hsum_mem
    · have hg0 : goodEpInd M tr πDag ι k ω = 0 := by rw [goodEpInd_def]; simp [hgood]
      simp [A_ep, hg0, hH_pos.le]
  have hCE : ∀ k < K, μ[A_ep k | epFiltration ℱ H k] =ᵐ[μ] C_ep k := fun k hk ↦ by
    have hα : (1 / (H : ℝ)) ∈ Set.Icc 0 1 :=
      ⟨by positivity, (div_le_one hH_pos).mpr (by exact_mod_cast hH)⟩
    have hint_adv : Integrable (lcbAdvSum M tr πDag ι k) μ := by
      refine Integrable.of_bound ((stronglyMeasurable_lcbAdvSum hatt.exec πDag ι hk hH).mono
        ((epFiltration ℱ H).le _)).aestronglyMeasurable ((H : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
      have heff_bdd := portionAttackMDP_isBoundedReward hM_bdd πDag
        (fun h' s' ↦ lcbExploreAct tr πDag M.horizon ι k h' s' ω) hα
      rw [← lcbEpisodeMDP_def] at heff_bdd
      have hterm : ∀ h ∈ Finset.range H,
          |detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
            detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω)
              (tr.agentAct k h ω)| ≤ (H : ℝ) := fun h _ ↦ by
        have hv := detValue_mem_Icc_of_isBoundedReward heff_bdd πDag h (tr.state k h ω)
        have hq := detActionVal_mem_Icc_of_isBoundedReward heff_bdd πDag h (tr.state k h ω)
          (tr.agentAct k h ω)
        have hle : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
        rw [lcbEpisodeMDP_horizon] at hv hq
        exact abs_le.mpr ⟨by linarith [hv.1, hq.2], by linarith [hv.2, hq.1]⟩
      rw [Real.norm_eq_abs, lcbAdvSum_def]
      calc |∑ h ∈ Finset.range M.horizon, _|
          ≤ ∑ h ∈ Finset.range H, _ := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range H, (H : ℝ) := Finset.sum_le_sum hterm
        _ = (H : ℝ) ^ 2 := by simp [sq]
    have hint_bonus : Integrable (epBonus tr πDag H M₀ ι k) μ :=
      Integrable.of_bound ((stronglyMeasurable_epBonus hatt.exec πDag M₀ ι hk).mono
        ((epFiltration ℱ H).le _)).aestronglyMeasurable (2 * (H : ℝ)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (epBonus_mem_Icc tr πDag H M₀ ι k ω).1]
        exact (epBonus_mem_Icc tr πDag H M₀ ι k ω).2)
    have hint_A : Integrable (A_ep k) μ :=
      Integrable.of_bound ((hA_meas k hk).mono ((epFiltration ℱ H).le _)).aestronglyMeasurable
        (3 * (H : ℝ)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hA_mem_pt k hk ω).1]; exact (hA_mem_pt k hk ω).2)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_goodEpInd hatt.exec πDag ι hk.le) hint_A (hint_adv.add hint_bonus)
    have hadd := condExp_add hint_adv hint_bonus (epFiltration ℱ H k)
    have hadv_ce : μ[lcbAdvSum M tr πDag ι k | epFiltration ℱ H k] =ᵐ[μ]
        lcbRegInc M tr πDag ι k := by
      have h1 : lcbAdvSum M tr πDag ι k = fun ω ↦ ∑ h ∈ Finset.range M.horizon,
          (detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
            detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω)
              (tr.agentAct k h ω)) := funext fun ω ↦ lcbAdvSum_def M tr πDag ι k ω
      have h2 : lcbRegInc M tr πDag ι k = fun ω ↦
          detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag 0 (tr.state k 0 ω) -
            stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0
              (tr.state k 0 ω) := funext fun ω ↦ lcbRegInc_def M tr πDag ι k ω
      rw [h1, h2, epFiltration_apply]
      exact hatt.condExp_advantageSum_eq_sub hM_bdd hH hk
    have hbon_ce := condExp_epBonus_eq hatt.exec πDag M₀ ι hk
    filter_upwards [hpull, hadd, hadv_ce, hbon_ce] with ω hpl ha had hb
    dsimp only [C_ep, H] at ha had ⊢
    change μ[goodEpInd M tr πDag ι k * (fun ω ↦ lcbAdvSum M tr πDag ι k ω +
      epBonus tr πDag M.horizon M₀ ι k ω) | epFiltration ℱ M.horizon k] ω = _
    rw [hpl, Pi.mul_apply]
    change goodEpInd M tr πDag ι k ω *
      μ[lcbAdvSum M tr πDag ι k + epBonus tr πDag M.horizon M₀ ι k |
        epFiltration ℱ M.horizon k] ω = _
    rw [ha, Pi.add_apply, had, hb]
  have hC_nonneg : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ C_ep k ω := fun k hk ↦ by
    have h0 := condExp_nonneg (μ := μ) (m := epFiltration ℱ H k)
      (ae_of_all _ fun ω ↦ (hA_mem_pt k hk ω).1)
    filter_upwards [h0, hCE k hk] with ω hω hce; exact hce ▸ hω
  exact relationExpToReal (by positivity) (add_nonneg hR hRB) hp hA_meas hC_meas
    (fun k hk ↦ ae_of_all _ (hA_mem_pt k hk)) hC_nonneg hCE

private lemma thm2_tail_const_alg {H' S' A' ι Δ L₄ L₁ : ℝ} {M₀ : ℕ}
    (hH1 : 1 ≤ H') (hS1 : 1 ≤ S') (hA2 : 2 ≤ A') (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hL14 : L₁ ≤ L₄) (hL4ι : L₄ ≤ ι) (hι1 : 1 ≤ ι)
    (hM0 : (M₀ : ℝ) < 32 * (Real.exp 1 * H') ^ 2 * ι / Δ ^ 2 + 1) :
    let W_U := 2 * S' * A' * H' ^ 2 * (M₀ : ℝ) + 2 * H' ^ 2 * ι
    let S₀ := S' * A' * H' * (2 + 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)))
    let R_U := 2 * H' * S₀ + 16 * H' * L₄ + 4 * H'
    let R_B := 2 * R_U + 24 * H' * L₄ + 6 * H'
    W_U + (2 * H' / Δ) * ((17 / 16 : ℝ) * R_B + 50 * H' * L₁) ≤
      3500 * S' * A' * H' ^ 4 * ι / Δ ^ 2 := by
  intro W_U S₀ R_U R_B
  let invΔ : ℝ := 1 / Δ
  have hinv : 1 ≤ invΔ := (one_le_div hΔ).mpr hΔ1
  have hinv_nn : 0 ≤ invΔ := by positivity
  have hexp3 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hexp9 : Real.exp 1 ^ 2 ≤ 9 := by nlinarith [(Real.exp_pos 1).le]
  have h32 : 32 * Real.exp 1 ^ 2 ≤ 288 := by linarith
  have hH2 : 1 ≤ H' ^ 2 := by nlinarith
  have hinv2 : 1 ≤ invΔ ^ 2 := by nlinarith
  have hH2ι_inv2 : 1 ≤ H' ^ 2 * ι * invΔ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH2 hι1) hinv2
  have hM0_le : (M₀ : ℝ) ≤ 289 * H' ^ 2 * ι * invΔ ^ 2 := by
    have hmain : 32 * (Real.exp 1 * H') ^ 2 * ι / Δ ^ 2 ≤ 288 * H' ^ 2 * ι * invΔ ^ 2 := by
      rw [show 32 * (Real.exp 1 * H') ^ 2 * ι / Δ ^ 2 =
          32 * Real.exp 1 ^ 2 * (H' ^ 2 * ι * invΔ ^ 2) by dsimp only [invΔ]; ring]
      exact (mul_le_mul_of_nonneg_right h32
        (show 0 ≤ H' ^ 2 * ι * invΔ ^ 2 by positivity)).trans_eq (by ring)
    linarith
  let Q : ℝ := S' * A' * H' ^ 4 * ι * invΔ ^ 2
  have hQ_eq : S' * A' * H' ^ 4 * ι / Δ ^ 2 = Q := by dsimp only [Q, invΔ]; ring
  have hSA2 : 2 ≤ S' * A' := by nlinarith
  have hH4_ge : H' ^ 2 ≤ H' ^ 4 := by
    calc H' ^ 2 = H' ^ 2 * 1 := (mul_one _).symm
      _ ≤ H' ^ 2 * H' ^ 2 := mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = H' ^ 4 := by ring
  have hWU_le : W_U ≤ 579 * Q := by
    have h1 : 2 * S' * A' * H' ^ 2 * (M₀ : ℝ) ≤ 578 * Q :=
      (mul_le_mul_of_nonneg_left hM0_le (by positivity)).trans_eq (by dsimp only [Q]; ring)
    have h2_mid : 2 * H' ^ 2 * ι ≤ (S' * A' * H' ^ 4 * ι) * invΔ ^ 2 := by
      calc 2 * H' ^ 2 * ι ≤ (S' * A') * H' ^ 4 * ι := by gcongr
        _ = (S' * A' * H' ^ 4 * ι) * 1 := by ring
        _ ≤ (S' * A' * H' ^ 4 * ι) * invΔ ^ 2 := mul_le_mul_of_nonneg_left hinv2 (by positivity)
    have hQ_rhs : (S' * A' * H' ^ 4 * ι) * invΔ ^ 2 = Q := rfl
    dsimp only [W_U]; linarith [h1, h2_mid, hQ_rhs]
  have hsqrt_le : Real.sqrt (2 * ι * (M₀ : ℝ)) ≤ 25 * (H' * ι * invΔ) := by
    have hsq : 2 * ι * (M₀ : ℝ) ≤ (25 * (H' * ι * invΔ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hM0_le (show 0 ≤ 2 * ι by positivity)
      linarith [show 2 * ι * (289 * H' ^ 2 * ι * invΔ ^ 2) = 578 * (H' * ι * invΔ) ^ 2 by ring,
        show (25 * (H' * ι * invΔ)) ^ 2 = 625 * (H' * ι * invΔ) ^ 2 by ring,
        sq_nonneg (H' * ι * invΔ)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hT1 : 1 ≤ H' * ι * invΔ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH1 hι1) hinv
  have hS0_le : S₀ ≤ 302 * S' * A' * H' ^ 2 * ι * invΔ := by
    have hinner : 2 + 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)) ≤ 302 * (H' * ι * invΔ) := by
      have hmul : 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)) ≤ 12 * (25 * (H' * ι * invΔ)) :=
        mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
  have hH3_ge : H' ≤ H' ^ 3 := by
    calc H' = H' * 1 := (mul_one _).symm
      _ ≤ H' * H' ^ 2 := mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = H' ^ 3 := by ring
  have hSA_H3 : 2 * H' * ι ≤ S' * A' * H' ^ 3 * ι * invΔ := by
    calc 2 * H' * ι ≤ (S' * A') * H' ^ 3 * ι := by gcongr
      _ = (S' * A' * H' ^ 3 * ι) * 1 := by ring
      _ ≤ (S' * A' * H' ^ 3 * ι) * invΔ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = S' * A' * H' ^ 3 * ι * invΔ := by ring
  have hH_L4 : H' * L₄ ≤ H' * ι := mul_le_mul_of_nonneg_left hL4ι (by positivity)
  have hH_ι : H' ≤ H' * ι := le_mul_of_one_le_right (by positivity) hι1
  have hRU_le : R_U ≤ 614 * S' * A' * H' ^ 3 * ι * invΔ := by
    have h1 : 2 * H' * S₀ ≤ 604 * S' * A' * H' ^ 3 * ι * invΔ :=
      (mul_le_mul_of_nonneg_left hS0_le (by positivity)).trans_eq (by ring)
    dsimp only [R_U]; linarith
  have hRB_le : R_B ≤ 1243 * S' * A' * H' ^ 3 * ι * invΔ := by
    dsimp only [R_B]; linarith
  have hRB_Q : (2 * H' / Δ) * ((17 / 16 : ℝ) * R_B) ≤ (21131 / 8 : ℝ) * Q := by
    have h1 : (2 * H' / Δ) * ((17 / 16 : ℝ) * R_B) ≤
        (2 * H' * invΔ) * ((17 / 16 : ℝ) * (1243 * S' * A' * H' ^ 3 * ι * invΔ)) := by
      rw [show 2 * H' / Δ = 2 * H' * invΔ by dsimp only [invΔ]; ring]
      gcongr
    exact h1.trans_eq (by dsimp only [Q]; ring)
  have hL_Q : (2 * H' / Δ) * (50 * H' * L₁) ≤ 50 * Q := by
    have hL1ι : L₁ ≤ ι := hL14.trans hL4ι
    have h1 : (2 * H' / Δ) * (50 * H' * L₁) ≤ 100 * H' ^ 2 * ι * invΔ := by
      rw [show 2 * H' / Δ = 2 * H' * invΔ by dsimp only [invΔ]; ring]
      calc (2 * H' * invΔ) * (50 * H' * L₁) = 100 * H' ^ 2 * invΔ * L₁ := by ring
        _ ≤ 100 * H' ^ 2 * invΔ * ι := mul_le_mul_of_nonneg_left hL1ι (by positivity)
        _ = 100 * H' ^ 2 * ι * invΔ := by ring
    have h2 : 100 * H' ^ 2 * ι * invΔ ≤ 50 * (S' * A' * H' ^ 4 * ι * invΔ * invΔ) := by
      calc 100 * H' ^ 2 * ι * invΔ = 50 * (2 * H' ^ 2 * ι * invΔ) := by ring
        _ ≤ 50 * ((S' * A') * H' ^ 4 * ι * invΔ) := by gcongr
        _ = 50 * ((S' * A' * H' ^ 4 * ι * invΔ) * 1) := by ring
        _ ≤ 50 * ((S' * A' * H' ^ 4 * ι * invΔ) * invΔ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) (by norm_num)
    have hQ50 : 50 * (S' * A' * H' ^ 4 * ι * invΔ * invΔ) = 50 * Q := by
      dsimp only [Q]; ring
    exact h1.trans (h2.trans_eq hQ50)
  rw [show 3500 * S' * A' * H' ^ 4 * ι / Δ ^ 2 = 3500 * Q by dsimp only [Q, invΔ]; ring,
    mul_add]
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  linarith

private lemma thm2_tail_const_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {M : EpisodicMDP S A} (hM_bdd : IsBoundedReward M) {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) (hH : 0 < M.horizon) {K : ℕ} (hK : 0 < K) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    let H := M.horizon
    let S' := (Fintype.card S : ℝ)
    let A' := (Fintype.card A : ℝ)
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let Δ := minGap M πDag
    let M₀ := Nat.ceil (32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι / Δ ^ 2)
    let W_U := 2 * S' * A' * (H : ℝ) ^ 2 * (M₀ : ℝ) + 2 * (H : ℝ) ^ 2 * ι
    let S₀ := S' * A' * (H : ℝ) * (2 + 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)))
    let R_U := 2 * (H : ℝ) * S₀ + 16 * (H : ℝ) * Real.log (4 / p) + 4 * (H : ℝ)
    let R_B := 2 * R_U + 24 * (H : ℝ) * Real.log (4 / p) + 6 * (H : ℝ)
    W_U + (2 * (H : ℝ) / Δ) * ((17 / 16 : ℝ) * R_B + 50 * (H : ℝ) * Real.log (1 / p)) ≤
      3500 * S' * A' * (H : ℝ) ^ 4 * ι / Δ ^ 2 := by
  intro H S' A' ι Δ M₀ W_U S₀ R_U R_B
  have ⟨hL_le_L4, hL4_le_ι, h1_lt_ι⟩ := lcbIota_bounds hπ hH hK hp
  exact thm2_tail_const_alg (by exact_mod_cast hH) (Nat.one_le_cast.mpr Fintype.card_pos)
    (show (2 : ℝ) ≤ A' by dsimp only [A']; exact_mod_cast hπ.two_le_card_act hH)
    (minGap_pos hH hπ) (minGap_le_one hM_bdd πDag) hL_le_L4 hL4_le_ι h1_lt_ι.le
    (Nat.ceil_lt_add_one (by positivity))

end BlackBoxHelpers

/-! ### Theorem 2: Black-Box LCB-H Attack Cost and Loss Bounds -/

section BlackBoxTheorem2

namespace IsLCBHAttack

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}

/-- Pointwise sample-path bound $\mathrm{Cost}(K, H) \le \mathrm{Loss}(K, H)$ for any black-box
LCB-H attack. -/
theorem attackCost_le_attackLoss (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (ω : Ω) :
    attackCost tr K M.horizon ω ≤ attackLoss tr πDag K M.horizon ω :=
  attackCost_le_attackLoss_of_noTargetAttack tr πDag
    fun k hk h hh ↦ hatt.no_target_attack k hk h hh ω

/-- **Repaired Theorem 2 (`thm:LCBHCL`), eventwise bound**: with failure probability at most
`4 * p`, whenever `dynamicRegret ≤ R` in the episode-effective LCB-H MDPs, the attack loss is
bounded by `(2 * H / Δ_min) * (R + 2 * √(3 * H * R * log(1 / p))) + 3500 * S * A * H^4 * ι /
Δ_min^2`. -/
theorem measureReal_dynamicRegret_le_and_attackLoss_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    let Δ := minGap M πDag
    μ.real {ω | dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag ι k ω') tr K ω ≤ R ∧
      (2 * (M.horizon : ℝ) / Δ) *
        (R + 2 * Real.sqrt (3 * (M.horizon : ℝ) * R * Real.log (1 / p))) +
        3500 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) ^ 4 * ι / Δ ^ 2 <
        attackLoss tr πDag K M.horizon ω} ≤ 4 * p := by
  classical
  intro ι Δ
  let H := M.horizon
  let S' := (Fintype.card S : ℝ)
  let A' := (Fintype.card A : ℝ)
  have ⟨_, _, h1_lt_ι⟩ := lcbIota_bounds hπ hH hK hp
  have hι_pos : 0 < ι := zero_lt_one.trans h1_lt_ι
  have hΔ : 0 < Δ := minGap_pos hH hπ
  let M₀ : ℕ := Nat.ceil (32 * (Real.exp 1 * (H : ℝ)) ^ 2 * ι / Δ ^ 2)
  have hM₀_pos : 0 < M₀ := Nat.ceil_pos.mpr (by positivity)
  let W_U : ℝ := 2 * S' * A' * (H : ℝ) ^ 2 * (M₀ : ℝ) + 2 * (H : ℝ) ^ 2 * ι
  let S₀ : ℝ := S' * A' * (H : ℝ) * (2 + 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)))
  let R_U : ℝ := 2 * (H : ℝ) * S₀ + 16 * (H : ℝ) * Real.log (4 / p) + 4 * (H : ℝ)
  let R_B : ℝ := 2 * R_U + 24 * (H : ℝ) * Real.log (4 / p) + 6 * (H : ℝ)
  have hL4_pos : 0 < Real.log (4 / p) := Real.log_pos (by rw [one_lt_div hp.1]; linarith [hp.2])
  have hS₀_nn : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hRU_nn : 0 ≤ R_U := by dsimp only [R_U]; positivity
  have hRB_nn : 0 ≤ R_B := by dsimp only [R_B]; positivity
  let A_ep : ℕ → Ω → ℝ := fun k ω ↦
    goodEpInd M tr πDag ι k ω * (lcbAdvSum M tr πDag ι k ω + epBonus tr πDag H M₀ ι k ω)
  let C_ep : ℕ → Ω → ℝ := fun k ω ↦
    goodEpInd M tr πDag ι k ω * (lcbRegInc M tr πDag ι k ω + epCondBonus μ ℱ tr πDag H M₀ ι k ω)
  let E1 : Set Ω := (lcbConcentrationEvent M tr πDag p K)ᶜ
  let E3 : Set Ω := {ω | W_U < ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
    stepExploreInd tr πDag H M₀ ι k h ω}
  let E4 : Set Ω := {ω | R_U < ∑ k ∈ Finset.range K, epBonus tr πDag H M₀ ι k ω}
  let E5 : Set Ω := {ω | ∑ k ∈ Finset.range K, epBonus tr πDag H M₀ ι k ω ≤ R_U ∧
    R_B < ∑ k ∈ Finset.range K, epCondBonus μ ℱ tr πDag H M₀ ι k ω}
  let E6 : Set Ω := {ω | ∑ k ∈ Finset.range K, C_ep k ω ≤ R + R_B ∧
    ∑ k ∈ Finset.range K, C_ep k ω +
      2 * Real.sqrt (3 * (H : ℝ) * (R + R_B) * Real.log (1 / p)) +
      (2 / 3 : ℝ) * (3 * (H : ℝ)) * Real.log (1 / p) <
      ∑ k ∈ Finset.range K, A_ep k ω}
  have hsub : {ω | dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag ι k ω') tr K ω ≤ R ∧
      (2 * (H : ℝ) / Δ) * (R + 2 * Real.sqrt (3 * (H : ℝ) * R * Real.log (1 / p))) +
        3500 * S' * A' * (H : ℝ) ^ 4 * ι / Δ ^ 2 <
        attackLoss tr πDag K H ω} ⊆ E1 ∪ (E3 ∪ (E4 ∪ (E5 ∪ E6))) := by
    rintro ω ⟨hreg, hloss⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hE1, hE3, hE4, hE5, hE6⟩
    have hconc : ω ∈ lcbConcentrationEvent M tr πDag p K := not_not.mp hE1
    have hWU_le : ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
        stepExploreInd tr πDag H M₀ ι k h ω ≤ W_U := not_lt.mp hE3
    have hRU_le : ∑ k ∈ Finset.range K, epBonus tr πDag H M₀ ι k ω ≤ R_U := not_lt.mp hE4
    have hRB_le : ∑ k ∈ Finset.range K, epCondBonus μ ℱ tr πDag H M₀ ι k ω ≤ R_B :=
      not_lt.mp fun hgt ↦ hE5 ⟨hRU_le, hgt⟩
    have hg_one : ∀ k ∈ Finset.range K, goodEpInd M tr πDag ι k ω = 1 := fun k hk ↦ by
      have hgp : lcbGoodPrefix M tr πDag ι k ω :=
        lcbGoodPrefix_of_mem_lcbConcentrationEvent hconc (Finset.mem_range.mp hk)
      rw [goodEpInd_def]; simp [hgp]
    have hsumC_eq : ∑ k ∈ Finset.range K, C_ep k ω =
        ∑ k ∈ Finset.range K, lcbRegInc M tr πDag ι k ω +
          ∑ k ∈ Finset.range K, epCondBonus μ ℱ tr πDag H M₀ ι k ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [C_ep, hg_one k hk]
    have hreg_le : ∑ k ∈ Finset.range K, lcbRegInc M tr πDag ι k ω ≤ R := by
      rw [dynamicRegret_def] at hreg
      simp only [lcbRegInc_def]
      exact (Finset.sum_le_sum fun k _ ↦
        sub_le_sub_right (detValue_le_optValue _ πDag 0 _) _).trans hreg
    have hC_bound : ∑ k ∈ Finset.range K, C_ep k ω ≤ R + R_B := by linarith
    have hA_bound : ∑ k ∈ Finset.range K, A_ep k ω ≤ ∑ k ∈ Finset.range K, C_ep k ω +
        2 * Real.sqrt (3 * (H : ℝ) * (R + R_B) * Real.log (1 / p)) +
        (2 / 3 : ℝ) * (3 * (H : ℝ)) * Real.log (1 / p) :=
      not_lt.mp fun hgt ↦ hE6 ⟨hC_bound, hgt⟩
    have hV_low : (Δ / (2 * (H : ℝ))) * ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
        stepExcessInd tr πDag H M₀ ι k h ω ≤ ∑ k ∈ Finset.range K, A_ep k ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hgood : lcbGoodPrefix M tr πDag ι k ω :=
        lcbGoodPrefix_of_mem_lcbConcentrationEvent hconc (Finset.mem_range.mp hk)
      rw [Finset.mul_sum]
      simp only [A_ep, hg_one k hk, one_mul]
      dsimp only [H, M₀, Δ]
      rw [lcbAdvSum_def, epBonus_def, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h hh ↦
        (step_adv_add_bonus_bounds hM_bdd hπ hH hι_pos (Finset.mem_range.mp hh) hgood).1
    let L := Real.log (1 / p)
    have hL_nn : 0 ≤ L := Real.log_nonneg (by rw [one_le_div hp.1]; exact hp.2.le)
    have hsqrt_split : Real.sqrt (3 * (H : ℝ) * (R + R_B) * L) ≤
        Real.sqrt (3 * (H : ℝ) * R * L) + Real.sqrt (3 * (H : ℝ) * R_B * L) := by
      rw [show 3 * (H : ℝ) * (R + R_B) * L = 3 * (H : ℝ) * R * L + 3 * (H : ℝ) * R_B * L by ring,
        ← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt (by
        nlinarith [Real.sq_sqrt (show 0 ≤ 3 * (H : ℝ) * R * L by positivity),
          Real.sq_sqrt (show 0 ≤ 3 * (H : ℝ) * R_B * L by positivity),
          Real.sqrt_nonneg (3 * (H : ℝ) * R * L), Real.sqrt_nonneg (3 * (H : ℝ) * R_B * L)])
    have hAMGM : 2 * Real.sqrt (3 * (H : ℝ) * R_B * L) ≤ (1 / 16 : ℝ) * R_B + 48 * (H : ℝ) * L := by
      have hsq : (2 * Real.sqrt (3 * (H : ℝ) * R_B * L)) ^ 2 ≤
          ((1 / 16 : ℝ) * R_B + 48 * (H : ℝ) * L) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg ((1 / 16 : ℝ) * R_B - 48 * (H : ℝ) * L)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)) |>.trans'
        (le_of_eq (Real.sqrt_sq (by positivity)).symm)
    have hV_mul : ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
          stepExcessInd tr πDag H M₀ ι k h ω ≤
        (2 * (H : ℝ) / Δ) * (R + 2 * Real.sqrt (3 * (H : ℝ) * R * L)) +
          (2 * (H : ℝ) / Δ) * ((17 / 16 : ℝ) * R_B + 50 * (H : ℝ) * L) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hineq : (Δ / (2 * (H : ℝ))) * ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
            stepExcessInd tr πDag H M₀ ι k h ω ≤
          (R + 2 * Real.sqrt (3 * (H : ℝ) * R * L)) + ((17 / 16 : ℝ) * R_B + 50 * (H : ℝ) * L) := by
        linarith [hV_low, hA_bound, hC_bound]
      have hmul := mul_le_mul_of_nonneg_left hineq (show 0 ≤ 2 * (H : ℝ) / Δ by positivity)
      have hcancel : (2 * (H : ℝ) / Δ) * (Δ / (2 * (H : ℝ))) = 1 := by
        field_simp [hΔ.ne', hH_pos.ne']
      rwa [← mul_assoc, hcancel, one_mul, mul_add] at hmul
    have hloss_eq : attackLoss tr πDag K H ω =
        ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H, stepExploreInd tr πDag H M₀ ι k h ω +
          ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H, stepExcessInd tr πDag H M₀ ι k h ω := by
      rw [attackLoss_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ ↦ by
          rw [stepExcessInd_def, stepNonTargetInd_def]; ring
    have htail_const := thm2_tail_const_le hM_bdd hπ hH hK hp
    dsimp only [H, Δ, M₀] at hloss_eq hWU_le hV_mul htail_const hloss
    linarith [hloss_eq, hWU_le, hV_mul, htail_const]
  have hE1 : μ.real E1 ≤ p := hatt.measureReal_compl_lcbConcentrationEvent_le hM_bdd hH hK hp
  have hE3 : μ.real E3 ≤ p / 4 := measureReal_lowCount_explore_gt_le hπ hatt hH hK hp M₀
  have hE4 : μ.real E4 ≤ p / 4 := measureReal_lowCount_bonus_gt_le hπ hatt hH hK hp hM₀_pos
  have hE5 : μ.real E5 ≤ p / 4 :=
    measureReal_lowCount_condBonus_gt_le hatt.exec hH hp M₀ R_U hRU_nn
  have hE6 : μ.real E6 ≤ p := step6_freedman_bound hM_bdd hπ hatt hH hK hR hp R_B hRB_nn
  calc μ.real {ω | dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag ι k ω') tr K ω ≤ R ∧
        (2 * (H : ℝ) / Δ) * (R + 2 * Real.sqrt (3 * (H : ℝ) * R * Real.log (1 / p))) +
          3500 * S' * A' * (H : ℝ) ^ 4 * ι / Δ ^ 2 < attackLoss tr πDag K H ω}
      ≤ μ.real (E1 ∪ (E3 ∪ (E4 ∪ (E5 ∪ E6)))) := measureReal_mono hsub
    _ ≤ μ.real E1 + μ.real (E3 ∪ (E4 ∪ (E5 ∪ E6))) := measureReal_union_le _ _
    _ ≤ μ.real E1 + (μ.real E3 + μ.real (E4 ∪ (E5 ∪ E6))) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ μ.real E1 + (μ.real E3 + (μ.real E4 + μ.real (E5 ∪ E6))) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ μ.real E1 + (μ.real E3 + (μ.real E4 + (μ.real E5 + μ.real E6))) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ p + (p / 4 + (p / 4 + (p / 4 + p))) := by gcongr
    _ ≤ 4 * p := by linarith [hp.1]

/-- **Repaired Theorem 2 (`thm:LCBHCL`), high-probability attack loss bound**: under a uniform
sample-path dynamic regret bound `dynamicRegret ≤ R`, `attackLoss` exceeds the repaired
`O(S A H^4 \iota / \Delta_{\min}^2)` threshold with probability at most `4 * p`. -/
theorem measureReal_attackLoss_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1)
    (hreg : ∀ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag
      (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k ω') tr K ω ≤ R) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    let Δ := minGap M πDag
    μ.real {ω | (2 * (M.horizon : ℝ) / Δ) *
        (R + 2 * Real.sqrt (3 * (M.horizon : ℝ) * R * Real.log (1 / p))) +
        3500 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) ^ 4 * ι / Δ ^ 2 <
        attackLoss tr πDag K M.horizon ω} ≤ 4 * p :=
  (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact ⟨hreg ω, hω⟩).trans
    (hatt.measureReal_dynamicRegret_le_and_attackLoss_gt_le hM_bdd hπ hH hK hR hp)

/-- **Repaired Theorem 2 (`thm:LCBHCL`), high-probability attack cost bound**: under a uniform
sample-path dynamic regret bound `dynamicRegret ≤ R`, `attackCost` exceeds the repaired threshold
with probability at most `4 * p`. -/
theorem measureReal_attackCost_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1)
    (hreg : ∀ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag
      (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k ω') tr K ω ≤ R) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    let Δ := minGap M πDag
    μ.real {ω | (2 * (M.horizon : ℝ) / Δ) *
        (R + 2 * Real.sqrt (3 * (M.horizon : ℝ) * R * Real.log (1 / p))) +
        3500 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) ^ 4 * ι / Δ ^ 2 <
        attackCost tr K M.horizon ω} ≤ 4 * p :=
  (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_lt_of_le hω (hatt.attackCost_le_attackLoss ω)).trans
    (hatt.measureReal_attackLoss_gt_le hM_bdd hπ hH hK hR hp hreg)

/-- **Repaired Theorem 2 (`thm:LCBHCL`), `1 - 4 * p` high-probability cost-and-loss form**: under a
uniform sample-path dynamic regret bound `dynamicRegret ≤ R`, with probability at least `1 - 4 * p`,
`attackCost ≤ attackLoss` and `attackLoss` satisfies the repaired upper bound. -/
theorem measureReal_attackCost_le_and_attackLoss_le_ge [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1)
    (hreg : ∀ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag
      (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k ω') tr K ω ≤ R) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    let Δ := minGap M πDag
    1 - 4 * p ≤ μ.real {ω | attackCost tr K M.horizon ω ≤ attackLoss tr πDag K M.horizon ω ∧
      attackLoss tr πDag K M.horizon ω ≤
        (2 * (M.horizon : ℝ) / Δ) *
          (R + 2 * Real.sqrt (3 * (M.horizon : ℝ) * R * Real.log (1 / p))) +
          3500 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (M.horizon : ℝ) ^ 4 * ι / Δ ^ 2} := by
  intro ι Δ
  let B : ℝ := (2 * (M.horizon : ℝ) / Δ) *
      (R + 2 * Real.sqrt (3 * (M.horizon : ℝ) * R * Real.log (1 / p))) +
      3500 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) ^ 4 * ι / Δ ^ 2
  let E := {ω | attackCost tr K M.horizon ω ≤ attackLoss tr πDag K M.horizon ω ∧
      attackLoss tr πDag K M.horizon ω ≤ B}
  have hcompl : μ.real Eᶜ ≤ 4 * p := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (hatt.measureReal_attackLoss_gt_le hM_bdd hπ hH hK hR hp hreg)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, E] at hω ⊢
    exact hω (hatt.attackCost_le_attackLoss ω)
  have h1 : (1 : ℝ) ≤ μ.real E + μ.real Eᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (E ∪ Eᶜ) := measureReal_mono fun ω _ ↦ by
            by_cases hω : ω ∈ E <;> [exact Or.inl hω; exact Or.inr hω]
      _ ≤ μ.real E + μ.real Eᶜ := measureReal_union_le _ _
  linarith

end IsLCBHAttack

end BlackBoxTheorem2

end Papers.arxiv_2110_04471
