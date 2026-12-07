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

public import Papers.arxiv_2110_04471.RolloutModel
public import Papers.arxiv_2110_04471.WeightedAzuma

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Importance Sampling Concentration and Confidence Bounds for LCB-H

Establishes the boundedness and conditional unbiasedness of the LCB-H importance-sampling
estimator and proves the high-probability Hoeffding confidence bound (Lemma 2, `lem:LCBHCB`) for
Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against
Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.lcbStepWeight_nonneg`,
  `Papers.arxiv_2110_04471.lcbISRatio_nonneg`,
  `Papers.arxiv_2110_04471.div_sub_one_pow_le_exp`,
  `Papers.arxiv_2110_04471.lcbISRatio_le_exp`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.lcbSampleReturn_mem_Icc`:
  nonnegativity and exponential upper bounds on importance-sampling ratios and sample returns.
- `Papers.arxiv_2110_04471.IsLCBHAttack.condExp_lcbStepWeight_eq_one`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.condExp_lcbISRatio_eq_one`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.condExp_lcbCumReward_mul_lcbISRatio`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.condExp_lcbSampleReturn`:
  conditional unbiasedness of the LCB-H importance-sampling weights, tail products, and return
  estimates.
- `Papers.arxiv_2110_04471.lcbConcentrationEvent`,
  `Papers.arxiv_2110_04471.lcbQHat_sub_detActionVal_abs_le_of_zero`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_compl_lcbConcentrationEvent_le`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_lcbConcentrationEvent_ge`:
  the simultaneous confidence event on `hat{Q}_h^†(s, a)` and its `1 - p` probability guarantee.

## Source correspondence

- `RL_action_attack_final.tex:316-375, 610-634`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Importance Sampling Boundedness -/

section ISBounds

/-- Step importance-sampling weights `lcbStepWeight` are always nonnegative. -/
lemma lcbStepWeight_nonneg {S A : Type*} (πDag : DetPolicy S A) {H h : ℕ} {s : S}
    {a ã : A} : 0 ≤ lcbStepWeight πDag H h s a ã := by
  classical
  rw [lcbStepWeight_def]
  split_ifs
  · exact zero_le_one
  · by_cases hH : 2 ≤ H
    · have h1 : (0 : ℝ) ≤ (H : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        linarith
      exact div_nonneg (Nat.cast_nonneg H) h1
    · have hlt : H = 0 ∨ H = 1 := by omega
      rcases hlt with rfl | rfl <;> norm_num
  · exact le_rfl

/-- For `2 ≤ H`, each step importance-sampling weight is at most `H / (H - 1)`. -/
lemma lcbStepWeight_le_div {S A : Type*} (πDag : DetPolicy S A) {H : ℕ} (hH : 2 ≤ H)
    {h : ℕ} {s : S} {a ã : A} :
    lcbStepWeight πDag H h s a ã ≤ (H : ℝ) / ((H : ℝ) - 1) := by
  classical
  have h1 : (0 : ℝ) < (H : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  rw [lcbStepWeight_def]
  split_ifs
  · rw [one_le_div h1]; linarith
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg H) h1.le

private lemma lcbStepWeight_le_max {S A : Type*} (πDag : DetPolicy S A) (H h : ℕ) (s : S)
    (a ã : A) :
    lcbStepWeight πDag H h s a ã ≤ max 1 ((H : ℝ) / ((H : ℝ) - 1)) := by
  by_cases hH : 2 ≤ H
  · exact (lcbStepWeight_le_div πDag hH).trans (le_max_right _ _)
  · have hlt : H = 0 ∨ H = 1 := by omega
    classical
    rw [lcbStepWeight_def]
    rcases hlt with rfl | rfl <;> split_ifs <;> norm_num

/-- Cumulative importance-sampling ratios `lcbISRatio` are always nonnegative. -/
lemma lcbISRatio_nonneg {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (ω : Ω) : 0 ≤ lcbISRatio tr πDag H k h ω := by
  rw [lcbISRatio_def]
  exact Finset.prod_nonneg fun _ _ ↦ lcbStepWeight_nonneg πDag

/-- For `2 ≤ H` and `m ≤ H - 1`, `(H / (H - 1)) ^ m ≤ exp 1`. -/
lemma div_sub_one_pow_le_exp {H m : ℕ} (hH : 2 ≤ H) (hm : m ≤ H - 1) :
    ((H : ℝ) / ((H : ℝ) - 1)) ^ m ≤ Real.exp 1 := by
  have hH1 : (0 : ℝ) < (H : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hdiv : (H : ℝ) / ((H : ℝ) - 1) = 1 + 1 / ((H : ℝ) - 1) := by
    field_simp [hH1.ne']; ring
  have hexp1 : (H : ℝ) / ((H : ℝ) - 1) ≤ Real.exp (1 / ((H : ℝ) - 1)) := by
    rw [hdiv, add_comm]; exact Real.add_one_le_exp _
  have hpow : ((H : ℝ) / ((H : ℝ) - 1)) ^ m ≤ (Real.exp (1 / ((H : ℝ) - 1))) ^ m :=
    pow_le_pow_left₀ (by positivity) hexp1 m
  have hm_le : (m : ℝ) ≤ (H : ℝ) - 1 := by
    have hm' : (m : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hm'
  have harg : (m : ℝ) * (1 / ((H : ℝ) - 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hH1]; exact hm_le
  exact hpow.trans ((Real.exp_nat_mul _ m).symm ▸ Real.exp_le_exp.mpr harg)

/-- For every `1 ≤ h'`, `lcbISRatio tr πDag H k h' ω ≤ Real.exp 1`. -/
lemma lcbISRatio_le_exp {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k : ℕ) {h' : ℕ} (hh' : 1 ≤ h') (ω : Ω) :
    lcbISRatio tr πDag H k h' ω ≤ Real.exp 1 := by
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases hH : 2 ≤ H
  · rw [lcbISRatio_def]
    have hprod : ∏ j ∈ Finset.Ico h' H,
        lcbStepWeight πDag H j (tr.state k j ω) (tr.agentAct k j ω) (tr.envAct k j ω) ≤
        ∏ _ ∈ Finset.Ico h' H, ((H : ℝ) / ((H : ℝ) - 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ lcbStepWeight_nonneg πDag)
        fun _ _ ↦ lcbStepWeight_le_div πDag hH
    rw [Finset.prod_const, Nat.card_Ico] at hprod
    exact hprod.trans (div_sub_one_pow_le_exp hH (by omega))
  · rw [lcbISRatio_of_le tr πDag (by omega)]
    exact hexp1

/-- For every `h : ℕ`, `lcbISRatio tr πDag H k (h + 1) ω ≤ Real.exp 1`. -/
lemma lcbISRatio_succ_le_exp {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (ω : Ω) : lcbISRatio tr πDag H k (h + 1) ω ≤ Real.exp 1 :=
  lcbISRatio_le_exp tr πDag H k (Nat.succ_pos h) ω

private lemma lcbISRatio_le_pow {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H k h : ℕ) (ω : Ω) :
    lcbISRatio tr πDag H k h ω ≤ (max 1 ((H : ℝ) / ((H : ℝ) - 1))) ^ H := by
  rw [lcbISRatio_def]
  have hprod : ∏ j ∈ Finset.Ico h H,
      lcbStepWeight πDag H j (tr.state k j ω) (tr.agentAct k j ω) (tr.envAct k j ω) ≤
      ∏ _ ∈ Finset.Ico h H, max 1 ((H : ℝ) / ((H : ℝ) - 1)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ lcbStepWeight_nonneg πDag)
      fun j _ ↦ lcbStepWeight_le_max πDag H j _ _ _
  rw [Finset.prod_const, Nat.card_Ico] at hprod
  exact hprod.trans (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le H h))

/-- Cumulative tail rewards `lcbCumReward tr M.horizon k h` lie almost surely in `[0, H - h]`. -/
lemma IsPoisonedExecution.lcbCumReward_mem_Icc {Ω S A : Type*} [Fintype S] [Fintype A]
    {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {K : ℕ} {tr : EpisodicRollout Ω S A} (hM : IsPoisonedExecution M μ ℱ K tr)
    {k : ℕ} (hk : k < K) (h : ℕ) :
    ∀ᵐ ω ∂μ, lcbCumReward tr M.horizon k h ω ∈ Set.Icc 0 ((M.horizon - h : ℕ) : ℝ) := by
  have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Ico h M.horizon, tr.reward k j ω ∈ Set.Icc 0 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
      hM.reward_mem_Icc k hk j (Finset.mem_Ico.mp hj).2
  filter_upwards [hall] with ω hω
  rw [Set.mem_Icc, lcbCumReward_def]
  refine ⟨Finset.sum_nonneg fun j hj ↦ (hω j hj).1, ?_⟩
  calc ∑ j ∈ Finset.Ico h M.horizon, tr.reward k j ω
      ≤ ∑ _ ∈ Finset.Ico h M.horizon, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ (hω j hj).2
    _ = ((M.horizon - h : ℕ) : ℝ) := by simp [Nat.card_Ico]

/-- Single-episode importance-sampled returns `lcbSampleReturn tr πDag M.horizon k h` lie almost
surely in `[0, exp 1 * (H - 1 - h) + 1]`. -/
lemma IsPoisonedExecution.lcbSampleReturn_mem_Icc {Ω S A : Type*} [Fintype S] [Fintype A]
    {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {K : ℕ} {tr : EpisodicRollout Ω S A} (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    ∀ᵐ ω ∂μ, lcbSampleReturn tr πDag M.horizon k h ω ∈
      Set.Icc 0 (Real.exp 1 * ((M.horizon - 1 - h : ℕ) : ℝ) + 1) := by
  filter_upwards [hM.reward_mem_Icc k hk h hh,
    hM.lcbCumReward_mem_Icc hk (h + 1)] with ω hr hc
  rw [Set.mem_Icc, lcbSampleReturn_def]
  have hrho0 := lcbISRatio_nonneg tr πDag M.horizon k (h + 1) ω
  have hrho1 := lcbISRatio_succ_le_exp tr πDag M.horizon k h ω
  rw [show M.horizon - (h + 1) = M.horizon - 1 - h by omega] at hc
  refine ⟨add_nonneg hr.1 (mul_nonneg hc.1 hrho0), ?_⟩
  have hmul := mul_le_mul hc.2 hrho1 hrho0 (Nat.cast_nonneg _)
  linarith [hr.2]

end ISBounds

/-! ### Importance Sampling Unbiasedness -/

section ISUnbiased

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
  {tr : EpisodicRollout Ω S A}

private lemma condExp_fun_mul_left {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hfg : Integrable (fun ω ↦ f ω * g ω) μ)
    (hg : Integrable g μ) :
    μ[fun ω ↦ f ω * g ω | m] =ᵐ[μ] fun ω ↦ f ω * μ[g | m] ω :=
  condExp_mul_of_stronglyMeasurable_left hf hfg hg

private lemma condExp_fun_mul_right {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hg : StronglyMeasurable[m] g) (hfg : Integrable (fun ω ↦ f ω * g ω) μ)
    (hf : Integrable f μ) :
    μ[fun ω ↦ f ω * g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω * g ω :=
  condExp_mul_of_stronglyMeasurable_right hg hfg hf

omit [Nonempty A] in
private lemma stronglyMeasurable_lcbStepWeight_actIdx
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A) {k : ℕ} (hk : k < K)
    {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (actIdx M.horizon k h)]
      (fun ω ↦ lcbStepWeight πDag M.horizon h
        (tr.state k h ω) (tr.agentAct k h ω) (tr.envAct k h ω)) := by
  let mAc := ℱ (actIdx M.horizon k h)
  have hs : ∀ s, MeasurableSet[mAc] {ω | tr.state k h ω = s} := fun s ↦
    ℱ.mono ((stateIdx_le_agentIdx M.horizon k h).trans
      (agentIdx_le_actIdx M.horizon k h)) _ (hM.state_meas k hk h hh s)
  have ha : ∀ a, MeasurableSet[mAc] {ω | tr.agentAct k h ω = a} := fun a ↦
    ℱ.mono (agentIdx_le_actIdx M.horizon k h) _ (hM.agentAct_meas k hk h hh a)
  have hp : ∀ p : S × A × A, MeasurableSet[mAc]
      {ω | (tr.state k h ω, tr.agentAct k h ω, tr.envAct k h ω) = p} := by
    rintro ⟨s, a, ã⟩
    have heq : {ω | (tr.state k h ω, tr.agentAct k h ω, tr.envAct k h ω) = (s, a, ã)} =
        {ω | tr.state k h ω = s} ∩ ({ω | tr.agentAct k h ω = a} ∩
          {ω | tr.envAct k h ω = ã}) := by ext ω; simp [Prod.ext_iff]
    rw [heq]
    exact (hs s).inter ((ha a).inter (hM.envAct_meas k hk h hh ã))
  exact stronglyMeasurable_comp_of_finite hp
    (fun p ↦ lcbStepWeight πDag M.horizon h p.1 p.2.1 p.2.2)

omit [Nonempty A] in
private lemma integrable_lcbISRatio [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    {k : ℕ} (hk : k < K) (j : ℕ) :
    Integrable (fun ω ↦ lcbISRatio tr πDag M.horizon k j ω) μ := by
  have hsm := (hM.stronglyMeasurable_lcbISRatio_epStartIdx πDag
    (Nat.lt_succ_self k) hk j).mono (ℱ.le _)
  refine Integrable.of_bound hsm.aestronglyMeasurable
    ((max 1 ((M.horizon : ℝ) / ((M.horizon : ℝ) - 1))) ^ M.horizon) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (lcbISRatio_nonneg tr πDag M.horizon k j ω)]
  exact lcbISRatio_le_pow tr πDag M.horizon k j ω

omit [Nonempty A] in
private lemma integrable_lcbCumReward_mul_lcbISRatio [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    {k : ℕ} (hk : k < K) (j : ℕ) :
    Integrable (fun ω ↦
      lcbCumReward tr M.horizon k j ω * lcbISRatio tr πDag M.horizon k j ω) μ := by
  have hsm1 := (hM.stronglyMeasurable_lcbCumReward_epStartIdx
    (Nat.lt_succ_self k) hk j).mono (ℱ.le _)
  have hsm2 := (hM.stronglyMeasurable_lcbISRatio_epStartIdx πDag
    (Nat.lt_succ_self k) hk j).mono (ℱ.le _)
  refine Integrable.of_bound (hsm1.mul hsm2).aestronglyMeasurable
    (((M.horizon - j : ℕ) : ℝ) *
      (max 1 ((M.horizon : ℝ) / ((M.horizon : ℝ) - 1))) ^ M.horizon) ?_
  filter_upwards [hM.lcbCumReward_mem_Icc hk j] with ω hc
  have hrho0 := lcbISRatio_nonneg tr πDag M.horizon k j ω
  rw [Real.norm_of_nonneg (mul_nonneg hc.1 hrho0)]
  exact mul_le_mul hc.2 (lcbISRatio_le_pow tr πDag M.horizon k j ω) hrho0 (Nat.cast_nonneg _)

omit [Nonempty A] in
private lemma integrable_lcbSampleReturn [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    Integrable (fun ω ↦ lcbSampleReturn tr πDag M.horizon k h ω) μ := by
  have hsm := (hM.stronglyMeasurable_lcbSampleReturn_epStartIdx πDag
    (Nat.lt_succ_self k) hk hh).mono (ℱ.le _)
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (Real.exp 1 * ((M.horizon - 1 - h : ℕ) : ℝ) + 1) ?_
  filter_upwards [hM.lcbSampleReturn_mem_Icc πDag hk hh] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

omit [Nonempty A] in
private lemma condExp_fn_nextState [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) {k : ℕ} (hk : k < K)
    {h : ℕ} (hh : h < M.horizon) (v : S → ℝ) :
    μ[fun ω ↦ v (tr.state k (h + 1) ω) | ℱ (actIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ expectedNextVal M v h (tr.state k h ω) (tr.envAct k h ω) := by
  classical
  let mAc := ℱ (actIdx M.horizon k h)
  let mN := ℱ (nextIdx M.horizon k h)
  have hmN : mN ≤ mΩ := ℱ.le _
  let term : S → Ω → ℝ := fun s' ω ↦
    {ω' | tr.state k (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω * v s'
  have heq : (fun ω ↦ v (tr.state k (h + 1) ω)) = ∑ s' : S, term s' := by
    ext ω
    simp only [term, Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (tr.state k (h + 1) ω)]
    · simp
    · intro s' _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hint : ∀ s' : S, Integrable (term s') μ := fun s' ↦ by
    refine Integrable.of_bound (((stronglyMeasurable_const.indicator
      (hM.nextState_meas k hk h hh s')).mono hmN).mul_const (v s')).aestronglyMeasurable
      |v s'| (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |{ω' | tr.state k (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
    nlinarith [abs_nonneg (v s')]
  rw [heq]
  have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset S)) (m := mAc) (μ := μ)
    fun s' _ ↦ hint s'
  have hterm : ∀ s' : S, μ[term s' | mAc] =ᵐ[μ]
      fun ω ↦ (M.transition h (tr.state k h ω) (tr.envAct k h ω) s').toReal * v s' := fun s' ↦ by
    have hpull := condExp_fun_mul_right (m := mAc)
      (stronglyMeasurable_const : StronglyMeasurable[mAc] fun _ : Ω ↦ v s') (hint s')
      ((integrable_const (1 : ℝ)).indicator (hmN _ (hM.nextState_meas k hk h hh s')))
    filter_upwards [hpull, hM.nextState_condExp k hk h hh s'] with ω hp hn
    rw [hp, hn]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset S))).mpr fun s' _ ↦
    hterm s'
  filter_upwards [hsum_ce, hall] with ω hsc hω
  rw [hsc, Finset.sum_apply, expectedNextVal_def]
  exact Finset.sum_congr rfl fun s' _ ↦ hω s' (Finset.mem_univ s')

/-- Weighting `g (s_h^k, \widetilde{a}_h^k)` by `lcbStepWeight` recovers
`g (s_h^k, \pi_h^\dag(s_h^k))` conditionally on `ℱ (agentIdx M.horizon k h)`. -/
private lemma IsLCBHAttack.condExp_lcbStepWeight_mul_eq [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hH : 2 ≤ M.horizon) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon)
    (g : S → A → ℝ) :
    μ[fun ω ↦ lcbStepWeight πDag M.horizon h (tr.state k h ω) (tr.agentAct k h ω)
          (tr.envAct k h ω) * g (tr.state k h ω) (tr.envAct k h ω) |
        ℱ (agentIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ g (tr.state k h ω) (πDag h (tr.state k h ω)) := by
  classical
  let mAg := ℱ (agentIdx M.horizon k h)
  let mAc := ℱ (actIdx M.horizon k h)
  have hmAc : mAc ≤ mΩ := ℱ.le _
  have hsAg : ∀ s, MeasurableSet[mAg] {ω | tr.state k h ω = s} := fun s ↦
    ℱ.mono (stateIdx_le_agentIdx M.horizon k h) _ (hatt.exec.state_meas k hk h hh s)
  have haAg : ∀ a, MeasurableSet[mAg] {ω | tr.agentAct k h ω = a} := fun a ↦
    hatt.exec.agentAct_meas k hk h hh a
  let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
  have hH_ne : (M.horizon : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH1_ne : (M.horizon : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (M.horizon : ℝ) := by exact_mod_cast hH
    linarith
  let coeff : A → Ω → ℝ := fun u ω ↦
    lcbStepWeight πDag M.horizon h (tr.state k h ω) (tr.agentAct k h ω) u * g (tr.state k h ω) u
  let term : A → Ω → ℝ := fun u ω ↦
    {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω * coeff u ω
  let p_cond : A → Ω → ℝ := fun u ω ↦
    if tr.agentAct k h ω = πDag h (tr.state k h ω) then
      (if u = πDag h (tr.state k h ω) then 1 else 0)
    else (if u = πDag h (tr.state k h ω) then 1 - 1 / (M.horizon : ℝ) else 0) +
      (if u = lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω then
        1 / (M.horizon : ℝ) else 0)
  have heq : (fun ω ↦ lcbStepWeight πDag M.horizon h (tr.state k h ω) (tr.agentAct k h ω)
        (tr.envAct k h ω) * g (tr.state k h ω) (tr.envAct k h ω)) = ∑ u : A, term u := by
    ext ω
    simp only [term, coeff, Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (tr.envAct k h ω)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsm_coeff : ∀ u : A, StronglyMeasurable[mAg] (coeff u) := fun u ↦
    stronglyMeasurable_comp₂_of_finite hsAg haAg
      (fun s a ↦ lcbStepWeight πDag M.horizon h s a u * g s u)
  have hint_term : ∀ u : A, Integrable (term u) μ := fun u ↦ by
    let C : ℝ := ∑ s : S, ∑ a : A, |lcbStepWeight πDag M.horizon h s a u * g s u|
    refine Integrable.of_bound ((((stronglyMeasurable_const.indicator
      (hatt.exec.envAct_meas k hk h hh u)).mono hmAc).mul
      ((hsm_coeff u).mono (ℱ.le _))).aestronglyMeasurable) C (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |{ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
    have h2 : |coeff u ω| ≤ C := by
      refine (Finset.single_le_sum (f := fun a : A ↦
          |lcbStepWeight πDag M.horizon h (tr.state k h ω) a u * g (tr.state k h ω) u|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (tr.agentAct k h ω))).trans ?_
      exact Finset.single_le_sum (f := fun s : S ↦ ∑ a : A,
          |lcbStepWeight πDag M.horizon h s a u * g s u|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (tr.state k h ω))
    nlinarith [abs_nonneg (coeff u ω)]
  rw [heq]
  have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset A)) (m := mAg) (μ := μ)
    fun u _ ↦ hint_term u
  have hterm : ∀ u : A, μ[term u | mAg] =ᵐ[μ] fun ω ↦ p_cond u ω * coeff u ω := fun u ↦ by
    have hpull := condExp_fun_mul_right (m := mAg) (hsm_coeff u) (hint_term u)
      ((integrable_const (1 : ℝ)).indicator (hmAc _ (hatt.exec.envAct_meas k hk h hh u)))
    filter_upwards [hpull, hatt.envAct_condExp k hk h hh u] with ω hp hce
    rw [hp, hce]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset A))).mpr fun u _ ↦
    hterm u
  filter_upwards [hsum_ce, hall] with ω hsc hω
  rw [hsc, Finset.sum_apply, Finset.sum_congr rfl fun u _ ↦ hω u (Finset.mem_univ u)]
  by_cases hact : tr.agentAct k h ω = πDag h (tr.state k h ω)
  · simp only [p_cond, coeff, hact, ↓reduceIte, lcbStepWeight_target, one_mul]
    rw [Finset.sum_eq_single (πDag h (tr.state k h ω))]
    · simp
    · intro u _ hu; simp [hu]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hexp_ne : lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω ≠
        πDag h (tr.state k h ω) := by
      have hcard : 1 < Fintype.card A :=
        Fintype.one_lt_card_iff.mpr ⟨tr.agentAct k h ω, πDag h (tr.state k h ω), hact⟩
      let M_aux : EpisodicMDP S A :=
        ⟨M.horizon, fun _ _ _ ↦ PMF.pure (tr.state k h ω), fun h' s' a' ↦ (by
          classical
          exact if a' = πDag h' s' then 1 else 0)⟩
      have hπ_aux : IsTargetPolicy M_aux πDag := by
        rw [isTargetPolicy_iff]
        intro h' hh' s'
        have hex : ∃ b : A, b ≠ πDag h' s' := by
          by_contra hno; push Not at hno
          have hle := Fintype.card_le_one_iff.mpr fun x y ↦ (hno x).trans (hno y).symm
          omega
        obtain ⟨b, hb⟩ := hex
        have hq : detActionVal M_aux πDag h' s' b < detValue M_aux πDag h' s' := by
          rw [detActionVal_of_lt M_aux πDag hh', detValue_step M_aux πDag hh',
            expectedNextVal_def, expectedNextVal_def]
          have hr0 : M_aux.rewardMean h' s' b = 0 := by simp [M_aux, hb]
          have hr1 : M_aux.rewardMean h' s' (πDag h' s') = 1 := by simp [M_aux]
          simp only [M_aux] at hr0 hr1 ⊢
          rw [hr0, hr1]; linarith
        exact (minTargetActionVal_le M_aux πDag h' s' b).trans_lt hq
      exact lcbExploreAct_ne_target hπ_aux tr ι k hh (tr.state k h ω) ω
    simp only [p_cond, coeff, hact, ↓reduceIte]
    rw [Finset.sum_eq_single (πDag h (tr.state k h ω))]
    · simp only [↓reduceIte, hexp_ne.symm, add_zero, lcbStepWeight_ne_target_eq _ _ _ _ hact]
      have hid : (1 - 1 / (M.horizon : ℝ)) * ((M.horizon : ℝ) / ((M.horizon : ℝ) - 1)) = 1 := by
        field_simp [hH_ne, hH1_ne]
      rw [← mul_assoc, hid, one_mul]
    · intro u _ hu
      rw [lcbStepWeight_ne_target_ne _ _ _ _ hact hu]
      simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Given `ℱ (agentIdx M.horizon k h)` and `2 ≤ M.horizon`, the conditional expectation of
`lcbStepWeight` equals `1` almost surely. -/
lemma IsLCBHAttack.condExp_lcbStepWeight_eq_one [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hH : 2 ≤ M.horizon) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    μ[fun ω ↦ lcbStepWeight πDag M.horizon h (tr.state k h ω) (tr.agentAct k h ω)
        (tr.envAct k h ω) | ℱ (agentIdx M.horizon k h)] =ᵐ[μ] 1 := by
  simpa only [mul_one, Pi.one_def] using
    hatt.condExp_lcbStepWeight_mul_eq hH hk hh (fun _ _ ↦ (1 : ℝ))

omit [Fintype S] [Fintype A] [Nonempty A] in
private lemma condExp_lcbISRatio_of_le [IsProbabilityMeasure μ]
    (πDag : DetPolicy S A) (k : ℕ) {m : ℕ} (hm : M.horizon ≤ m) :
    μ[fun ω ↦ lcbISRatio tr πDag M.horizon k m ω | ℱ (stateIdx M.horizon k m)] =ᵐ[μ] 1 := by
  have heq : (fun ω ↦ lcbISRatio tr πDag M.horizon k m ω) = fun _ ↦ (1 : ℝ) := by
    ext ω; exact lcbISRatio_of_le tr πDag hm ω
  rw [heq]
  exact (condExp_const (ℱ.le _) (1 : ℝ)).eventuallyEq

/-- Given `ℱ (stateIdx M.horizon k j)` with `1 ≤ j ∨ 2 ≤ M.horizon`, the conditional expectation
of `lcbISRatio tr πDag M.horizon k j` equals `1` almost surely. -/
lemma IsLCBHAttack.condExp_lcbISRatio_eq_one [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    {k : ℕ} (hk : k < K) {j : ℕ} (hj : 1 ≤ j ∨ 2 ≤ M.horizon) :
    μ[fun ω ↦ lcbISRatio tr πDag M.horizon k j ω | ℱ (stateIdx M.horizon k j)] =ᵐ[μ] 1 := by
  by_cases hge : M.horizon ≤ j
  · exact condExp_lcbISRatio_of_le πDag k hge
  · have hH : 2 ≤ M.horizon := by omega
    suffices ∀ d m : ℕ, M.horizon - m ≤ d → m ≤ M.horizon →
        μ[fun ω ↦ lcbISRatio tr πDag M.horizon k m ω |
          ℱ (stateIdx M.horizon k m)] =ᵐ[μ] 1 from
      this (M.horizon - j) j le_rfl (by omega)
    intro d
    induction d with
    | zero => intro m _ hm; exact condExp_lcbISRatio_of_le πDag k (by omega)
    | succ d ih =>
      intro m _ hm
      by_cases hmlt : m < M.horizon
      · have ih1 := ih (m + 1) (by omega) hmlt
        let mS := ℱ (stateIdx M.horizon k m)
        let mAg := ℱ (agentIdx M.horizon k m)
        let mN := ℱ (stateIdx M.horizon k (m + 1))
        have hmAc_N : ℱ (actIdx M.horizon k m) ≤ mN := ℱ.mono
          ((actIdx_le_nextIdx M.horizon k m).trans (by rw [nextIdx_eq_stateIdx_succ]))
        have hmAg_N : mAg ≤ mN := (ℱ.mono (agentIdx_le_actIdx M.horizon k m)).trans hmAc_N
        let W : Ω → ℝ := fun ω ↦ lcbStepWeight πDag M.horizon m
          (tr.state k m ω) (tr.agentAct k m ω) (tr.envAct k m ω)
        have hW_sm : StronglyMeasurable[mN] W :=
          (stronglyMeasurable_lcbStepWeight_actIdx hatt.exec πDag hk hmlt).mono hmAc_N
        have heq_step : (fun ω ↦ lcbISRatio tr πDag M.horizon k m ω) =
            fun ω ↦ W ω * lcbISRatio tr πDag M.horizon k (m + 1) ω := by
          ext ω; exact lcbISRatio_step tr πDag hmlt ω
        have hpull : μ[fun ω ↦ lcbISRatio tr πDag M.horizon k m ω | mN] =ᵐ[μ] W := by
          rw [heq_step]
          have hint_prod :
              Integrable (fun ω ↦ W ω * lcbISRatio tr πDag M.horizon k (m + 1) ω) μ :=
            heq_step ▸ integrable_lcbISRatio hatt.exec πDag hk m
          have hp := condExp_fun_mul_left (m := mN) hW_sm hint_prod
            (integrable_lcbISRatio hatt.exec πDag hk (m + 1))
          filter_upwards [hp, ih1] with ω h1 h2
          rw [h1, h2, Pi.one_apply, mul_one]
        have hAg : μ[fun ω ↦ lcbISRatio tr πDag M.horizon k m ω | mAg] =ᵐ[μ] 1 :=
          (condExp_condExp_of_le (μ := μ) hmAg_N (ℱ.le _)).symm.trans
            ((condExp_congr_ae (μ := μ) (m := mAg) hpull).trans
              (hatt.condExp_lcbStepWeight_eq_one hH hk hmlt))
        exact (condExp_condExp_of_le (μ := μ) (ℱ.mono (stateIdx_le_agentIdx M.horizon k m))
          (ℱ.le _)).symm.trans ((condExp_congr_ae (μ := μ) (m := mS) hAg).trans
            (condExp_const (ℱ.le _) (1 : ℝ)).eventuallyEq)
      · exact condExp_lcbISRatio_of_le πDag k (by omega)

omit [Fintype A] [Nonempty A] in
private lemma condExp_lcbCumReward_mul_lcbISRatio_horizon [IsProbabilityMeasure μ]
    (πDag : DetPolicy S A) (k : ℕ) :
    μ[fun ω ↦ lcbCumReward tr M.horizon k M.horizon ω *
        lcbISRatio tr πDag M.horizon k M.horizon ω |
      ℱ (stateIdx M.horizon k M.horizon)] =ᵐ[μ]
      fun ω ↦ detValue M πDag M.horizon (tr.state k M.horizon ω) := by
  have h0 : (fun ω ↦ lcbCumReward tr M.horizon k M.horizon ω *
      lcbISRatio tr πDag M.horizon k M.horizon ω) = fun _ ↦ 0 := by
    ext ω; simp
  have h0' : (fun ω ↦ detValue M πDag M.horizon (tr.state k M.horizon ω)) = fun _ ↦ 0 := by
    ext ω; simp
  rw [h0, h0']
  exact (condExp_const (ℱ.le _) (0 : ℝ)).eventuallyEq

/-- By backward induction on `j ≤ M.horizon`, when `2 ≤ M.horizon` or `j = M.horizon`, the
importance-weighted cumulative tail return `lcbCumReward * lcbISRatio` is an unbiased
conditional estimator of `V_j^\dag(s_j^k)` given `ℱ (stateIdx M.horizon k j)`. -/
lemma IsLCBHAttack.condExp_lcbCumReward_mul_lcbISRatio [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    {k : ℕ} (hk : k < K) {j : ℕ} (hj : j ≤ M.horizon)
    (hH : 2 ≤ M.horizon ∨ j = M.horizon) :
    μ[fun ω ↦ lcbCumReward tr M.horizon k j ω * lcbISRatio tr πDag M.horizon k j ω |
      ℱ (stateIdx M.horizon k j)] =ᵐ[μ] fun ω ↦ detValue M πDag j (tr.state k j ω) := by
  suffices ∀ d m : ℕ, M.horizon - m ≤ d → m ≤ M.horizon → (2 ≤ M.horizon ∨ m = M.horizon) →
      μ[fun ω ↦ lcbCumReward tr M.horizon k m ω * lcbISRatio tr πDag M.horizon k m ω |
        ℱ (stateIdx M.horizon k m)] =ᵐ[μ] fun ω ↦ detValue M πDag m (tr.state k m ω) from
    this (M.horizon - j) j le_rfl hj hH
  intro d
  induction d with
  | zero =>
    intro m _ hm _; obtain rfl : m = M.horizon := by omega
    exact condExp_lcbCumReward_mul_lcbISRatio_horizon πDag k
  | succ d ih =>
    intro m _ hm hmH
    by_cases hmlt : m < M.horizon
    · have hH2 : 2 ≤ M.horizon := by omega
      have hH1_pos : (0 : ℝ) < (M.horizon : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (M.horizon : ℝ) := by exact_mod_cast hH2
        linarith
      have ih1 := ih (m + 1) (by omega) hmlt (Or.inl hH2)
      let mS := ℱ (stateIdx M.horizon k m)
      let mAg := ℱ (agentIdx M.horizon k m)
      let mAc := ℱ (actIdx M.horizon k m)
      let mN := ℱ (stateIdx M.horizon k (m + 1))
      have hmS_Ag : mS ≤ mAg := ℱ.mono (stateIdx_le_agentIdx M.horizon k m)
      have hmAg_Ac : mAg ≤ mAc := ℱ.mono (agentIdx_le_actIdx M.horizon k m)
      have hmAc_N : mAc ≤ mN := ℱ.mono
        ((actIdx_le_nextIdx M.horizon k m).trans (by rw [nextIdx_eq_stateIdx_succ]))
      let W : Ω → ℝ := fun ω ↦ lcbStepWeight πDag M.horizon m
        (tr.state k m ω) (tr.agentAct k m ω) (tr.envAct k m ω)
      have hW_Ac : StronglyMeasurable[mAc] W :=
        stronglyMeasurable_lcbStepWeight_actIdx hatt.exec πDag hk hmlt
      have hW_N : StronglyMeasurable[mN] W := hW_Ac.mono hmAc_N
      let t1 : Ω → ℝ := fun ω ↦
        (tr.reward k m ω * W ω) * lcbISRatio tr πDag M.horizon k (m + 1) ω
      let t2 : Ω → ℝ := fun ω ↦ W ω *
        (lcbCumReward tr M.horizon k (m + 1) ω * lcbISRatio tr πDag M.horizon k (m + 1) ω)
      have hsplit : (fun ω ↦ lcbCumReward tr M.horizon k m ω *
          lcbISRatio tr πDag M.horizon k m ω) = t1 + t2 := by
        ext ω; simp only [t1, t2, Pi.add_apply]
        rw [lcbCumReward_step tr hmlt ω, lcbISRatio_step tr πDag hmlt ω]; ring
      have hrew_N : StronglyMeasurable[mN] (tr.reward k m) := by
        have hm' := hatt.exec.reward_meas k hk m hmlt; rwa [nextIdx_eq_stateIdx_succ] at hm'
      have hint_t1 : Integrable t1 μ := by
        have hsm := ((hrew_N.mul hW_N).mono (ℱ.le _)).mul
          ((hatt.exec.stronglyMeasurable_lcbISRatio_epStartIdx πDag
            (Nat.lt_succ_self k) hk (m + 1)).mono (ℱ.le _))
        refine Integrable.of_bound hsm.aestronglyMeasurable
          (((M.horizon : ℝ) / ((M.horizon : ℝ) - 1)) * Real.exp 1) ?_
        filter_upwards [hatt.exec.reward_mem_Icc k hk m hmlt] with ω hr
        have hw0 : 0 ≤ W ω := lcbStepWeight_nonneg πDag
        have hrho0 := lcbISRatio_nonneg tr πDag M.horizon k (m + 1) ω
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr.1 hw0) hrho0)]
        have h1 : tr.reward k m ω * W ω ≤ (M.horizon : ℝ) / ((M.horizon : ℝ) - 1) := by
          simpa only [one_mul] using
            mul_le_mul hr.2 (lcbStepWeight_le_div πDag hH2) hw0 zero_le_one
        exact mul_le_mul h1 (lcbISRatio_succ_le_exp tr πDag M.horizon k m ω) hrho0
          (div_nonneg (Nat.cast_nonneg _) hH1_pos.le)
      have hint_t2 : Integrable t2 μ := by
        have hsm := (hW_N.mono (ℱ.le _)).mul
          (((hatt.exec.stronglyMeasurable_lcbCumReward_epStartIdx
            (Nat.lt_succ_self k) hk (m + 1)).mono (ℱ.le _)).mul
            ((hatt.exec.stronglyMeasurable_lcbISRatio_epStartIdx πDag
              (Nat.lt_succ_self k) hk (m + 1)).mono (ℱ.le _)))
        refine Integrable.of_bound hsm.aestronglyMeasurable
          (((M.horizon : ℝ) / ((M.horizon : ℝ) - 1)) *
            (((M.horizon - (m + 1) : ℕ) : ℝ) * Real.exp 1)) ?_
        filter_upwards [hatt.exec.lcbCumReward_mem_Icc hk (m + 1)] with ω hc
        have hw0 : 0 ≤ W ω := lcbStepWeight_nonneg πDag
        have hrho0 := lcbISRatio_nonneg tr πDag M.horizon k (m + 1) ω
        rw [Real.norm_of_nonneg (mul_nonneg hw0 (mul_nonneg hc.1 hrho0))]
        exact mul_le_mul (lcbStepWeight_le_div πDag hH2)
          (mul_le_mul hc.2 (lcbISRatio_succ_le_exp tr πDag M.horizon k m ω) hrho0
            (Nat.cast_nonneg _))
          (mul_nonneg hc.1 hrho0) (div_nonneg (Nat.cast_nonneg _) hH1_pos.le)
      have ht1_N : μ[t1 | mN] =ᵐ[μ] fun ω ↦ W ω * tr.reward k m ω := by
        have hsm_rW : StronglyMeasurable[mN] (fun ω ↦ tr.reward k m ω * W ω) := hrew_N.mul hW_N
        have hpull := condExp_fun_mul_left (m := mN) hsm_rW hint_t1
          (integrable_lcbISRatio hatt.exec πDag hk (m + 1))
        filter_upwards [hpull, hatt.condExp_lcbISRatio_eq_one hk (Or.inl (Nat.succ_pos m))]
          with ω h1 h2
        rw [h1, h2, Pi.one_apply, mul_one, mul_comm]
      have ht1_Ac : μ[t1 | mAc] =ᵐ[μ]
          fun ω ↦ W ω * M.rewardMean m (tr.state k m ω) (tr.envAct k m ω) := by
        have hint_Wr : Integrable (fun ω ↦ W ω * tr.reward k m ω) μ := by
          refine Integrable.of_bound ((hW_N.mul hrew_N).mono (ℱ.le _)).aestronglyMeasurable
            ((M.horizon : ℝ) / ((M.horizon : ℝ) - 1)) ?_
          filter_upwards [hatt.exec.reward_mem_Icc k hk m hmlt] with ω hr
          rw [Real.norm_of_nonneg (mul_nonneg (lcbStepWeight_nonneg πDag) hr.1)]
          simpa only [mul_one] using
            mul_le_mul (lcbStepWeight_le_div πDag hH2) hr.2 hr.1
              (div_nonneg (Nat.cast_nonneg _) hH1_pos.le)
        have hpull := condExp_fun_mul_left (m := mAc) hW_Ac hint_Wr
          (hatt.exec.reward_integrable hk hmlt)
        filter_upwards [condExp_condExp_of_le (μ := μ) hmAc_N (ℱ.le _) (f := t1),
          condExp_congr_ae (μ := μ) (m := mAc) ht1_N, hpull,
          hatt.exec.reward_condExp k hk m hmlt] with ω h1 h2 h3 h4
        rw [← h1, h2, h3, h4]
      have ht2_N : μ[t2 | mN] =ᵐ[μ]
          fun ω ↦ W ω * detValue M πDag (m + 1) (tr.state k (m + 1) ω) := by
        have hpull := condExp_fun_mul_left (m := mN) hW_N hint_t2
          (integrable_lcbCumReward_mul_lcbISRatio hatt.exec πDag hk (m + 1))
        filter_upwards [hpull, ih1] with ω h1 h2
        rw [h1, h2]
      have ht2_Ac : μ[t2 | mAc] =ᵐ[μ] fun ω ↦ W ω *
          expectedNextVal M (detValue M πDag (m + 1)) m (tr.state k m ω) (tr.envAct k m ω) := by
        let Vnext : Ω → ℝ := fun ω ↦ detValue M πDag (m + 1) (tr.state k (m + 1) ω)
        have hV_N : StronglyMeasurable[mN] Vnext :=
          stronglyMeasurable_comp_of_finite (fun s' ↦ by
            have hm' := hatt.exec.nextState_meas k hk m hmlt s'
            rwa [nextIdx_eq_stateIdx_succ] at hm') (fun s' ↦ detValue M πDag (m + 1) s')
        let CV : ℝ := ∑ s' : S, |detValue M πDag (m + 1) s'|
        have hV_bdd : ∀ ω, |Vnext ω| ≤ CV := fun ω ↦
          Finset.single_le_sum (f := fun s' : S ↦ |detValue M πDag (m + 1) s'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (tr.state k (m + 1) ω))
        have hV_int : Integrable Vnext μ :=
          Integrable.of_bound (hV_N.mono (ℱ.le _)).aestronglyMeasurable CV
            (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hV_bdd ω)
        have hint_WV : Integrable (fun ω ↦ W ω * Vnext ω) μ := by
          refine Integrable.of_bound ((hW_N.mul hV_N).mono (ℱ.le _)).aestronglyMeasurable
            (((M.horizon : ℝ) / ((M.horizon : ℝ) - 1)) * CV) (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lcbStepWeight_nonneg πDag)]
          exact mul_le_mul (lcbStepWeight_le_div πDag hH2) (hV_bdd ω) (abs_nonneg _)
            (div_nonneg (Nat.cast_nonneg _) hH1_pos.le)
        have hpull := condExp_fun_mul_left (m := mAc) hW_Ac hint_WV hV_int
        filter_upwards [condExp_condExp_of_le (μ := μ) hmAc_N (ℱ.le _) (f := t2),
          condExp_congr_ae (μ := μ) (m := mAc) ht2_N, hpull,
          condExp_fn_nextState hatt.exec hk hmlt (detValue M πDag (m + 1))]
          with ω h1 h2 h3 h4
        rw [← h1, h2, h3, h4]
      have hAc : μ[t1 + t2 | mAc] =ᵐ[μ] fun ω ↦
          W ω * detActionVal M πDag m (tr.state k m ω) (tr.envAct k m ω) := by
        filter_upwards [condExp_add hint_t1 hint_t2 mAc, ht1_Ac, ht2_Ac] with ω ha h1 h2
        rw [ha, Pi.add_apply, h1, h2, detActionVal_of_lt M πDag hmlt]; ring
      have hAg : μ[t1 + t2 | mAg] =ᵐ[μ] fun ω ↦ detValue M πDag m (tr.state k m ω) := by
        filter_upwards [condExp_condExp_of_le (μ := μ) hmAg_Ac (ℱ.le _) (f := t1 + t2),
          condExp_congr_ae (μ := μ) (m := mAg) hAc,
          hatt.condExp_lcbStepWeight_mul_eq hH2 hk hmlt (fun s a ↦ detActionVal M πDag m s a)]
          with ω h1 h2 h3
        rw [← h1, h2, h3, detActionVal_self]
      have hV_S : StronglyMeasurable[mS] (fun ω ↦ detValue M πDag m (tr.state k m ω)) :=
        stronglyMeasurable_comp_of_finite (hatt.exec.state_meas k hk m hmlt)
          (fun s ↦ detValue M πDag m s)
      have hV_int : Integrable (fun ω ↦ detValue M πDag m (tr.state k m ω)) μ :=
        Integrable.of_bound (hV_S.mono (ℱ.le _)).aestronglyMeasurable
          (∑ s : S, |detValue M πDag m s|) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact Finset.single_le_sum (f := fun s : S ↦ |detValue M πDag m s|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (tr.state k m ω)))
      have hceV := condExp_of_stronglyMeasurable (ℱ.le _) hV_S hV_int
      rw [hsplit]
      filter_upwards [condExp_condExp_of_le (μ := μ) hmS_Ag (ℱ.le _) (f := t1 + t2),
        condExp_congr_ae (μ := μ) (m := mS) hAg] with ω h1 h2
      rw [← h1, h2, hceV]
    · obtain rfl : m = M.horizon := by omega
      exact condExp_lcbCumReward_mul_lcbISRatio_horizon πDag k

/-- Conditional unbiasedness of the single-episode importance-sampled return `lcbSampleReturn`
given `ℱ (actIdx M.horizon k h)`. -/
theorem IsLCBHAttack.condExp_lcbSampleReturn [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    μ[fun ω ↦ lcbSampleReturn tr πDag M.horizon k h ω | ℱ (actIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ detActionVal M πDag h (tr.state k h ω) (tr.envAct k h ω) := by
  let mAc := ℱ (actIdx M.horizon k h)
  have hmAc_N : mAc ≤ ℱ (stateIdx M.horizon k (h + 1)) :=
    ℱ.mono ((actIdx_le_nextIdx M.horizon k h).trans (by rw [nextIdx_eq_stateIdx_succ]))
  have htail_Ac : μ[fun ω ↦ lcbCumReward tr M.horizon k (h + 1) ω *
        lcbISRatio tr πDag M.horizon k (h + 1) ω | mAc] =ᵐ[μ]
      fun ω ↦ expectedNextVal M (detValue M πDag (h + 1)) h
        (tr.state k h ω) (tr.envAct k h ω) :=
    (condExp_condExp_of_le (μ := μ) hmAc_N (ℱ.le _)).symm.trans
      ((condExp_congr_ae (μ := μ) (m := mAc)
        (hatt.condExp_lcbCumReward_mul_lcbISRatio hk hh (by omega))).trans
        (condExp_fn_nextState hatt.exec hk hh (detValue M πDag (h + 1))))
  have heq : (fun ω ↦ lcbSampleReturn tr πDag M.horizon k h ω) =
      tr.reward k h + fun ω ↦ lcbCumReward tr M.horizon k (h + 1) ω *
        lcbISRatio tr πDag M.horizon k (h + 1) ω := by
    ext ω; exact lcbSampleReturn_def tr πDag M.horizon k h ω
  rw [heq]
  have hadd := condExp_add (hatt.exec.reward_integrable hk hh)
    (integrable_lcbCumReward_mul_lcbISRatio hatt.exec πDag hk (h + 1)) mAc
  filter_upwards [hadd, hatt.exec.reward_condExp k hk h hh, htail_Ac] with ω ha hr ht
  rw [ha, Pi.add_apply, hr, ht, detActionVal_of_lt M πDag hh]

end ISUnbiased

/-! ### Simultaneous Confidence Bound Event and Lemma 2 -/

section ConfidenceBound

/-- Simultaneous Hoeffding confidence event (`lem:LCBHCB`): for every episode `k ≤ K`,
step `h < M.horizon`, state `s`, and action `a` with positive visit count `N_h^k(s, a) > 0`,
`|\hat{Q}_{h,k}^\dag(s, a) - Q_h^\dag(s, a)| \le B_h(N_h^k(s, a))`. -/
def lcbConcentrationEvent {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (p : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
    0 < lcbVisitCount tr k h s a ω →
      |lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a| ≤
        lcbRadius M.horizon h
          (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
          (lcbVisitCount tr k h s a ω)}

lemma lcbConcentrationEvent_def {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (p : ℝ) (K : ℕ) :
    lcbConcentrationEvent M tr πDag p K =
      {ω | ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
        0 < lcbVisitCount tr k h s a ω →
          |lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a| ≤
            lcbRadius M.horizon h
              (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
              (lcbVisitCount tr k h s a ω)} := by rfl

@[simp]
lemma mem_lcbConcentrationEvent_iff {Ω S A : Type*} [Fintype S] [Fintype A]
    {M : EpisodicMDP S A} {tr : EpisodicRollout Ω S A} {πDag : DetPolicy S A}
    {p : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ lcbConcentrationEvent M tr πDag p K ↔
      ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
        0 < lcbVisitCount tr k h s a ω →
          |lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a| ≤
            lcbRadius M.horizon h
              (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
              (lcbVisitCount tr k h s a ω) := by rfl

/-- When `lcbVisitCount tr k h s a ω = 0`, `lcbQHat` is `0` and the confidence bound holds with
`lcbRadius M.horizon h ι 0 = M.horizon`. -/
lemma lcbQHat_sub_detActionVal_abs_le_of_zero {Ω S A : Type*} [Fintype S]
    {M : EpisodicMDP S A} (hM : IsBoundedReward M) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (ι : ℝ) {k h : ℕ} {s : S} {a : A} {ω : Ω}
    (h0 : lcbVisitCount tr k h s a ω = 0) :
    |lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a| ≤
      lcbRadius M.horizon h ι (lcbVisitCount tr k h s a ω) := by
  classical
  have hQ : lcbQHat tr πDag M.horizon k h s a ω = 0 := by rw [lcbQHat_def, h0]; simp
  have hmem := detActionVal_mem_Icc_of_isBoundedReward hM πDag h s a
  have hle : ((M.horizon - h : ℕ) : ℝ) ≤ (M.horizon : ℝ) := by
    exact_mod_cast Nat.sub_le M.horizon h
  rw [hQ, h0, lcbRadius_zero, zero_sub, abs_neg, abs_of_nonneg hmem.1]
  exact hmem.2.trans hle

/-- On `lcbConcentrationEvent`, the confidence bound holds unconditionally for all `k ≤ K`,
`h < M.horizon`, `s : S`, and `a : A`, including unvisited pairs (`N = 0`). -/
lemma mem_lcbConcentrationEvent_abs_le {Ω S A : Type*} [Fintype S] [Fintype A]
    {M : EpisodicMDP S A} (hM : IsBoundedReward M) {tr : EpisodicRollout Ω S A}
    {πDag : DetPolicy S A} {p : ℝ} {K : ℕ} {ω : Ω}
    (hω : ω ∈ lcbConcentrationEvent M tr πDag p K)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) :
    |lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a| ≤
      lcbRadius M.horizon h
        (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
        (lcbVisitCount tr k h s a ω) := by
  rcases Nat.eq_zero_or_pos (lcbVisitCount tr k h s a ω) with h0 | hpos
  · exact lcbQHat_sub_detActionVal_abs_le_of_zero hM tr πDag _ h0
  · exact mem_lcbConcentrationEvent_iff.mp hω k hk h hh s a hpos

private lemma lcbVisitCount_le_self {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (k h : ℕ) (s : S) (a : A) (ω : Ω) : lcbVisitCount tr k h s a ω ≤ k := by
  classical
  rw [lcbVisitCount_def]
  calc ∑ k' ∈ Finset.range k,
        (if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then (1 : ℕ) else 0)
      ≤ ∑ _ ∈ Finset.range k, (1 : ℕ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = k := by simp

/-- The simultaneous confidence event `lcbConcentrationEvent` is measurable. -/
lemma IsPoisonedExecution.measurableSet_lcbConcentrationEvent {Ω S A : Type*} [Fintype S]
    [Fintype A] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A) (p : ℝ) :
    MeasurableSet (lcbConcentrationEvent M tr πDag p K) := by
  let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
  have heq : lcbConcentrationEvent M tr πDag p K =
      ⋂ k ∈ Finset.range (K + 1), ⋂ h ∈ Finset.range M.horizon, ⋂ s : S, ⋂ a : A,
        ⋃ t ∈ Finset.range (K + 1),
          {ω | lcbVisitCount tr k h s a ω = t} ∩
            (if t = 0 then Set.univ
            else {ω | |lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a| ≤
              lcbRadius M.horizon h ι t}) := by
    ext ω
    simp only [mem_lcbConcentrationEvent_iff, Set.mem_iInter, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω k hk h hh s a
      refine ⟨lcbVisitCount tr k h s a ω, (lcbVisitCount_le_self tr k h s a ω).trans hk, rfl, ?_⟩
      split_ifs with h0
      · exact Set.mem_univ _
      · exact hω k hk h hh s a (Nat.pos_of_ne_zero h0)
    · intro hω k hk h hh s a hpos
      obtain ⟨t, _, ht, hmem⟩ := hω k hk h hh s a
      subst ht
      simpa [Nat.pos_iff_ne_zero.mp hpos] using hmem
  rw [heq]
  refine MeasurableSet.biInter (Finset.range (K + 1)).countable_toSet fun k hk ↦
    MeasurableSet.biInter (Finset.range M.horizon).countable_toSet fun h hh ↦
      MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun a ↦
        MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet fun t _ ↦ ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hh' : h < M.horizon := Finset.mem_range.mp hh
  have hN := ℱ.le (epStartIdx M.horizon k) _
    (hM.measurableSet_lcbVisitCount_eq hk' hh' s a t)
  have hQ := (hM.stronglyMeasurable_lcbQHat πDag hk' hh' s a).mono (ℱ.le _)
  refine hN.inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_le ((hQ.sub stronglyMeasurable_const).norm.measurable) measurable_const

private lemma lcbVisitCount_mono {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : ℕ) (s : S) (a : A) (ω : Ω) :
    lcbVisitCount tr k₁ h s a ω ≤ lcbVisitCount tr k₂ h s a ω := by
  classical
  rw [lcbVisitCount_def, lcbVisitCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)

private lemma activePrefix_sum_eq_min {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (h : ℕ) (s : S) (a : A) (t m : ℕ) (ω : Ω) :
    (∑ k' ∈ Finset.range m,
      by classical exact if tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧
        lcbVisitCount tr k' h s a ω < t then (1 : ℝ) else 0) =
      ((min (lcbVisitCount tr m h s a ω) t : ℕ) : ℝ) := by
  classical
  induction m with
  | zero => simp
  | succ k' ih =>
    rw [Finset.sum_range_succ, ih, lcbVisitCount_succ]
    by_cases h1 : tr.state k' h ω = s <;> by_cases h2 : tr.envAct k' h ω = a
    · by_cases hlt : lcbVisitCount tr k' h s a ω < t
      · simp [h1, h2, hlt, Nat.min_eq_left hlt.le]
      · have hge : t ≤ lcbVisitCount tr k' h s a ω := not_lt.mp hlt
        simp [h1, h2, hlt, Nat.min_eq_right hge, Nat.min_eq_right (Nat.le_succ_of_le hge)]
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

private lemma activePrefix_sum_eq_of_lcbVisitCount_eq {Ω S A : Type*}
    (tr : EpisodicRollout Ω S A) (h : ℕ) (s : S) (a : A) {k K t : ℕ} (hk : k ≤ K)
    (ω : Ω) (ht : lcbVisitCount tr k h s a ω = t) (f : ℕ → ℝ) :
    (∑ k' ∈ Finset.range K,
      by classical exact if tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧
        lcbVisitCount tr k' h s a ω < t then f k' else 0) =
      ∑ k' ∈ Finset.range k,
        by classical exact if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then f k' else 0 := by
  classical
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have htail : (∑ k' ∈ Finset.Ico k K,
      if tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧
        lcbVisitCount tr k' h s a ω < t then f k' else 0) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    have hge : t ≤ lcbVisitCount tr k' h s a ω :=
      ht ▸ lcbVisitCount_mono tr (Finset.mem_Ico.mp hk').1 h s a ω
    simp [not_lt.mpr hge]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  by_cases h1 : tr.state k' h ω = s <;> by_cases h2 : tr.envAct k' h ω = a
  · have hlt : lcbVisitCount tr k' h s a ω < t := by
      have hmono := lcbVisitCount_mono tr (Finset.mem_range.mp hk') h s a ω
      rw [lcbVisitCount_succ, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨h1, h2⟩ hnot), ht]
        at hmono
      omega
    simp [h1, h2, hlt]
  · simp [h1, h2]
  · simp [h1]
  · simp [h1]

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
  {tr : EpisodicRollout Ω S A}

private lemma measureReal_lcb_quad_tail [IsProbabilityMeasure μ]
    (hM_bdd : IsBoundedReward M) {πDag : DetPolicy S A} {p : ℝ}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (ι : ℝ) (hι : 0 ≤ ι)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) {t : ℕ} (ht : 1 ≤ t) :
    let Z : ℕ → Ω → ℝ := fun k' ω ↦ by
      classical
      exact if tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧
        lcbVisitCount tr k' h s a ω < t then 1 else 0
    let D : ℕ → Ω → ℝ := fun k' ω ↦
      Z k' ω * (lcbSampleReturn tr πDag M.horizon k' h ω - detActionVal M πDag h s a)
    μ.real {ω | (t : ℝ) * lcbRadius M.horizon h ι t ≤ |∑ k' ∈ Finset.range K, D k' ω|} ≤
      2 * Real.exp (-4 * ι) := by
  classical
  intro Z D
  let W : ℝ := Real.exp 1 * ((M.horizon - 1 - h : ℕ) : ℝ) + 1
  let ℱ' : Filtration ℕ mΩ := epFiltration ℱ M.horizon
  let 𝒢 : ℕ → MeasurableSpace Ω := fun k' ↦ ℱ (actIdx M.horizon k' h)
  let Q : ℝ := detActionVal M πDag h s a
  let w : ℕ → Ω → ℝ := fun k' ω ↦ Z k' ω * W
  let a_bd : ℕ → Ω → ℝ := fun k' ω ↦ -(Z k' ω * Q)
  let b_bd : ℕ → Ω → ℝ := fun k' ω ↦ Z k' ω * (W - Q)
  have hFG : ∀ k', ℱ' k' ≤ 𝒢 k' := fun k' ↦ by
    dsimp only [ℱ', 𝒢]; rw [epFiltration_apply]
    exact ℱ.mono (epStartIdx_le_actIdx M.horizon k' h)
  have hGF : ∀ k', 𝒢 k' ≤ ℱ' (k' + 1) := fun k' ↦ by
    dsimp only [ℱ', 𝒢]; rw [epFiltration_apply]
    exact ℱ.mono ((actIdx_le_nextIdx M.horizon k' h).trans
      (nextIdx_le_epStartIdx_succ M.horizon k' hh))
  have hZ_meas : ∀ k' < K, StronglyMeasurable[𝒢 k'] (Z k') := fun k' hk' ↦ by
    have hs : MeasurableSet[𝒢 k'] {ω | tr.state k' h ω = s} :=
      ℱ.mono ((stateIdx_le_agentIdx M.horizon k' h).trans
        (agentIdx_le_actIdx M.horizon k' h)) _ (hatt.exec.state_meas k' hk' h hh s)
    have hN : MeasurableSet[𝒢 k'] {ω | lcbVisitCount tr k' h s a ω < t} := by
      rw [show {ω | lcbVisitCount tr k' h s a ω < t} =
          ⋃ m ∈ Finset.range t, {ω | lcbVisitCount tr k' h s a ω = m} by ext ω; simp]
      refine MeasurableSet.biUnion (Finset.range t).countable_toSet fun m _ ↦ ?_
      have hm := hatt.exec.measurableSet_lcbVisitCount_eq hk'.le hh s a m
      rw [← epFiltration_apply ℱ M.horizon k'] at hm
      exact hFG k' _ hm
    have hE := (hs.inter (hatt.exec.envAct_meas k' hk' h hh a)).inter hN
    have heqZ : Z k' = ({ω | tr.state k' h ω = s} ∩ {ω | tr.envAct k' h ω = a} ∩
        {ω | lcbVisitCount tr k' h s a ω < t}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [Z, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases h1 : tr.state k' h ω = s <;> by_cases h2 : tr.envAct k' h ω = a <;>
        by_cases h3 : lcbVisitCount tr k' h s a ω < t <;> simp [h1, h2, h3]
    rw [heqZ]
    exact stronglyMeasurable_const.indicator hE
  have hW_pos : 0 < W := by
    have hexp : 0 ≤ Real.exp 1 * ((M.horizon - 1 - h : ℕ) : ℝ) :=
      mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)
    linarith
  have hD_meas : ∀ k' < K, StronglyMeasurable[ℱ' (k' + 1)] (D k') := fun k' hk' ↦ by
    have hsm_ret : StronglyMeasurable[ℱ' (k' + 1)]
        (fun ω ↦ lcbSampleReturn tr πDag M.horizon k' h ω) := by
      have hm := hatt.exec.stronglyMeasurable_lcbSampleReturn_epStartIdx πDag
        (Nat.lt_succ_self k') hk' hh
      rwa [← epFiltration_apply ℱ M.horizon (k' + 1)] at hm
    exact ((hZ_meas k' hk').mono (hGF k')).mul (hsm_ret.sub stronglyMeasurable_const)
  have hQ_mem := detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h s a
  have hQW : Q ≤ W := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcast : ((M.horizon - h : ℕ) : ℝ) = ((M.horizon - 1 - h : ℕ) : ℝ) + 1 := by
      rw [show M.horizon - h = (M.horizon - 1 - h) + 1 by omega, Nat.cast_add, Nat.cast_one]
    have h1 : ((M.horizon - 1 - h : ℕ) : ℝ) ≤ Real.exp 1 * ((M.horizon - 1 - h : ℕ) : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (Nat.cast_nonneg _)
    linarith [hQ_mem.2]
  have hD_Icc : ∀ k' < K, ∀ᵐ ω ∂μ, D k' ω ∈ Set.Icc (a_bd k' ω) (b_bd k' ω) := fun k' hk' ↦ by
    filter_upwards [hatt.exec.lcbSampleReturn_mem_Icc πDag hk' hh] with ω hY
    dsimp only [D, Z, a_bd, b_bd, Q]
    split_ifs
    · refine ⟨by linarith [hY.1], by linarith [hY.2]⟩
    · simp
  have hD_int : ∀ k' < K, Integrable (D k') μ := fun k' hk' ↦ by
    refine Integrable.of_bound ((hD_meas k' hk').mono (ℱ'.le _)).aestronglyMeasurable W ?_
    filter_upwards [hD_Icc k' hk'] with ω hIcc
    dsimp only [a_bd, b_bd, Z] at hIcc
    have hQ0 : 0 ≤ Q := hQ_mem.1
    rw [Real.norm_eq_abs, abs_le]
    split_ifs at hIcc
    · simp only [one_mul] at hIcc
      exact ⟨by linarith [hIcc.1, hQW], by linarith [hIcc.2, hQ0]⟩
    · simp only [zero_mul, neg_zero] at hIcc
      exact ⟨by linarith [hIcc.1, hW_pos], by linarith [hIcc.2, hW_pos]⟩
  have hD_mean : ∀ k' < K, μ[D k' | 𝒢 k'] =ᵐ[μ] 0 := fun k' hk' ↦ by
    have hsub_int : Integrable (fun ω ↦ lcbSampleReturn tr πDag M.horizon k' h ω - Q) μ :=
      (integrable_lcbSampleReturn hatt.exec πDag hk' hh).sub (integrable_const Q)
    have hpull := condExp_fun_mul_left (m := 𝒢 k') (hZ_meas k' hk') (hD_int k' hk') hsub_int
    have hce_sub : μ[fun ω ↦ lcbSampleReturn tr πDag M.horizon k' h ω - Q | 𝒢 k'] =ᵐ[μ]
        μ[fun ω ↦ lcbSampleReturn tr πDag M.horizon k' h ω | 𝒢 k'] - μ[fun _ : Ω ↦ Q | 𝒢 k'] :=
      condExp_sub (integrable_lcbSampleReturn hatt.exec πDag hk' hh) (integrable_const Q) (𝒢 k')
    have hce_c : μ[fun _ : Ω ↦ Q | 𝒢 k'] = fun _ ↦ Q := condExp_const (ℱ.le _) Q
    filter_upwards [hpull, hce_sub, hatt.condExp_lcbSampleReturn hk' hh] with ω hp hs hY
    rw [hp, hs, Pi.sub_apply, hce_c, hY, Pi.zero_apply]
    by_cases hZ : tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧
        lcbVisitCount tr k' h s a ω < t
    · simp [hZ.1, hZ.2.1, Q]
    · simp [Z, hZ]
  let V : ℝ := (t : ℝ) * W ^ 2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hV_pos : 0 < V := mul_pos ht_pos (sq_pos_of_pos hW_pos)
  have hsumV : ∀ᵐ ω ∂μ, ∑ k' ∈ Finset.range K, w k' ω ^ 2 ≤ V := ae_of_all _ fun ω ↦ by
    have hsq : ∀ k', w k' ω ^ 2 = Z k' ω * W ^ 2 := fun k' ↦ by
      dsimp only [w, Z]; split_ifs <;> ring
    simp_rw [hsq, ← Finset.sum_mul]
    have hsumZ : ∑ k' ∈ Finset.range K, Z k' ω ≤ (t : ℝ) := by
      dsimp only [Z]; rw [activePrefix_sum_eq_min]; exact_mod_cast Nat.min_le_right _ t
    exact mul_le_mul_of_nonneg_right hsumZ (sq_nonneg W)
  let η : ℝ := (t : ℝ) * lcbRadius M.horizon h ι t
  have hη_nn : 0 ≤ η := by
    dsimp only [η]; rw [lcbRadius_of_pos M.horizon h ι ht]
    exact mul_nonneg ht_pos.le (mul_nonneg hW_pos.le (Real.sqrt_nonneg _))
  have htail := measureReal_abs_sum_range_ge_le_of_predictable_Icc hFG hGF
    (fun k' hk' ↦ (hZ_meas k' hk').mul_const W)
    (fun k' _ ↦ ae_of_all _ fun ω ↦ mul_nonneg (by dsimp only [Z]; split_ifs <;> norm_num)
      hW_pos.le)
    (fun k' hk' ↦ ((hZ_meas k' hk').mul_const Q).neg)
    (fun k' hk' ↦ (hZ_meas k' hk').mul_const (W - Q))
    hD_meas hD_int hD_mean hD_Icc
    (fun k' _ ↦ ae_of_all _ fun ω ↦ by simp only [Pi.neg_apply]; linarith)
    hV_pos hsumV hη_nn
  refine htail.trans_eq ?_
  have hrad : η = (t : ℝ) * W * Real.sqrt (2 * ι / (t : ℝ)) := by
    dsimp only [η, W]; rw [lcbRadius_of_pos M.horizon h ι ht]; ring
  have hexp_eq : -2 * η ^ 2 / V = -4 * ι := by
    rw [hrad, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hι) ht_pos.le)]
    dsimp only [V]
    field_simp [ht_pos.ne', hW_pos.ne']; ring
  rw [hexp_eq]

/-- **Lemma 2 (`lem:LCBHCB`, RL_action_attack_final.tex:366-374, 610-634)**:
under the LCB-H attack with `p ∈ (0, 1)`, the failure probability of the simultaneous confidence
event `lcbConcentrationEvent M tr πDag p K` is at most `p`. -/
theorem IsLCBHAttack.measureReal_compl_lcbConcentrationEvent_le [IsProbabilityMeasure μ]
    [Nonempty S] (hM_bdd : IsBoundedReward M) (hH : 0 < M.horizon) (hK : 0 < K)
    {πDag : DetPolicy S A} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) :
    μ.real (lcbConcentrationEvent M tr πDag p K)ᶜ ≤ p := by
  classical
  let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
  let N : ℝ := (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ)
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hKH_pos : (0 : ℝ) < ((K * M.horizon : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hK hH)
  have hN_ge : 1 ≤ N := by
    have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
    have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    have hKH1 : (1 : ℝ) ≤ ((K * M.horizon : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
    dsimp only [N]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS1 hA1) hKH1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge
  have harg_gt : 1 < 2 * N / p := by rw [one_lt_div hp.1]; linarith [hp.2]
  have hι_eq : ι = Real.log (2 * N / p) := by
    dsimp only [ι, N]; rw [lcbIota_def]; congr 1; ring
  have hι_pos : 0 < ι := hι_eq ▸ Real.log_pos harg_gt
  let bad : ℕ → S → A → ℕ → Set Ω := fun h s a t ↦
    {ω | (t : ℝ) * lcbRadius M.horizon h ι t ≤
      |∑ k' ∈ Finset.range K,
        (if tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧ lcbVisitCount tr k' h s a ω < t
         then 1 else (0 : ℝ)) *
        (lcbSampleReturn tr πDag M.horizon k' h ω - detActionVal M πDag h s a)|}
  have hsub : (lcbConcentrationEvent M tr πDag p K)ᶜ ⊆
      ⋃ h ∈ Finset.range M.horizon, ⋃ s : S, ⋃ a : A, ⋃ t ∈ Finset.Icc 1 K, bad h s a t := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_lcbConcentrationEvent_iff, not_forall, not_le] at hω
    rcases hω with ⟨k, hk, h, hh, s, a, hpos, hgt⟩
    let t := lcbVisitCount tr k h s a ω
    have ht1 : 1 ≤ t := hpos
    have htK : t ≤ K := (lcbVisitCount_le_self tr k h s a ω).trans hk
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hdiff_eq : (t : ℝ) * (lcbQHat tr πDag M.horizon k h s a ω - detActionVal M πDag h s a) =
        ∑ k' ∈ Finset.range K,
          (if tr.state k' h ω = s ∧ tr.envAct k' h ω = a ∧ lcbVisitCount tr k' h s a ω < t
           then 1 else (0 : ℝ)) *
          (lcbSampleReturn tr πDag M.horizon k' h ω - detActionVal M πDag h s a) := by
      have hQ : lcbQHat tr πDag M.horizon k h s a ω =
          (∑ k' ∈ Finset.range k,
            if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then
              lcbSampleReturn tr πDag M.horizon k' h ω
            else 0) / (t : ℝ) := by
        rw [lcbQHat_def]; simp [t, Nat.pos_iff_ne_zero.mp ht1]
      have ht_real : (t : ℝ) = ∑ k' ∈ Finset.range k,
          if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then (1 : ℝ) else 0 := by
        have ht_nat : t = ∑ k' ∈ Finset.range k,
            if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then 1 else 0 := by
          dsimp only [t]; rw [lcbVisitCount_def]
        rw [ht_nat, Nat.cast_sum]
        exact Finset.sum_congr rfl fun k' _ ↦ by split_ifs <;> simp
      have hN_sum : (t : ℝ) * detActionVal M πDag h s a =
          ∑ k' ∈ Finset.range k,
            if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then
              detActionVal M πDag h s a
            else 0 := by
        rw [ht_real, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k' _ ↦ by split_ifs <;> simp
      have hsub_sum : (t : ℝ) * (lcbQHat tr πDag M.horizon k h s a ω -
          detActionVal M πDag h s a) =
          ∑ k' ∈ Finset.range k,
            if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then
              lcbSampleReturn tr πDag M.horizon k' h ω - detActionVal M πDag h s a
            else 0 := by
        rw [mul_sub, hQ, mul_div_cancel₀ _ ht_pos.ne', hN_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k' _ ↦ by split_ifs <;> simp
      rw [hsub_sum]
      symm
      simpa only [ite_mul, one_mul, zero_mul] using
        activePrefix_sum_eq_of_lcbVisitCount_eq tr h s a hk ω rfl
          (fun k' ↦ lcbSampleReturn tr πDag M.horizon k' h ω - detActionVal M πDag h s a)
    have hbad : ω ∈ bad h s a t := by
      dsimp only [bad]
      rw [Set.mem_ofPred_eq, ← hdiff_eq, abs_mul, abs_of_pos ht_pos]
      exact (mul_lt_mul_of_pos_left hgt ht_pos).le
    simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_Icc]
    exact ⟨h, hh, s, a, t, ⟨ht1, htK⟩, hbad⟩
  have hterm : ∀ h ∈ Finset.range M.horizon, ∀ s : S, ∀ a : A, ∀ t ∈ Finset.Icc 1 K,
      μ.real (bad h s a t) ≤ p / N := fun h hh s a t ht ↦ by
    have h1 := measureReal_lcb_quad_tail hM_bdd hatt ι hι_pos.le
      (Finset.mem_range.mp hh) s a (Finset.mem_Icc.mp ht).1
    have h2 : 2 * Real.exp (-4 * ι) ≤ 2 * Real.exp (-ι) := by gcongr; linarith
    have h3 : 2 * Real.exp (-ι) = p / N := by
      rw [hι_eq, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one harg_gt)]
      field_simp [hp.1.ne', hN_pos.ne']
    exact h1.trans (h2.trans_eq h3)
  have hunion : μ.real (⋃ h ∈ Finset.range M.horizon, ⋃ s : S, ⋃ a : A,
        ⋃ t ∈ Finset.Icc 1 K, bad h s a t) ≤
      ∑ h ∈ Finset.range M.horizon, ∑ s : S, ∑ a : A, ∑ t ∈ Finset.Icc 1 K,
        μ.real (bad h s a t) := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    exact measureReal_biUnion_finset_le _ _
  calc μ.real (lcbConcentrationEvent M tr πDag p K)ᶜ
      ≤ μ.real (⋃ h ∈ Finset.range M.horizon, ⋃ s : S, ⋃ a : A,
          ⋃ t ∈ Finset.Icc 1 K, bad h s a t) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ h ∈ Finset.range M.horizon, ∑ s : S, ∑ a : A, ∑ t ∈ Finset.Icc 1 K,
          μ.real (bad h s a t) := hunion
    _ ≤ ∑ _ ∈ Finset.range M.horizon, ∑ _ : S, ∑ _ : A, ∑ _ ∈ Finset.Icc 1 K, (p / N) := by
        gcongr with h hh s _ a _ t ht; exact hterm h hh s a t ht
    _ = p := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
        dsimp only [N]; rw [Nat.cast_mul]; field_simp [hS_pos.ne', hA_pos.ne', hKH_pos.ne']

/-- Equivalent high-probability formulation of `measureReal_compl_lcbConcentrationEvent_le`:
`1 - p ≤ μ.real (lcbConcentrationEvent M tr πDag p K)`. -/
theorem IsLCBHAttack.measureReal_lcbConcentrationEvent_ge [IsProbabilityMeasure μ]
    [Nonempty S] (hM_bdd : IsBoundedReward M) (hH : 0 < M.horizon) (hK : 0 < K)
    {πDag : DetPolicy S A} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) :
    1 - p ≤ μ.real (lcbConcentrationEvent M tr πDag p K) := by
  have hcomp := hatt.measureReal_compl_lcbConcentrationEvent_le hM_bdd hH hK hp
  have huniv : Set.univ ⊆ lcbConcentrationEvent M tr πDag p K ∪
      (lcbConcentrationEvent M tr πDag p K)ᶜ := fun ω _ ↦ by
    by_cases hω : ω ∈ lcbConcentrationEvent M tr πDag p K
    · exact Or.inl hω
    · exact Or.inr hω
  have h1 : (1 : ℝ) ≤ μ.real (lcbConcentrationEvent M tr πDag p K) +
      μ.real (lcbConcentrationEvent M tr πDag p K)ᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (lcbConcentrationEvent M tr πDag p K ∪
            (lcbConcentrationEvent M tr πDag p K)ᶜ) := measureReal_mono huniv (measure_ne_top μ _)
      _ ≤ μ.real (lcbConcentrationEvent M tr πDag p K) +
            μ.real (lcbConcentrationEvent M tr πDag p K)ᶜ := measureReal_union_le _ _
  linarith

end ConfidenceBound

end Papers.arxiv_2110_04471
