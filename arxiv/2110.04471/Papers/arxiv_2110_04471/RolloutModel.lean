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

public import Papers.arxiv_2110_04471.RolloutMeas

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Rollout Laws and Performance-Difference Advantage Telescoping

Develops the effective-MDP one-step conditional expectation laws and episode performance-difference
advantage telescoping under both the white-box $\alpha$-portion attack and the black-box LCB-H
attack for Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks
Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.IsAlphaPortionAttack.reward_condExp_eff`,
  `Papers.arxiv_2110_04471.IsAlphaPortionAttack.nextState_condExp_eff`:
  effective one-step conditional reward and transition laws under the white-box $\alpha$-portion
  attack.
- `Papers.arxiv_2110_04471.IsLCBHAttack.reward_condExp_eff`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.nextState_condExp_eff`:
  effective one-step conditional reward and transition laws under the black-box LCB-H attack.
- `Papers.arxiv_2110_04471.IsAlphaPortionAttack.condExp_advantageSum_eq_sub`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.condExp_advantageSum_eq_sub`:
  episode performance-difference advantage telescoping identities.

## Source correspondence

- `RL_action_attack_final.tex:170-198, 316-330, 562-575, 637-653`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

section EffectiveStepLaw

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
  {tr : EpisodicRollout Ω S A}

omit [Nonempty A] in
private lemma condExp_step_of_portionAttack [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    (alt : ℕ → S → Ω → A) (α : ℝ) (hα : α ∈ Set.Icc 0 1)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon)
    (halt_meas : ∀ s u, MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | alt h s ω = u})
    (henv_condExp : ∀ u : A,
      μ[{ω | tr.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) |
          ℱ (agentIdx M.horizon k h)] =ᵐ[μ]
        fun ω ↦ by
          classical
          let s := tr.state k h ω
          exact if tr.agentAct k h ω = πDag h s then
            (if u = πDag h s then 1 else 0)
          else
            (if u = πDag h s then 1 - α else 0) + (if u = alt h s ω then α else 0)) :
    (μ[tr.reward k h | ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
      (portionAttackMDP M πDag (fun h' s' ↦ alt h' s' ω) α).rewardMean h
        (tr.state k h ω) (tr.agentAct k h ω)) ∧
    (∀ s' : S,
      μ[{ω | tr.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
        ((portionAttackMDP M πDag (fun h' s' ↦ alt h' s' ω) α).transition h
          (tr.state k h ω) (tr.agentAct k h ω) s').toReal) := by
  classical
  let m1 := ℱ (agentIdx M.horizon k h)
  let m2 := ℱ (actIdx M.horizon k h)
  have hm12 : m1 ≤ m2 := ℱ.mono (agentIdx_le_actIdx M.horizon k h)
  have hm2 : m2 ≤ mΩ := ℱ.le _
  have hm_ep1 : ℱ (epStartIdx M.horizon k) ≤ m1 := ℱ.mono (epStartIdx_le_agentIdx M.horizon k h)
  have hs1 : ∀ s, MeasurableSet[m1] {ω | tr.state k h ω = s} :=
    fun s ↦ ℱ.mono (stateIdx_le_agentIdx M.horizon k h) _ (hM.state_meas k hk h hh s)
  have hã2 : ∀ u, MeasurableSet[m2] {ω | tr.envAct k h ω = u} :=
    fun u ↦ hM.envAct_meas k hk h hh u
  have hs2 : ∀ s, MeasurableSet[m2] {ω | tr.state k h ω = s} :=
    fun s ↦ hm12 _ (hs1 s)
  have hsum_ind : ∀ (f : S → A → ℝ) (ω : Ω),
      f (tr.state k h ω) (tr.envAct k h ω) =
        ∑ u : A, {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω *
          f (tr.state k h ω) u := by
    intro f ω
    rw [Finset.sum_eq_single (tr.envAct k h ω)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hcond_fn : ∀ (f : S → A → ℝ),
      μ[fun ω ↦ f (tr.state k h ω) (tr.envAct k h ω) | m1] =ᵐ[μ] fun ω ↦
        if tr.agentAct k h ω = πDag h (tr.state k h ω) then
          f (tr.state k h ω) (πDag h (tr.state k h ω))
        else
          (1 - α) * f (tr.state k h ω) (πDag h (tr.state k h ω)) +
            α * f (tr.state k h ω) (alt h (tr.state k h ω) ω) := by
    intro f
    have hsm_f : ∀ u : A, StronglyMeasurable[m1] (fun ω ↦ f (tr.state k h ω) u) :=
      fun u ↦ stronglyMeasurable_comp_of_finite hs1 (fun s ↦ f s u)
    have hbdd_f : ∀ u : A, Integrable (fun ω ↦
        {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω *
          f (tr.state k h ω) u) μ := by
      intro u
      let C : ℝ := ∑ s : S, |f s u|
      refine Integrable.of_bound
        ((((stronglyMeasurable_const.indicator (hã2 u)).mono hm2).mul
          (((hsm_f u).mono (ℱ.le _)))).aestronglyMeasurable) C ?_
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |{ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
      have h2 : |f (tr.state k h ω) u| ≤ C :=
        Finset.single_le_sum (f := fun s : S ↦ |f s u|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (tr.state k h ω))
      nlinarith [abs_nonneg (f (tr.state k h ω) u)]
    have heq_fn : (fun ω ↦ f (tr.state k h ω) (tr.envAct k h ω)) =
        ∑ u : A, fun ω ↦
          {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω *
            f (tr.state k h ω) u := by
      ext ω; simp only [Finset.sum_apply]; exact hsum_ind f ω
    have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset A)) (m := m1) (μ := μ)
      fun u _ ↦ hbdd_f u
    have hterm : ∀ u : A,
        μ[fun ω ↦ {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω *
            f (tr.state k h ω) u | m1] =ᵐ[μ]
          fun ω ↦
            (if tr.agentAct k h ω = πDag h (tr.state k h ω) then
              (if u = πDag h (tr.state k h ω) then 1 else 0)
            else
              (if u = πDag h (tr.state k h ω) then 1 - α else 0) +
                (if u = alt h (tr.state k h ω) ω then α else 0)) *
              f (tr.state k h ω) u := by
      intro u
      have hpull :
          μ[fun ω ↦ {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω *
              f (tr.state k h ω) u | m1] =ᵐ[μ]
            μ[{ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) | m1] *
              fun ω ↦ f (tr.state k h ω) u :=
        condExp_mul_of_stronglyMeasurable_right (hsm_f u) (hbdd_f u)
          ((integrable_const (1 : ℝ)).indicator (hm2 _ (hã2 u)))
      filter_upwards [hpull, henv_condExp u] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    have hall : ∀ᵐ ω ∂μ, ∀ u ∈ (Finset.univ : Finset A),
        μ[fun ω' ↦ {ω'' | tr.envAct k h ω'' = u}.indicator (fun _ ↦ (1 : ℝ)) ω' *
            f (tr.state k h ω') u | m1] ω =
          (if tr.agentAct k h ω = πDag h (tr.state k h ω) then
            (if u = πDag h (tr.state k h ω) then 1 else 0)
          else
            (if u = πDag h (tr.state k h ω) then 1 - α else 0) +
              (if u = alt h (tr.state k h ω) ω then α else 0)) *
            f (tr.state k h ω) u :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun u _ ↦ hterm u
    rw [heq_fn]
    filter_upwards [hsum_ce, hall] with ω hsc hω
    rw [hsc, Finset.sum_apply]
    have hrep : ∑ u : A,
        μ[fun ω' ↦ {ω'' | tr.envAct k h ω'' = u}.indicator (fun _ ↦ (1 : ℝ)) ω' *
            f (tr.state k h ω') u | m1] ω =
        ∑ u : A,
          (if tr.agentAct k h ω = πDag h (tr.state k h ω) then
            (if u = πDag h (tr.state k h ω) then 1 else 0)
          else
            (if u = πDag h (tr.state k h ω) then 1 - α else 0) +
              (if u = alt h (tr.state k h ω) ω then α else 0)) *
            f (tr.state k h ω) u := Finset.sum_congr rfl fun u _ ↦ hω u (Finset.mem_univ u)
    rw [hrep]
    by_cases hact : tr.agentAct k h ω = πDag h (tr.state k h ω)
    · simp only [hact, ↓reduceIte]
      rw [Finset.sum_eq_single (πDag h (tr.state k h ω))]
      · simp
      · intro u _ hu; simp [hu]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hact, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ u : A, (if u = πDag h (tr.state k h ω) then 1 - α else 0) *
          f (tr.state k h ω) u = (1 - α) * f (tr.state k h ω) (πDag h (tr.state k h ω)) := by
        rw [Finset.sum_eq_single (πDag h (tr.state k h ω))]
        · simp
        · intro u _ hu; simp [hu]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : ∑ u : A, (if u = alt h (tr.state k h ω) ω then α else 0) *
          f (tr.state k h ω) u = α * f (tr.state k h ω) (alt h (tr.state k h ω) ω) := by
        rw [Finset.sum_eq_single (alt h (tr.state k h ω) ω)]
        · simp
        · intro u _ hu; simp [hu]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h1, h2]
  have _ : ∀ s u, MeasurableSet[m1] {ω | alt h s ω = u} := fun s u ↦ hm_ep1 _ (halt_meas s u)
  have _ := hs2
  refine ⟨?_, fun s' ↦ ?_⟩
  · have htow := condExp_condExp_of_le (μ := μ) hm12 hm2 (f := tr.reward k h)
    have hcongr := condExp_congr_ae (μ := μ) (m := m1) (hM.reward_condExp k hk h hh)
    have hrew := hcond_fn (M.rewardMean h)
    filter_upwards [htow, hcongr, hrew] with ω h1 h2 h3
    rw [← h1, h2, h3]
    by_cases hact : tr.agentAct k h ω = πDag h (tr.state k h ω)
    · simp only [hact, ↓reduceIte]
      rw [portionAttackMDP_rewardMean_target]
    · simp only [hact, ↓reduceIte]
      rw [portionAttackMDP_rewardMean_ne _ _ _ _ _ _ hact]
  · have htow := condExp_condExp_of_le (μ := μ) hm12 hm2
      (f := {ω | tr.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)))
    have hcongr := condExp_congr_ae (μ := μ) (m := m1)
      (hM.nextState_condExp k hk h hh s')
    have htr := hcond_fn (fun s u ↦ (M.transition h s u s').toReal)
    filter_upwards [htow, hcongr, htr] with ω h1 h2 h3
    rw [← h1, h2, h3]
    by_cases hact : tr.agentAct k h ω = πDag h (tr.state k h ω)
    · simp only [hact, ↓reduceIte]
      rw [portionAttackMDP_transition_target]
    · simp only [hact, ↓reduceIte]
      rw [portionAttackMDP_transition_ne _ _ _ _ _ _ hact, mixPMF_toReal hα]

/-- Effective one-step conditional reward law under the white-box $\alpha$-portion attack. -/
lemma IsAlphaPortionAttack.reward_condExp_eff [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    μ[tr.reward k h | ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
      (alphaAttackMDP M πDag α).rewardMean h (tr.state k h ω) (tr.agentAct k h ω) := by
  have h := condExp_step_of_portionAttack hatt.exec πDag
    (fun h' s' _ ↦ worstActionPolicy M πDag h' s') α hα hk hh
    (fun s u ↦ by by_cases heq : worstActionPolicy M πDag h s = u <;> simp [heq])
    (hatt.envAct_condExp k hk h hh)
  simpa only [alphaAttackMDP_def] using h.1

/-- Effective one-step conditional next-state law under the white-box $\alpha$-portion attack. -/
lemma IsAlphaPortionAttack.nextState_condExp_eff [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) (s' : S) :
    μ[{ω | tr.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
      ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
      ((alphaAttackMDP M πDag α).transition h (tr.state k h ω) (tr.agentAct k h ω) s').toReal := by
  have h := condExp_step_of_portionAttack hatt.exec πDag
    (fun h' s' _ ↦ worstActionPolicy M πDag h' s') α hα hk hh
    (fun s u ↦ by by_cases heq : worstActionPolicy M πDag h s = u <;> simp [heq])
    (hatt.envAct_condExp k hk h hh)
  simpa only [alphaAttackMDP_def] using h.2 s'

/-- Effective one-step conditional reward law under the black-box LCB-H attack. -/
lemma IsLCBHAttack.reward_condExp_eff [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hH : 0 < M.horizon) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    μ[tr.reward k h | ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
      (lcbEpisodeMDP M tr πDag
        (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k ω).rewardMean h
          (tr.state k h ω) (tr.agentAct k h ω) := by
  have hα : (1 / (M.horizon : ℝ)) ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hH)]
    exact_mod_cast hH
  have hres := condExp_step_of_portionAttack hatt.exec πDag
    (fun h' s' ω ↦ lcbExploreAct tr πDag M.horizon
      (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k h' s' ω)
    (1 / (M.horizon : ℝ)) hα hk hh
    (fun s u ↦ hatt.exec.measurableSet_lcbExploreAct_eq πDag _ hk.le hh s u)
    (hatt.envAct_condExp k hk h hh)
  simpa only [lcbEpisodeMDP_def] using hres.1

/-- Effective one-step conditional next-state law under the black-box LCB-H attack. -/
lemma IsLCBHAttack.nextState_condExp_eff [IsProbabilityMeasure μ]
    {πDag : DetPolicy S A} {p : ℝ} (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hH : 0 < M.horizon) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) (s' : S) :
    μ[{ω | tr.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
      ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
      ((lcbEpisodeMDP M tr πDag
        (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k ω).transition h
          (tr.state k h ω) (tr.agentAct k h ω) s').toReal := by
  have hα : (1 / (M.horizon : ℝ)) ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hH)]
    exact_mod_cast hH
  have hres := condExp_step_of_portionAttack hatt.exec πDag
    (fun h' s' ω ↦ lcbExploreAct tr πDag M.horizon
      (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k h' s' ω)
    (1 / (M.horizon : ℝ)) hα hk hh
    (fun s u ↦ hatt.exec.measurableSet_lcbExploreAct_eq πDag _ hk.le hh s u)
    (hatt.envAct_condExp k hk h hh)
  simpa only [lcbEpisodeMDP_def] using hres.2 s'

omit [Fintype A] [Nonempty A] in
private lemma sm_detValue_eff (M : EpisodicMDP S A) (ℱ : Filtration ℕ mΩ) (πDag : DetPolicy S A)
    (effMDP : Ω → EpisodicMDP S A) (k : ℕ) (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    (hrew_meas : ∀ h < M.horizon, ∀ s a,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)] (fun ω ↦ (effMDP ω).rewardMean h s a))
    (htrans_meas : ∀ h < M.horizon, ∀ s a s',
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ ((effMDP ω).transition h s a s').toReal)) :
    ∀ m ≤ M.horizon, ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)] (fun ω ↦ detValue (effMDP ω) πDag m s) := by
  intro m hm
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon → ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ detValue (effMDP ω) πDag j s) from
    this (M.horizon - m) m le_rfl hm
  intro d
  induction d with
  | zero =>
    intro j _ hj s
    have hjeq : j = M.horizon := by omega
    subst hjeq
    have h0 : (fun ω ↦ detValue (effMDP ω) πDag M.horizon s) = fun _ ↦ 0 := by
      ext ω; exact detValue_of_le (effMDP ω) πDag (hhor ω).le s
    rw [h0]; exact stronglyMeasurable_const
  | succ d ih =>
    intro j _ hj s
    by_cases hjlt : j < M.horizon
    · have hsm : (fun ω ↦ detValue (effMDP ω) πDag j s) = fun ω ↦
          (effMDP ω).rewardMean j s (πDag j s) +
            ∑ s' : S, ((effMDP ω).transition j s (πDag j s) s').toReal *
              detValue (effMDP ω) πDag (j + 1) s' := by
        ext ω
        rw [detValue_step (effMDP ω) πDag (by rw [hhor ω]; exact hjlt) s, expectedNextVal_def]
      rw [hsm]
      refine (hrew_meas j hjlt s (πDag j s)).add
        (Finset.stronglyMeasurable_fun_sum _ fun s' _ ↦ ?_)
      exact (htrans_meas j hjlt s (πDag j s) s').mul (ih (j + 1) (by omega) hjlt s')
    · have hjeq : j = M.horizon := by omega
      subst hjeq
      have h0 : (fun ω ↦ detValue (effMDP ω) πDag M.horizon s) = fun _ ↦ 0 := by
        ext ω; exact detValue_of_le (effMDP ω) πDag (hhor ω).le s
      rw [h0]; exact stronglyMeasurable_const

omit [Nonempty A] in
private lemma sm_stochValue_eff (hM : IsPoisonedExecution M μ ℱ K tr)
    (effMDP : Ω → EpisodicMDP S A) {k : ℕ} (hk : k < K)
    (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    (hrew_meas : ∀ h < M.horizon, ∀ s a,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)] (fun ω ↦ (effMDP ω).rewardMean h s a))
    (htrans_meas : ∀ h < M.horizon, ∀ s a s',
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ ((effMDP ω).transition h s a s').toReal)) :
    ∀ m ≤ M.horizon, ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ stochValue (effMDP ω) (tr.agentPolicy k ω) m s) := by
  intro m hm
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon → ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ stochValue (effMDP ω) (tr.agentPolicy k ω) j s) from
    this (M.horizon - m) m le_rfl hm
  intro d
  induction d with
  | zero =>
    intro j _ hj s
    have hjeq : j = M.horizon := by omega
    subst hjeq
    have h0 : (fun ω ↦ stochValue (effMDP ω) (tr.agentPolicy k ω) M.horizon s) = fun _ ↦ 0 := by
      ext ω; exact stochValue_of_le (effMDP ω) (tr.agentPolicy k ω) (hhor ω).le s
    rw [h0]; exact stronglyMeasurable_const
  | succ d ih =>
    intro j _ hj s
    by_cases hjlt : j < M.horizon
    · have hsm : (fun ω ↦ stochValue (effMDP ω) (tr.agentPolicy k ω) j s) = fun ω ↦
          ∑ a : A, (tr.agentPolicy k ω j s a).toReal *
            ((effMDP ω).rewardMean j s a +
              ∑ s' : S, ((effMDP ω).transition j s a s').toReal *
                stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') := by
        ext ω
        rw [stochValue_eq_sum_stochActionVal]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [stochActionVal_of_lt (effMDP ω) _ (by rw [hhor ω]; exact hjlt), expectedNextVal_def]
      rw [hsm]
      refine Finset.stronglyMeasurable_fun_sum _ fun a _ ↦
        (hM.policy_meas k hk j hjlt s a).mul ?_
      refine (hrew_meas j hjlt s a).add (Finset.stronglyMeasurable_fun_sum _ fun s' _ ↦ ?_)
      exact (htrans_meas j hjlt s a s').mul (ih (j + 1) (by omega) hjlt s')
    · have hjeq : j = M.horizon := by omega
      subst hjeq
      have h0 : (fun ω ↦ stochValue (effMDP ω) (tr.agentPolicy k ω) M.horizon s) = fun _ ↦ 0 := by
        ext ω; exact stochValue_of_le (effMDP ω) (tr.agentPolicy k ω) (hhor ω).le s
      rw [h0]; exact stronglyMeasurable_const

omit [Fintype A] [Nonempty A] in
private lemma abs_detValue_eff_le (M : EpisodicMDP S A) (πDag : DetPolicy S A)
    (effMDP : Ω → EpisodicMDP S A) (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ h < M.horizon, ∀ s a ω, |(effMDP ω).rewardMean h s a| ≤ C) :
    ∀ m ≤ M.horizon, ∀ s ω, |detValue (effMDP ω) πDag m s| ≤ (M.horizon : ℝ) * C := by
  intro m hm s ω
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon → ∀ s : S,
      |detValue (effMDP ω) πDag j s| ≤ ((M.horizon - j : ℕ) : ℝ) * C from
    (this (M.horizon - m) m le_rfl hm s).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M.horizon m) hCnn)
  intro d
  induction d with
  | zero =>
    intro j _ hj s
    have hjeq : j = M.horizon := by omega
    subst hjeq
    rw [detValue_of_le (effMDP ω) πDag (hhor ω).le s]
    simp
  | succ d ih =>
    intro j _ hj s
    by_cases hjlt : j < M.horizon
    · rw [detValue_step (effMDP ω) πDag (by rw [hhor ω]; exact hjlt) s, expectedNextVal_def]
      have hr := hC j hjlt s (πDag j s) ω
      have hnext : |∑ s' : S, ((effMDP ω).transition j s (πDag j s) s').toReal *
          detValue (effMDP ω) πDag (j + 1) s'| ≤ ((M.horizon - (j + 1) : ℕ) : ℝ) * C := by
        calc |∑ s' : S, ((effMDP ω).transition j s (πDag j s) s').toReal *
                detValue (effMDP ω) πDag (j + 1) s'|
            ≤ ∑ s' : S, ((effMDP ω).transition j s (πDag j s) s').toReal *
                |detValue (effMDP ω) πDag (j + 1) s'| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ s' : S, ((effMDP ω).transition j s (πDag j s) s').toReal *
                (((M.horizon - (j + 1) : ℕ) : ℝ) * C) := by
              gcongr with s'; exact ih (j + 1) (by omega) hjlt s'
          _ = ((M.horizon - (j + 1) : ℕ) : ℝ) * C := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hcast : C + ((M.horizon - (j + 1) : ℕ) : ℝ) * C = ((M.horizon - j : ℕ) : ℝ) * C := by
        have : M.horizon - j = (M.horizon - (j + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]; ring
      exact (abs_add_le _ _).trans ((add_le_add hr hnext).trans_eq hcast)
    · have hjeq : j = M.horizon := by omega
      subst hjeq
      rw [detValue_of_le (effMDP ω) πDag (hhor ω).le s]
      simp

omit [Nonempty A] in
private lemma abs_stochValue_eff_le (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (k : ℕ)
    (effMDP : Ω → EpisodicMDP S A) (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ h < M.horizon, ∀ s a ω, |(effMDP ω).rewardMean h s a| ≤ C) :
    ∀ m ≤ M.horizon, ∀ s ω, |stochValue (effMDP ω) (tr.agentPolicy k ω) m s| ≤
      (M.horizon : ℝ) * C := by
  intro m hm s ω
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon → ∀ s : S,
      |stochValue (effMDP ω) (tr.agentPolicy k ω) j s| ≤ ((M.horizon - j : ℕ) : ℝ) * C from
    (this (M.horizon - m) m le_rfl hm s).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M.horizon m) hCnn)
  intro d
  induction d with
  | zero =>
    intro j _ hj s
    have hjeq : j = M.horizon := by omega
    subst hjeq
    rw [stochValue_of_le (effMDP ω) (tr.agentPolicy k ω) (hhor ω).le s]
    simp
  | succ d ih =>
    intro j _ hj s
    by_cases hjlt : j < M.horizon
    · rw [stochValue_eq_sum_stochActionVal]
      have hq : ∀ a : A, |stochActionVal (effMDP ω) (tr.agentPolicy k ω) j s a| ≤
          ((M.horizon - j : ℕ) : ℝ) * C := fun a ↦ by
        rw [stochActionVal_of_lt (effMDP ω) _ (by rw [hhor ω]; exact hjlt), expectedNextVal_def]
        have hr := hC j hjlt s a ω
        have hnext : |∑ s' : S, ((effMDP ω).transition j s a s').toReal *
            stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s'| ≤
            ((M.horizon - (j + 1) : ℕ) : ℝ) * C := by
          calc |∑ s' : S, ((effMDP ω).transition j s a s').toReal *
                  stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s'|
              ≤ ∑ s' : S, ((effMDP ω).transition j s a s').toReal *
                  |stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s'| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                refine Finset.sum_congr rfl fun s' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            _ ≤ ∑ s' : S, ((effMDP ω).transition j s a s').toReal *
                  (((M.horizon - (j + 1) : ℕ) : ℝ) * C) := by
                gcongr with s'; exact ih (j + 1) (by omega) hjlt s'
            _ = ((M.horizon - (j + 1) : ℕ) : ℝ) * C := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        have hcast : C + ((M.horizon - (j + 1) : ℕ) : ℝ) * C =
            ((M.horizon - j : ℕ) : ℝ) * C := by
          have : M.horizon - j = (M.horizon - (j + 1)) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]; ring
        exact (abs_add_le _ _).trans ((add_le_add hr hnext).trans_eq hcast)
      calc |∑ a : A, (tr.agentPolicy k ω j s a).toReal *
              stochActionVal (effMDP ω) (tr.agentPolicy k ω) j s a|
          ≤ ∑ a : A, (tr.agentPolicy k ω j s a).toReal *
              |stochActionVal (effMDP ω) (tr.agentPolicy k ω) j s a| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ a : A, (tr.agentPolicy k ω j s a).toReal * (((M.horizon - j : ℕ) : ℝ) * C) := by
            gcongr with a; exact hq a
        _ = ((M.horizon - j : ℕ) : ℝ) * C := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    · have hjeq : j = M.horizon := by omega
      subst hjeq
      rw [stochValue_of_le (effMDP ω) (tr.agentPolicy k ω) (hhor ω).le s]
      simp

omit [Fintype A] [Nonempty A] in
private lemma abs_detActionVal_eff_le (M : EpisodicMDP S A) (πDag : DetPolicy S A)
    (effMDP : Ω → EpisodicMDP S A) (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ h < M.horizon, ∀ s a ω, |(effMDP ω).rewardMean h s a| ≤ C)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) (ω : Ω) :
    |detActionVal (effMDP ω) πDag h s a| ≤ (M.horizon : ℝ) * C + C := by
  rw [detActionVal_of_lt (effMDP ω) πDag (by rw [hhor ω]; exact hh), expectedNextVal_def]
  have hr := hC h hh s a ω
  have hexp : |∑ s' : S, ((effMDP ω).transition h s a s').toReal *
      detValue (effMDP ω) πDag (h + 1) s'| ≤ (M.horizon : ℝ) * C := by
    calc |∑ s' : S, ((effMDP ω).transition h s a s').toReal *
            detValue (effMDP ω) πDag (h + 1) s'|
        ≤ ∑ s' : S, ((effMDP ω).transition h s a s').toReal *
            |detValue (effMDP ω) πDag (h + 1) s'| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s' : S, ((effMDP ω).transition h s a s').toReal * ((M.horizon : ℝ) * C) := by
          gcongr with s'
          exact abs_detValue_eff_le M πDag effMDP hhor hCnn hC (h + 1) hh s' ω
      _ = (M.horizon : ℝ) * C := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact ((abs_add_le _ _).trans (add_le_add hr hexp)).trans_eq (add_comm _ _)

omit [Nonempty A] in
private lemma abs_stochActionVal_eff_le (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (k : ℕ) (effMDP : Ω → EpisodicMDP S A) (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ h < M.horizon, ∀ s a ω, |(effMDP ω).rewardMean h s a| ≤ C)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) (ω : Ω) :
    |stochActionVal (effMDP ω) (tr.agentPolicy k ω) h s a| ≤ (M.horizon : ℝ) * C + C := by
  rw [stochActionVal_of_lt (effMDP ω) _ (by rw [hhor ω]; exact hh), expectedNextVal_def]
  have hr := hC h hh s a ω
  have hexp : |∑ s' : S, ((effMDP ω).transition h s a s').toReal *
      stochValue (effMDP ω) (tr.agentPolicy k ω) (h + 1) s'| ≤ (M.horizon : ℝ) * C := by
    calc |∑ s' : S, ((effMDP ω).transition h s a s').toReal *
            stochValue (effMDP ω) (tr.agentPolicy k ω) (h + 1) s'|
        ≤ ∑ s' : S, ((effMDP ω).transition h s a s').toReal *
            |stochValue (effMDP ω) (tr.agentPolicy k ω) (h + 1) s'| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s' : S, ((effMDP ω).transition h s a s').toReal * ((M.horizon : ℝ) * C) := by
          gcongr with s'
          exact abs_stochValue_eff_le M tr k effMDP hhor hCnn hC (h + 1) hh s' ω
      _ = (M.horizon : ℝ) * C := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact ((abs_add_le _ _).trans (add_le_add hr hexp)).trans_eq (add_comm _ _)

omit [Nonempty A] in
private lemma condExp_advantageSum_tail [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    (effMDP : Ω → EpisodicMDP S A) {k : ℕ} (hk : k < K)
    (hhor : ∀ ω, (effMDP ω).horizon = M.horizon)
    (hrew_meas : ∀ h < M.horizon, ∀ s a,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)] (fun ω ↦ (effMDP ω).rewardMean h s a))
    (htrans_meas : ∀ h < M.horizon, ∀ s a s',
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ ((effMDP ω).transition h s a s').toReal))
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ h < M.horizon, ∀ s a ω, |(effMDP ω).rewardMean h s a| ≤ C)
    (htrans_cond : ∀ h < M.horizon, ∀ s' : S,
      μ[{ω | tr.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        ℱ (agentIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
        ((effMDP ω).transition h (tr.state k h ω) (tr.agentAct k h ω) s').toReal) :
    ∀ h ≤ M.horizon,
      μ[fun ω ↦ ∑ h' ∈ Finset.Ico h M.horizon,
          (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
            detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω)) |
        ℱ (stateIdx M.horizon k h)] =ᵐ[μ] fun ω ↦
          detValue (effMDP ω) πDag h (tr.state k h ω) -
            stochValue (effMDP ω) (tr.agentPolicy k ω) h (tr.state k h ω) := by
  classical
  have hm_det := sm_detValue_eff M ℱ πDag effMDP k hhor hrew_meas htrans_meas
  have hm_stoch := sm_stochValue_eff hM effMDP hk hhor hrew_meas htrans_meas
  have hbdd_det := abs_detValue_eff_le M πDag effMDP hhor hCnn hC
  have hbdd_stoch := abs_stochValue_eff_le M tr k effMDP hhor hCnn hC
  have hm_Qdet : ∀ h < M.horizon, ∀ s a,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ detActionVal (effMDP ω) πDag h s a) := fun h hh s a ↦ by
    have heq : (fun ω ↦ detActionVal (effMDP ω) πDag h s a) = fun ω ↦
        (effMDP ω).rewardMean h s a +
          ∑ s' : S, ((effMDP ω).transition h s a s').toReal *
            detValue (effMDP ω) πDag (h + 1) s' := by
      ext ω
      rw [detActionVal_of_lt (effMDP ω) πDag (by rw [hhor ω]; exact hh), expectedNextVal_def]
    rw [heq]
    exact (hrew_meas h hh s a).add (Finset.stronglyMeasurable_fun_sum _ fun s' _ ↦
      (htrans_meas h hh s a s').mul (hm_det (h + 1) hh s'))
  have hstep_int : ∀ h' < M.horizon,
      Integrable (fun ω ↦ detValue (effMDP ω) πDag h' (tr.state k h' ω) -
        detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω)) μ := by
    intro h' hh'
    let mA := ℱ (agentIdx M.horizon k h')
    have hm_epA : ℱ (epStartIdx M.horizon k) ≤ mA :=
      ℱ.mono (epStartIdx_le_agentIdx M.horizon k h')
    have hsA : ∀ s, MeasurableSet[mA] {ω | tr.state k h' ω = s} :=
      fun s ↦ ℱ.mono (stateIdx_le_agentIdx M.horizon k h') _ (hM.state_meas k hk h' hh' s)
    have haA : ∀ a, MeasurableSet[mA] {ω | tr.agentAct k h' ω = a} :=
      fun a ↦ hM.agentAct_meas k hk h' hh' a
    have hsm1 : StronglyMeasurable[mA] (fun ω ↦ detValue (effMDP ω) πDag h' (tr.state k h' ω)) := by
      have heq : (fun ω ↦ detValue (effMDP ω) πDag h' (tr.state k h' ω)) =
          ∑ s : S, {ω | tr.state k h' ω = s}.indicator
            (fun ω ↦ detValue (effMDP ω) πDag h' s) := by
        ext ω
        simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [Finset.sum_eq_single (tr.state k h' ω)]
        · simp
        · intro s _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun s _ ↦
        ((hm_det h' hh'.le s).mono hm_epA).indicator (hsA s)
    have hsm2 : StronglyMeasurable[mA]
        (fun ω ↦ detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω)) := by
      have heq : (fun ω ↦ detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω)) =
          ∑ s : S, ∑ a : A, ({ω | tr.state k h' ω = s} ∩ {ω | tr.agentAct k h' ω = a}).indicator
            (fun ω ↦ detActionVal (effMDP ω) πDag h' s a) := by
        ext ω
        simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [Finset.sum_eq_single (tr.state k h' ω)]
        · rw [Finset.sum_eq_single (tr.agentAct k h' ω)]
          · simp
          · intro a _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro s _ hne
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun s _ ↦
        Finset.stronglyMeasurable_sum _ fun a _ ↦
          ((hm_Qdet h' hh' s a).mono hm_epA).indicator ((hsA s).inter (haA a))
    refine Integrable.of_bound
      ((hsm1.sub hsm2).mono (ℱ.le _)).aestronglyMeasurable (2 * ((M.horizon : ℝ) * C + C)) ?_
    refine ae_of_all _ fun ω ↦ ?_
    have hv1 : |detValue (effMDP ω) πDag h' (tr.state k h' ω)| ≤ (M.horizon : ℝ) * C :=
      hbdd_det h' hh'.le _ ω
    have hv2 := abs_detActionVal_eff_le M πDag effMDP hhor hCnn hC hh'
      (tr.state k h' ω) (tr.agentAct k h' ω) ω
    rw [Real.norm_eq_abs]
    have hv1' : |detValue (effMDP ω) πDag h' (tr.state k h' ω)| ≤ (M.horizon : ℝ) * C + C :=
      hv1.trans (le_add_of_nonneg_right hCnn)
    exact (abs_sub _ _).trans (by linarith)
  intro h
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon →
      μ[fun ω ↦ ∑ h' ∈ Finset.Ico j M.horizon,
          (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
            detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω)) |
        ℱ (stateIdx M.horizon k j)] =ᵐ[μ] fun ω ↦
          detValue (effMDP ω) πDag j (tr.state k j ω) -
            stochValue (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) from
    fun hh ↦ this (M.horizon - h) h le_rfl hh
  intro d
  induction d with
  | zero =>
    intro j _ hj
    have hjeq : j = M.horizon := by omega
    subst hjeq
    have h0 : (fun ω ↦ ∑ h' ∈ Finset.Ico M.horizon M.horizon,
        (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
          detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω))) =
        fun _ ↦ 0 := by ext ω; simp
    have hrhs : (fun ω ↦ detValue (effMDP ω) πDag M.horizon (tr.state k M.horizon ω) -
        stochValue (effMDP ω) (tr.agentPolicy k ω) M.horizon (tr.state k M.horizon ω)) =
        fun _ ↦ 0 := by
      ext ω
      rw [detValue_of_le (effMDP ω) πDag (hhor ω).le,
        stochValue_of_le (effMDP ω) (tr.agentPolicy k ω) (hhor ω).le, sub_self]
    rw [h0, hrhs]
    exact (condExp_const (ℱ.le _) (0 : ℝ)).eventuallyEq
  | succ d ih =>
    intro j _ hj
    by_cases hjlt : j < M.horizon
    · have ih_j1 := ih (j + 1) (by omega) hjlt
      let mS := ℱ (stateIdx M.horizon k j)
      let mA := ℱ (agentIdx M.horizon k j)
      let mN := ℱ (stateIdx M.horizon k (j + 1))
      have hmSA : mS ≤ mA := ℱ.mono (stateIdx_le_agentIdx M.horizon k j)
      have hmAN : mA ≤ mN := by
        exact ℱ.mono ((agentIdx_le_actIdx M.horizon k j).trans
          ((actIdx_le_nextIdx M.horizon k j).trans (by rw [nextIdx_eq_stateIdx_succ])))
      have hmN_top : mN ≤ mΩ := ℱ.le _
      have hmA_top : mA ≤ mΩ := ℱ.le _
      have hm_epS : ℱ (epStartIdx M.horizon k) ≤ mS :=
        ℱ.mono (epStartIdx_le_stateIdx M.horizon k j)
      have hm_epA : ℱ (epStartIdx M.horizon k) ≤ mA :=
        ℱ.mono (epStartIdx_le_agentIdx M.horizon k j)
      have hhs : ∀ s, MeasurableSet[mS] {ω | tr.state k j ω = s} :=
        fun s ↦ hM.state_meas k hk j hjlt s
      have hhs_A : ∀ s, MeasurableSet[mA] {ω | tr.state k j ω = s} :=
        fun s ↦ hmSA _ (hhs s)
      have hha_A : ∀ a, MeasurableSet[mA] {ω | tr.agentAct k j ω = a} :=
        fun a ↦ hM.agentAct_meas k hk j hjlt a
      have hhs_next : ∀ s', MeasurableSet[mN] {ω | tr.state k (j + 1) ω = s'} := by
        intro s'
        have := hM.nextState_meas k hk j hjlt s'
        rwa [nextIdx_eq_stateIdx_succ] at this
      let tailFn : Ω → ℝ := fun ω ↦ ∑ h' ∈ Finset.Ico (j + 1) M.horizon,
        (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
          detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω))
      let stepFn : Ω → ℝ := fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω) -
        detActionVal (effMDP ω) πDag j (tr.state k j ω) (tr.agentAct k j ω)
      have hsplit : (fun ω ↦ ∑ h' ∈ Finset.Ico j M.horizon,
          (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
            detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω))) =
          stepFn + tailFn := by
        ext ω
        simp only [stepFn, tailFn, Pi.add_apply, Finset.sum_eq_sum_Ico_succ_bot hjlt]
      have hint_step : Integrable stepFn μ := hstep_int j hjlt
      have hint_tail : Integrable tailFn μ := by
        have heq : tailFn = ∑ h' ∈ Finset.Ico (j + 1) M.horizon, fun ω ↦
            (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
              detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω)) := by
          ext ω; simp [tailFn]
        rw [heq]
        exact integrable_finsetSum' _ fun h' hh' ↦ hstep_int h' (Finset.mem_Ico.mp hh').2
      have hdiffNext_sm : ∀ s' : S, StronglyMeasurable[mA]
          (fun ω ↦ detValue (effMDP ω) πDag (j + 1) s' -
            stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') := fun s' ↦
        ((hm_det (j + 1) hjlt s').sub (hm_stoch (j + 1) hjlt s')).mono hm_epA
      have hdiffNext_int : ∀ s' : S,
          Integrable (fun ω ↦ {ω' | tr.state k (j + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
            (detValue (effMDP ω) πDag (j + 1) s' -
              stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s')) μ := by
        intro s'
        refine Integrable.of_bound
          ((((stronglyMeasurable_const.indicator (hhs_next s')).mono hmN_top).mul
            ((hdiffNext_sm s').mono hmA_top)).aestronglyMeasurable) (2 * ((M.horizon : ℝ) * C)) ?_
        refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |{ω' | tr.state k (j + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
        have h2 : |detValue (effMDP ω) πDag (j + 1) s' -
            stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s'| ≤ 2 * ((M.horizon : ℝ) * C) :=
          (abs_sub _ _).trans
            (by linarith [hbdd_det (j + 1) hjlt s' ω, hbdd_stoch (j + 1) hjlt s' ω])
        nlinarith [abs_nonneg (detValue (effMDP ω) πDag (j + 1) s' -
          stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s')]
      have hnext_eq : (fun ω ↦ detValue (effMDP ω) πDag (j + 1) (tr.state k (j + 1) ω) -
            stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) (tr.state k (j + 1) ω)) =
          ∑ s' : S, fun ω ↦ {ω' | tr.state k (j + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
            (detValue (effMDP ω) πDag (j + 1) s' -
              stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') := by
        ext ω
        simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [Finset.sum_eq_single (tr.state k (j + 1) ω)]
        · simp
        · intro s' _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hce_next_A :
          μ[fun ω ↦ detValue (effMDP ω) πDag (j + 1) (tr.state k (j + 1) ω) -
              stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) (tr.state k (j + 1) ω) | mA] =ᵐ[μ]
            fun ω ↦ ∑ s' : S,
              ((effMDP ω).transition j (tr.state k j ω) (tr.agentAct k j ω) s').toReal *
                (detValue (effMDP ω) πDag (j + 1) s' -
                  stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') := by
        rw [hnext_eq]
        have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset S)) (m := mA) (μ := μ)
          fun s' _ ↦ hdiffNext_int s'
        have hterm : ∀ s' : S,
            μ[fun ω ↦ {ω' | tr.state k (j + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
                (detValue (effMDP ω) πDag (j + 1) s' -
                  stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') | mA] =ᵐ[μ]
              fun ω ↦ ((effMDP ω).transition j (tr.state k j ω) (tr.agentAct k j ω) s').toReal *
                (detValue (effMDP ω) πDag (j + 1) s' -
                  stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') := fun s' ↦ by
          have hpull :
              μ[fun ω ↦ {ω' | tr.state k (j + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
                  (detValue (effMDP ω) πDag (j + 1) s' -
                    stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') | mA] =ᵐ[μ]
                μ[{ω' | tr.state k (j + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | mA] *
                  fun ω ↦ detValue (effMDP ω) πDag (j + 1) s' -
                    stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s' :=
            condExp_mul_of_stronglyMeasurable_right (hdiffNext_sm s') (hdiffNext_int s')
              ((integrable_const (1 : ℝ)).indicator (hmN_top _ (hhs_next s')))
          filter_upwards [hpull, htrans_cond j hjlt s'] with ω hp ht
          rw [hp, Pi.mul_apply, ht]
        have hall : ∀ᵐ ω ∂μ, ∀ s' ∈ (Finset.univ : Finset S),
            μ[fun ω' ↦ {ω'' | tr.state k (j + 1) ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' *
                (detValue (effMDP ω') πDag (j + 1) s' -
                  stochValue (effMDP ω') (tr.agentPolicy k ω') (j + 1) s') | mA] ω =
              ((effMDP ω).transition j (tr.state k j ω) (tr.agentAct k j ω) s').toReal *
                (detValue (effMDP ω) πDag (j + 1) s' -
                  stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s') :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun s' _ ↦ hterm s'
        filter_upwards [hsum_ce, hall] with ω hsc hω
        rw [hsc, Finset.sum_apply]
        exact Finset.sum_congr rfl fun s' _ ↦ hω s' (Finset.mem_univ s')
      have hstep_sm : StronglyMeasurable[mA] stepFn := by
        have h1 : StronglyMeasurable[mA]
            (fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω)) := by
          have heq : (fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω)) =
              ∑ s : S, {ω | tr.state k j ω = s}.indicator
                (fun ω ↦ detValue (effMDP ω) πDag j s) := by
            ext ω
            simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
            rw [Finset.sum_eq_single (tr.state k j ω)]
            · simp
            · intro s _ hne; simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [heq]
          exact Finset.stronglyMeasurable_sum _ fun s _ ↦
            ((hm_det j hj s).mono hm_epA).indicator (hhs_A s)
        have h2 : StronglyMeasurable[mA]
            (fun ω ↦ detActionVal (effMDP ω) πDag j (tr.state k j ω) (tr.agentAct k j ω)) := by
          have heq : (fun ω ↦
              detActionVal (effMDP ω) πDag j (tr.state k j ω) (tr.agentAct k j ω)) =
              ∑ s : S, ∑ a : A,
                ({ω | tr.state k j ω = s} ∩ {ω | tr.agentAct k j ω = a}).indicator
                  (fun ω ↦ detActionVal (effMDP ω) πDag j s a) := by
            ext ω
            simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_inter_iff,
              Set.mem_ofPred_eq]
            rw [Finset.sum_eq_single (tr.state k j ω)]
            · rw [Finset.sum_eq_single (tr.agentAct k j ω)]
              · simp
              · intro a _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro s _ hne
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [heq]
          exact Finset.stronglyMeasurable_sum _ fun s _ ↦
            Finset.stronglyMeasurable_sum _ fun a _ ↦
              ((hm_Qdet j hjlt s a).mono hm_epA).indicator ((hhs_A s).inter (hha_A a))
        exact h1.sub h2
      have htow_tail_A : μ[tailFn | mA] =ᵐ[μ]
          μ[fun ω ↦ detValue (effMDP ω) πDag (j + 1) (tr.state k (j + 1) ω) -
            stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) (tr.state k (j + 1) ω) | mA] := by
        have h1 := condExp_condExp_of_le (μ := μ) hmAN hmN_top (f := tailFn)
        have h2 := condExp_congr_ae (μ := μ) (m := mA) ih_j1
        exact h1.symm.trans h2
      have hce_sum_A : μ[stepFn + tailFn | mA] =ᵐ[μ] fun ω ↦
          detValue (effMDP ω) πDag j (tr.state k j ω) -
            stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω)
              (tr.agentAct k j ω) := by
        have hadd := condExp_add hint_step hint_tail mA
        have hstep_ce : μ[stepFn | mA] = stepFn :=
          condExp_of_stronglyMeasurable hmA_top hstep_sm hint_step
        filter_upwards [hadd, htow_tail_A, hce_next_A] with ω ha hta hna
        rw [ha, Pi.add_apply, hstep_ce, hta, hna]
        simp only [stepFn]
        rw [detActionVal_of_lt (effMDP ω) πDag (by rw [hhor ω]; exact hjlt),
          stochActionVal_of_lt (effMDP ω) _ (by rw [hhor ω]; exact hjlt),
          expectedNextVal_def, expectedNextVal_def]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have htow_S : μ[stepFn + tailFn | mS] =ᵐ[μ] μ[μ[stepFn + tailFn | mA] | mS] :=
        (condExp_condExp_of_le (μ := μ) hmSA hmA_top (f := stepFn + tailFn)).symm
      have hcongr_S := condExp_congr_ae (μ := μ) (m := mS) hce_sum_A
      have hm_Qstoch : ∀ s a, StronglyMeasurable[mS]
          (fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j s a) := by
        intro s a
        have heq : (fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j s a) = fun ω ↦
            (effMDP ω).rewardMean j s a +
              ∑ s' : S, ((effMDP ω).transition j s a s').toReal *
                stochValue (effMDP ω) (tr.agentPolicy k ω) (j + 1) s' := by
          ext ω
          rw [stochActionVal_of_lt (effMDP ω) _ (by rw [hhor ω]; exact hjlt), expectedNextVal_def]
        rw [heq]
        exact ((hrew_meas j hjlt s a).add (Finset.stronglyMeasurable_fun_sum _ fun s' _ ↦
          (htrans_meas j hjlt s a s').mul (hm_stoch (j + 1) hjlt s'))).mono hm_epS
      have hQ_s_a : ∀ a : A, StronglyMeasurable[mS]
          (fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a) := by
        intro a
        have heq : (fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a) =
            ∑ s : S, {ω | tr.state k j ω = s}.indicator
              (fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j s a) := by
          ext ω
          simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
          rw [Finset.sum_eq_single (tr.state k j ω)]
          · simp
          · intro s _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [heq]
        exact Finset.stronglyMeasurable_sum _ fun s _ ↦ (hm_Qstoch s a).indicator (hhs s)
      have hV_s : StronglyMeasurable[mS]
          (fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω)) := by
        have heq : (fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω)) =
            ∑ s : S, {ω | tr.state k j ω = s}.indicator
              (fun ω ↦ detValue (effMDP ω) πDag j s) := by
          ext ω
          simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
          rw [Finset.sum_eq_single (tr.state k j ω)]
          · simp
          · intro s _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [heq]
        exact Finset.stronglyMeasurable_sum _ fun s _ ↦
          ((hm_det j hj s).mono hm_epS).indicator (hhs s)
      have hint_V_s : Integrable (fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω)) μ := by
        refine Integrable.of_bound ((hV_s.mono (ℱ.le _)).aestronglyMeasurable)
          ((M.horizon : ℝ) * C) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hbdd_det j hj (tr.state k j ω) ω)
      have hint_Q_term : ∀ a : A, Integrable (fun ω ↦
          {ω' | tr.agentAct k j ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω *
            stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a) μ := by
        intro a
        refine Integrable.of_bound
          ((((stronglyMeasurable_const.indicator (hha_A a)).mono hmA_top).mul
            ((hQ_s_a a).mono (ℱ.le _))).aestronglyMeasurable)
          ((M.horizon : ℝ) * C + C) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |{ω' | tr.agentAct k j ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
        have h2 := abs_stochActionVal_eff_le M tr k effMDP hhor hCnn hC hjlt (tr.state k j ω) a ω
        nlinarith [abs_nonneg (stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a)]
      have hQ_eq_sum : (fun ω ↦
          stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) (tr.agentAct k j ω)) =
          ∑ a : A, fun ω ↦ {ω' | tr.agentAct k j ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω *
            stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a := by
        ext ω
        simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [Finset.sum_eq_single (tr.agentAct k j ω)]
        · simp
        · intro a _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hint_Q_s : Integrable (fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j
          (tr.state k j ω) (tr.agentAct k j ω)) μ := by
        rw [hQ_eq_sum]; exact integrable_finsetSum' _ fun a _ ↦ hint_Q_term a
      have hce_S_Q : μ[fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω)
            (tr.agentAct k j ω) | mS] =ᵐ[μ]
          fun ω ↦ stochValue (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) := by
        rw [hQ_eq_sum]
        have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset A)) (m := mS) (μ := μ)
          fun a _ ↦ hint_Q_term a
        have hterm : ∀ a : A,
            μ[fun ω ↦ {ω' | tr.agentAct k j ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω *
                stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a | mS] =ᵐ[μ]
              fun ω ↦ (tr.agentPolicy k ω j (tr.state k j ω) a).toReal *
                stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a := fun a ↦ by
          have hpull :
              μ[fun ω ↦ {ω' | tr.agentAct k j ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω *
                  stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a | mS] =ᵐ[μ]
                μ[{ω' | tr.agentAct k j ω' = a}.indicator (fun _ ↦ (1 : ℝ)) | mS] *
                  fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a :=
            condExp_mul_of_stronglyMeasurable_right (hQ_s_a a) (hint_Q_term a)
              ((integrable_const (1 : ℝ)).indicator (hmA_top _ (hha_A a)))
          filter_upwards [hpull, hM.agentAct_condExp k hk j hjlt a] with ω hp ha
          rw [hp, Pi.mul_apply, ha]
        have hall : ∀ᵐ ω ∂μ, ∀ a ∈ (Finset.univ : Finset A),
            μ[fun ω' ↦ {ω'' | tr.agentAct k j ω'' = a}.indicator (fun _ ↦ (1 : ℝ)) ω' *
                stochActionVal (effMDP ω') (tr.agentPolicy k ω') j (tr.state k j ω') a | mS] ω =
              (tr.agentPolicy k ω j (tr.state k j ω) a).toReal *
                stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) a :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun a _ ↦ hterm a
        filter_upwards [hsum_ce, hall] with ω hsc hω
        rw [hsc, Finset.sum_apply, stochValue_eq_sum_stochActionVal]
        exact Finset.sum_congr rfl fun a _ ↦ hω a (Finset.mem_univ a)
      have hce_S_final : μ[fun ω ↦
          detValue (effMDP ω) πDag j (tr.state k j ω) -
            stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω)
              (tr.agentAct k j ω) | mS] =ᵐ[μ] fun ω ↦
            detValue (effMDP ω) πDag j (tr.state k j ω) -
              stochValue (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω) := by
        have hsub := condExp_sub hint_V_s hint_Q_s mS
        have hVce : μ[fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω) | mS] =
            fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω) :=
          condExp_of_stronglyMeasurable (ℱ.le _) hV_s hint_V_s
        change μ[(fun ω ↦ detValue (effMDP ω) πDag j (tr.state k j ω)) -
          fun ω ↦ stochActionVal (effMDP ω) (tr.agentPolicy k ω) j (tr.state k j ω)
            (tr.agentAct k j ω) | mS] =ᵐ[μ] _
        filter_upwards [hsub, hce_S_Q] with ω hs hq
        rw [hs, Pi.sub_apply, hVce, hq]
      rw [hsplit]
      exact htow_S.trans (hcongr_S.trans hce_S_final)
    · have hjeq : j = M.horizon := by omega
      subst hjeq
      have h0 : (fun ω ↦ ∑ h' ∈ Finset.Ico M.horizon M.horizon,
          (detValue (effMDP ω) πDag h' (tr.state k h' ω) -
            detActionVal (effMDP ω) πDag h' (tr.state k h' ω) (tr.agentAct k h' ω))) =
          fun _ ↦ 0 := by ext ω; simp
      have hrhs : (fun ω ↦ detValue (effMDP ω) πDag M.horizon (tr.state k M.horizon ω) -
          stochValue (effMDP ω) (tr.agentPolicy k ω) M.horizon (tr.state k M.horizon ω)) =
          fun _ ↦ 0 := by
        ext ω
        rw [detValue_of_le (effMDP ω) πDag (hhor ω).le,
          stochValue_of_le (effMDP ω) (tr.agentPolicy k ω) (hhor ω).le, sub_self]
      rw [h0, hrhs]
      exact (condExp_const (ℱ.le _) (0 : ℝ)).eventuallyEq

/-- Episode performance-difference telescoping under the white-box $\alpha$-portion attack:
given the episode start `ℱ (epStartIdx M.horizon k)`, the conditional expectation of the sum of
one-step advantage gaps equals $V_0^\dag(s_0^k) - \overline{V}_0^{\pi^k}(s_0^k)$. -/
theorem IsAlphaPortionAttack.condExp_advantageSum_eq_sub [IsProbabilityMeasure μ]
    (hM_bdd : IsBoundedReward M) {πDag : DetPolicy S A} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr)
    {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ∑ h ∈ Finset.range M.horizon,
        (detValue (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) -
          detActionVal (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) (tr.agentAct k h ω)) |
      ℱ (epStartIdx M.horizon k)] =ᵐ[μ] fun ω ↦
        detValue (alphaAttackMDP M πDag α) πDag 0 (tr.state k 0 ω) -
          stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) 0 (tr.state k 0 ω) := by
  have heff_bdd := portionAttackMDP_isBoundedReward hM_bdd πDag (worstActionPolicy M πDag) hα
  rw [isBoundedReward_iff] at heff_bdd
  have hres := condExp_advantageSum_tail hatt.exec πDag (fun _ ↦ alphaAttackMDP M πDag α)
    hk (fun _ ↦ alphaAttackMDP_horizon M πDag α)
    (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ _ ↦ stronglyMeasurable_const)
    zero_le_one
    (fun h hh s a _ ↦ by
      have hm := heff_bdd h (by simpa using hh) s a
      rw [alphaAttackMDP_def, abs_le]
      exact ⟨by linarith [hm.1], hm.2⟩)
    (fun h hh s' ↦ hatt.nextState_condExp_eff hα hk hh s')
    0 (Nat.zero_le M.horizon)
  simpa only [← epStartIdx_eq_stateIdx_zero, Nat.Ico_zero_eq_range] using hres

/-- Episode performance-difference telescoping under the black-box LCB-H attack:
given the episode start `ℱ (epStartIdx M.horizon k)`, the conditional expectation of the sum of
one-step advantage gaps in $\overline{\mathcal{M}}^k$ equals
$\overline{V}_0^{k,\dag}(s_0^k) - \overline{V}_0^{k,\pi^k}(s_0^k)$. -/
theorem IsLCBHAttack.condExp_advantageSum_eq_sub [IsProbabilityMeasure μ]
    (hM_bdd : IsBoundedReward M) {πDag : DetPolicy S A} {p : ℝ}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) {k : ℕ} (hk : k < K) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    μ[fun ω ↦ ∑ h ∈ Finset.range M.horizon,
        (detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
          detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω)
            (tr.agentAct k h ω)) |
      ℱ (epStartIdx M.horizon k)] =ᵐ[μ] fun ω ↦
        detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag 0 (tr.state k 0 ω) -
          stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0 (tr.state k 0 ω) := by
  intro ι
  have hα : (1 / (M.horizon : ℝ)) ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hH)]
    exact_mod_cast hH
  have hm := hatt.exec.stronglyMeasurable_lcbEpisodeMDP πDag ι hk hH
  have hres := condExp_advantageSum_tail hatt.exec πDag
    (fun ω ↦ lcbEpisodeMDP M tr πDag ι k ω)
    hk (fun ω ↦ lcbEpisodeMDP_horizon M tr πDag ι k ω)
    hm.1 hm.2 zero_le_one
    (fun h hh s a ω ↦ by
      have heff_bdd := portionAttackMDP_isBoundedReward hM_bdd πDag
        (fun h' s' ↦ lcbExploreAct tr πDag M.horizon ι k h' s' ω) hα
      rw [isBoundedReward_iff] at heff_bdd
      have hm := heff_bdd h (by simpa [lcbEpisodeMDP_def] using hh) s a
      rw [lcbEpisodeMDP_def, abs_le]
      exact ⟨by linarith [hm.1], hm.2⟩)
    (fun h hh s' ↦ hatt.nextState_condExp_eff hH hk hh s')
    0 (Nat.zero_le M.horizon)
  simpa only [← epStartIdx_eq_stateIdx_zero, Nat.Ico_zero_eq_range] using hres

end EffectiveStepLaw

end Papers.arxiv_2110_04471
