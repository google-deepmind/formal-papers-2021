module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.SequentialDecision
public import Papers.arxiv_2110_13973.Defs
public import Papers.arxiv_2110_13973.BanditModel
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ConditionalProbability

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Blahut–Arimoto Information-Directed Sampling and Reward-Variance Bounds

Sequential decision-making optimal value achievement, performance-difference decomposition of
target-policy distortion, integration of history-sliced mutual information, and Pinsker
reward-variance lower bounds for Blahut–Arimoto Information-Directed Sampling (BLAIDS) for
`arXiv:2110.13973v1` (*The Value of Information When Deciding What to Learn*, Dilip Arumugam and
Benjamin Van Roy), proved under standard Lean axioms—both for discrete `PMF` models and on general
measurable action, environment, and observation spaces `(A, Θ, O)`.

## Main declarations

- Finite-alphabet sequential decision & BLAIDS:
  `Papers.arxiv_2110_13973.policyValueFrom_le_optimalValueFrom`,
  `Papers.arxiv_2110_13973.greedyOptimalPolicy`,
  `Papers.arxiv_2110_13973.optimalClassValue_univ_eq_optimalValueFrom`,
  `Papers.arxiv_2110_13973.expectedReturn_ofBandit_const`,
  `Papers.arxiv_2110_13973.optimalValueFrom_ofBandit`,
  `Papers.arxiv_2110_13973.expectedAdvantageSum_eq_optimalValue_sub_policyValue`,
  `Papers.arxiv_2110_13973.rlPolicyDistortion_eq_sq_expectedAdvantageSum`,
  `Papers.arxiv_2110_13973.optimalClassValue_sub_expectedReturn_sq_eq_expectedAdvantageSum`,
  `Papers.arxiv_2110_13973.expect_mutualInfo_cond_history_eq_condMutualInfoRVReal`,
  `Papers.arxiv_2110_13973.blaidsActionObsJointPMF`,
  `Papers.arxiv_2110_13973.actionObsMutualInfo`,
  `Papers.arxiv_2110_13973.blaidsInfoGain_eq_sum_actionObsMutualInfo`,
  `Papers.arxiv_2110_13973.two_mul_sq_expect_sub_le_discreteKLDiv`,
  `Papers.arxiv_2110_13973.two_mul_blaidsRewardVariance_le_actionObsMutualInfo`,
  `Papers.arxiv_2110_13973.two_mul_blaidsRewardVariance_le_blaidsInfoGain`,
  `Papers.arxiv_2110_13973.blaidsInfoRatio_le_half_varianceBlaidsRatio`,
  `Papers.arxiv_2110_13973.blaidsInfoRatio_le_varianceBlaidsRatio`.
- General measurable-space distortion & BLAIDS:
  `Papers.arxiv_2110_13973.measExpectedDistortionMeasure_rlPolicyDistortion_eq`,
  `Papers.arxiv_2110_13973.measBlaidsInfoGain_eq_sum_measActionObsMutualInfo`,
  `Papers.arxiv_2110_13973.two_mul_measBlaidsRewardVariance_le_measActionObsMutualInfo`,
  `Papers.arxiv_2110_13973.two_mul_measBlaidsRewardVariance_le_measBlaidsInfoGain`,
  `Papers.arxiv_2110_13973.measBlaidsInfoRatio_le_half_measVarianceBlaidsRatio`,
  `Papers.arxiv_2110_13973.measBlaidsInfoRatio_le_measVarianceBlaidsRatio`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.1 (lines 140–156): `policyValueFrom_le_optimalValueFrom`,
  `optimalClassValue_univ_eq_optimalValueFrom`, `expectedReturn_ofBandit_const`,
  `optimalValueFrom_ofBandit`.
- Section 2.4 (lines 231–244): `expectedAdvantageSum_eq_optimalValue_sub_policyValue`,
  `rlPolicyDistortion_eq_sq_expectedAdvantageSum`,
  `measExpectedDistortionMeasure_rlPolicyDistortion_eq`.
- Section 3.2 (lines 280–286): `expect_mutualInfo_cond_history_eq_condMutualInfoRVReal`,
  `blaidsInfoGain_eq_sum_actionObsMutualInfo` / `measBlaidsInfoGain_eq_sum_measActionObsMutualInfo`,
  `two_mul_blaidsRewardVariance_le_blaidsInfoGain` /
  `two_mul_measBlaidsRewardVariance_le_measBlaidsInfoGain`,
  `blaidsInfoRatio_le_half_varianceBlaidsRatio` /
  `measBlaidsInfoRatio_le_half_measVarianceBlaidsRatio`,
  `blaidsInfoRatio_le_varianceBlaidsRatio` / `measBlaidsInfoRatio_le_measVarianceBlaidsRatio`.

## Formalization Notes

General measurable-space results cover arbitrary measurable `(A, Θ, O)` under standard bounded
reward (and, on uncountable action spaces, Bellman measurability / $\varepsilon$-optimal policy
selection) guards, alongside the discrete `PMF` specializations. The Pinsker variance-BLAIDS
bounds make explicit `[0, 1]`-bounded rewards (Footnote 2) and positive expected reward variance in
the ratio inequality; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2110_13973

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := p.tsum_coe; rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), h, ENNReal.toReal_one]

section SeqOptimalityAndDistortion

variable {A O : Type*} [Fintype A] [Nonempty A] [Fintype O]

/-- Every policy's finite-horizon continuation value is bounded above by `optimalValueFrom`. -/
theorem policyValueFrom_le_optimalValueFrom (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      policyValueFrom env π rem t h ≤ optimalValueFrom env rem t h
  | 0, _, _ => by rw [policyValueFrom_zero, optimalValueFrom_zero]
  | rem + 1, t, h => by
    rw [policyValueFrom_succ_eq_sum_policyQValueFrom]
    have hq : ∀ a : A, policyQValueFrom env π rem t h a ≤ optimalValueFrom env (rem + 1) t h :=
      fun a ↦ le_trans (by
        rw [policyQValueFrom_def, optimalQValueFrom_def]
        refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        linarith [policyValueFrom_le_optimalValueFrom env π rem (t + 1) (appendHistory h a o)])
        (optimalQValueFrom_le_optimalValueFrom_succ env rem t h a)
    exact (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hq a) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul])

/-- Every policy's action-value `policyQValueFrom` is bounded above by `optimalQValueFrom`. -/
theorem policyQValueFrom_le_optimalQValueFrom (env : SeqDecisionEnv A O) (π : AgentPolicy A O)
    (rem t : ℕ) (h : ActionObsHistory A O t) (a : A) :
    policyQValueFrom env π rem t h a ≤ optimalQValueFrom env rem t h a := by
  rw [policyQValueFrom_def, optimalQValueFrom_def]
  refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  linarith [policyValueFrom_le_optimalValueFrom env π rem (t + 1) (appendHistory h a o)]

/-- Finite-horizon expected return of any policy is at most `optimalValueFrom` from `Fin.elim0`. -/
theorem expectedReturn_le_optimalValueFrom (env : SeqDecisionEnv A O) (T : ℕ)
    (π : AgentPolicy A O) :
    expectedReturn env T π ≤ optimalValueFrom env T 0 Fin.elim0 := by
  rw [expectedReturn_def]; exact policyValueFrom_le_optimalValueFrom env π T 0 Fin.elim0

/-- Deterministic backward-induction greedy optimal policy for horizon `T`. -/
def greedyOptimalPolicy (env : SeqDecisionEnv A O) (T : ℕ) : AgentPolicy A O :=
  fun t h ↦ PMF.pure (Classical.choose
    (exists_optimalQValueFrom_eq_optimalValueFrom_succ env (T - t - 1) t h))

/-- Definitional expansion of `greedyOptimalPolicy`. -/
lemma greedyOptimalPolicy_def (env : SeqDecisionEnv A O) (T : ℕ) :
    greedyOptimalPolicy env T = fun t h ↦ PMF.pure (Classical.choose
      (exists_optimalQValueFrom_eq_optimalValueFrom_succ env (T - t - 1) t h)) := by rfl

/-- Pointwise action distribution chosen by `greedyOptimalPolicy` at history `h`. -/
@[simp, grind =]
theorem greedyOptimalPolicy_apply (env : SeqDecisionEnv A O) (T t : ℕ)
    (h : ActionObsHistory A O t) :
    greedyOptimalPolicy env T t h = PMF.pure (Classical.choose
      (exists_optimalQValueFrom_eq_optimalValueFrom_succ env (T - t - 1) t h)) := by rfl

private lemma policyValueFrom_greedyOptimalPolicy_of_add_eq (env : SeqDecisionEnv A O) (T : ℕ) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t), rem + t = T →
      policyValueFrom env (greedyOptimalPolicy env T) rem t h = optimalValueFrom env rem t h
  | 0, _, _, _ => by rw [policyValueFrom_zero, optimalValueFrom_zero]
  | rem + 1, t, h, hT => by
    classical
    have hrem : T - t - 1 = rem := by omega
    set aStar : A := Classical.choose
      (exists_optimalQValueFrom_eq_optimalValueFrom_succ env rem t h)
    have haStar : optimalQValueFrom env rem t h aStar =
        optimalValueFrom env (rem + 1) t h :=
      Classical.choose_spec
        (exists_optimalQValueFrom_eq_optimalValueFrom_succ env rem t h)
    rw [policyValueFrom_succ_eq_sum_policyQValueFrom]
    have hsum : ∑ a : A, (greedyOptimalPolicy env T t h a).toReal *
        policyQValueFrom env (greedyOptimalPolicy env T) rem t h a =
        policyQValueFrom env (greedyOptimalPolicy env T) rem t h aStar := by
      rw [greedyOptimalPolicy_apply]
      simp only [hrem]
      change ∑ a : A, ((PMF.pure aStar : PMF A) a).toReal * _ = _
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hsum, policyQValueFrom_def]
    have hih : ∀ o : O,
        policyValueFrom env (greedyOptimalPolicy env T) rem (t + 1) (appendHistory h aStar o) =
          optimalValueFrom env rem (t + 1) (appendHistory h aStar o) := fun o ↦
      policyValueFrom_greedyOptimalPolicy_of_add_eq env T rem (t + 1) _ (by omega)
    simp_rw [hih, ← optimalQValueFrom_def]
    exact haStar

/-- Evaluating `greedyOptimalPolicy env (rem + t)` achieves `optimalValueFrom env rem t h`. -/
theorem policyValueFrom_greedyOptimalPolicy (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    policyValueFrom env (greedyOptimalPolicy env (rem + t)) rem t h =
      optimalValueFrom env rem t h := by
  exact policyValueFrom_greedyOptimalPolicy_of_add_eq env (rem + t) rem t h rfl

/-- Over horizon `T`, `greedyOptimalPolicy env T` achieves `optimalValueFrom env T 0 Fin.elim0`. -/
theorem expectedReturn_greedyOptimalPolicy (env : SeqDecisionEnv A O) (T : ℕ) :
    expectedReturn env T (greedyOptimalPolicy env T) = optimalValueFrom env T 0 Fin.elim0 := by
  rw [expectedReturn_def]
  exact policyValueFrom_greedyOptimalPolicy_of_add_eq env T T 0 Fin.elim0 (Nat.add_zero T)

/-- Unconstrained optimal class value `optimalClassValue env T Set.univ` equals
`optimalValueFrom env T 0 Fin.elim0`. -/
theorem optimalClassValue_univ_eq_optimalValueFrom (env : SeqDecisionEnv A O) (T : ℕ) :
    optimalClassValue env T Set.univ = optimalValueFrom env T 0 Fin.elim0 := by
  rw [optimalClassValue_def, Set.image_univ]
  exact IsGreatest.csSup_eq ⟨⟨greedyOptimalPolicy env T, expectedReturn_greedyOptimalPolicy env T⟩,
    by rintro _ ⟨π, rfl⟩; exact expectedReturn_le_optimalValueFrom env T π⟩

omit [Nonempty A] in
/-- Stationary policy continuation value in `SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward`. -/
theorem policyValueFrom_ofBandit_const {Θ : Type*} (M : BanditRewardModel Θ A O) (e : Θ)
    (π : PMF A) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      policyValueFrom (SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward) (fun _ _ ↦ π) rem t h =
        (rem : ℝ) * ∑ a : A, (π a).toReal * M.meanReward e a
  | 0, _, _ => by simp
  | rem + 1, t, h => by
    rw [policyValueFrom_succ]
    have hih : ∀ (a : A) (o : O),
        policyValueFrom (SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward) (fun _ _ ↦ π)
          rem (t + 1) (appendHistory h a o) =
          (rem : ℝ) * ∑ a' : A, (π a').toReal * M.meanReward e a' :=
      fun a o ↦ policyValueFrom_ofBandit_const M e π rem (t + 1) (appendHistory h a o)
    simp_rw [SeqDecisionEnv.obsKernel_ofBandit, SeqDecisionEnv.reward_ofBandit, hih, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul,
      ← BanditRewardModel.meanReward_def, Nat.cast_add, Nat.cast_one]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
    ring

omit [Nonempty A] in
/-- Expected `T`-step return of a stationary policy `π` in a multi-armed bandit. -/
theorem expectedReturn_ofBandit_const {Θ : Type*} (M : BanditRewardModel Θ A O) (e : Θ) (T : ℕ)
    (π : PMF A) :
    expectedReturn (SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward) T (fun _ _ ↦ π) =
      (T : ℝ) * ∑ a : A, (π a).toReal * M.meanReward e a := by
  rw [expectedReturn_def, policyValueFrom_ofBandit_const M e π T 0 Fin.elim0]

/-- Optimal continuation value over `rem` steps in a stationary multi-armed bandit. -/
theorem optimalValueFrom_ofBandit_any {Θ : Type*} (M : BanditRewardModel Θ A O) (e : Θ) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      optimalValueFrom (SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward) rem t h =
        (rem : ℝ) * M.optimalMeanReward e
  | 0, _, _ => by simp
  | rem + 1, t, h => by
    rw [optimalValueFrom_succ]
    have hih : ∀ (a : A) (o : O),
        optimalValueFrom (SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward)
          rem (t + 1) (appendHistory h a o) = (rem : ℝ) * M.optimalMeanReward e :=
      fun a o ↦ optimalValueFrom_ofBandit_any M e rem (t + 1) (appendHistory h a o)
    simp_rw [SeqDecisionEnv.obsKernel_ofBandit, SeqDecisionEnv.reward_ofBandit, hih, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul,
      ← BanditRewardModel.meanReward_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · have hle := M.meanReward_le_optimalMeanReward e a; push_cast; linarith
    · obtain ⟨a, ha⟩ := M.exists_meanReward_eq_optimalMeanReward e
      refine le_trans ?_ (Finset.le_sup'
        (fun a' ↦ M.meanReward e a' + (rem : ℝ) * M.optimalMeanReward e) (Finset.mem_univ a))
      rw [ha]; push_cast; linarith

/-- Optimal `T`-step value from `Fin.elim0` in a stationary multi-armed bandit. -/
theorem optimalValueFrom_ofBandit {Θ : Type*} (M : BanditRewardModel Θ A O) (e : Θ) (T : ℕ) :
    optimalValueFrom (SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward) T 0 Fin.elim0 =
      (T : ℝ) * M.optimalMeanReward e := by
  exact optimalValueFrom_ofBandit_any M e T 0 Fin.elim0

/-- Finite-horizon performance-difference identity: expected cumulative optimal-advantage sum along
`π_χ` equals `optimalValueFrom env rem t h - policyValueFrom env π_χ rem t h`. -/
theorem expectedAdvantageSum_eq_optimalValue_sub_policyValue (env : SeqDecisionEnv A O)
    (π_χ : AgentPolicy A O) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      expectedAdvantageSum env π_χ rem t h =
        optimalValueFrom env rem t h - policyValueFrom env π_χ rem t h
  | 0, _, _ => by rw [expectedAdvantageSum_zero, optimalValueFrom_zero, policyValueFrom_zero,
      sub_self]
  | rem + 1, t, h => by
    rw [expectedAdvantageSum_succ, policyValueFrom_succ]
    have hinner : ∀ a : A,
        (optimalValueFrom env (rem + 1) t h - optimalQValueFrom env rem t h a) +
          ∑ o : O, (env.obsKernel t h a o).toReal *
            expectedAdvantageSum env π_χ rem (t + 1) (appendHistory h a o) =
          optimalValueFrom env (rem + 1) t h -
            ∑ o : O, (env.obsKernel t h a o).toReal *
              (env.reward t h a o + policyValueFrom env π_χ rem (t + 1) (appendHistory h a o)) := by
      intro a
      simp_rw [expectedAdvantageSum_eq_optimalValue_sub_policyValue env π_χ rem (t + 1),
        optimalQValueFrom_def, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one,
      one_mul]

/-- Reinforcement-learning target-policy distortion equals the squared expected cumulative
optimal-advantage sum along `π_χ`. -/
theorem rlPolicyDistortion_eq_sq_expectedAdvantageSum (env : SeqDecisionEnv A O)
    (π_χ : AgentPolicy A O) (rem t : ℕ) (h : ActionObsHistory A O t) :
    rlPolicyDistortion env rem t h π_χ = expectedAdvantageSum env π_χ rem t h ^ 2 := by
  rw [rlPolicyDistortion_def env rem t h π_χ, expectedAdvantageSum_eq_optimalValue_sub_policyValue]

/-- From the initial empty history `Fin.elim0`, the squared performance shortfall between the
unconstrained optimal value `optimalClassValue env T Set.univ` and `expectedReturn env T π_χ`
equals the squared expected cumulative optimal-advantage sum along `π_χ`. -/
theorem optimalClassValue_sub_expectedReturn_sq_eq_expectedAdvantageSum (env : SeqDecisionEnv A O)
    (T : ℕ) (π_χ : AgentPolicy A O) :
    (optimalClassValue env T Set.univ - expectedReturn env T π_χ) ^ 2 =
      expectedAdvantageSum env π_χ T 0 Fin.elim0 ^ 2 := by
  rw [optimalClassValue_univ_eq_optimalValueFrom env T, expectedReturn_def,
    expectedAdvantageSum_eq_optimalValue_sub_policyValue]

/-- Discrete posterior-channel expected target-policy distortion equals the expected squared
cumulative advantage sum. -/
theorem expectedDistortion_rlPolicyDistortion_eq {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    (p : PMF Θ) (W : InformationTheory.DiscreteChannel Θ Ξ) (envOf : Θ → SeqDecisionEnv A O)
    (policyOf : Ξ → AgentPolicy A O) (rem t : ℕ) (h : ActionObsHistory A O t) :
    InformationTheory.expectedDistortion p W
        (fun e χ ↦ rlPolicyDistortion (envOf e) rem t h (policyOf χ)) =
      ∑ e : Θ, ∑ χ : Ξ, (p e).toReal * (W e χ).toReal *
        expectedAdvantageSum (envOf e) (policyOf χ) rem t h ^ 2 := by
  rw [InformationTheory.expectedDistortion_def]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun χ _ ↦ by
    rw [rlPolicyDistortion_eq_sq_expectedAdvantageSum]

/-- Measure-theoretic expected target-policy distortion equals the Bochner integral of the squared
cumulative advantage sum. -/
theorem expectedDistortionMeasure_rlPolicyDistortion_eq {Θ Ξ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ξ] (ρ : Measure (Θ × Ξ)) (envOf : Θ → SeqDecisionEnv A O)
    (policyOf : Ξ → AgentPolicy A O) (rem t : ℕ) (h : ActionObsHistory A O t) :
    expectedDistortionMeasure ρ
        (fun z ↦ rlPolicyDistortion (envOf z.1) rem t h (policyOf z.2)) =
      ∫ z, expectedAdvantageSum (envOf z.1) (policyOf z.2) rem t h ^ 2 ∂ρ := by
  rw [expectedDistortionMeasure_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    rlPolicyDistortion_eq_sq_expectedAdvantageSum (envOf z.1) (policyOf z.2) rem t h)

end SeqOptimalityAndDistortion

section BlaidsVarianceBound

private lemma mul_negMulLog_div_eq {a c : ℝ} (hc : c ≠ 0) :
    c * Real.negMulLog (a / c) = a * Real.log (c / a) := by
  simp only [Real.negMulLog_def]
  rw [← inv_div, Real.log_inv]
  field_simp

private lemma map_prodMk_real_eq_zero {Ω δ γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} {U : Ω → δ} {H : Ω → γ} (hU : Measurable U) (hH : Measurable H)
    {h : γ} (hs : P (H ⁻¹' {h}) = 0) (u : δ) :
    (P.map fun ω ↦ (U ω, H ω)).real {(u, h)} = 0 := by
  have hle : (P.map fun ω ↦ (U ω, H ω)) {(u, h)} ≤ P (H ⁻¹' {h}) := by
    rw [Measure.map_apply (hU.prodMk hH) (measurableSet_singleton (u, h))]
    exact measure_mono fun ω hω ↦ by simpa using (Prod.mk.inj hω).2
  simp [Measure.real_def, nonpos_iff_eq_zero.mp (hle.trans_eq hs)]

private lemma mul_shannonEntropyReal_cond_map_eq {Ω α γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → α} {H : Ω → γ}
    (hU : Measurable U) (hH : Measurable H) (h : γ) (hs : P (H ⁻¹' {h}) ≠ 0) :
    P.real (H ⁻¹' {h}) *
        InformationTheory.shannonEntropyReal ((P[|H ⁻¹' {h}]).map U) =
      ∑ u : α, (P.map fun ω ↦ (U ω, H ω)).real {(u, h)} *
        Real.log ((P.map fun ω ↦ (U ω, H ω)).snd.real {h} /
          (P.map fun ω ↦ (U ω, H ω)).real {(u, h)}) := by
  set s : Set Ω := H ⁻¹' {h}
  have hms : MeasurableSet s := hH (measurableSet_singleton h)
  have hs_pos : 0 < P.real s := ENNReal.toReal_pos hs (measure_ne_top P s)
  rw [InformationTheory.shannonEntropyReal_def, Finset.mul_sum]
  have hsnd : (P.map fun ω ↦ (U ω, H ω)).snd.real {h} = P.real s := by
    rw [Measure.snd_map_prodMk hU hH, Measure.real_def,
      Measure.map_apply hH (measurableSet_singleton h), ← Measure.real_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcond : ((P[|s]).map U).real {u} =
      (P.map fun ω ↦ (U ω, H ω)).real {(u, h)} / P.real s := by
    rw [Measure.real_def, Measure.map_apply hU (measurableSet_singleton u),
      ProbabilityTheory.cond_apply hms P (U ⁻¹' {u}), ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.real_def, Measure.map_apply (hU.prodMk hH) (measurableSet_singleton (u, h))]
    have hpre : (fun ω ↦ (U ω, H ω)) ⁻¹' {(u, h)} = s ∩ U ⁻¹' {u} := by ext ω; simp [s, and_comm]
    rw [hpre, Measure.real_def, inv_mul_eq_div]
  rw [hcond, hsnd, mul_negMulLog_div_eq hs_pos.ne']

/-- Integrating history-sliced mutual information $\mathbb{I}(X; Y \mid H = h)$ over the marginal
distribution of a finite random variable $H$ recovers `InformationTheory.condMutualInfoRVReal`. -/
theorem expect_mutualInfo_cond_history_eq_condMutualInfoRVReal
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {H : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hH : Measurable H) :
    ∑ h : γ, P.real (H ⁻¹' {h}) *
        (InformationTheory.mutualInfo ((P[|H ⁻¹' {h}]).map fun ω ↦ (X ω, Y ω))).toReal =
      InformationTheory.condMutualInfoRVReal X Y H P := by
  rw [InformationTheory.condMutualInfoRVReal_def, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyReal_def, InformationTheory.condEntropyReal_def,
    InformationTheory.condEntropyReal_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hs : P (H ⁻¹' {h}) = 0
  · have hs_real : P.real (H ⁻¹' {h}) = 0 := by simp [Measure.real_def, hs]
    simp_rw [hs_real, zero_mul, map_prodMk_real_eq_zero hX hH hs,
      map_prodMk_real_eq_zero hY hH hs, map_prodMk_real_eq_zero (hX.prodMk hY) hH hs,
      zero_mul, Finset.sum_const_zero, add_zero, sub_self]
  · have hprob_cond : IsProbabilityMeasure (P[|H ⁻¹' {h}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hs
    let ρ_h : Measure (α × β) := (P[|H ⁻¹' {h}]).map fun ω ↦ (X ω, Y ω)
    have _ : IsProbabilityMeasure ρ_h :=
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY).aemeasurable).mpr hprob_cond
    change P.real (H ⁻¹' {h}) * (InformationTheory.mutualInfo ρ_h).toReal = _
    rw [InformationTheory.toReal_mutualInfo_eq ρ_h, mul_sub, mul_add,
      show ρ_h.fst = (P[|H ⁻¹' {h}]).map X from Measure.fst_map_prodMk hX hY,
      show ρ_h.snd = (P[|H ⁻¹' {h}]).map Y from Measure.snd_map_prodMk hX hY,
      mul_shannonEntropyReal_cond_map_eq P hX hH h hs,
      mul_shannonEntropyReal_cond_map_eq P hY hH h hs,
      mul_shannonEntropyReal_cond_map_eq P (hX.prodMk hY) hH h hs]

/-- Joint probability mass function of $(\chi, O_{t+1})$ under posterior `p`, target channel `W`,
and fixed action `a`. -/
def blaidsActionObsJointPMF {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) : PMF (A × O) :=
  (InformationTheory.channelJointPMF p W).bind fun ez ↦
    (M.obsDist ez.1 a).map fun o ↦ (ez.2, o)

/-- Definitional expansion of `blaidsActionObsJointPMF`. -/
lemma blaidsActionObsJointPMF_def {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsActionObsJointPMF M p W a = (InformationTheory.channelJointPMF p W).bind fun ez ↦
      (M.obsDist ez.1 a).map fun o ↦ (ez.2, o) := by rfl

/-- Real-valued probability mass of `(a_tar, o)` under `blaidsActionObsJointPMF`. -/
@[simp, grind =]
theorem toReal_blaidsActionObsJointPMF_apply {Θ A O : Type*} [Fintype Θ]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) (o : O) :
    (blaidsActionObsJointPMF M p W a (a_tar, o)).toReal =
      ∑ e : Θ, (p e).toReal * (W e a_tar).toReal * (M.obsDist e a o).toReal := by
  classical
  have h1 := toReal_blaidsTargetObsJointPMF_apply M p W (PMF.pure a) a_tar a o
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one] at h1
  rw [← h1]; congr 1
  rw [blaidsActionObsJointPMF_def, blaidsTargetObsJointPMF_def, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun ez ↦ ?_
  congr 1
  rw [PMF.bind_apply, tsum_eq_single a]
  · simp [PMF.pure_apply, PMF.map_apply]
  · intro a' ha'; simp [PMF.pure_apply, Ne.symm ha']

/-- Mutual information $\mathbb{I}(\chi; O_{t+1} \mid A_t = a, H_t)$ (in nats) when arm `a` is
selected. -/
def actionObsMutualInfo {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) : ℝ :=
  (InformationTheory.mutualInfo (blaidsActionObsJointPMF M p W a).toMeasure).toReal

/-- Definitional expansion of `actionObsMutualInfo`. -/
lemma actionObsMutualInfo_def {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    actionObsMutualInfo M p W a =
      (InformationTheory.mutualInfo (blaidsActionObsJointPMF M p W a).toMeasure).toReal := by rfl

/-- Action-conditioned mutual information `actionObsMutualInfo` is always nonnegative. -/
theorem actionObsMutualInfo_nonneg {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    0 ≤ actionObsMutualInfo M p W a := by
  rw [actionObsMutualInfo_def M p W a]; exact ENNReal.toReal_nonneg

private lemma fst_real_singleton_eq {α β : Type*} [Fintype β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF (α × β)) (x : α) :
    q.toMeasure.fst.real {x} = ∑ y : β, (q (x, y)).toReal := by
  rw [Measure.real_def, Measure.fst_apply (measurableSet_singleton x),
    show Prod.fst ⁻¹' ({x} : Set α) =
      ((({x} : Finset α) ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun y _ ↦ q.toMeasure_apply_singleton (x, y)
    (measurableSet_singleton _) ▸ rfl

private lemma snd_real_singleton_eq {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF (α × β)) (y : β) :
    q.toMeasure.snd.real {y} = ∑ x : α, (q (x, y)).toReal := by
  rw [Measure.real_def, Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set β) =
      (((Finset.univ : Finset α) ×ˢ ({y} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun x _ ↦ q.toMeasure_apply_singleton (x, y)
    (measurableSet_singleton _) ▸ rfl

/-- Because $A_t \sim \pi$ is conditionally independent of $(\mathcal{E}, \chi)$ given $H_t$,
`blaidsInfoGain` decomposes as the $\pi$-weighted expectation of `actionObsMutualInfo`. -/
theorem blaidsInfoGain_eq_sum_actionObsMutualInfo {Θ A O : Type*}
    [Finite Θ] [Fintype A] [Finite O]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsInfoGain M p W π = ∑ a : A, (π a).toReal * actionObsMutualInfo M p W a := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  let _ : Fintype O := Fintype.ofFinite O
  set J := blaidsTargetObsJointPMF M p W π
  set Ja := fun a : A ↦ blaidsActionObsJointPMF M p W a
  have hpoint : ∀ (a_tar a : A) (o : O),
      (J (a_tar, (a, o))).toReal = (π a).toReal * (Ja a (a_tar, o)).toReal := fun a_tar a o ↦ by
    rw [toReal_blaidsTargetObsJointPMF_apply, toReal_blaidsActionObsJointPMF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hfst_eq : ∀ (a a_tar : A),
      (Ja a).toMeasure.fst.real {a_tar} = (InformationTheory.channelOutputPMF p W a_tar).toReal :=
    fun a a_tar ↦ by
      rw [fst_real_singleton_eq, InformationTheory.toReal_channelOutputPMF_apply]
      simp_rw [Ja, toReal_blaidsActionObsJointPMF_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_pmf_toReal_eq_one, mul_one]
  have hJ_fst : ∀ a_tar : A,
      J.toMeasure.fst.real {a_tar} = (InformationTheory.channelOutputPMF p W a_tar).toReal :=
    fun a_tar ↦ by
      rw [fst_real_singleton_eq, Fintype.sum_prod_type]
      simp_rw [hpoint, ← Finset.mul_sum, ← fst_real_singleton_eq, hfst_eq, ← Finset.sum_mul,
        sum_pmf_toReal_eq_one, one_mul]
  have hJ_snd : ∀ (a : A) (o : O),
      J.toMeasure.snd.real {(a, o)} = (π a).toReal * (Ja a).toMeasure.snd.real {o} :=
    fun a o ↦ by
      rw [snd_real_singleton_eq, snd_real_singleton_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a_tar _ ↦ hpoint a_tar a o
  have hJa_sum : ∀ a : A, ∑ a_tar : A, ∑ o : O, (Ja a (a_tar, o)).toReal = 1 := fun a ↦
    (Fintype.sum_prod_type fun z : A × O ↦ (Ja a z).toReal).symm.trans
      (sum_pmf_toReal_eq_one (Ja a))
  have hJa_snd_sum : ∀ a : A, ∑ o : O, (Ja a).toMeasure.snd.real {o} = 1 := fun a ↦ by
    simp_rw [snd_real_singleton_eq]; rw [Finset.sum_comm]; exact hJa_sum a
  rw [blaidsInfoGain_def, InformationTheory.toReal_mutualInfo_eq J.toMeasure]
  have hH_fst : InformationTheory.shannonEntropyReal J.toMeasure.fst =
      ∑ a : A, (π a).toReal * InformationTheory.shannonEntropyReal (Ja a).toMeasure.fst := by
    have hc : ∀ a : A, InformationTheory.shannonEntropyReal (Ja a).toMeasure.fst =
        InformationTheory.shannonEntropyReal J.toMeasure.fst := fun a ↦ by
      rw [InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def]
      exact Finset.sum_congr rfl fun a_tar _ ↦ by rw [hfst_eq, hJ_fst]
    simp_rw [hc, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
  have hH_snd : InformationTheory.shannonEntropyReal J.toMeasure.snd =
      (∑ a : A, (π a).toReal * InformationTheory.shannonEntropyReal (Ja a).toMeasure.snd) +
        ∑ a : A, Real.negMulLog (π a).toReal := by
    rw [InformationTheory.shannonEntropyReal_def, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [InformationTheory.shannonEntropyReal_def]
    simp_rw [hJ_snd a, Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hJa_snd_sum a, one_mul, ← Finset.mul_sum]; ring
  have hH_joint : InformationTheory.shannonEntropyReal J.toMeasure =
      (∑ a : A, (π a).toReal * InformationTheory.shannonEntropyReal (Ja a).toMeasure) +
        ∑ a : A, Real.negMulLog (π a).toReal := by
    rw [InformationTheory.shannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hr : ∀ (a_tar : A) (o : O), J.toMeasure.real {(a_tar, (a, o))} =
        (π a).toReal * (Ja a (a_tar, o)).toReal := fun a_tar o ↦ by
      rw [Measure.real_def, J.toMeasure_apply_singleton _ (measurableSet_singleton _), hpoint]
    have hra : ∀ (a_tar : A) (o : O), (Ja a).toMeasure.real {(a_tar, o)} =
        (Ja a (a_tar, o)).toReal := fun a_tar o ↦ by
      rw [Measure.real_def, (Ja a).toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [InformationTheory.shannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [hr, hra, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [hJa_sum a, one_mul]; ring
  rw [hH_fst, hH_snd, hH_joint]
  have hcomb :
      (∑ a : A, (π a).toReal * InformationTheory.shannonEntropyReal (Ja a).toMeasure.fst) +
        ((∑ a : A, (π a).toReal * InformationTheory.shannonEntropyReal (Ja a).toMeasure.snd) +
          ∑ a : A, Real.negMulLog (π a).toReal) -
        ((∑ a : A, (π a).toReal * InformationTheory.shannonEntropyReal (Ja a).toMeasure) +
          ∑ a : A, Real.negMulLog (π a).toReal) =
        ∑ a : A, (π a).toReal * actionObsMutualInfo M p W a := by
    simp_rw [actionObsMutualInfo_def, InformationTheory.toReal_mutualInfo_eq, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  exact hcomb

/-- Finite-alphabet Pinsker expectation inequality: for any `u, v : PMF O` with `u ≪ v` and any
`[0, 1]`-valued `f : O → ℝ`, twice the squared expectation difference is bounded by
`InformationTheory.discreteKLDiv`. -/
theorem two_mul_sq_expect_sub_le_discreteKLDiv {O : Type*} [Fintype O] (u v : PMF O)
    {f : O → ℝ} (hf : ∀ o, f o ∈ Set.Icc (0 : ℝ) 1) (huv : ∀ o, v o = 0 → u o = 0) :
    2 * ((∑ o : O, (u o).toReal * f o) - ∑ o : O, (v o).toReal * f o) ^ 2 ≤
      InformationTheory.discreteKLDiv (fun o ↦ (u o).toReal) (fun o ↦ (v o).toReal) := by
  classical
  let _ : MeasurableSpace O := ⊤
  have _ : MeasurableSingletonClass O := ⟨fun _ ↦ trivial⟩
  let μ : Measure O := u.toMeasure
  let ν : Measure O := v.toMeasure
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun o ho ↦ ?_
    have hle : ν {o} ≤ ν s :=
      measure_mono (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ho))
    rw [v.toMeasure_apply_singleton o trivial] at hle
    rw [u.toMeasure_apply_singleton o trivial, huv o (nonpos_iff_eq_zero.mp (hle.trans_eq hs0))]
  have hkl_ne_top : InformationTheory.klDiv μ ν ≠ ∞ :=
    InformationTheory.klDiv_ne_top hac Integrable.of_finite
  have hkl_eq : (InformationTheory.klDiv μ ν).toReal =
      InformationTheory.discreteKLDiv (fun o ↦ (u o).toReal) (fun o ↦ (v o).toReal) := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
      integral_fintype Integrable.of_finite, InformationTheory.discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [smul_eq_mul]
    have hu_r : μ.real {o} = (u o).toReal := by
      rw [Measure.real_def, u.toMeasure_apply_singleton o trivial]
    have hv_r : ν.real {o} = (v o).toReal := by
      rw [Measure.real_def, v.toMeasure_apply_singleton o trivial]
    rw [hu_r]
    by_cases hu0 : (u o).toReal = 0
    · simp [hu0]
    · have hv_ne : ν {o} ≠ 0 := by
        rw [v.toMeasure_apply_singleton o trivial]
        exact fun h ↦ hu0 (by simp [huv o h])
      rw [Measure.llr_eq_log_real_div_real_singleton μ ν o hv_ne (measure_ne_top _ _), hu_r, hv_r]
  set S : Finset O := Finset.univ.filter fun o ↦ (v o).toReal ≤ (u o).toReal
  have hl1 : ∑ o : O, |(u o).toReal - (v o).toReal| =
      2 * (μ.real (S : Set O) - ν.real (S : Set O)) := by
    rw [ProbabilityTheory.l1Dist_eq_two_mul_sum_filter_of_sum_eq
      (p := fun o ↦ (v o).toReal) (q := fun o ↦ (u o).toReal)
      (by rw [sum_pmf_toReal_eq_one, sum_pmf_toReal_eq_one])]
    have hS : ∀ w : PMF O, w.toMeasure.real (S : Set O) = ∑ o ∈ S, (w o).toReal := fun w ↦ by
      rw [Measure.real_def, ← sum_measure_singleton,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun o _ ↦
        congrArg ENNReal.toReal (w.toMeasure_apply_singleton o trivial)
    rw [hS u, hS v, ← Finset.sum_sub_distrib]
  have hdiff : |(∑ o : O, (u o).toReal * f o) - ∑ o : O, (v o).toReal * f o| ≤
      μ.real (S : Set O) - ν.real (S : Set O) := by
    have hshift : (∑ o : O, (u o).toReal * f o) - ∑ o : O, (v o).toReal * f o =
        ∑ o : O, ((u o).toReal - (v o).toReal) * (f o - 1 / 2) := by
      have h0 : ∑ o : O, ((u o).toReal - (v o).toReal) * (1 / 2 : ℝ) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_pmf_toReal_eq_one,
          sum_pmf_toReal_eq_one, sub_self, zero_mul]
      rw [← sub_zero (_ - _), ← h0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ by ring
    rw [hshift]
    calc |∑ o : O, ((u o).toReal - (v o).toReal) * (f o - 1 / 2)|
        ≤ ∑ o : O, |((u o).toReal - (v o).toReal) * (f o - 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ o : O, |(u o).toReal - (v o).toReal| * (1 / 2) := by
          refine Finset.sum_le_sum fun o _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [(hf o).1], by linarith [(hf o).2]⟩) (abs_nonneg _)
      _ = μ.real (S : Set O) - ν.real (S : Set O) := by
          rw [← Finset.sum_mul, hl1]; ring
  have habs_sq : ((∑ o : O, (u o).toReal * f o) - ∑ o : O, (v o).toReal * f o) ^ 2 ≤
      (μ.real (S : Set O) - ν.real (S : Set O)) ^ 2 := by
    rw [← sq_abs ((∑ o : O, (u o).toReal * f o) - ∑ o : O, (v o).toReal * f o)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hpinsker : 2 * (μ.real (S : Set O) - ν.real (S : Set O)) ^ 2 ≤
      (InformationTheory.klDiv μ ν).toReal := by
    have hle := ENNReal.toReal_mono hkl_ne_top
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) (s := (S : Set O)) trivial)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  linarith

private def blaidsMarginalObsPMF {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (a : A) : PMF O := p.bind fun e ↦ M.obsDist e a

private lemma toReal_blaidsMarginalObsPMF_apply {Θ A O : Type*} [Fintype Θ]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) (a : A) (o : O) :
    (blaidsMarginalObsPMF M p a o).toReal =
      ∑ e : Θ, (p e).toReal * (M.obsDist e a o).toReal := by
  rw [blaidsMarginalObsPMF, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun e _ ↦ ENNReal.mul_ne_top (p.apply_ne_top e)
      ((M.obsDist e a).apply_ne_top o))]
  exact Finset.sum_congr rfl fun e _ ↦ ENNReal.toReal_mul

private def blaidsCondObsChannel {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    InformationTheory.DiscreteChannel A O := fun a_tar ↦
  if hq : InformationTheory.channelOutputPMF p W a_tar = 0 then
    blaidsMarginalObsPMF M p a
  else
    PMF.ofFintype (fun o ↦ blaidsActionObsJointPMF M p W a (a_tar, o) /
      InformationTheory.channelOutputPMF p W a_tar) (by
      have hsum : ∑ o : O, blaidsActionObsJointPMF M p W a (a_tar, o) =
          InformationTheory.channelOutputPMF p W a_tar := by
        rw [InformationTheory.channelOutputPMF_apply_fintype]
        have h1 : ∀ o : O, blaidsActionObsJointPMF M p W a (a_tar, o) =
            ∑ e : Θ, p e * W e a_tar * M.obsDist e a o := fun o ↦ by
          rw [← ENNReal.ofReal_toReal ((blaidsActionObsJointPMF M p W a).apply_ne_top _),
            toReal_blaidsActionObsJointPMF_apply, ENNReal.ofReal_sum_of_nonneg
              (fun _ _ ↦ by positivity)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal (p.apply_ne_top e),
            ENNReal.ofReal_toReal ((W e).apply_ne_top a_tar),
            ENNReal.ofReal_toReal ((M.obsDist e a).apply_ne_top o)]
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have ho : ∑ o : O, M.obsDist e a o = 1 := by
          simpa [tsum_fintype] using (M.obsDist e a).tsum_coe
        rw [← Finset.mul_sum, ho, mul_one]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum]
      exact ENNReal.mul_inv_cancel hq ((InformationTheory.channelOutputPMF p W).apply_ne_top a_tar))

private lemma channelJointPMF_blaidsCondObsChannel {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    InformationTheory.channelJointPMF (InformationTheory.channelOutputPMF p W)
      (blaidsCondObsChannel M p W a) = blaidsActionObsJointPMF M p W a := by
  ext ⟨a_tar, o⟩
  rw [InformationTheory.channelJointPMF_apply, blaidsCondObsChannel]
  split_ifs with hq
  · rw [hq, zero_mul]
    have hq_real : (InformationTheory.channelOutputPMF p W a_tar).toReal = 0 := by simp [hq]
    rw [InformationTheory.toReal_channelOutputPMF_apply] at hq_real
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hq_real
    have h0 : (blaidsActionObsJointPMF M p W a (a_tar, o)).toReal = 0 := by
      rw [toReal_blaidsActionObsJointPMF_apply]
      exact Finset.sum_eq_zero fun e he ↦ by rw [hall e he, zero_mul]
    exact (((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right
      ((blaidsActionObsJointPMF M p W a).apply_ne_top _)).symm
  · rw [PMF.ofFintype_apply, div_eq_mul_inv, mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel hq ((InformationTheory.channelOutputPMF p W).apply_ne_top a_tar),
      mul_one]

private lemma channelOutputPMF_blaidsCondObsChannel {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    InformationTheory.channelOutputPMF (InformationTheory.channelOutputPMF p W)
      (blaidsCondObsChannel M p W a) = blaidsMarginalObsPMF M p a := by
  rw [← InformationTheory.map_snd_channelJointPMF, channelJointPMF_blaidsCondObsChannel,
    blaidsActionObsJointPMF_def, PMF.map_bind]
  have hcomp : ∀ ez : Θ × A,
      ((M.obsDist ez.1 a).map fun o ↦ (ez.2, o)).map Prod.snd = M.obsDist ez.1 a := fun ez ↦ by
    rw [PMF.map_comp]; exact PMF.map_id _
  simp_rw [hcomp]
  conv_rhs =>
    rw [blaidsMarginalObsPMF, ← InformationTheory.map_fst_channelJointPMF p W, PMF.bind_map]
  rfl

/-- For `[0, 1]`-bounded rewards, twice `blaidsRewardVariance` is bounded above by
`actionObsMutualInfo`. -/
theorem two_mul_blaidsRewardVariance_le_actionObsMutualInfo {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Fintype O]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A)
    (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    2 * blaidsRewardVariance M p W a ≤ actionObsMutualInfo M p W a := by
  rw [actionObsMutualInfo_def, ← channelJointPMF_blaidsCondObsChannel M p W a,
    InformationTheory.toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    InformationTheory.channelMutualInfoNat_eq_sum_discreteKLDiv,
    channelOutputPMF_blaidsCondObsChannel, blaidsRewardVariance_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun a_tar _ ↦ ?_
  rw [mul_left_comm]
  by_cases hq : InformationTheory.channelOutputPMF p W a_tar = 0
  · simp [hq]
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hq_ne : (InformationTheory.channelOutputPMF p W a_tar).toReal ≠ 0 :=
      (ENNReal.toReal_pos hq ((InformationTheory.channelOutputPMF p W).apply_ne_top a_tar)).ne'
    have hu_apply : ∀ o : O, (blaidsCondObsChannel M p W a a_tar o).toReal =
        (blaidsActionObsJointPMF M p W a (a_tar, o)).toReal /
          (InformationTheory.channelOutputPMF p W a_tar).toReal := fun o ↦ by
      simp [blaidsCondObsChannel, hq, ENNReal.toReal_div]
    have hexp_u : ∑ o : O, (blaidsCondObsChannel M p W a a_tar o).toReal * M.obsReward a o =
        blaidsCondMeanReward M p W a_tar a := by
      rw [blaidsCondMeanReward_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne]
      simp_rw [hu_apply, div_mul_eq_mul_div, ← Finset.sum_div,
        toReal_blaidsActionObsJointPMF_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun e _ ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← BanditRewardModel.meanReward_def]
    have hexp_v : ∑ o : O, (blaidsMarginalObsPMF M p a o).toReal * M.obsReward a o =
        blaidsUncondMeanReward M p a := by
      rw [blaidsUncondMeanReward_def]
      simp_rw [toReal_blaidsMarginalObsPMF_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← BanditRewardModel.meanReward_def]
    have hac : ∀ o : O, blaidsMarginalObsPMF M p a o = 0 →
        blaidsCondObsChannel M p W a a_tar o = 0 := fun o hv0 ↦ by
      have hv_r : (blaidsMarginalObsPMF M p a o).toReal = 0 := by simp [hv0]
      rw [toReal_blaidsMarginalObsPMF_apply] at hv_r
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hv_r
      have hu_r : (blaidsCondObsChannel M p W a a_tar o).toReal = 0 := by
        rw [hu_apply, toReal_blaidsActionObsJointPMF_apply,
          Finset.sum_eq_zero fun e he ↦ by rw [mul_right_comm, hall e he, zero_mul], zero_div]
      exact ((ENNReal.toReal_eq_zero_iff _).mp hu_r).resolve_right
        ((blaidsCondObsChannel M p W a a_tar).apply_ne_top o)
    conv_lhs => rw [← hexp_u, ← hexp_v]
    exact two_mul_sq_expect_sub_le_discreteKLDiv _ _ (hR a) hac

/-- For `[0, 1]`-bounded rewards, twice the policy-averaged reward variance is bounded above by
`blaidsInfoGain`. -/
theorem two_mul_blaidsRewardVariance_le_blaidsInfoGain {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Fintype O]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A)
    (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) :
    2 * ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a ≤ blaidsInfoGain M p W π := by
  rw [blaidsInfoGain_eq_sum_actionObsMutualInfo, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (two_mul_blaidsRewardVariance_le_actionObsMutualInfo M p W hR a) ENNReal.toReal_nonneg

/-- Tighter Pinsker ratio bound: for `[0, 1]` rewards and positive expected reward variance,
`blaidsInfoRatio` is at most half of `varianceBlaidsRatio`. -/
theorem blaidsInfoRatio_le_half_varianceBlaidsRatio {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Fintype O]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A)
    (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a) :
    blaidsInfoRatio M p W π ≤ varianceBlaidsRatio M p W π / 2 := by
  rw [blaidsInfoRatio_def, varianceBlaidsRatio_def, div_div, mul_comm _ (2 : ℝ)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (two_mul_blaidsRewardVariance_le_blaidsInfoGain M p W π hR)

/-- Variance-BLAIDS upper bound on `blaidsInfoRatio` for `[0, 1]`-bounded rewards. -/
theorem blaidsInfoRatio_le_varianceBlaidsRatio {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Fintype O]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A)
    (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a) :
    blaidsInfoRatio M p W π ≤ varianceBlaidsRatio M p W π := by
  have hhalf := blaidsInfoRatio_le_half_varianceBlaidsRatio M p W π hR hvar
  have hnn : 0 ≤ varianceBlaidsRatio M p W π := by
    rw [varianceBlaidsRatio_def]; exact div_nonneg (sq_nonneg _) hvar.le
  linarith

end BlaidsVarianceBound

section MeasSeqOptimalityAndDistortion

/-- Measure-theoretic expected RL target-policy distortion equals the Bochner integral of the
squared cumulative advantage sum. -/
theorem measExpectedDistortionMeasure_rlPolicyDistortion_eq {A O Θ Ξ : Type*} [MeasurableSpace A]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace Ξ] [Nonempty A]
    (ρ : Measure (Θ × Ξ)) (envOf : Θ → MeasSeqDecisionEnv A O)
    (policyOf : Ξ → MeasAgentPolicy A O) {B : Θ → ℝ}
    (hB : ∀ e t h a o, |(envOf e).reward t h a o| ≤ B e)
    (hopt : ∀ e rem t, Measurable (measOptimalValueFrom (envOf e) rem t))
    (rem t : ℕ) (h : ActionObsHistory A O t) :
    expectedDistortionMeasure ρ
        (fun z ↦ measRlPolicyDistortion (envOf z.1) rem t h (policyOf z.2)) =
      ∫ z, measExpectedAdvantageSum (envOf z.1) (policyOf z.2) rem t h ^ 2 ∂ρ := by
  rw [expectedDistortionMeasure_def]
  exact integral_congr_ae (ae_of_all _ fun z ↦
    measRlPolicyDistortion_eq_sq_expectedAdvantageSum (envOf z.1) (policyOf z.2) (hB z.1)
      (hopt z.1) rem t h)

end MeasSeqOptimalityAndDistortion

section MeasBlaidsVarianceBound

private lemma klFun_le_of_le {y c : ℝ} (hy0 : 0 ≤ y) (hyc : y ≤ c) (hc : 1 ≤ c) :
    InformationTheory.klFun y ≤ c * Real.log c + 1 := by
  rw [InformationTheory.klFun_apply]
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  rcases le_total y 1 with hy1 | hy1
  · have hmul : y * Real.log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0 (Real.log_nonpos hy0 hy1)
    nlinarith [mul_nonneg (zero_le_one.trans hc) hlogc]
  · have hlog : Real.log y ≤ Real.log c := Real.log_le_log (zero_lt_one.trans_le hy1) hyc
    nlinarith [mul_le_mul hyc hlog (Real.log_nonneg hy1) (zero_le_one.trans hc)]

private lemma klDiv_ne_top_of_le_smul {O : Type*} [MeasurableSpace O] (u v : Measure O)
    [IsFiniteMeasure u] [IsFiniteMeasure v] {c : ℝ} (hc : 1 ≤ c)
    (hle : u ≤ ENNReal.ofReal c • v) :
    InformationTheory.klDiv u v ≠ ⊤ := by
  have hac : u ≪ v := Measure.AbsolutelyContinuous.mk fun s hs hv ↦ by
    have h1 := Measure.le_iff.mp hle s hs
    simp only [smul_apply, smul_eq_mul, hv, mul_zero, nonpos_iff_eq_zero] at h1
    exact h1
  have hrn_le : ∀ᵐ x ∂v, u.rnDeriv v x ≤ ENNReal.ofReal c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv u v) ?_
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv hac, lintegral_const, Measure.restrict_apply_univ]
    exact (Measure.le_iff.mp hle s hs).trans_eq (by simp)
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c * Real.log c + 1))
      (measure_ne_top v Set.univ)) ?_
  calc ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (u.rnDeriv v x).toReal) ∂v
      ≤ ∫⁻ _, ENNReal.ofReal (c * Real.log c + 1) ∂v := by
        refine lintegral_mono_ae ?_
        filter_upwards [hrn_le] with x hx_le
        refine ENNReal.ofReal_le_ofReal (klFun_le_of_le ENNReal.toReal_nonneg ?_ hc)
        exact ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans hc) hx_le
    _ = ENNReal.ofReal (c * Real.log c + 1) * v Set.univ := by simp

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h1 := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  simpa [Measure.map_map e.symm.measurable e.measurable] using h1

private def swapTripleEquiv (A O : Type*) [MeasurableSpace A] [MeasurableSpace O] :
    A × (A × O) ≃ᵐ A × (A × O) where
  toFun z := (z.2.1, (z.1, z.2.2))
  invFun z := (z.2.1, (z.1, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  measurable_invFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)

private lemma measActionObsJoint_fst {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) :
    (measActionObsJoint M P_E W a).fst = (P_E.compProd W).snd := by
  rw [measActionObsJoint_def, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  have hcomp : Prod.fst ∘ (fun z : (Θ × A) × O ↦ (z.1.2, z.2)) = Prod.snd ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
    Measure.fst_compProd, ← Measure.snd]

private lemma measBlaidsTargetObsJoint_fst {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) [IsProbabilityMeasure π] :
    (measBlaidsTargetObsJoint M P_E W π).fst = (P_E.compProd W).snd := by
  rw [measBlaidsTargetObsJoint_def, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  have hcomp : Prod.fst ∘ (fun z : ((Θ × A) × A) × O ↦ (z.1.1.2, (z.1.2, z.2))) =
      (Prod.snd ∘ Prod.fst) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_snd.comp measurable_fst) measurable_fst, ← Measure.fst,
    Measure.fst_compProd, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
    Measure.fst_prod, ← Measure.snd]

private lemma measActionObsJoint_apply {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) {s : Set (A × O)} (hs : MeasurableSet s) :
    measActionObsJoint M P_E W a s =
      ∫⁻ ea : Θ × A, M.obsDist (ea.1, a) (Prod.mk ea.2 ⁻¹' s) ∂(P_E.compProd W) := by
  rw [measActionObsJoint_def, Measure.map_apply (by fun_prop) hs]
  rw [Measure.compProd_apply ((measurable_fst.snd.prodMk measurable_snd) hs)]
  rfl

private def measActionObsJointKernel {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) (W : Kernel Θ A) :
    Kernel A (A × O) :=
  ⟨fun a ↦ measActionObsJoint M P_E W a, Measurable.of_discrete⟩

private instance instIsMarkovKernelMeasActionObsJointKernel {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] :
    IsMarkovKernel (measActionObsJointKernel M P_E W) :=
  ⟨fun a ↦ by change IsProbabilityMeasure (measActionObsJoint M P_E W a); exact inferInstance⟩

private lemma measBlaidsTargetObsJoint_map_swap {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (π : Measure A) :
    (measBlaidsTargetObsJoint M P_E W π).map (swapTripleEquiv A O) =
      π.compProd (measActionObsJointKernel M P_E W) := by
  refine Measure.ext fun s hs ↦ ?_
  have h1 : Measurable (fun z : ((Θ × A) × A) × O ↦ (z.1.1.2, (z.1.2, z.2))) :=
    measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hm_pre : MeasurableSet (swapTripleEquiv A O ⁻¹' s) := (swapTripleEquiv A O).measurable hs
  rw [Measure.map_apply (swapTripleEquiv A O).measurable hs, measBlaidsTargetObsJoint_def,
    Measure.map_apply h1 hm_pre, Measure.compProd_apply (h1 hm_pre),
    Measure.compProd_apply hs, lintegral_prod_symm]
  · refine lintegral_congr fun a ↦ ?_
    change _ = measActionObsJoint M P_E W a (Prod.mk a ⁻¹' s)
    rw [measActionObsJoint_apply M P_E W a (measurable_prodMk_left hs)]
    rfl
  · exact (Kernel.measurable_kernel_prodMk_left (h1 hm_pre)).aemeasurable

private def measActionObsProdKernel {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) (W : Kernel Θ A) :
    Kernel A (A × O) :=
  ⟨fun a ↦ (measActionObsJoint M P_E W a).fst.prod (measActionObsJoint M P_E W a).snd,
    Measurable.of_discrete⟩

private instance instIsMarkovKernelMeasActionObsProdKernel {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] :
    IsMarkovKernel (measActionObsProdKernel M P_E W) :=
  ⟨fun a ↦ by
    change IsProbabilityMeasure
      ((measActionObsJoint M P_E W a).fst.prod (measActionObsJoint M P_E W a).snd)
    exact inferInstance⟩

private lemma measBlaidsTargetObsJoint_snd_apply {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A)
    {s : Set (A × O)} (hs : MeasurableSet s) :
    (measBlaidsTargetObsJoint M P_E W π).snd s =
      ∫⁻ a : A, (measActionObsJoint M P_E W a).snd (Prod.mk a ⁻¹' s) ∂π := by
  rw [Measure.snd_apply hs]
  have h1 : Measurable (fun z : ((Θ × A) × A) × O ↦ (z.1.1.2, (z.1.2, z.2))) :=
    measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)
  rw [measBlaidsTargetObsJoint_def, Measure.map_apply h1 (measurable_snd hs),
    Measure.compProd_apply (h1 (measurable_snd hs)), lintegral_prod_symm _
      (Kernel.measurable_kernel_prodMk_left (h1 (measurable_snd hs))).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.snd_apply (measurable_prodMk_left hs),
    measActionObsJoint_apply M P_E W a (measurable_snd (measurable_prodMk_left hs))]
  rfl

private lemma measBlaidsTargetObsJoint_prod_map_swap {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (π : Measure A) [IsProbabilityMeasure π] :
    ((measBlaidsTargetObsJoint M P_E W π).fst.prod
      (measBlaidsTargetObsJoint M P_E W π).snd).map (swapTripleEquiv A O) =
      π.compProd (measActionObsProdKernel M P_E W) := by
  refine Measure.ext fun s hs ↦ ?_
  set J := measBlaidsTargetObsJoint M P_E W π
  rw [Measure.map_apply (swapTripleEquiv A O).measurable hs,
    Measure.prod_apply ((swapTripleEquiv A O).measurable hs),
    Measure.compProd_apply hs]
  have hinner : ∀ a_tar : A,
      J.snd (Prod.mk a_tar ⁻¹' (swapTripleEquiv A O ⁻¹' s)) =
        ∫⁻ a : A, (measActionObsJoint M P_E W a).snd {o | (a, (a_tar, o)) ∈ s} ∂π :=
    fun a_tar ↦ by
      rw [measBlaidsTargetObsJoint_snd_apply M P_E W π
        (measurable_prodMk_left ((swapTripleEquiv A O).measurable hs))]
      rfl
  simp_rw [hinner]
  rw [lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  change _ = ((measActionObsJoint M P_E W a).fst.prod (measActionObsJoint M P_E W a).snd)
    (Prod.mk a ⁻¹' s)
  rw [measActionObsJoint_fst, ← measBlaidsTargetObsJoint_fst M P_E W π,
    Measure.prod_apply (measurable_prodMk_left hs)]
  rfl

private def condObsKernel {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) (W : Kernel Θ A) (a : A) :
    Kernel A O :=
  ⟨fun a_tar ↦
    if (P_E.compProd W).snd {a_tar} = 0 then (measActionObsJoint M P_E W a).snd
    else ((P_E.compProd W).snd {a_tar})⁻¹ •
      ((measActionObsJoint M P_E W a).restrict ({a_tar} ×ˢ Set.univ)).snd,
    Measurable.of_discrete⟩

private lemma condObsKernel_apply {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) (W : Kernel Θ A) (a a_tar : A) :
    condObsKernel M P_E W a a_tar =
      if (P_E.compProd W).snd {a_tar} = 0 then (measActionObsJoint M P_E W a).snd
      else ((P_E.compProd W).snd {a_tar})⁻¹ •
        ((measActionObsJoint M P_E W a).restrict ({a_tar} ×ˢ Set.univ)).snd := rfl

private instance instIsMarkovKernelCondObsKernel {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (a : A) :
    IsMarkovKernel (condObsKernel M P_E W a) := by
  refine ⟨fun a_tar ↦ ⟨?_⟩⟩
  rw [condObsKernel_apply]
  split_ifs with hq
  · exact measure_univ
  · rw [smul_apply, smul_eq_mul, Measure.snd_apply MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      show ({a_tar} ×ˢ Set.univ : Set (A × O)) = Prod.fst ⁻¹' {a_tar} by ext ⟨x, y⟩; simp,
      ← Measure.fst_apply (measurableSet_singleton a_tar), measActionObsJoint_fst]
    exact ENNReal.inv_mul_cancel hq (measure_ne_top _ _)

private lemma compProd_condObsKernel_eq {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (a : A) :
    (P_E.compProd W).snd.compProd (condObsKernel M P_E W a) = measActionObsJoint M P_E W a := by
  let _ : Fintype A := Fintype.ofFinite A
  refine Measure.ext fun s hs ↦ ?_
  set Q_χ := (P_E.compProd W).snd
  set Ja := measActionObsJoint M P_E W a
  rw [Measure.compProd_apply hs, lintegral_fintype]
  have hpart : Ja s = ∑ a_tar : A, Ja (s ∩ ({a_tar} ×ˢ Set.univ)) := by
    have hdisj : Pairwise fun x y : A ↦
        Disjoint ({x} ×ˢ Set.univ : Set (A × O)) ({y} ×ˢ Set.univ : Set (A × O)) :=
      fun x y hxy ↦ Set.disjoint_left.mpr fun ⟨z, o⟩ hx hy ↦ hxy (by simp_all)
    have hunion : s = ⋃ a_tar : A, (s ∩ ({a_tar} ×ˢ Set.univ)) := by
      ext ⟨x, y⟩; simp
    conv_lhs => rw [hunion]
    exact (measure_iUnion
      (fun x y hxy ↦ (hdisj hxy).mono Set.inter_subset_right Set.inter_subset_right)
      (fun x ↦ hs.inter ((measurableSet_singleton x).prod MeasurableSet.univ))).trans
      (tsum_fintype _)
  rw [hpart]
  refine Finset.sum_congr rfl fun a_tar _ ↦ ?_
  rw [condObsKernel_apply, mul_comm]
  split_ifs with hq
  · rw [hq, zero_mul, eq_comm, ← nonpos_iff_eq_zero]
    exact (measure_mono Set.inter_subset_right).trans_eq <| by
      rw [show ({a_tar} ×ˢ Set.univ : Set (A × O)) = Prod.fst ⁻¹' {a_tar} by ext ⟨x, y⟩; simp,
        ← Measure.fst_apply (measurableSet_singleton a_tar), measActionObsJoint_fst, hq]
  · rw [smul_apply, smul_eq_mul, Measure.snd_apply (measurable_prodMk_left hs),
      Measure.restrict_apply (measurable_snd (measurable_prodMk_left hs)),
      ← mul_assoc, ENNReal.mul_inv_cancel hq (measure_ne_top _ _), one_mul]
    congr 1; ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true]
    exact ⟨fun ⟨h1, rfl⟩ ↦ ⟨h1, rfl⟩, fun ⟨h1, rfl⟩ ↦ ⟨h1, rfl⟩⟩

private lemma condObsKernel_klDiv_ne_top {Θ A O : Type*} [MeasurableSpace Θ] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (a a_tar : A)
    (hq : (P_E.compProd W).snd {a_tar} ≠ 0) :
    InformationTheory.klDiv (condObsKernel M P_E W a a_tar)
      (measActionObsJoint M P_E W a).snd ≠ ⊤ := by
  set Q_χ := (P_E.compProd W).snd
  have hq_pos : 0 < Q_χ.real {a_tar} := ENNReal.toReal_pos hq (measure_ne_top Q_χ _)
  have hq_le1 : Q_χ.real {a_tar} ≤ 1 := by
    have hle : Q_χ {a_tar} ≤ Q_χ Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  refine klDiv_ne_top_of_le_smul _ _ ((one_le_inv₀ hq_pos).mpr hq_le1) ?_
  rw [condObsKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hq,
    ENNReal.ofReal_inv_of_pos hq_pos, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top Q_χ _)]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.snd_apply hs,
    Measure.snd_apply hs, Measure.restrict_apply (measurable_snd hs)]
  exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) (by positivity)

private lemma mutualInfo_measActionObsJoint_eq_lintegral {Θ A O : Type*} [MeasurableSpace Θ]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (a : A) :
    InformationTheory.mutualInfo (measActionObsJoint M P_E W a) =
      ∫⁻ a_tar : A, InformationTheory.klDiv (condObsKernel M P_E W a a_tar)
        (measActionObsJoint M P_E W a).snd ∂(P_E.compProd W).snd := by
  set Q_χ := (P_E.compProd W).snd
  set Ja := measActionObsJoint M P_E W a
  have hcomp : Q_χ.compProd (condObsKernel M P_E W a) = Ja := compProd_condObsKernel_eq M P_E W a
  have hkl_eq : InformationTheory.klDiv (Q_χ.compProd (condObsKernel M P_E W a))
      (Q_χ.compProd (Kernel.const A Ja.snd)) =
      ∫⁻ a_tar : A, InformationTheory.klDiv (condObsKernel M P_E W a a_tar) Ja.snd ∂Q_χ :=
    TauCeti.klDiv_compProd_right
  rw [InformationTheory.mutualInfo_def, measActionObsJoint_fst M P_E W a,
    ← Measure.compProd_const (ν := Ja.snd) (μ := Q_χ), ← hkl_eq, hcomp]

/-- On arbitrary measurable environment and observation spaces `(Θ, O)`, because $A_t \sim \pi$ is
conditionally independent of $(\mathcal{E}, \chi)$ given $H_t$, `measBlaidsInfoGain` decomposes
as the $\pi$-weighted expectation of `measActionObsMutualInfo`. -/
theorem measBlaidsInfoGain_eq_sum_measActionObsMutualInfo {Θ A O : Type*} [MeasurableSpace Θ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace O]
    (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (W : Kernel Θ A) [IsMarkovKernel W] (π : Measure A) [IsProbabilityMeasure π] :
    measBlaidsInfoGain M P_E W π = ∑ a : A, π.real {a} * measActionObsMutualInfo M P_E W a := by
  set J := measBlaidsTargetObsJoint M P_E W π
  have hmi : InformationTheory.mutualInfo J =
      ∫⁻ a : A, InformationTheory.mutualInfo (measActionObsJoint M P_E W a) ∂π := by
    rw [InformationTheory.mutualInfo_def,
      ← klDiv_map_measurableEquiv J (J.fst.prod J.snd) (swapTripleEquiv A O),
      measBlaidsTargetObsJoint_map_swap, measBlaidsTargetObsJoint_prod_map_swap,
      TauCeti.klDiv_compProd_right (μ := π)
        (κ := measActionObsJointKernel M P_E W) (η := measActionObsProdKernel M P_E W)]
    refine lintegral_congr fun a ↦ ?_
    rw [InformationTheory.mutualInfo_def]
    rfl
  have hfin : ∀ a : A, InformationTheory.mutualInfo (measActionObsJoint M P_E W a) ≠ ⊤ := by
    intro a
    set Q_χ := (P_E.compProd W).snd
    rw [mutualInfo_measActionObsJoint_eq_lintegral, lintegral_fintype, ne_eq, ENNReal.sum_eq_top]
    push Not
    intro a_tar _
    by_cases hq : Q_χ {a_tar} = 0
    · have hq' : (P_E.compProd W).snd {a_tar} = 0 := hq
      rw [hq', mul_zero]
      exact ENNReal.zero_ne_top
    · exact ENNReal.mul_ne_top (condObsKernel_klDiv_ne_top M P_E W a a_tar hq)
        (measure_ne_top Q_χ _)
  rw [measBlaidsInfoGain_def, hmi, lintegral_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (hfin a) (measure_ne_top π _))]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [ENNReal.toReal_mul, Measure.real_def, measActionObsMutualInfo_def, mul_comm]

/-- For `[0, 1]`-bounded rewards on arbitrary measurable `(Θ, O)`, twice `measBlaidsRewardVariance`
is bounded above by `measActionObsMutualInfo`. -/
theorem two_mul_measBlaidsRewardVariance_le_measActionObsMutualInfo {Θ A O : Type*}
    [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] (W : Kernel Θ A) [IsMarkovKernel W]
    (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    2 * measBlaidsRewardVariance M P_E W a ≤ measActionObsMutualInfo M P_E W a := by
  set Q_χ := (P_E.compProd W).snd
  set Ja := measActionObsJoint M P_E W a
  have hmi_eq : measActionObsMutualInfo M P_E W a =
      ∑ a_tar : A, Q_χ.real {a_tar} *
        (InformationTheory.klDiv (condObsKernel M P_E W a a_tar) Ja.snd).toReal := by
    rw [measActionObsMutualInfo_def, mutualInfo_measActionObsJoint_eq_lintegral, lintegral_fintype,
      ENNReal.toReal_sum (fun a_tar _ ↦ by
        by_cases hq : Q_χ {a_tar} = 0
        · have hq' : (P_E.compProd W).snd {a_tar} = 0 := hq
          rw [hq', mul_zero]
          exact ENNReal.zero_ne_top
        · exact ENNReal.mul_ne_top (condObsKernel_klDiv_ne_top M P_E W a a_tar hq)
            (measure_ne_top Q_χ _))]
    exact Finset.sum_congr rfl fun a_tar _ ↦ by rw [ENNReal.toReal_mul, Measure.real_def, mul_comm]
  have hrew_int : Measurable (fun o ↦ M.obsReward a o) :=
    M.measurable_obsReward.comp (measurable_const.prodMk measurable_id)
  have hbd_r : ∀ o, |M.obsReward a o| ≤ 1 := fun o ↦
    abs_le.mpr ⟨by linarith [(hR a o).1], by linarith [(hR a o).2]⟩
  have hmean_eq : (fun e : Θ ↦ M.meanReward e a) =
      fun e ↦ ∫ o, M.obsReward a o ∂(M.obsDist (e, a)) :=
    funext fun e ↦ MeasBanditRewardModel.meanReward_def M e a
  have hmean_meas : Measurable (fun e : Θ ↦ M.meanReward e a) := by
    rw [hmean_eq]
    have hf : Measurable (fun z : (Θ × A) × O ↦ M.obsReward a z.2) := hrew_int.comp measurable_snd
    exact (measurable_integral_kernel_of_bound M.obsDist hf fun _ o ↦ hbd_r o).1.comp
      (measurable_id.prodMk measurable_const)
  have huncond_eq : ∫ o, M.obsReward a o ∂Ja.snd = measBlaidsUncondMeanReward M P_E a := by
    rw [measBlaidsUncondMeanReward_def]
    dsimp only [Ja]
    rw [measActionObsJoint_def, Measure.snd, Measure.map_map measurable_snd
      (measurable_fst.snd.prodMk measurable_snd)]
    have hcomp : Prod.snd ∘ (fun z : (Θ × A) × O ↦ (z.1.2, z.2)) = Prod.snd := rfl
    rw [hcomp, integral_map measurable_snd.aemeasurable hrew_int.aestronglyMeasurable]
    have hint_cp : Integrable (fun z : (Θ × A) × O ↦ M.obsReward a z.2)
        ((P_E.compProd W).compProd
          (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a)) (measurable_fst.prodMk measurable_const))) :=
      integrable_of_abs_le_seq _ (hrew_int.comp measurable_snd) fun z ↦ hbd_r z.2
    rw [Measure.integral_compProd hint_cp]
    have hint_p : Integrable (fun ea : Θ × A ↦ M.meanReward ea.1 a) (P_E.compProd W) :=
      integrable_of_abs_le_seq _ (hmean_meas.comp measurable_fst) (B := 1) fun ea ↦ by
        rw [MeasBanditRewardModel.meanReward_def]
        exact (abs_integral_le_integral_abs).trans <|
          (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun o ↦ hbd_r o)).trans_eq (by simp)
    rw [show (fun ea : Θ × A ↦ ∫ o, M.obsReward a o ∂(M.obsDist.comap
        (fun p : Θ × A ↦ (p.1, a)) (measurable_fst.prodMk measurable_const) ea)) =
        fun ea : Θ × A ↦ M.meanReward ea.1 a from funext fun ea ↦
        (MeasBanditRewardModel.meanReward_def M ea.1 a).symm,
      Measure.integral_compProd hint_p]
    simp [MeasBanditRewardModel.meanReward_def]
  have hcond_eq : ∀ a_tar : A, Q_χ {a_tar} ≠ 0 →
      ∫ o, M.obsReward a o ∂(condObsKernel M P_E W a a_tar) =
        measBlaidsCondMeanReward M P_E W a_tar a := by
    intro a_tar hq
    have hq_real_ne : Q_χ.real {a_tar} ≠ 0 :=
      (ENNReal.toReal_pos hq (measure_ne_top Q_χ _)).ne'
    rw [condObsKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hq, integral_smul_measure,
      ENNReal.toReal_inv, ← Measure.real_def, measBlaidsCondMeanReward_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq_real_ne, smul_eq_mul, inv_mul_eq_div]
    congr 1
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hrew_int.aestronglyMeasurable]
    change ∫ z in ({a_tar} ×ˢ Set.univ : Set (A × O)), M.obsReward a z.2
        ∂(measActionObsJoint M P_E W a) = _
    rw [measActionObsJoint_def, Measure.restrict_map (measurable_fst.snd.prodMk measurable_snd)
        ((measurableSet_singleton a_tar).prod MeasurableSet.univ)]
    have hpre : (fun z : (Θ × A) × O ↦ (z.1.2, z.2)) ⁻¹' ({a_tar} ×ˢ Set.univ) =
        (Set.univ ×ˢ {a_tar}) ×ˢ Set.univ := by ext ⟨⟨e, x⟩, o⟩; simp
    rw [hpre]
    have hlhs : (∫ z : A × O, M.obsReward a z.2 ∂(Measure.map (fun z : (Θ × A) × O ↦
        (z.1.2, z.2)) (((P_E.compProd W).compProd (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a))
          (measurable_fst.prodMk measurable_const))).restrict
          ((Set.univ ×ˢ {a_tar}) ×ˢ Set.univ)))) =
        ∫ y : A × O, ((fun o ↦ M.obsReward a o) ∘ Prod.snd) y
          ∂(Measure.map (fun z : (Θ × A) × O ↦ (z.1.2, z.2))
            (((P_E.compProd W).compProd (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a))
              (measurable_fst.prodMk measurable_const))).restrict
              ((Set.univ ×ˢ {a_tar}) ×ˢ Set.univ))) := rfl
    have hmap := integral_map
      (μ := ((P_E.compProd W).compProd (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a))
        (measurable_fst.prodMk measurable_const))).restrict ((Set.univ ×ˢ {a_tar}) ×ˢ Set.univ))
      (measurable_fst.snd.prodMk measurable_snd).aemeasurable
      (hrew_int.comp measurable_snd).aestronglyMeasurable
    rw [hlhs, hmap]
    have hint_cp : IntegrableOn (fun z : (Θ × A) × O ↦ M.obsReward a z.2)
        ((Set.univ ×ˢ {a_tar}) ×ˢ Set.univ)
        ((P_E.compProd W).compProd (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a))
          (measurable_fst.prodMk measurable_const))) :=
      (integrable_of_abs_le_seq _ (hrew_int.comp measurable_snd) fun z ↦ hbd_r z.2).integrableOn
    change ∫ z in (Set.univ ×ˢ {a_tar}) ×ˢ Set.univ, M.obsReward a z.2
        ∂((P_E.compProd W).compProd (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a))
          (measurable_fst.prodMk measurable_const))) = _
    rw [Measure.setIntegral_compProd (MeasurableSet.univ.prod (measurableSet_singleton a_tar))
      MeasurableSet.univ hint_cp]
    simp only [Kernel.comap_apply, Measure.restrict_univ, MeasBanditRewardModel.meanReward_def]
  rw [hmi_eq, measBlaidsRewardVariance_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun a_tar _ ↦ ?_
  rw [mul_left_comm]
  by_cases hq : Q_χ {a_tar} = 0
  · rw [Measure.real_def, hq, ENNReal.toReal_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← hcond_eq a_tar hq, ← huncond_eq]
    exact two_mul_sq_integral_sub_le_klDiv (condObsKernel M P_E W a a_tar) Ja.snd hrew_int
      (hR a) (condObsKernel_klDiv_ne_top M P_E W a a_tar hq)

/-- For `[0, 1]`-bounded rewards on arbitrary measurable `(Θ, O)`, twice the policy-averaged
reward variance is bounded above by `measBlaidsInfoGain`. -/
theorem two_mul_measBlaidsRewardVariance_le_measBlaidsInfoGain {Θ A O : Type*}
    [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] (W : Kernel Θ A) [IsMarkovKernel W] (π : Measure A)
    [IsProbabilityMeasure π] (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) :
    2 * ∑ a : A, π.real {a} * measBlaidsRewardVariance M P_E W a ≤
      measBlaidsInfoGain M P_E W π := by
  rw [measBlaidsInfoGain_eq_sum_measActionObsMutualInfo, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (two_mul_measBlaidsRewardVariance_le_measActionObsMutualInfo M P_E W hR a)
    ENNReal.toReal_nonneg

/-- Tighter Pinsker ratio bound on arbitrary measurable `(Θ, O)`: for `[0, 1]` rewards and positive
expected reward variance, `measBlaidsInfoRatio` is at most half of `measVarianceBlaidsRatio`. -/
theorem measBlaidsInfoRatio_le_half_measVarianceBlaidsRatio {Θ A O : Type*}
    [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] (W : Kernel Θ A) [IsMarkovKernel W] (π : Measure A)
    [IsProbabilityMeasure π] (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < ∑ a : A, π.real {a} * measBlaidsRewardVariance M P_E W a) :
    measBlaidsInfoRatio M P_E W π ≤ measVarianceBlaidsRatio M P_E W π / 2 := by
  rw [measBlaidsInfoRatio_def, measVarianceBlaidsRatio_def, div_div, mul_comm _ (2 : ℝ)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (two_mul_measBlaidsRewardVariance_le_measBlaidsInfoGain M P_E W π hR)

/-- Variance-BLAIDS upper bound on `measBlaidsInfoRatio` for `[0, 1]`-bounded rewards on arbitrary
measurable environment and observation spaces `(Θ, O)`. -/
theorem measBlaidsInfoRatio_le_measVarianceBlaidsRatio {Θ A O : Type*}
    [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] (W : Kernel Θ A) [IsMarkovKernel W] (π : Measure A)
    [IsProbabilityMeasure π] (hR : ∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < ∑ a : A, π.real {a} * measBlaidsRewardVariance M P_E W a) :
    measBlaidsInfoRatio M P_E W π ≤ measVarianceBlaidsRatio M P_E W π := by
  have hhalf := measBlaidsInfoRatio_le_half_measVarianceBlaidsRatio M P_E W π hR hvar
  have hnn : 0 ≤ measVarianceBlaidsRatio M P_E W π := by
    rw [measVarianceBlaidsRatio_def]; exact div_nonneg (sq_nonneg _) hvar.le
  linarith

end MeasBlaidsVarianceBound

end Papers.arxiv_2110_13973

end

end
