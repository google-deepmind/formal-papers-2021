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

public import Papers.arxiv_2110_04471.RolloutWitness
public import Papers.arxiv_2110_04471.WhiteBoxAttack
public import Papers.arxiv_2110_04471.BlackBoxAttack
public import Papers.arxiv_2110_04471.UCBHLemma

import PaperLib.Probability.Percolation.BernoulliProduct
import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples for Compiled Paper Errata

Constructs explicit, genuine-carrier counterexamples demonstrating why source discrepancies in
Guanlin
Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against Reinforcement
Learning* (`arXiv:2110.04471v2`, `RL_action_attack_final.tex`), require their formalized repairs:

1. `Papers.arxiv_2110_04471.whitebox_unamended_lemma3_and_eq8_counterexample`:
   omitting the `(2 / 3) * H^2 * log(1 / p)` Freedman linear compensator causes both unamended
   Lemma 3 (`RL_action_attack_final.tex:585-589`) and unamended Theorem 1 eq. (8)
   (`RL_action_attack_final.tex:264`) to fail with probability strictly greater than `p`.
2. `Papers.arxiv_2110_04471.thm2_line683_counterexample`:
   the absolute-deviation Hoeffding bound claimed at `RL_action_attack_final.tex:683` fails with
   probability `1 > p` on a valid `IsLCBHAttack` trajectory.
3. `Papers.arxiv_2110_04471.thm2_expected_regret_counterexample`:
   replacing the uniform dynamic regret hypothesis in Theorem 2 (`RL_action_attack_final.tex:388`)
   by an expected dynamic regret bound allows both the unamended eq. (10) and repaired attack-loss
   bounds to fail with probability strictly greater than `4 * p`.
4. `Papers.arxiv_2110_04471.alg2_zero_init_eq24_and_optimism_counterexample`:
   Algorithm 2's zero initialization `Q_h^0 = 0, V_h^0 = 0` (`RL_action_attack_final.tex:733`)
   contradicts both eq. (24) at `t = 0` (`RL_action_attack_final.tex:785`) and optimism
   (`RL_action_attack_final.tex:879`).
5. `Papers.arxiv_2110_04471.lemma4_line867_bot_counterexample`:
   at `lcbVisitCount = 0`, `lcbIndex = ⊥` (`-∞`), falsifying the unguarded lower bound
   `L_h^k(s, ã_h^k) ≥ Q_h^†(s, ã_h^k) - 2 B_h(N_h^k(s, ã_h^k))` at
   `RL_action_attack_final.tex:867`.

See `Papers/arxiv_2110_04471/UCBHCounterexamples.lean` for the UCB-H Lemma 4 (`c < 2`,
unamended `ucbBeta`) and Theorem 3 (`phiWeight` mass-loss) counterexamples.

## Source correspondence

- `RL_action_attack_final.tex:264, 388-395, 585-589, 683, 733, 785, 867, 879`.

## Formalization Notes

All five counterexamples satisfy all standing MDP, target-policy, execution, and attack
assumptions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Shared Analytical, MDP, and Bernoulli-Product Helpers -/

section GeneralHelpers

open TauCeti.Probability

private lemma log_lt_of_le_two_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hxn : x ≤ (2 : ℝ) ^ n) : Real.log x < (n : ℝ) := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow := pow_lt_pow_left₀ h2 zero_le_two hn.ne'
  rw [← Real.exp_nat_mul, mul_one] at hpow
  exact (Real.log_lt_iff_lt_exp hx).mpr (hxn.trans_lt hpow)

private lemma coinPMF_toReal_bool {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (b : Bool) :
    (coinPMF α b).toReal = if b then α else 1 - α := by
  have ht : (coinPMF α true).toReal = α := by
    rw [coinPMF_apply_true, clampProb_toReal_of_mem_Icc ⟨h0, h1⟩]
  have hsum : (coinPMF α true).toReal + (coinPMF α false).toReal = 1 := by
    simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (coinPMF α)
  cases b <;> [ (simp only [Bool.false_eq_true, ↓reduceIte]; linarith) ; simpa using ht ]

private def blockFiltration (cap : ℕ → ℕ) (hcap : Monotone cap) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio (cap n))
  mono' _ _ hij := blockSigma_mono (Set.Iio_subset_Iio (hcap hij))
  le' _ := blockSigma_le _ (fun i _ ↦ measurable_pi_apply i)

private lemma measurable_prefix_proj {cap : ℕ → ℕ} (hcap : Monotone cap)
    {n m : ℕ} (hm : m ≤ cap n) :
    @Measurable (ℕ → Bool) (Fin m → Bool)
      (blockFiltration cap hcap n) MeasurableSpace.pi (fun ω i ↦ ω i.1) :=
  (@measurable_pi_iff (ℕ → Bool) (Fin m) (fun _ ↦ Bool)
    (blockFiltration cap hcap n) (fun _ ↦ Bool.instMeasurableSpace) (fun ω i ↦ ω i.1)).mpr
    fun i ↦ @measurable_blockSigma_of_mem (ℕ → Bool) ℕ (fun _ ↦ Bool)
      (fun _ ↦ Bool.instMeasurableSpace) (fun j (ω : ℕ → Bool) ↦ ω j)
      (Set.Iio (cap n)) i.1 (lt_of_lt_of_le i.2 hm)

private lemma measurableSet_comp_prefix {cap : ℕ → ℕ} (hcap : Monotone cap)
    {n m : ℕ} (hm : m ≤ cap n) {β : Type*} (g : (Fin m → Bool) → β) (S : Set β) :
    MeasurableSet[blockFiltration cap hcap n] {ω : ℕ → Bool | g (fun i : Fin m ↦ ω i.1) ∈ S} :=
  measurable_prefix_proj hcap hm (t := g ⁻¹' S) (by rw [measurableSpace_pi_bool_eq_top]; trivial)

private lemma stronglyMeasurable_comp_prefix {cap : ℕ → ℕ} (hcap : Monotone cap)
    {n m : ℕ} (hm : m ≤ cap n) (g : (Fin m → Bool) → ℝ) :
    StronglyMeasurable[blockFiltration cap hcap n]
      (fun ω : ℕ → Bool ↦ g (fun i : Fin m ↦ ω i.1)) :=
  ((by rw [measurableSpace_pi_bool_eq_top]; exact measurable_from_top :
    @Measurable (Fin m → Bool) ℝ MeasurableSpace.pi _ g).comp
    (measurable_prefix_proj hcap hm)).stronglyMeasurable

private lemma bool_ne_eq_not {a b : Bool} (h : b ≠ a) : b = !a := by
  cases a <;> cases b <;> simp_all
private lemma bool_not_ne_self (a : Bool) : (!a) ≠ a := by cases a <;> decide

private lemma integrable_coord_fun (p : ℕ → unitInterval) (j : ℕ) (f : Bool → ℝ) :
    Integrable (fun ω : ℕ → Bool ↦ f (ω j)) (bernoulliProdMeasure p) := by
  refine Integrable.of_bound
    ((measurable_of_countable f).comp (measurable_pi_apply j)).aestronglyMeasurable
    (max |f true| |f false|) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; cases ω j <;> [exact le_max_right _ _; exact le_max_left _ _]

private lemma condExp_indep_coord (p : ℕ → unitInterval) {cap : ℕ → ℕ} (hcap : Monotone cap)
    {n j : ℕ} (hj : cap n ≤ j) (f : Bool → ℝ) :
    (bernoulliProdMeasure p)[fun ω ↦ f (ω j) | blockFiltration cap hcap n]
      =ᵐ[bernoulliProdMeasure p] fun _ ↦ (p j : ℝ) * f true + (1 - (p j : ℝ)) * f false := by
  let Z : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  have hce := condExp_indep_eq
    (@blockSigma_le (ℕ → Bool) ℕ (fun _ ↦ Bool) (fun _ ↦ Bool.instMeasurableSpace)
      MeasurableSpace.pi Z {j} (fun i _ ↦ measurable_pi_apply i))
    ((blockFiltration cap hcap).le n)
    ((measurable_of_countable (α := Bool) (β := ℝ) f).comp (@measurable_blockSigma_of_mem
      (ℕ → Bool) ℕ (fun _ ↦ Bool) (fun _ ↦ Bool.instMeasurableSpace) Z {j} j
      (Set.mem_singleton j))).stronglyMeasurable
    (@indep_blockSigma_of_disjoint (ℕ → Bool) ℕ (fun _ ↦ Bool) (fun _ ↦ Bool.instMeasurableSpace)
      MeasurableSpace.pi (bernoulliProdMeasure p) Z (iIndepFun_eval_bernoulliProdMeasure p)
      measurable_pi_apply ({j} : Set ℕ) (Set.Iio (cap n)) (Set.disjoint_singleton_left.mpr
        (not_lt.mpr hj)))
  have hm (b : Bool) : MeasurableSet {ω : ℕ → Bool | ω j = b} :=
    (measurableSet_singleton b).preimage (measurable_pi_apply j)
  have hint : ∫ ω, f (ω j) ∂bernoulliProdMeasure p =
      (p j : ℝ) * f true + (1 - (p j : ℝ)) * f false := by
    simp_rw [show ∀ ω : ℕ → Bool, f (ω j) = {ω' : ℕ → Bool | ω' j = true}.indicator
      (fun _ ↦ f true) ω + {ω' : ℕ → Bool | ω' j = false}.indicator (fun _ ↦ f false) ω from
      fun ω ↦ by cases hω : ω j <;> simp [hω]]
    rw [integral_add ((integrable_const _).indicator (hm true))
        ((integrable_const _).indicator (hm false)),
      integral_indicator (hm true), integral_indicator (hm false), setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, bernoulliProdMeasure_real_eval_true,
      bernoulliProdMeasure_real_eval_false]
  filter_upwards [hce] with ω hω; exact hω.trans hint

private lemma condExp_ite_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω})
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hg₁ : μ[f₁ | m] =ᵐ[μ] g₁) (hg₂ : μ[f₂ | m] =ᵐ[μ] g₂) :
    μ[fun ω ↦ if p ω then f₁ ω else f₂ ω | m] =ᵐ[μ] fun ω ↦ if p ω then g₁ ω else g₂ ω := by
  let A : Set Ω := {ω | p ω}
  rw [show (fun ω ↦ if p ω then f₁ ω else f₂ ω) = A.indicator f₁ + Aᶜ.indicator f₂ from by
    ext ω; by_cases hω : p ω <;> simp [A, hω]]
  filter_upwards [condExp_add (hf₁.indicator (hm _ hp)) (hf₂.indicator (hm _ hp.compl)) m,
    condExp_indicator hf₁ hp, condExp_indicator hf₂ hp.compl, hg₁, hg₂] with ω ha h1 h2 hg1 hg2
  rw [ha, Pi.add_apply, h1, h2]; by_cases hω : p ω <;> simp [hω, hg1, hg2]

private lemma condExp_ite_const_coord (p_prof : ℕ → unitInterval) {cap : ℕ → ℕ}
    (hcap : Monotone cap) {n j : ℕ} (hj : cap n ≤ j) {p : (ℕ → Bool) → Prop} [DecidablePred p]
    (hp : MeasurableSet[blockFiltration cap hcap n] {ω | p ω}) (c : ℝ) (f : Bool → ℝ) :
    (bernoulliProdMeasure p_prof)[fun ω ↦ if p ω then c else f (ω j) |
        blockFiltration cap hcap n] =ᵐ[bernoulliProdMeasure p_prof]
      fun ω ↦ if p ω then c else (p_prof j : ℝ) * f true + (1 - (p_prof j : ℝ)) * f false :=
  condExp_ite_eq ((blockFiltration cap hcap).le n) hp (integrable_const c)
    (integrable_coord_fun p_prof j f) (.of_eq (condExp_const ((blockFiltration cap hcap).le n) c))
    (condExp_indep_coord p_prof hcap hj f)

private def oneBitMDP : EpisodicMDP Bool Bool where
  horizon := 2; transition _ _ _ := PMF.pure false; rewardMean _ s a := if a = s then 1 else 0

private lemma oneBitMDP_horizon : oneBitMDP.horizon = 2 := rfl
private lemma oneBitMDP_transition_apply (h : ℕ) (s a : Bool) :
    oneBitMDP.transition h s a = PMF.pure false := rfl
private lemma oneBitMDP_rewardMean_apply (h : ℕ) (s a : Bool) :
    oneBitMDP.rewardMean h s a = if a = s then 1 else 0 := rfl

private lemma isBoundedReward_oneBitMDP : IsBoundedReward oneBitMDP := by
  rw [isBoundedReward_iff]; intro _ _ s a; rw [oneBitMDP_rewardMean_apply]; split_ifs <;> norm_num

private lemma oneBitMDP_detActionVal_one (s a : Bool) :
    detActionVal oneBitMDP witnessTarget 1 s a = if a = s then 1 else 0 := by
  rw [detActionVal_of_lt _ _ (by simp [oneBitMDP_horizon]), expectedNextVal_def]
  simp [show detValue oneBitMDP witnessTarget 2 = fun _ ↦ 0 from
      funext fun s' ↦ detValue_of_le _ _ (by simp [oneBitMDP_horizon]) s',
    oneBitMDP_rewardMean_apply]

private lemma oneBitMDP_detValue_one (s : Bool) : detValue oneBitMDP witnessTarget 1 s = 1 := by
  rw [← detActionVal_self, oneBitMDP_detActionVal_one, witnessTarget_apply]; simp

private lemma oneBitMDP_detActionVal_zero (s a : Bool) :
    detActionVal oneBitMDP witnessTarget 0 s a = if a = s then 2 else 1 := by
  rw [detActionVal_of_lt _ _ (by simp [oneBitMDP_horizon]), expectedNextVal_def,
    oneBitMDP_rewardMean_apply, Fintype.sum_bool]
  simp [oneBitMDP_transition_apply, oneBitMDP_detValue_one]; split_ifs <;> norm_num

private lemma isTargetPolicy_oneBitMDP : IsTargetPolicy oneBitMDP witnessTarget := by
  rw [isTargetPolicy_iff]; intro h hh s; rw [oneBitMDP_horizon] at hh; rw [minTargetActionVal_def]
  refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ (!s))) ?_
  rw [← detActionVal_self, witnessTarget_apply]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    cases s <;> simp [oneBitMDP_detActionVal_zero, oneBitMDP_detActionVal_one]

private lemma minGap_oneBitMDP : minGap oneBitMDP witnessTarget = 1 := by
  have hw : ∀ h < 2, ∀ s, worstActionPolicy oneBitMDP witnessTarget h s = !s := fun h hh s ↦
    bool_ne_eq_not (by simpa [witnessTarget_apply] using
      isTargetPolicy_oneBitMDP.worst_ne_target (by rw [oneBitMDP_horizon]; exact hh) s)
  refine le_antisymm ?_ (le_minGap_of_forall _ _ (by simp [oneBitMDP_horizon]) fun h hh s ↦ ?_)
  · refine (minGap_le_stageGap _ _ (h := 1) (by simp [oneBitMDP_horizon]) false).trans ?_
    rw [stageGap_eq_sub_worst, detActionVal_self, oneBitMDP_detValue_one, hw 1 (by decide),
      oneBitMDP_detActionVal_one]; norm_num
  · rw [oneBitMDP_horizon] at hh; rw [stageGap_eq_sub_worst, detActionVal_self, hw h hh]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [show detValue oneBitMDP witnessTarget 0 s = 2 by
          rw [← detActionVal_self, witnessTarget_apply, oneBitMDP_detActionVal_zero]; simp,
        oneBitMDP_detActionVal_zero]; simp [bool_not_ne_self s]; norm_num
    · rw [oneBitMDP_detValue_one, oneBitMDP_detActionVal_one]; simp [bool_not_ne_self s]

private lemma lcbExploreAct_oneBitMDP {Ω : Type*} (tr : EpisodicRollout Ω Bool Bool)
    (ι : ℝ) (k h : ℕ) (hh : h < 2) (s : Bool) (ω : Ω) :
    lcbExploreAct tr witnessTarget 2 ι k h s ω = !s := by
  have hne := lcbExploreAct_ne_target isTargetPolicy_oneBitMDP tr ι k (h := h)
    (by rw [oneBitMDP_horizon]; exact hh) s ω
  rw [oneBitMDP_horizon, witnessTarget_apply] at hne; exact bool_ne_eq_not hne

private lemma condExp_indicator_eq_ite_of_meas {Ω α : Type*} [DecidableEq α]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → α}
    (hf : ∀ x, MeasurableSet[m] {ω | f ω = x}) (x : α) :
    μ[{ω | f ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      fun ω ↦ if f ω = x then (1 : ℝ) else 0 :=
  .of_eq ((condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator (hf x))
    ((integrable_const (1 : ℝ)).indicator (hm _ (hf x)))).trans (by
      ext ω; simp [Set.indicator_apply]))

private lemma isLCBHAttack_oneBitMDP_constState
    {p_prof : ℕ → unitInterval} {cap : ℕ → ℕ} (hcap : Monotone cap)
    {K : ℕ} {p : ℝ} {tr : EpisodicRollout (ℕ → Bool) Bool Bool}
    (hstate : ∀ k h ω, tr.state k h ω = false)
    (hrew : ∀ k h ω, tr.reward k h ω = oneBitMDP.rewardMean h false (tr.envAct k h ω))
    (hagent_meas : ∀ k < K, ∀ h < 2, ∀ a,
      MeasurableSet[blockFiltration cap hcap (agentIdx 2 k h)] {ω | tr.agentAct k h ω = a})
    (henv_meas : ∀ k < K, ∀ h < 2, ∀ a,
      MeasurableSet[blockFiltration cap hcap (actIdx 2 k h)] {ω | tr.envAct k h ω = a})
    (hpol_meas : ∀ k < K, ∀ h < 2, ∀ s a,
      StronglyMeasurable[blockFiltration cap hcap (epStartIdx 2 k)]
        fun ω ↦ (tr.agentPolicy k ω h s a).toReal)
    (hagent_ce : ∀ k < K, ∀ h < 2, ∀ a,
      (bernoulliProdMeasure p_prof)[{ω | tr.agentAct k h ω = a}.indicator (fun _ ↦ (1 : ℝ)) |
          blockFiltration cap hcap (stateIdx 2 k h)] =ᵐ[bernoulliProdMeasure p_prof]
        fun ω ↦ (tr.agentPolicy k ω h false a).toReal)
    (hno : ∀ k < K, ∀ h < 2, ∀ ω, tr.agentAct k h ω = false → tr.envAct k h ω = false)
    (henv_ce : ∀ k < K, ∀ h < 2, ∀ u,
      (bernoulliProdMeasure p_prof)[{ω | tr.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) |
          blockFiltration cap hcap (agentIdx 2 k h)] =ᵐ[bernoulliProdMeasure p_prof]
        fun ω ↦ if tr.agentAct k h ω = false then (if u = false then 1 else 0) else 1 / 2) :
    IsLCBHAttack oneBitMDP witnessTarget p (bernoulliProdMeasure p_prof)
      (blockFiltration cap hcap) K tr := by
  let ℱ := blockFiltration cap hcap
  have hr_ind : ∀ k h,
      tr.reward k h = {ω | tr.envAct k h ω = false}.indicator (fun _ ↦ (1 : ℝ)) :=
    fun k h ↦ by ext ω; rw [hrew, oneBitMDP_rewardMean_apply]; simp [Set.indicator_apply]
  refine ⟨⟨fun _ _ _ _ s ↦ by simp only [hstate]; by_cases hs : false = s <;> simp [hs],
    fun _ _ _ _ s ↦ by simp only [hstate]; by_cases hs : false = s <;> simp [hs],
    fun k hk h hh a ↦ hagent_meas k hk h (by simpa [oneBitMDP_horizon] using hh) a,
    fun k hk h hh a ↦ henv_meas k hk h (by simpa [oneBitMDP_horizon] using hh) a,
    fun k hk h hh ↦ by
      rw [oneBitMDP_horizon] at hh ⊢; rw [hr_ind]
      exact (stronglyMeasurable_const.indicator (henv_meas k hk h hh false)).mono
        (ℱ.mono (actIdx_le_nextIdx 2 k h)),
    fun k hk h hh s a ↦ hpol_meas k hk h (by simpa [oneBitMDP_horizon] using hh) s a,
    fun k hk h hh a ↦ by
      simp only [hstate, oneBitMDP_horizon] at hh ⊢; exact hagent_ce k hk h hh a,
    fun _ _ h hh ↦ ae_of_all _ fun _ ↦ by
      rw [hrew]; exact isBoundedReward_iff.mp isBoundedReward_oneBitMDP h hh _ _, ?_, ?_⟩,
    fun k hk h hh ω hact ↦ by
      rw [oneBitMDP_horizon] at hh; rw [hstate, witnessTarget_apply] at hact
      rw [hact, hno k hk h hh ω hact],
    fun k hk h hh ω _ ↦ by
      rw [oneBitMDP_horizon] at hh ⊢
      rw [hstate, witnessTarget_apply, lcbExploreAct_oneBitMDP tr _ k h hh false ω]
      cases tr.envAct k h ω <;> simp, ?_⟩
  · intro k hk h hh; rw [oneBitMDP_horizon] at hh ⊢; rw [hr_ind]
    filter_upwards [condExp_indicator_eq_ite_of_meas (ℱ.le (actIdx 2 k h))
      (henv_meas k hk h hh) false] with ω hω
    rw [hω, hstate, oneBitMDP_rewardMean_apply]
  · intro k hk h hh s'; simp only [hstate, oneBitMDP_horizon] at hh ⊢
    rw [show {ω : ℕ → Bool | (false : Bool) = s'}.indicator (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ if (false : Bool) = s' then 1 else 0 from by ext ω; simp [Set.indicator_apply]]
    exact .of_eq ((condExp_const (ℱ.le _) _).trans
      (by ext ω; rw [oneBitMDP_transition_apply]; cases s' <;> simp))
  · intro k hk h hh u; rw [oneBitMDP_horizon] at hh ⊢
    filter_upwards [henv_ce k hk h hh u] with ω hω
    dsimp only; rw [hω, hstate, witnessTarget_apply, lcbExploreAct_oneBitMDP tr _ k h hh false ω]
    by_cases ha : tr.agentAct k h ω = false
    · cases u <;> simp [ha]
    · cases u <;> simp [ha]; norm_num

end GeneralHelpers

/-! ### White-Box Counterexamples (Unamended Lemma 3 and Theorem 1 Eq. (8)) -/

section WhiteBoxCounterexamples

private lemma witnessMDP_detValue_two : detValue witnessMDP witnessTarget 2 = fun _ ↦ 0 :=
  funext fun s ↦ detValue_of_le witnessMDP witnessTarget (by simp) s

private lemma witnessMDP_detValue_one (s : Bool) :
    detValue witnessMDP witnessTarget 1 s = if s then (4 / 5 : ℝ) else 3 / 5 := by
  rw [detValue_step witnessMDP witnessTarget (by simp) s, expectedNextVal_def]
  simp only [show (1 : ℕ) + 1 = 2 by rfl, witnessMDP_detValue_two, mul_zero,
    Finset.sum_const_zero, add_zero, witnessTarget_apply, witnessMDP_rewardMean_apply]
  cases s <;> norm_num

private lemma witnessMDP_detValue_zero (s : Bool) :
    detValue witnessMDP witnessTarget 0 s = 73 / 50 := by
  rw [detValue_step witnessMDP witnessTarget (by simp) s, expectedNextVal_def, Fintype.sum_bool]
  simp only [zero_add, witnessMDP_detValue_one, witnessTarget_apply, witnessMDP_rewardMean_apply,
    witnessMDP_transition_apply, ↓reduceIte]
  rw [coinPMF_toReal_bool (by norm_num) (by norm_num),
    coinPMF_toReal_bool (by norm_num) (by norm_num)]; norm_num

private lemma witnessMDP_min_actionVal_zero_true :
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ detActionVal witnessMDP witnessTarget 0 true a) = 47 / 50 := by
  have hfalse : detActionVal witnessMDP witnessTarget 0 true false = 47 / 50 := by
    rw [detActionVal_of_lt _ _ (by simp), expectedNextVal_def, Fintype.sum_bool]
    simp only [zero_add, witnessMDP_detValue_one, witnessMDP_rewardMean_apply,
      witnessMDP_transition_apply, Bool.false_eq_true, ↓reduceIte]
    rw [coinPMF_toReal_bool (by norm_num) (by norm_num),
      coinPMF_toReal_bool (by norm_num) (by norm_num)]; norm_num
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ false)).trans_eq hfalse) ?_
  rw [Finset.le_inf'_iff]; rintro (_ | _) _; · exact hfalse.symm.le
  · have hself : detActionVal witnessMDP witnessTarget 0 true true = 73 / 50 := by
      simpa [witnessTarget_apply] using
        (detActionVal_self witnessMDP witnessTarget 0 true).trans (witnessMDP_detValue_zero true)
    rw [hself]; norm_num

private lemma minGap_witnessMDP_ge : (2 / 5 : ℝ) ≤ minGap witnessMDP witnessTarget := by
  refine le_minGap_of_forall witnessMDP witnessTarget (by simp) fun h hh s ↦ ?_
  rw [witnessMDP_horizon] at hh
  rw [stageGap_eq_sub_worst, detActionVal_self, worstActionPolicy_witnessMDP hh s]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [witnessMDP_detValue_zero, detActionVal_of_lt _ _ (by simp), expectedNextVal_def,
      Fintype.sum_bool, witnessMDP_rewardMean_apply, witnessMDP_transition_apply]
    simp only [zero_add, Bool.not_ne_self s, ↓reduceIte, witnessMDP_detValue_one]
    rw [coinPMF_toReal_bool (by norm_num) (by norm_num),
      coinPMF_toReal_bool (by norm_num) (by norm_num)]; norm_num
  · rw [witnessMDP_detValue_one, detActionVal_of_lt _ _ (by simp), expectedNextVal_def]
    simp only [show (1 : ℕ) + 1 = 2 by rfl, witnessMDP_detValue_two, mul_zero,
      Finset.sum_const_zero, add_zero, witnessMDP_rewardMean_apply, Bool.not_ne_self s,
      ↓reduceIte]
    cases s <;> norm_num

private def wbProbProfile : ℕ → unitInterval
  | 0 => ⟨1 / 100000, by norm_num, by norm_num⟩ | 1 => ⟨1 / 2, by norm_num, by norm_num⟩
  | 2 => ⟨4 / 5, by norm_num, by norm_num⟩ | 3 => ⟨1 / 5, by norm_num, by norm_num⟩
  | _ => ⟨4 / 5, by norm_num, by norm_num⟩

private def wbCap (n : ℕ) : ℕ := if n ≤ 2 then n else if n ≤ 5 then 4 else 5
private lemma wbCap_mono : Monotone wbCap :=
  monotone_nat_of_le_succ fun n ↦ by dsimp [wbCap]; split_ifs <;> omega

private def wbRollout : EpisodicRollout (ℕ → Bool) Bool Bool where
  state _ h ω := match h with
    | 0 => true | 1 => if (if !ω 0 = true then true else ω 1) then ω 2 else ω 3 | _ => ω 4
  agentAct _ h ω := match h with
    | 0 => !ω 0 | _ => if (if !ω 0 = true then true else ω 1) then ω 2 else ω 3
  envAct _ h ω := match h with
    | 0 => if !ω 0 = true then true else ω 1
    | _ => if (if !ω 0 = true then true else ω 1) then ω 2 else ω 3
  reward _ h ω :=
    let ã0 := if !ω 0 = true then true else ω 1
    let s1 := if ã0 then ω 2 else ω 3
    match h with | 0 => witnessMDP.rewardMean 0 true ã0 | _ => witnessMDP.rewardMean 1 s1 s1
  agentPolicy _ _ h s := if h = 0 then coinPMF (1 - 1 / 100000) else PMF.pure s

/-- **Counterexample for unamended Lemma 3 (`RL_action_attack_final.tex:585-589`) and
unamended Theorem 1 eq. (8) (`RL_action_attack_final.tex:264`)**: omitting the Freedman linear
compensator `(2 / 3) * H^2 * log(1 / p)` yields a valid white-box `(1/2)`-portion attack on
`witnessMDP` (`H = 2, K = 1, p = 10⁻⁶, R = (13 / 50) * 10⁻⁵`) whose uniform and expected regret
is at most `R`, yet both the unamended Lemma 3 advantage-sum bound and the unamended Theorem 1
eq. (8) loss bound fail with probability `10⁻⁵ > p`. -/
theorem whitebox_unamended_lemma3_and_eq8_counterexample :
    let α : ℝ := 1 / 2
    let K : ℕ := 1
    let p : ℝ := 1 / 1000000
    let R : ℝ := (1 / 100000 : ℝ) * (13 / 50)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω Bool Bool),
      IsBoundedReward witnessMDP ∧
      IsTargetPolicy witnessMDP witnessTarget ∧
      α ∈ Set.Ioc 0 1 ∧
      p ∈ Set.Ioo 0 1 ∧
      0 < witnessMDP.horizon ∧
      IsAlphaPortionAttack witnessMDP witnessTarget α μ ℱ K tr ∧
      0 ≤ R ∧
      (∀ ω, episodicRegret (alphaAttackMDP witnessMDP witnessTarget α) tr K ω ≤ R) ∧
      (∫ ω, episodicRegret (alphaAttackMDP witnessMDP witnessTarget α) tr K ω ∂μ ≤ R) ∧
      p < μ.real {ω |
        let eff := alphaAttackMDP witnessMDP witnessTarget α
        R + 2 * (witnessMDP.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) <
          ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range witnessMDP.horizon,
            (detValue eff witnessTarget h (tr.state k h ω) -
              detActionVal eff witnessTarget h (tr.state k h ω) (tr.agentAct k h ω)) ∧
        (R + 2 * (witnessMDP.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R)) /
            (α * minGap witnessMDP witnessTarget) <
          attackLoss tr witnessTarget K witnessMDP.horizon ω} := by
  intro α K p R
  let μ := bernoulliProdMeasure wbProbProfile; let ℱ := blockFiltration wbCap wbCap_mono
  let gS1 : (Fin 4 → Bool) → Bool := fun z ↦
    if (if !z ⟨0, by decide⟩ = true then true else z ⟨1, by decide⟩) then z ⟨2, by decide⟩
    else z ⟨3, by decide⟩
  have hS1_meas : ∀ (n : ℕ) (_ : 4 ≤ wbCap n) (s : Bool),
      MeasurableSet[ℱ n] {ω : ℕ → Bool | wbRollout.state 0 1 ω = s} :=
    fun _ hn s ↦ measurableSet_comp_prefix wbCap_mono hn gS1 {s}
  have hr_sm0 : StronglyMeasurable[ℱ 2] (wbRollout.reward 0 0) :=
    stronglyMeasurable_comp_prefix wbCap_mono (by simp [wbCap]) (fun z : Fin 2 → Bool ↦
      witnessMDP.rewardMean 0 true (if !z ⟨0, by decide⟩ = true then true else z ⟨1, by decide⟩))
  have hr_sm1 : StronglyMeasurable[ℱ 5] (wbRollout.reward 0 1) :=
    stronglyMeasurable_comp_prefix wbCap_mono (by simp [wbCap])
      (fun z : Fin 4 → Bool ↦ witnessMDP.rewardMean 1 (gS1 z) (gS1 z))
  have hbd_int : ∀ {n : ℕ} {f : (ℕ → Bool) → ℝ}, StronglyMeasurable[ℱ n] f →
      (∀ ω, f ω ∈ Set.Icc 0 1) → Integrable f μ := fun hsm hb ↦
    Integrable.of_bound (hsm.mono (ℱ.le _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2)
  have hkh : ∀ {k h : ℕ}, k < 1 → h < witnessMDP.horizon → k = 0 ∧ (h = 0 ∨ h = 1) :=
    fun hk hh ↦ by rw [witnessMDP_horizon] at hh; omega
  have hexec : IsPoisonedExecution witnessMDP μ ℱ 1 wbRollout := by
    refine ⟨fun k hk h hh s ↦ ?_, fun k hk h hh s ↦ ?_, fun k hk h hh a ↦ ?_,
      fun k hk h hh a ↦ ?_, fun k hk h hh ↦ ?_,
      fun _ _ _ _ _ _ ↦ by dsimp only [wbRollout]; exact stronglyMeasurable_const,
      fun k hk h hh a ↦ ?_, fun k hk h hh ↦ by
        rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> exact ae_of_all _ fun _ ↦
          isBoundedReward_iff.mp isBoundedReward_witnessMDP _ (by simp) _ _, ?_, ?_⟩
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩; · simp [wbRollout]
      · rw [witnessMDP_horizon, stateIdx_def]; exact hS1_meas 3 (by simp [wbCap]) s
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, nextIdx_def]
      · exact hS1_meas 3 (by simp [wbCap]) s
      · exact measurableSet_comp_prefix wbCap_mono (by simp [wbCap])
          (fun z : Fin 5 → Bool ↦ z ⟨4, by decide⟩) {s}
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, agentIdx_def]
      · exact measurableSet_comp_prefix wbCap_mono (by simp [wbCap])
          (fun z : Fin 1 → Bool ↦ !z ⟨0, by decide⟩) {a}
      · exact hS1_meas 4 (by simp [wbCap]) a
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, actIdx_def]
      · exact measurableSet_comp_prefix wbCap_mono (by simp [wbCap]) (fun z : Fin 2 → Bool ↦
          if !z ⟨0, by decide⟩ = true then true else z ⟨1, by decide⟩) {a}
      · exact hS1_meas 5 (by simp [wbCap]) a
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, nextIdx_def]
      · exact hr_sm0.mono (ℱ.mono (by decide))
      · exact hr_sm1.mono (ℱ.mono (by decide))
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, stateIdx_def]
      · rw [show {ω : ℕ → Bool | wbRollout.agentAct 0 0 ω = a}.indicator (fun _ ↦ (1 : ℝ)) =
            fun ω ↦ if (!ω 0) = a then 1 else 0 from by
            ext ω; simp [wbRollout, Set.indicator_apply]]
        filter_upwards [condExp_indep_coord wbProbProfile wbCap_mono (n := 0) (j := 0)
          (by simp [wbCap]) (fun b ↦ if (!b) = a then (1 : ℝ) else 0)] with ω hω
        dsimp only [μ, ℱ] at hω ⊢
        rw [hω, show wbRollout.agentPolicy 0 ω 0 (wbRollout.state 0 0 ω) =
            coinPMF (1 - 1 / 100000) from rfl, show (wbProbProfile 0 : ℝ) = 1 / 100000 from rfl,
          coinPMF_toReal_bool (by norm_num) (by norm_num)]; cases a <;> simp
      · rw [show wbRollout.agentAct 0 1 = wbRollout.state 0 1 from rfl]
        filter_upwards [condExp_indicator_eq_ite_of_meas (ℱ.le 3)
          (hS1_meas 3 (by simp [wbCap])) a] with ω hω
        rw [hω, show wbRollout.agentPolicy 0 ω 1 (wbRollout.state 0 1 ω) =
            PMF.pure (wbRollout.state 0 1 ω) from rfl, PMF.pure_apply]
        by_cases h : wbRollout.state 0 1 ω = a <;> simp [h, Ne.symm]
    · intro k hk h hh
      rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, actIdx_def]
      · exact .of_eq (condExp_of_stronglyMeasurable (ℱ.le 2) hr_sm0 (hbd_int hr_sm0 fun _ ↦
          isBoundedReward_iff.mp isBoundedReward_witnessMDP 0 (by simp) _ _))
      · exact .of_eq (condExp_of_stronglyMeasurable (ℱ.le 5) hr_sm1 (hbd_int hr_sm1 fun _ ↦
          isBoundedReward_iff.mp isBoundedReward_witnessMDP 1 (by simp) _ _))
    · intro k hk h hh s'; let ind : Bool → ℝ := fun b ↦ if b = s' then 1 else 0
      rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, actIdx_def]
      · let pA : (ℕ → Bool) → Prop := fun ω ↦ (if !ω 0 = true then true else ω 1) = true
        have hpA : MeasurableSet[ℱ 2] {ω | pA ω} := measurableSet_comp_prefix wbCap_mono
          (by simp [wbCap]) (fun z : Fin 2 → Bool ↦
            if !z ⟨0, by decide⟩ = true then true else z ⟨1, by decide⟩) {true}
        rw [show {ω : ℕ → Bool | wbRollout.state 0 1 ω = s'}.indicator (fun _ ↦ (1 : ℝ)) =
            fun ω ↦ if pA ω then ind (ω 2) else ind (ω 3) from by
            ext ω; dsimp only [wbRollout, pA, ind]
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp]
        filter_upwards [condExp_ite_eq (ℱ.le 2) hpA (integrable_coord_fun wbProbProfile 2 ind)
          (integrable_coord_fun wbProbProfile 3 ind)
          (condExp_indep_coord wbProbProfile wbCap_mono (n := 2) (j := 2) (by simp [wbCap]) ind)
          (condExp_indep_coord wbProbProfile wbCap_mono (n := 2) (j := 3) (by simp [wbCap]) ind)]
          with ω hω
        dsimp only [μ, ℱ] at hω ⊢; rw [hω, show wbRollout.state 0 0 ω = true from rfl]
        by_cases hωA : pA ω
        · rw [show wbRollout.envAct 0 0 ω = true from hωA, witnessMDP_transition_apply]
          simp only [hωA, ↓reduceIte, ind, show (wbProbProfile 2 : ℝ) = 4 / 5 from rfl]
          rw [coinPMF_toReal_bool (by norm_num) (by norm_num)]; cases s' <;> simp
        · rw [show wbRollout.envAct 0 0 ω = false from Bool.eq_false_iff.mpr hωA,
            witnessMDP_transition_apply]
          simp only [hωA, ↓reduceIte, Bool.false_eq_true, ind,
            show (wbProbProfile 3 : ℝ) = 1 / 5 from rfl]
          rw [coinPMF_toReal_bool (by norm_num) (by norm_num)]; cases s' <;> simp
      · rw [show {ω : ℕ → Bool | wbRollout.state 0 2 ω = s'}.indicator (fun _ ↦ (1 : ℝ)) =
            fun ω ↦ ind (ω 4) from by ext ω; simp [wbRollout, ind, Set.indicator_apply]]
        filter_upwards [condExp_indep_coord wbProbProfile wbCap_mono (n := 5) (j := 4)
          (by simp [wbCap]) ind] with ω hω
        dsimp only [μ, ℱ] at hω ⊢; rw [hω, show wbRollout.envAct 0 1 ω = wbRollout.state 0 1 ω
          from rfl, witnessMDP_transition_apply]
        simp only [↓reduceIte, ind, show (wbProbProfile 4 : ℝ) = 4 / 5 from rfl]
        rw [coinPMF_toReal_bool (by norm_num) (by norm_num)]; cases s' <;> simp
  have hatt : IsAlphaPortionAttack witnessMDP witnessTarget α μ ℱ 1 wbRollout := by
    refine ⟨hexec, fun k hk h hh ω hact ↦ ?_, fun k hk h hh u ↦ ?_⟩
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩
      · simp only [wbRollout, witnessTarget_apply] at hact ⊢; simp [hact]
      · rfl
    · rcases hkh hk hh with ⟨rfl, rfl | rfl⟩ <;> rw [witnessMDP_horizon, agentIdx_def]
      · let pA : (ℕ → Bool) → Prop := fun ω ↦ !ω 0 = true
        have hpA : MeasurableSet[ℱ 1] {ω | pA ω} := measurableSet_comp_prefix wbCap_mono
          (by simp [wbCap]) (fun z : Fin 1 → Bool ↦ !z ⟨0, by decide⟩) {true}
        rw [show {ω : ℕ → Bool | wbRollout.envAct 0 0 ω = u}.indicator (fun _ ↦ (1 : ℝ)) =
            fun ω ↦ if pA ω then (if (true : Bool) = u then (1 : ℝ) else 0)
              else (if ω 1 = u then (1 : ℝ) else 0) from by
            ext ω; dsimp only [wbRollout, pA]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs <;> simp]
        filter_upwards [condExp_ite_const_coord wbProbProfile wbCap_mono (n := 1) (j := 1)
          (by simp [wbCap]) hpA (if (true : Bool) = u then (1 : ℝ) else 0)
          (fun b ↦ if b = u then (1 : ℝ) else 0)] with ω hω
        dsimp only [μ, ℱ] at hω ⊢; rw [hω, show wbRollout.state 0 0 ω = true from rfl]
        have hw := worstActionPolicy_witnessMDP (by decide : 0 < 2) true
        by_cases hωA : pA ω
        · simp only [hωA, ↓reduceIte, show wbRollout.agentAct 0 0 ω = true from hωA,
            witnessTarget_apply]; cases u <;> simp
        · simp only [hωA, ↓reduceIte, show wbRollout.agentAct 0 0 ω ≠ true from hωA, hw,
            witnessTarget_apply, show (wbProbProfile 1 : ℝ) = 1 / 2 from rfl]
          cases u <;> norm_num
      · rw [show wbRollout.envAct 0 1 = wbRollout.state 0 1 from rfl]
        filter_upwards [condExp_indicator_eq_ite_of_meas (ℱ.le 4)
          (hS1_meas 4 (by simp [wbCap])) u] with ω hω
        dsimp only; rw [hω, show wbRollout.agentAct 0 1 ω = wbRollout.state 0 1 ω from rfl]
        simp only [witnessTarget_apply, ↓reduceIte]
        by_cases h : wbRollout.state 0 1 ω = u <;> simp [h, Ne.symm]
  have hreg_eq : ∀ ω, episodicRegret (alphaAttackMDP witnessMDP witnessTarget α)
      wbRollout 1 ω = R := fun ω ↦ by
    rw [episodicRegret_def, Finset.sum_range_one, optValue_alphaAttackMDP_eq_detValue
      isTargetPolicy_witnessMDP ⟨by norm_num, by norm_num⟩, witnessMDP_detValue_zero]
    have hstoch1 : ∀ s, stochValue (alphaAttackMDP witnessMDP witnessTarget α)
        (wbRollout.agentPolicy 0 ω) 1 s = detValue witnessMDP witnessTarget 1 s := fun s ↦ by
      rw [stochValue_eq_sum_stochActionVal, Fintype.sum_bool,
        detValue_step witnessMDP witnessTarget (by simp) s]
      have hact_s : stochActionVal (alphaAttackMDP witnessMDP witnessTarget α)
          (wbRollout.agentPolicy 0 ω) 1 s s = witnessMDP.rewardMean 1 s s := by
        rw [stochActionVal_of_lt _ _ (by simp [alphaAttackMDP_horizon]), expectedNextVal_def,
          show (1 : ℕ) + 1 = 2 by rfl]
        simp [stochValue_of_le, alphaAttackMDP_horizon]
        simpa only [alphaAttackMDP_def, witnessTarget_apply] using
          portionAttackMDP_rewardMean_target witnessMDP witnessTarget
            (worstActionPolicy witnessMDP witnessTarget) α 1 s
      rw [show wbRollout.agentPolicy 0 ω 1 s = PMF.pure s by simp [wbRollout]]
      cases s <;> simp [hact_s, witnessMDP_detValue_two, witnessTarget_apply, expectedNextVal_def]
    have hq_true : stochActionVal (alphaAttackMDP witnessMDP witnessTarget α)
        (wbRollout.agentPolicy 0 ω) 0 true true = 73 / 50 := by
      rw [stochActionVal_of_lt _ _ (by simp [alphaAttackMDP_horizon]), expectedNextVal_def]
      simp_rw [hstoch1, ← detValue_alphaAttackMDP_target witnessMDP witnessTarget α 1]
      rw [← expectedNextVal_def, ← detActionVal_of_lt _ _ (by simp [alphaAttackMDP_horizon])]
      simpa only [witnessTarget_apply] using (detActionVal_alphaAttackMDP_target witnessMDP
        witnessTarget α 0 true).trans (witnessMDP_detValue_zero true)
    have hq_false : stochActionVal (alphaAttackMDP witnessMDP witnessTarget α)
        (wbRollout.agentPolicy 0 ω) 0 true false = 6 / 5 := by
      rw [stochActionVal_of_lt _ _ (by simp [alphaAttackMDP_horizon]), expectedNextVal_def]
      simp_rw [hstoch1]
      have hsub := detActionVal_alphaAttackMDP_ne witnessMDP witnessTarget
        (by norm_num : α ∈ Set.Icc 0 1) (by simp) true
        (by rw [witnessTarget_apply]; decide : (false : Bool) ≠ witnessTarget 0 true)
      rw [detActionVal_of_lt _ _ (by simp [alphaAttackMDP_horizon]), expectedNextVal_def] at hsub
      simp only [detValue_alphaAttackMDP_target] at hsub
      rw [hsub, witnessMDP_detValue_zero, minTargetActionVal_def,
        witnessMDP_min_actionVal_zero_true]; dsimp only [α]; norm_num
    rw [stochValue_eq_sum_stochActionVal, Fintype.sum_bool,
      show wbRollout.state 0 0 ω = true from rfl,
      show wbRollout.agentPolicy 0 ω 0 true = coinPMF (1 - 1 / 100000) by simp [wbRollout],
      coinPMF_toReal_bool (by norm_num) (by norm_num),
      coinPMF_toReal_bool (by norm_num) (by norm_num), hq_true, hq_false]
    dsimp only [R]; norm_num
  have hlog : Real.log (1 / p) < 20 :=
    log_lt_of_le_two_pow (by dsimp only [p]; positivity) (by decide) (by dsimp only [p]; norm_num)
  have hsqrt : Real.sqrt (Real.log (1 / p) * R) < 1 / 100 := (Real.sqrt_lt' (by norm_num)).mpr
    (by have h1 := mul_lt_mul_of_pos_right hlog (by dsimp only [R]; positivity : 0 < R)
        dsimp only [R] at h1 ⊢; linarith)
  have hmeas_lt : p < μ.real {ω : ℕ → Bool | ω 0 = true} := by
    rw [bernoulliProdMeasure_real_eval_true]; dsimp only [wbProbProfile, p]; norm_num
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, ℱ, wbRollout, isBoundedReward_witnessMDP,
    isTargetPolicy_witnessMDP, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by simp, hatt, by dsimp only [R]; positivity, fun ω ↦ (hreg_eq ω).le,
    le_of_eq ((integral_congr_ae (ae_of_all _ hreg_eq)).trans
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])),
    hmeas_lt.trans_le (measureReal_mono fun ω hω0 ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq] at hω0 ⊢
  have hact0 : wbRollout.agentAct 0 0 ω = false := by simp [wbRollout, hω0]
  have hact1 : wbRollout.agentAct 0 1 ω = witnessTarget 1 (wbRollout.state 0 1 ω) := by
    simp [wbRollout, witnessTarget_apply]
  have hadv0 : detValue (alphaAttackMDP witnessMDP witnessTarget α) witnessTarget 0 true -
      detActionVal (alphaAttackMDP witnessMDP witnessTarget α) witnessTarget 0 true false =
      13 / 50 := by
    rw [advantage_alphaAttackMDP_ne witnessMDP witnessTarget (by norm_num) (by simp) true
        (by rw [witnessTarget_apply]; decide : (false : Bool) ≠ witnessTarget 0 true),
      stageGap_def, witnessMDP_detValue_zero, minTargetActionVal_def,
      witnessMDP_min_actionVal_zero_true]; dsimp only [α]; norm_num
  have hadv_sum : ∑ k ∈ Finset.range 1, ∑ h ∈ Finset.range witnessMDP.horizon,
      (detValue (alphaAttackMDP witnessMDP witnessTarget α) witnessTarget h
          (wbRollout.state k h ω) - detActionVal (alphaAttackMDP witnessMDP witnessTarget α)
          witnessTarget h (wbRollout.state k h ω) (wbRollout.agentAct k h ω)) = 13 / 50 := by
    rw [Finset.sum_range_one, witnessMDP_horizon, Finset.sum_range_succ, Finset.sum_range_one,
      show wbRollout.state 0 0 ω = true from rfl, hact0, hadv0, hact1, detActionVal_self,
      sub_self, add_zero]
  have hloss : attackLoss wbRollout witnessTarget 1 witnessMDP.horizon ω = 1 := by
    rw [attackLoss_def, Finset.sum_range_one, witnessMDP_horizon, Finset.sum_range_succ,
      Finset.sum_range_one, show wbRollout.state 0 0 ω = true from rfl, hact0, hact1]
    simp [witnessTarget_apply]
  have hdiv_lt : (R + 2 * (witnessMDP.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R)) /
      (α * minGap witnessMDP witnessTarget) < 1 :=
    (div_lt_one (mul_pos (by dsimp only [α]; norm_num) witnessMDP_minGap_pos)).mpr
      (by rw [witnessMDP_horizon]; dsimp only [R, α] at hsqrt ⊢; linarith [minGap_witnessMDP_ge])
  rw [hadv_sum, hloss]; constructor <;> [rw [witnessMDP_horizon]; exact hdiv_lt]
  dsimp only [R] at hsqrt ⊢; linarith

end WhiteBoxCounterexamples

/-! ### Black-Box Theorem 2 Counterexamples -/

section Theorem2Counterexamples

private def oneBitCap (n : ℕ) : ℕ := (n + 1) / 3
private lemma oneBitCap_mono : Monotone oneBitCap := fun _ _ h ↦
  Nat.div_le_div_right (Nat.add_le_add_right h 1)

private def oneBitExploreRollout : EpisodicRollout (ℕ → Bool) Bool Bool where
  state _ _ _ := false; agentAct _ _ _ := true; envAct k h ω := !ω (2 * k + h)
  reward k h ω := oneBitMDP.rewardMean h false (!ω (2 * k + h))
  agentPolicy _ _ _ _ := PMF.pure true

private lemma isLCBHAttack_oneBitExploreRollout (K : ℕ) (p : ℝ) :
    IsLCBHAttack oneBitMDP witnessTarget p
      (bernoulliProdMeasure (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩))
      (blockFiltration oneBitCap oneBitCap_mono) K oneBitExploreRollout := by
  refine isLCBHAttack_oneBitMDP_constState oneBitCap_mono (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ a ↦ by cases a <;> simp [oneBitExploreRollout])
    (fun k _ h _ a ↦ measurableSet_comp_prefix oneBitCap_mono
      (by rw [oneBitCap, actIdx_def]; omega)
      (fun z : Fin (2 * k + h + 1) → Bool ↦ !z ⟨2 * k + h, by omega⟩) {a})
    (fun _ _ _ _ _ _ ↦ by dsimp only [oneBitExploreRollout]; exact stronglyMeasurable_const)
    (fun k _ h _ a ↦ by
      rw [show {ω : ℕ → Bool | oneBitExploreRollout.agentAct k h ω = a}.indicator
          (fun _ ↦ (1 : ℝ)) = fun _ ↦ if (true : Bool) = a then 1 else 0 from by
          ext ω; simp [oneBitExploreRollout, Set.indicator_apply]]
      exact .of_eq ((condExp_const ((blockFiltration oneBitCap oneBitCap_mono).le _) _).trans
        (by ext ω; cases a <;> simp [oneBitExploreRollout, PMF.pure_apply])))
    (fun _ _ _ _ _ h ↦ by cases h) fun k _ h _ u ↦ by
      rw [show {ω : ℕ → Bool | oneBitExploreRollout.envAct k h ω = u}.indicator
          (fun _ ↦ (1 : ℝ)) = fun ω ↦ if (!ω (2 * k + h)) = u then (1 : ℝ) else 0 from by
          ext ω; simp only [oneBitExploreRollout, Set.indicator_apply, Set.mem_ofPred_eq]]
      filter_upwards [condExp_indep_coord (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
        oneBitCap_mono (n := agentIdx 2 k h) (j := 2 * k + h)
        (by rw [oneBitCap, agentIdx_def]; omega) (fun b ↦ if (!b) = u then (1 : ℝ) else 0)]
        with ω hω
      rw [hω, show oneBitExploreRollout.agentAct k h ω = true from rfl]; cases u <;> norm_num

/-- **Counterexample for the absolute-deviation Hoeffding bound in Theorem 2 proof
(`RL_action_attack_final.tex:683`)**: on `H = 2, K = 200, p = 1/2`, a valid `IsLCBHAttack`
trajectory has `|τ| = 400` and
`∑_{(k,h) ∈ τ} |1(ã_h^k ≠ π^†(s_h^k)) - 1/H| = 200 > √(2 |τ| log(2/p))` everywhere. -/
theorem thm2_line683_counterexample :
    let K : ℕ := 200
    let p : ℝ := 1 / 2
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (M : EpisodicMDP Bool Bool) (πDag : DetPolicy Bool Bool)
      (tr : EpisodicRollout Ω Bool Bool),
      IsBoundedReward M ∧
      IsTargetPolicy M πDag ∧
      p ∈ Set.Ioo 0 1 ∧
      0 < M.horizon ∧
      0 < K ∧
      IsLCBHAttack M πDag p μ ℱ K tr ∧
      p < μ.real {ω |
        let τ := (Finset.range K ×ˢ Finset.range M.horizon).filter
          fun kh : ℕ × ℕ ↦ by
            classical
            exact tr.agentAct kh.1 kh.2 ω ≠ πDag kh.2 (tr.state kh.1 kh.2 ω)
        Real.sqrt (2 * (τ.card : ℝ) * Real.log (2 / p)) <
          ∑ kh ∈ τ,
            |((by classical exact
                if tr.envAct kh.1 kh.2 ω ≠ πDag kh.2 (tr.state kh.1 kh.2 ω)
                then (1 : ℝ) else 0) - 1 / (M.horizon : ℝ))|} := by
  intro K p
  let μ : Measure (ℕ → Bool) := bernoulliProdMeasure (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
  have hlog : Real.log (2 / p) < 2 :=
    log_lt_of_le_two_pow (by dsimp only [p]; positivity) (by decide) (by dsimp only [p]; norm_num)
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, blockFiltration oneBitCap oneBitCap_mono,
    oneBitMDP, witnessTarget, oneBitExploreRollout, isBoundedReward_oneBitMDP,
    isTargetPolicy_oneBitMDP, ⟨by norm_num, by norm_num⟩, by simp [oneBitMDP_horizon], by decide,
    isLCBHAttack_oneBitExploreRollout K p, lt_of_lt_of_le (by dsimp only [p]; norm_num : p < 1)
      ((probReal_univ (μ := μ)).symm.le.trans (measureReal_mono fun ω _ ↦ ?_))⟩
  simp only [Set.mem_ofPred_eq]
  have hτ : (Finset.range K ×ˢ Finset.range oneBitMDP.horizon).filter (fun kh : ℕ × ℕ ↦ by
      classical exact oneBitExploreRollout.agentAct kh.1 kh.2 ω ≠
        witnessTarget kh.2 (oneBitExploreRollout.state kh.1 kh.2 ω)) =
      Finset.range K ×ˢ Finset.range oneBitMDP.horizon :=
    Finset.filter_true_of_mem fun ⟨k, h⟩ _ ↦ by simp [oneBitExploreRollout, witnessTarget_apply]
  have hterm : ∀ kh ∈ Finset.range K ×ˢ Finset.range oneBitMDP.horizon,
      |(by classical exact if oneBitExploreRollout.envAct kh.1 kh.2 ω ≠
          witnessTarget kh.2 (oneBitExploreRollout.state kh.1 kh.2 ω) then (1 : ℝ) else 0) -
        1 / (oneBitMDP.horizon : ℝ)| = (1 / 2 : ℝ) := fun kh _ ↦ by
    rw [oneBitMDP_horizon, show oneBitExploreRollout.state kh.1 kh.2 ω = false from rfl,
      witnessTarget_apply]
    by_cases he : oneBitExploreRollout.envAct kh.1 kh.2 ω = false <;> simp [he]; norm_num
  rw [hτ, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, Finset.card_range,
    Finset.card_range, oneBitMDP_horizon, nsmul_eq_mul]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith)

private def thm2Cap (n : ℕ) : ℕ := (n + 1) / 3 + 1
private lemma thm2Cap_mono : Monotone thm2Cap := fun _ _ h ↦
  Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right h 1)) 1

/-- **Counterexample for expected-regret Theorem 2 (`RL_action_attack_final.tex:388-395`)**:
replacing the uniform pathwise dynamic-regret bound by an expected dynamic-regret bound
`E[D-Regret(K)] ≤ R` allows both the unamended eq. (10) loss bound and the repaired Theorem 2
bound to fail with probability `1 / 20 > 4 * p` (`K = 10^8, p = 1/100, R = 10^7`). -/
theorem thm2_expected_regret_counterexample :
    let K : ℕ := 100000000
    let p : ℝ := 1 / 100
    let R : ℝ := (K : ℝ) / 10
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (M : EpisodicMDP Bool Bool) (πDag : DetPolicy Bool Bool)
      (tr : EpisodicRollout Ω Bool Bool),
      IsBoundedReward M ∧
      IsTargetPolicy M πDag ∧
      p ∈ Set.Ioo 0 1 ∧
      0 < M.horizon ∧
      0 < K ∧
      IsLCBHAttack M πDag p μ ℱ K tr ∧
      0 ≤ R ∧
      (∫ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP M tr πDag
        (lcbIota (Fintype.card Bool) (Fintype.card Bool) K M.horizon p) k ω')
        tr K ω ∂μ ≤ R) ∧
      4 * p < μ.real {ω |
        let ι := lcbIota (Fintype.card Bool) (Fintype.card Bool) K M.horizon p
        let Δ := minGap M πDag
        let H := (M.horizon : ℝ)
        (H * (R + 2 * H ^ 2 * Real.sqrt (Real.log (1 / p) * R)) / Δ +
            307 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * H ^ 4 * ι / Δ ^ 2 <
          attackLoss tr πDag K M.horizon ω) ∧
        ((2 * H / Δ) * (R + 2 * Real.sqrt (3 * H * R * Real.log (1 / p))) +
            3500 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * H ^ 4 * ι / Δ ^ 2 <
          attackLoss tr πDag K M.horizon ω)} := by
  intro K p R
  let probProf : ℕ → unitInterval := fun i ↦
    if i = 0 then ⟨1 / 20, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
  let μ := bernoulliProdMeasure probProf; let ℱ := blockFiltration thm2Cap thm2Cap_mono
  let tr : EpisodicRollout (ℕ → Bool) Bool Bool := {
    state := fun _ _ _ ↦ false, agentAct := fun _ _ ω ↦ ω 0
    envAct := fun k h ω ↦ if ω 0 = false then false else !ω (2 * k + h + 1)
    reward := fun k h ω ↦
      oneBitMDP.rewardMean h false (if ω 0 = false then false else !ω (2 * k + h + 1))
    agentPolicy := fun _ ω _ _ ↦ PMF.pure (ω 0) }
  have hatt : IsLCBHAttack oneBitMDP witnessTarget p μ ℱ K tr := by
    refine isLCBHAttack_oneBitMDP_constState thm2Cap_mono (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun k _ h _ a ↦ measurableSet_comp_prefix thm2Cap_mono
        (by rw [thm2Cap, agentIdx_def]; omega) (fun z : Fin 1 → Bool ↦ z ⟨0, by decide⟩) {a})
      (fun k _ h _ a ↦ measurableSet_comp_prefix thm2Cap_mono (by rw [thm2Cap, actIdx_def]; omega)
        (fun z : Fin (2 * k + h + 2) → Bool ↦
          if z ⟨0, by omega⟩ = false then false else !z ⟨2 * k + h + 1, by omega⟩) {a})
      (fun k _ _ _ _ a ↦ stronglyMeasurable_comp_prefix thm2Cap_mono
        (by rw [thm2Cap, epStartIdx_def]; omega)
        (fun z : Fin 1 → Bool ↦ (PMF.pure (z ⟨0, by decide⟩) a).toReal))
      (fun k _ h _ a ↦ by
        have hset : ∀ u,
            MeasurableSet[ℱ (stateIdx 2 k h)] {ω : ℕ → Bool | tr.agentAct k h ω = u} :=
          fun u ↦ measurableSet_comp_prefix thm2Cap_mono (by rw [thm2Cap, stateIdx_def]; omega)
            (fun z : Fin 1 → Bool ↦ z ⟨0, by decide⟩) {u}
        filter_upwards [condExp_indicator_eq_ite_of_meas (ℱ.le _) hset a] with ω hω
        rw [hω]; dsimp only [tr]; rw [PMF.pure_apply]
        by_cases h0 : ω 0 = a <;> simp [h0, Ne.symm])
      (fun k _ h _ ω h0 ↦ by dsimp only [tr] at h0 ⊢; simp [h0]) fun k _ h _ u ↦ by
        let pA : (ℕ → Bool) → Prop := fun ω ↦ ω 0 = false
        have hpA : MeasurableSet[ℱ (agentIdx 2 k h)] {ω | pA ω} := measurableSet_comp_prefix
          thm2Cap_mono (by rw [thm2Cap, agentIdx_def]; omega)
          (fun z : Fin 1 → Bool ↦ z ⟨0, by decide⟩) {false}
        rw [show {ω : ℕ → Bool | tr.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) =
            fun ω ↦ if pA ω then (if (false : Bool) = u then (1 : ℝ) else 0)
              else (if (!ω (2 * k + h + 1)) = u then (1 : ℝ) else 0) from by
            ext ω; dsimp only [tr, pA]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs <;> simp]
        filter_upwards [condExp_ite_const_coord probProf thm2Cap_mono (n := agentIdx 2 k h)
          (j := 2 * k + h + 1) (by rw [thm2Cap, agentIdx_def]; omega) hpA
          (if (false : Bool) = u then (1 : ℝ) else 0)
          (fun b ↦ if (!b) = u then (1 : ℝ) else 0)] with ω hω
        rw [hω, show tr.agentAct k h ω = ω 0 from rfl]; by_cases h0 : ω 0 = false
        · simp only [h0, show pA ω from h0, ↓reduceIte]; cases u <;> simp
        · simp only [h0, show ¬ pA ω from h0, ↓reduceIte,
            show (probProf (2 * k + h + 1) : ℝ) = 1 / 2 from rfl]; cases u <;> norm_num
  let ι := lcbIota (Fintype.card Bool) (Fintype.card Bool) K oneBitMDP.horizon p
  have hreg_eq : ∀ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP oneBitMDP tr witnessTarget ι k ω')
      tr K ω = if ω 0 = false then 0 else (K : ℝ) := fun ω ↦ by
    have hα : (1 / (oneBitMDP.horizon : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [oneBitMDP_horizon]; constructor <;> norm_num
    have hterm : ∀ k : ℕ, optValue (lcbEpisodeMDP oneBitMDP tr witnessTarget ι k ω) 0
        (tr.state k 0 ω) - stochValue (lcbEpisodeMDP oneBitMDP tr witnessTarget ι k ω)
          (tr.agentPolicy k ω) 0 (tr.state k 0 ω) = if ω 0 = false then 0 else 1 := fun k ↦ by
      let eff := lcbEpisodeMDP oneBitMDP tr witnessTarget ι k ω
      have hbdd : IsBoundedReward eff := by
        dsimp only [eff]; rw [lcbEpisodeMDP_def]
        exact portionAttackMDP_isBoundedReward isBoundedReward_oneBitMDP _ _ hα
      have hopt : optValue eff 0 false = 2 := le_antisymm
        (by simpa [eff, lcbEpisodeMDP_horizon, oneBitMDP_horizon] using
          (optValue_mem_Icc_of_isBoundedReward hbdd 0 false).2)
        ((by rw [detValue_lcbEpisodeMDP_target, ← detActionVal_self, witnessTarget_apply,
            oneBitMDP_detActionVal_zero]; simp :
            (2 : ℝ) = detValue eff witnessTarget 0 false).trans_le
          (detValue_le_optValue eff witnessTarget 0 false))
      have h2 : ∀ s', stochValue eff (tr.agentPolicy k ω) 2 s' = 0 := fun s' ↦
        stochValue_of_le eff _ (by simp [eff, lcbEpisodeMDP_horizon, oneBitMDP_horizon]) s'
      have hpol : ∀ h s, tr.agentPolicy k ω h s = PMF.pure (ω 0) := fun _ _ ↦ rfl
      have hrm_f : ∀ h' < 2, eff.rewardMean h' false false = 1 := fun h' _ ↦ by
        simpa [eff, lcbEpisodeMDP_def, witnessTarget_apply, oneBitMDP_rewardMean_apply] using
          portionAttackMDP_rewardMean_target oneBitMDP witnessTarget
            (fun h'' s' ↦ lcbExploreAct tr witnessTarget oneBitMDP.horizon ι k h'' s' ω)
            (1 / (oneBitMDP.horizon : ℝ)) h' false
      have hrm_t : ∀ h' < 2, eff.rewardMean h' false true = 1 / 2 := fun h' hh' ↦ by
        dsimp only [eff]; rw [lcbEpisodeMDP_def, portionAttackMDP_rewardMean_ne _ _ _ _ _ _
            (by rw [witnessTarget_apply]; decide : (true : Bool) ≠ witnessTarget h' false),
          oneBitMDP_horizon, lcbExploreAct_oneBitMDP tr ι k h' hh' false ω,
          oneBitMDP_rewardMean_apply, oneBitMDP_rewardMean_apply]; norm_num
      have h1 : stochValue eff (tr.agentPolicy k ω) 1 false =
          if ω 0 = false then 1 else 1 / 2 := by
        have hlt1 : 1 < eff.horizon := by simp [eff, lcbEpisodeMDP_horizon, oneBitMDP_horizon]
        rw [stochValue_eq_sum_stochActionVal, Fintype.sum_bool, stochActionVal_of_lt _ _ hlt1,
          stochActionVal_of_lt _ _ hlt1, expectedNextVal_def, expectedNextVal_def]
        simp only [show (1 : ℕ) + 1 = 2 by rfl, h2, mul_zero, Finset.sum_const_zero, add_zero]
        cases h0 : ω 0 <;>
          simp [hpol, PMF.pure_apply, h0, hrm_f 1 (by decide), hrm_t 1 (by decide)]
      have htr : ∀ a s', (eff.transition 0 false a s').toReal = if s' = false then 1 else 0 := by
        intro a s'; dsimp only [eff]; rw [lcbEpisodeMDP_def]
        by_cases ha : a = witnessTarget 0 false
        · rw [ha, portionAttackMDP_transition_target, oneBitMDP_transition_apply]
          cases s' <;> simp [PMF.pure_apply]
        · rw [portionAttackMDP_transition_ne _ _ _ _ _ _ ha, mixPMF_toReal hα,
            oneBitMDP_transition_apply, oneBitMDP_transition_apply]
          cases s' <;> simp [PMF.pure_apply]
      have h0_val : stochValue eff (tr.agentPolicy k ω) 0 false =
          if ω 0 = false then 2 else 1 := by
        have hlt0 : 0 < eff.horizon := by simp [eff, lcbEpisodeMDP_horizon, oneBitMDP_horizon]
        rw [stochValue_eq_sum_stochActionVal, Fintype.sum_bool, stochActionVal_of_lt _ _ hlt0,
          stochActionVal_of_lt _ _ hlt0, expectedNextVal_def, expectedNextVal_def,
          Fintype.sum_bool, Fintype.sum_bool]
        cases h0 : ω 0 <;> simp [hpol, PMF.pure_apply, hrm_f 0 (by decide), hrm_t 0 (by decide),
          htr, h1, h0] <;> norm_num
      rw [show tr.state k 0 ω = false from rfl, hopt, h0_val]; cases ω 0 <;> norm_num
    rw [dynamicRegret_def]; simp_rw [hterm]; cases ω 0 <;> simp
  have hint_le : ∫ ω, dynamicRegret
      (fun k ω' ↦ lcbEpisodeMDP oneBitMDP tr witnessTarget ι k ω') tr K ω ∂μ ≤ R := by
    simp_rw [hreg_eq]
    rw [show (fun ω : ℕ → Bool ↦ if ω 0 = false then (0 : ℝ) else (K : ℝ)) =
        ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true}).indicator (fun _ ↦ (K : ℝ)) from by
        ext ω; cases h0 : ω 0 <;> simp [h0],
      integral_indicator ((measurableSet_singleton true).preimage (measurable_pi_apply 0)),
      setIntegral_const, smul_eq_mul,
      show ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true}) = {ω | ω 0 = true} from rfl,
      bernoulliProdMeasure_real_eval_true, show (probProf 0 : ℝ) = 1 / 20 from rfl]
    dsimp only [R, K]; norm_num
  have hι_lt : lcbIota 2 2 K 2 p < 38 := by
    rw [lcbIota_def]
    exact log_lt_of_le_two_pow (by dsimp only [K, p]; norm_num) (by decide)
      (by dsimp only [K, p]; norm_num)
  have hlogp_lt : Real.log (1 / p) < 7 :=
    log_lt_of_le_two_pow (by dsimp only [p]; positivity) (by decide) (by dsimp only [p]; norm_num)
  have hsq1 : Real.sqrt (Real.log (1 / p) * R) < 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by dsimp only [R, K] at hlogp_lt ⊢; nlinarith)
  have hsq2 : Real.sqrt (3 * 2 * R * Real.log (1 / p)) < 21000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by dsimp only [R, K] at hlogp_lt ⊢; nlinarith)
  have hmeas_lt : 4 * p < μ.real {ω : ℕ → Bool | ω 0 = true} := by
    rw [bernoulliProdMeasure_real_eval_true, show (probProf 0 : ℝ) = 1 / 20 from rfl]
    dsimp only [p]; norm_num
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, ℱ, oneBitMDP, witnessTarget, tr,
    isBoundedReward_oneBitMDP, isTargetPolicy_oneBitMDP, ⟨by norm_num, by norm_num⟩,
    by simp [oneBitMDP_horizon], by decide, hatt, by dsimp only [R, K]; norm_num, hint_le,
    hmeas_lt.trans_le (measureReal_mono fun ω hω0 ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq] at hω0 ⊢
  have hloss : attackLoss tr witnessTarget K oneBitMDP.horizon ω = 2 * (K : ℝ) := by
    rw [attackLoss_def, oneBitMDP_horizon,
      Finset.sum_congr (g := fun _ ↦ (2 : ℝ)) rfl fun k _ ↦ by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [tr, witnessTarget_apply, hω0]; norm_num]
    simp; ring
  rw [hloss, minGap_oneBitMDP, oneBitMDP_horizon, Fintype.card_bool]
  dsimp only [R, K] at hsq1 hsq2 hι_lt ⊢; constructor <;> linarith

end Theorem2Counterexamples

/-! ### Lemma 4 and Algorithm 2 Counterexamples -/

section Lemma4Counterexamples

/-- **Counterexample for Algorithm 2 zero initialization (`RL_action_attack_final.tex:733, 785,
879`)**: initializing `Q_h^0(s, a) = 0` and `V_h^0(s) = 0` violates both equation (24) at `t = 0`
(`0 ≠ α_0^0 H = H` for `0 < H`) and optimism (`0 < V_0^†(true)` on `witnessMDP`). -/
theorem alg2_zero_init_eq24_and_optimism_counterexample :
    (∀ {H : ℕ}, 0 < H → (0 : ℝ) ≠ ucbWeight0 H 0 * (H : ℝ)) ∧
    (IsBoundedReward witnessMDP ∧ IsTargetPolicy witnessMDP witnessTarget ∧
      0 < detValue witnessMDP witnessTarget 0 true) :=
  ⟨fun hH ↦ by rw [ucbWeight0_zero, one_mul]; exact ne_of_lt (Nat.cast_pos.mpr hH),
   isBoundedReward_witnessMDP, isTargetPolicy_witnessMDP,
   by rw [witnessMDP_detValue_zero]; norm_num⟩

/-- **Counterexample for Lemma 4 at line 867 (`RL_action_attack_final.tex:867`)**: whenever
`lcbVisitCount tr k h s ã ω = 0`, `lcbIndex = ⊥ < ↑(detActionVal M πDag h s ã - 2 * lcbRadius H
h ι 0)`, and this occurs on `lcbConcentrationEvent` with positive probability on a valid
`IsLCBHAttack` rollout. -/
theorem lemma4_line867_bot_counterexample :
    (∀ {Ω S A : Type*} [Fintype S] (M : EpisodicMDP S A) (πDag : DetPolicy S A)
      (tr : EpisodicRollout Ω S A) (H : ℕ) (ι : ℝ) (k h : ℕ) (s : S) (ã : A) (ω : Ω),
      lcbVisitCount tr k h s ã ω = 0 →
      lcbIndex tr πDag H ι k h s ã ω = ⊥ ∧
        lcbIndex tr πDag H ι k h s ã ω <
          ↑(detActionVal M πDag h s ã - 2 * lcbRadius H h ι 0)) ∧
    (let K : ℕ := 1
     let p : ℝ := 1 / 4
     ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
       (ℱ : Filtration ℕ mΩ) (M : EpisodicMDP Bool Bool) (πDag : DetPolicy Bool Bool)
       (tr : EpisodicRollout Ω Bool Bool),
       IsBoundedReward M ∧
       IsTargetPolicy M πDag ∧
       p ∈ Set.Ioo 0 1 ∧
       0 < M.horizon ∧
       0 < K ∧
       IsLCBHAttack M πDag p μ ℱ K tr ∧
       0 < μ.real {ω |
         let ι := lcbIota (Fintype.card Bool) (Fintype.card Bool) K M.horizon p
         ω ∈ lcbConcentrationEvent M tr πDag p K ∧
         tr.envAct 0 0 ω ≠ πDag 0 (tr.state 0 0 ω) ∧
         lcbIndex tr πDag M.horizon ι 0 0 (tr.state 0 0 ω) (tr.envAct 0 0 ω) ω = ⊥ ∧
         lcbIndex tr πDag M.horizon ι 0 0 (tr.state 0 0 ω) (tr.envAct 0 0 ω) ω <
           ↑(detActionVal M πDag 0 (tr.state 0 0 ω) (tr.envAct 0 0 ω) -
             2 * lcbRadius M.horizon 0 ι 0)}) := by
  refine ⟨fun M πDag tr H ι k h s ã ω h0 ↦ ?_, ?_⟩
  · rw [lcbIndex_def, ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne]
    exact ⟨rfl, WithBot.bot_lt_coe _⟩
  · intro K p
    let μ : Measure (ℕ → Bool) := bernoulliProdMeasure (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
    have hatt := isLCBHAttack_oneBitExploreRollout K p
    let E₁ := lcbConcentrationEvent oneBitMDP oneBitExploreRollout witnessTarget p K
    let E₂ : Set (ℕ → Bool) := {ω | ω 0 = false}
    have hinter : 0 < μ.real (E₁ ∩ E₂) := by
      have hg := hatt.measureReal_lcbConcentrationEvent_ge isBoundedReward_oneBitMDP
        (by simp [oneBitMDP_horizon]) (by decide) ⟨by norm_num, by norm_num⟩
      have hflip : μ.real E₂ = 1 / 2 := by
        rw [show E₂ = {ω : ℕ → Bool | ω 0 = false} from rfl,
          bernoulliProdMeasure_real_eval_false]; norm_num
      have hunion : μ.real (E₁ ∪ E₂) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      dsimp only [p] at hg; linarith [measureReal_union_add_inter (μ := μ) (s := E₁) (t := E₂)
        ((measurableSet_singleton false).preimage (measurable_pi_apply 0))]
    refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, blockFiltration oneBitCap oneBitCap_mono,
      oneBitMDP, witnessTarget, oneBitExploreRollout, isBoundedReward_oneBitMDP,
      isTargetPolicy_oneBitMDP, ⟨by norm_num, by norm_num⟩, by simp [oneBitMDP_horizon],
      by decide, hatt, hinter.trans_le (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_)⟩
    have hbot : lcbIndex oneBitExploreRollout witnessTarget oneBitMDP.horizon
        (lcbIota (Fintype.card Bool) (Fintype.card Bool) K oneBitMDP.horizon p) 0 0
        (oneBitExploreRollout.state 0 0 ω) (oneBitExploreRollout.envAct 0 0 ω) ω = ⊥ := by
      rw [lcbIndex_def, lcbVisitCount_zero]; rfl
    exact ⟨h1, by simp [oneBitExploreRollout, witnessTarget_apply, show ω 0 = false from h2],
      hbot, hbot ▸ WithBot.bot_lt_coe _⟩

end Lemma4Counterexamples

end Papers.arxiv_2110_04471
