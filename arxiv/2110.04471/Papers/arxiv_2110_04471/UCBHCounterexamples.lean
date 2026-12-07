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

public import Papers.arxiv_2110_04471.UCBHTheorem

import PaperLib.Probability.Percolation.BernoulliProduct
import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for UCB-H Lemma 4 and Theorem 3 Errata

Constructs explicit, genuine-carrier counterexamples demonstrating why the Lemma 4 and Theorem 3
repairs in Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks
Against Reinforcement Learning* (`arXiv:2110.04471v2`, `RL_action_attack_final.tex`), are
necessary under all standing MDP, target-policy, `IsLCBHAttack`, and `IsUCBHAgent` assumptions:

1. `Papers.arxiv_2110_04471.lemma4_small_c_counterexample`:
   assuming only `0 < c` (`c = 1 / 1000`) rather than `2 ≤ c` in Lemma 4
   (`RL_action_attack_final.tex:752, 755, 879`) allows both eq. (20) and optimism to fail on
   `ucbGoodEvent` with probability strictly greater than `3 * p`.
2. `Papers.arxiv_2110_04471.lemma4_unamended_beta_counterexample`:
   the unamended Lemma 4 confidence radius `(c * H + 2 * (H - h) + 2) * √(H * ι / t)` without the
   factor `2` on `c * H` (`RL_action_attack_final.tex:752, 850`) fails on `ucbGoodEvent` with
   probability `1`.
3. `Papers.arxiv_2110_04471.thm3_phiWeight_mass_loss_counterexample`:
   for `K = 1, H = 2, c = 2` on `unitMDP`, valid `IsLCBHAttack` and `IsUCBHAgent` executions
   satisfy `∑ k < K, φ_{0, 1}^k = 0 < 1 = ∑ k < K, φ_{0, 0}^k` almost surely, refuting the
   mass-conservation identity claimed at `RL_action_attack_final.tex:963, 971`.

## Source correspondence

- `RL_action_attack_final.tex:752, 755, 850, 879, 963, 971`.

## Formalization Notes

All three counterexamples satisfy all standing MDP, target-policy, execution, attack, and UCB-H
assumptions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See also
`Papers/arxiv_2110_04471/Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Private Bernoulli-Product, `unitMDP`, and UCB-H Congruence Helpers -/

section Helpers

open TauCeti.Probability

private lemma log_lt_of_le_two_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hxn : x ≤ (2 : ℝ) ^ n) : Real.log x < (n : ℝ) := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow := pow_lt_pow_left₀ h2 zero_le_two hn.ne'
  rw [← Real.exp_nat_mul, mul_one] at hpow
  exact (Real.log_lt_iff_lt_exp hx).mpr (hxn.trans_lt hpow)

private lemma bool_ne_eq_not {a b : Bool} (h : b ≠ a) : b = !a := by
  cases a <;> cases b <;> simp_all
private lemma bool_self_ne_not (a : Bool) : a ≠ (!a) := by cases a <;> decide
private lemma bool_not_ne_self (a : Bool) : (!a) ≠ a := by cases a <;> decide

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

private lemma condExp_indicator_eq_ite_of_meas {Ω α : Type*} [DecidableEq α]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → α}
    (hf : ∀ x, MeasurableSet[m] {ω | f ω = x}) (x : α) :
    μ[{ω | f ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      fun ω ↦ if f ω = x then (1 : ℝ) else 0 :=
  .of_eq ((condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator (hf x))
    ((integrable_const (1 : ℝ)).indicator (hm _ (hf x)))).trans (by
      ext ω; simp [Set.indicator_apply]))

private lemma bernoulliProdMeasure_real_two_false (p : ℕ → unitInterval)
    {i j : ℕ} (hij : i ≠ j) :
    (bernoulliProdMeasure p).real {ω : ℕ → Bool | ω i = false ∧ ω j = false} =
      (1 - (p i : ℝ)) * (1 - (p j : ℝ)) := by
  have hmul := indepFun_iff_measure_inter_preimage_eq_mul.mp
    ((iIndepFun_eval_bernoulliProdMeasure p).indepFun hij) {false} {false}
    (measurableSet_singleton false) (measurableSet_singleton false)
  rw [measureReal_def, show {ω : ℕ → Bool | ω i = false ∧ ω j = false} =
      (fun ω ↦ ω i) ⁻¹' {false} ∩ (fun ω ↦ ω j) ⁻¹' {false} from rfl, hmul, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, show ((fun ω : ℕ → Bool ↦ ω i) ⁻¹' {false}) =
      {ω | ω i = false} from rfl, show ((fun ω : ℕ → Bool ↦ ω j) ⁻¹' {false}) =
      {ω | ω j = false} from rfl, bernoulliProdMeasure_real_eval_false,
    bernoulliProdMeasure_real_eval_false]

private lemma ucbGreedyAct_eq_of_strict {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) {a : A}
    (hstrict : ∀ b : A, b ≠ a → ucbQTable tr H c ι k h s b ω < ucbQTable tr H c ι k h s a ω) :
    ucbGreedyAct tr H c ι k h s ω = a := by
  by_contra hne; linarith [hstrict _ hne, ucbQTable_le_ucbGreedyAct tr H c ι k h s a ω]

private def unitMDP (a₀ : Bool) (r₀ r₁ : ℝ) : EpisodicMDP Unit Bool where
  horizon := 2; transition _ _ _ := PMF.pure ()
  rewardMean h _ a := if a = a₀ then (if h = 0 then r₀ else r₁) else 0

private lemma unitMDP_horizon (a₀ : Bool) (r₀ r₁ : ℝ) : (unitMDP a₀ r₀ r₁).horizon = 2 := rfl

private def dummyUnitRollout : EpisodicRollout Unit Unit Bool where
  state _ _ _ := (); agentAct _ _ _ := true; envAct _ _ _ := true
  reward _ _ _ := 0; agentPolicy _ _ _ _ := PMF.pure true

private lemma isBoundedReward_unitMDP {a₀ : Bool} {r₀ r₁ : ℝ}
    (h0 : r₀ ∈ Set.Icc 0 1) (h1 : r₁ ∈ Set.Icc 0 1) : IsBoundedReward (unitMDP a₀ r₀ r₁) := by
  rw [isBoundedReward_iff]; intro h _ _ a; dsimp only [unitMDP]
  split_ifs <;> first | exact h0 | exact h1 | exact ⟨le_rfl, zero_le_one⟩

private lemma unitMDP_detActionVal_one (a₀ : Bool) (r₀ r₁ : ℝ) (a : Bool) :
    detActionVal (unitMDP a₀ r₀ r₁) (fun _ _ ↦ a₀) 1 () a = if a = a₀ then r₁ else 0 := by
  rw [detActionVal_of_lt _ _ (by rw [unitMDP_horizon]; exact Nat.one_lt_two),
    expectedNextVal_def]; simp [unitMDP]

private lemma unitMDP_detValue_one (a₀ : Bool) (r₀ r₁ : ℝ) :
    detValue (unitMDP a₀ r₀ r₁) (fun _ _ ↦ a₀) 1 () = r₁ := by
  rw [← detActionVal_self, unitMDP_detActionVal_one]; simp

private lemma unitMDP_detActionVal_zero (a₀ : Bool) (r₀ r₁ : ℝ) (a : Bool) :
    detActionVal (unitMDP a₀ r₀ r₁) (fun _ _ ↦ a₀) 0 () a = (if a = a₀ then r₀ else 0) + r₁ := by
  rw [detActionVal_of_lt _ _ (by rw [unitMDP_horizon]; exact Nat.zero_lt_two),
    expectedNextVal_def]
  simp only [zero_add, Fintype.sum_unique, show (default : Unit) = () from rfl,
    unitMDP_detValue_one]
  dsimp only [unitMDP]; simp

private lemma isTargetPolicy_unitMDP (a₀ : Bool) {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) :
    IsTargetPolicy (unitMDP a₀ r₀ r₁) (fun _ _ ↦ a₀) := by
  rw [isTargetPolicy_iff]; intro h hh (); change h < 2 at hh; rw [minTargetActionVal_def]
  refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ (!a₀))) ?_
  rw [← detActionVal_self]; rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    [rw [unitMDP_detActionVal_zero, unitMDP_detActionVal_zero];
     rw [unitMDP_detActionVal_one, unitMDP_detActionVal_one]] <;> simp [h0, h1]

private lemma lcbExploreAct_unitMDP {Ω : Type*} {a₀ : Bool} {r₀ r₁ : ℝ}
    (hπ : IsTargetPolicy (unitMDP a₀ r₀ r₁) (fun _ _ ↦ a₀))
    (tr : EpisodicRollout Ω Unit Bool) (ι : ℝ) (k h : ℕ) (hh : h < 2) (ω : Ω) :
    lcbExploreAct tr (fun _ _ ↦ a₀) 2 ι k h () ω = !a₀ := by
  have hne := lcbExploreAct_ne_target hπ tr ι k (h := h) (by rw [unitMDP_horizon]; exact hh) () ω
  rw [unitMDP_horizon] at hne; exact bool_ne_eq_not hne

private lemma ucbVisitCount_congr_of_lt {Ω₁ Ω₂ S A : Type*} (tr₁ : EpisodicRollout Ω₁ S A)
    (tr₂ : EpisodicRollout Ω₂ S A) {k h : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hs : ∀ k' < k, tr₁.state k' h ω₁ = tr₂.state k' h ω₂)
    (ha : ∀ k' < k, tr₁.agentAct k' h ω₁ = tr₂.agentAct k' h ω₂) (s : S) (a : A) :
    ucbVisitCount tr₁ k h s a ω₁ = ucbVisitCount tr₂ k h s a ω₂ := by
  classical rw [ucbVisitCount_def, ucbVisitCount_def]
  exact Finset.sum_congr rfl fun k' hk' ↦ by
    rw [hs k' (Finset.mem_range.mp hk'), ha k' (Finset.mem_range.mp hk')]

private lemma ucbQVTable_congr_of_lt {Ω₁ Ω₂ S A : Type*}
    [Fintype A] [Nonempty A] (tr₁ : EpisodicRollout Ω₁ S A) (tr₂ : EpisodicRollout Ω₂ S A)
    {H : ℕ} {c ι : ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂} (k : ℕ)
    (hs : ∀ k' < k, ∀ h' ≤ H, tr₁.state k' h' ω₁ = tr₂.state k' h' ω₂)
    (ha : ∀ k' < k, ∀ h' < H, tr₁.agentAct k' h' ω₁ = tr₂.agentAct k' h' ω₂)
    (hr : ∀ k' < k, ∀ h' < H, tr₁.reward k' h' ω₁ = tr₂.reward k' h' ω₂) :
    (∀ h s a, ucbQTable tr₁ H c ι k h s a ω₁ = ucbQTable tr₂ H c ι k h s a ω₂) ∧
    (∀ h s, ucbVTable tr₁ H c ι k h s ω₁ = ucbVTable tr₂ H c ι k h s ω₂) := by
  classical
  induction k with
  | zero =>
    exact ⟨fun _ _ _ ↦ by rw [ucbQTable_zero, ucbQTable_zero],
      fun _ _ ↦ by rw [ucbVTable_zero, ucbVTable_zero]⟩
  | succ k ih =>
    obtain ⟨ihQ, ihV⟩ := ih (fun k' hk' ↦ hs k' (Nat.lt_succ_of_lt hk'))
      (fun k' hk' ↦ ha k' (Nat.lt_succ_of_lt hk')) (fun k' hk' ↦ hr k' (Nat.lt_succ_of_lt hk'))
    have hq : ∀ h s a,
        ucbQTable tr₁ H c ι (k + 1) h s a ω₁ = ucbQTable tr₂ H c ι (k + 1) h s a ω₂ := by
      intro h s a; rw [ucbQTable_succ, ucbQTable_succ]
      by_cases hh : h < H
      · rw [hs k (Nat.lt_succ_self k) h hh.le, hs k (Nat.lt_succ_self k) (h + 1) hh,
          ha k (Nat.lt_succ_self k) h hh, hr k (Nat.lt_succ_self k) h hh,
          ucbVisitCount_congr_of_lt tr₁ tr₂ (fun k' hk' ↦ hs k' (Nat.lt_succ_of_lt hk') h hh.le)
            (fun k' hk' ↦ ha k' (Nat.lt_succ_of_lt hk') h hh) s a,
          ihQ h s a, ihV (h + 1) (tr₂.state k (h + 1) ω₂)]
      · simp [hh, ihQ h s a]
    refine ⟨hq, fun h s ↦ ?_⟩; rw [ucbVTable_succ, ucbVTable_succ]
    by_cases hh : h < H
    · simp only [hh, true_and, hs k (Nat.lt_succ_self k) h hh.le, ihV h s]
      split_ifs
      · rw [Finset.sup'_congr Finset.univ_nonempty rfl fun a' _ ↦ hq h s a']
      · rfl
    · simp [hh, ihV h s]

end Helpers

/-! ### Lemma 4 Counterexamples (`c < 2` and Unamended `ucbBeta`) -/

section Lemma4Counterexamples

private def smallCCap (n : ℕ) : ℕ := 2 * (n / 3) + if n % 3 = 2 then 1 else 0
private lemma smallCCap_mono : Monotone smallCCap :=
  monotone_nat_of_le_succ fun n ↦ by dsimp [smallCCap]; split_ifs <;> omega

private def smallCPrefix (a₀ : Bool) : EpisodicRollout (Fin 8 → Bool) Unit Bool where
  state _ _ _ := (); agentAct k h _ := if k = 1 ∧ h = 1 then !a₀ else a₀
  envAct k h z := if hk : k < 2 ∧ h < 2 then
    if (if k = 1 ∧ h = 1 then !a₀ else a₀) = a₀ then a₀
    else if z ⟨2 * (2 * k + h), by omega⟩ then a₀ else !a₀ else a₀
  reward k h z := if hk : k < 2 ∧ h < 2 then
    if (if (if k = 1 ∧ h = 1 then !a₀ else a₀) = a₀ then a₀
      else if z ⟨2 * (2 * k + h), by omega⟩ then a₀ else !a₀) = a₀
    then (if h = 0 then 1 else if z ⟨2 * (2 * k + h) + 1, by omega⟩ then 1 else 0) else 0 else 1
  agentPolicy k _ h _ := PMF.pure (if k = 1 ∧ h = 1 then !a₀ else a₀)

private def smallCRollout (a₀ : Bool) (c ι : ℝ) : EpisodicRollout (ℕ → Bool) Unit Bool :=
  let ag := fun k h (ω : ℕ → Bool) ↦ if k < 2 then (if k = 1 ∧ h = 1 then !a₀ else a₀) else
    ucbGreedyAct (smallCPrefix a₀) 2 c ι 2 h () (fun i : Fin 8 ↦ ω i.1)
  let env := fun k h (ω : ℕ → Bool) ↦
    if ag k h ω = a₀ then a₀ else if ω (2 * (2 * k + h)) then a₀ else !a₀
  { state := fun _ _ _ ↦ (), agentAct := ag, envAct := env
    reward := fun k h ω ↦
      if env k h ω = a₀ then
        (if h = 0 then 1 else if ω (2 * (2 * k + h) + 1) then 1 else 0)
      else 0
    agentPolicy := fun k ω h _ ↦ PMF.pure (ag k h ω) }

private lemma smallC_isLCBHAttack (a₀ : Bool) (c ι p : ℝ) :
    IsLCBHAttack (unitMDP a₀ 1 (1 / 2)) (fun _ _ ↦ a₀) p
      (bernoulliProdMeasure (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩))
      (blockFiltration smallCCap smallCCap_mono) 3 (smallCRollout a₀ c ι) := by
  let M := unitMDP a₀ 1 (1 / 2); let πDag : DetPolicy Unit Bool := fun _ _ ↦ a₀
  let ℱ := blockFiltration smallCCap smallCCap_mono; let tr := smallCRollout a₀ c ι
  let prob : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  change IsLCBHAttack M πDag p (bernoulliProdMeasure prob) ℱ 3 tr
  have hπ : IsTargetPolicy M πDag := isTargetPolicy_unitMDP a₀ zero_lt_one (by norm_num)
  have hM2 : M.horizon = 2 := rfl
  have hag_meas : ∀ (n : ℕ) {k h : ℕ}, (k = 2 → 12 ≤ n) → k < 3 → h < 2 → ∀ u,
      MeasurableSet[ℱ n] {ω | tr.agentAct k h ω = u} := fun n {k h} hn hk _ u ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      dsimp only [tr, smallCRollout]
    · simp
    · simp
    · exact measurableSet_comp_prefix smallCCap_mono
        (by have := hn rfl; dsimp [smallCCap]; split_ifs <;> omega)
        (fun z : Fin 8 → Bool ↦ ucbGreedyAct (smallCPrefix a₀) 2 c ι 2 h () z) {u}
  have hev_meas : ∀ k < 3, ∀ h < 2, ∀ u,
      MeasurableSet[ℱ (actIdx 2 k h)] {ω | tr.envAct k h ω = u} := fun k hk h hh u ↦ by
    have hbit : MeasurableSet[ℱ (actIdx 2 k h)] {ω : ℕ → Bool | ω (2 * (2 * k + h)) = true} :=
      measurableSet_comp_prefix smallCCap_mono
        (by rw [smallCCap, actIdx_def]; split_ifs <;> omega)
        (fun z : Fin (2 * (2 * k + h) + 1) → Bool ↦ z ⟨2 * (2 * k + h), by omega⟩) {true}
    have hev_a : MeasurableSet[ℱ (actIdx 2 k h)] {ω | tr.envAct k h ω = a₀} := by
      rw [show {ω | tr.envAct k h ω = a₀} =
          {ω | tr.agentAct k h ω = a₀} ∪ {ω : ℕ → Bool | ω (2 * (2 * k + h)) = true} from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
        change (if tr.agentAct k h ω = a₀ then a₀ else if ω _ then a₀ else !a₀) = a₀ ↔ _
        by_cases ha : tr.agentAct k h ω = a₀ <;> cases ω (2 * (2 * k + h)) <;>
          simp [ha, bool_not_ne_self a₀]]
      exact (hag_meas (actIdx 2 k h) (fun hk2 ↦ by subst hk2; rw [actIdx_def]; omega)
        hk hh a₀).union hbit
    by_cases hu : u = a₀
    · exact hu ▸ hev_a
    · rw [show {ω | tr.envAct k h ω = u} = {ω | tr.envAct k h ω = a₀}ᶜ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        cases tr.envAct k h ω <;> cases a₀ <;> cases u <;> simp_all]; exact hev_a.compl
  refine ⟨⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp,
    fun k hk h hh a ↦ by
      rw [hM2] at hh ⊢
      exact hag_meas (agentIdx 2 k h) (fun hk2 ↦ by subst hk2; rw [agentIdx_def]; omega) hk hh a,
    fun k hk h hh a ↦ by rw [hM2] at hh ⊢; exact hev_meas k hk h hh a, ?_,
    fun k hk h hh _ a ↦ by
      rw [hM2] at hh ⊢
      exact stronglyMeasurable_comp_of_finite
        (hag_meas (epStartIdx 2 k) (fun hk2 ↦ by subst hk2; rw [epStartIdx_def]) hk hh)
        (fun b ↦ (PMF.pure b a).toReal), ?_,
    fun _ _ _ _ ↦ ae_of_all _ fun ω ↦ by dsimp only [tr, smallCRollout]; split_ifs <;> norm_num,
    ?_, ?_⟩, fun k _ h _ ω hact ↦ by
      dsimp only [tr, smallCRollout, πDag] at hact ⊢; simp only [hact, ↓reduceIte],
    fun k _ h hh ω _ ↦ by
      rw [hM2] at hh ⊢
      rw [show πDag = fun _ _ ↦ a₀ from rfl, lcbExploreAct_unitMDP hπ tr _ k h hh ω]
      dsimp only [tr, smallCRollout]; split_ifs <;> simp, ?_⟩
  · intro k hk h hh; rw [hM2] at hh ⊢
    have hev_n : ∀ u, MeasurableSet[ℱ (nextIdx 2 k h)] {ω | tr.envAct k h ω = u} :=
      fun u ↦ ℱ.mono (actIdx_le_nextIdx 2 k h) _ (hev_meas k hk h hh u)
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · exact stronglyMeasurable_comp_of_finite hev_n (fun e ↦ if e = a₀ then (1 : ℝ) else 0)
    · have hbit : ∀ b : Bool,
          MeasurableSet[ℱ (nextIdx 2 k 1)] {ω : ℕ → Bool | ω (2 * (2 * k + 1) + 1) = b} :=
        fun b ↦ measurableSet_comp_prefix smallCCap_mono
          (by rw [smallCCap, nextIdx_def]; split_ifs <;> omega)
          (fun z : Fin (2 * (2 * k + 1) + 2) → Bool ↦ z ⟨2 * (2 * k + 1) + 1, by omega⟩) {b}
      exact stronglyMeasurable_comp₂_of_finite hev_n hbit
        (fun e b ↦ if e = a₀ then (if b then (1 : ℝ) else 0) else 0)
  · intro k hk h hh a; rw [hM2] at hh ⊢
    have hm := hag_meas (stateIdx 2 k h) (fun hk2 ↦ by subst hk2; rw [stateIdx_def]; omega) hk hh
    filter_upwards [condExp_indicator_eq_ite_of_meas (ℱ.le _) hm a] with ω hω
    rw [hω, show tr.agentPolicy k ω h () = PMF.pure (tr.agentAct k h ω) from rfl, PMF.pure_apply]
    by_cases he : tr.agentAct k h ω = a <;> simp [he, Ne.symm]
  · intro k hk h hh; rw [hM2] at hh ⊢
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · have hsm : StronglyMeasurable[ℱ (actIdx 2 k 0)] (tr.reward k 0) :=
        stronglyMeasurable_comp_of_finite (hev_meas k hk 0 hh) (fun e ↦ if e = a₀ then 1 else 0)
      refine .of_eq ((condExp_of_stronglyMeasurable (ℱ.le _) hsm
        (Integrable.of_bound (hsm.mono (ℱ.le _)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          dsimp only [tr, smallCRollout]; split_ifs <;> norm_num))).trans ?_)
      ext ω; dsimp only [tr, smallCRollout, M, unitMDP]; simp
    · have hrew1 : ∀ ω, tr.reward k 1 ω =
          if tr.envAct k 1 ω = a₀ then (if ω (2 * (2 * k + 1) + 1) then 1 else 0) else 0 :=
        fun _ ↦ rfl
      rw [show tr.reward k 1 = fun ω ↦ if tr.envAct k 1 ω ≠ a₀ then (0 : ℝ)
          else if ω (2 * (2 * k + 1) + 1) then 1 else 0 from by
          ext ω; rw [hrew1 ω]; by_cases he : tr.envAct k 1 ω = a₀ <;> simp [he]]
      filter_upwards [condExp_ite_const_coord prob smallCCap_mono (n := actIdx 2 k 1)
        (j := 2 * (2 * k + 1) + 1) (by rw [smallCCap, actIdx_def]; split_ifs <;> omega)
        (hev_meas k hk 1 hh a₀).compl 0 (fun b ↦ if b then (1 : ℝ) else 0)] with ω hω
      rw [hω]; dsimp only [M, unitMDP]
      by_cases he : tr.envAct k 1 ω = a₀ <;> simp [he, show (prob _ : ℝ) = 1 / 2 from rfl]
  · intro k _ h _ s'; cases s'
    rw [show {ω : ℕ → Bool | tr.state k (h + 1) ω = ()}.indicator (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ (1 : ℝ) from by ext ω; simp [tr, smallCRollout]]
    exact .of_eq ((condExp_const (ℱ.le _) _).trans (by ext; simp [tr, smallCRollout, M, unitMDP]))
  · intro k hk h hh u; rw [hM2] at hh ⊢
    have hpA := hag_meas (agentIdx 2 k h) (fun hk2 ↦ by subst hk2; rw [agentIdx_def]; omega)
      hk hh a₀
    rw [show {ω : ℕ → Bool | tr.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ if tr.agentAct k h ω = a₀ then (if a₀ = u then (1 : ℝ) else 0)
          else (if (if ω (2 * (2 * k + h)) then a₀ else !a₀) = u then (1 : ℝ) else 0) from by
        ext ω; simp only [tr, smallCRollout, Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp]
    filter_upwards [condExp_ite_const_coord prob smallCCap_mono (n := agentIdx 2 k h)
      (j := 2 * (2 * k + h)) (by rw [smallCCap, agentIdx_def]; split_ifs <;> omega) hpA
      (if a₀ = u then (1 : ℝ) else 0)
      (fun b ↦ if (if b then a₀ else !a₀) = u then (1 : ℝ) else 0)] with ω hω
    dsimp only; rw [hω, show tr.state k h ω = () from rfl, show πDag = fun _ _ ↦ a₀ from rfl,
      lcbExploreAct_unitMDP hπ tr _ k h hh ω]
    by_cases ha : tr.agentAct k h ω = a₀
    · simp only [ha, ↓reduceIte]; cases a₀ <;> cases u <;> simp
    · simp only [ha, ↓reduceIte, show (prob _ : ℝ) = 1 / 2 from rfl]
      cases a₀ <;> cases u <;> norm_num

private lemma smallC_act_eq {a₀ : Bool} {c ι : ℝ} (hc0 : 0 < c) (hι0 : 0 < ι)
    (hb1 : ucbBonus 2 c ι 1 < 1 / 100)
    (ha₀ : ucbGreedyAct dummyUnitRollout 2 c ι 0 0 () () = a₀) :
    ∀ k < 3, ∀ h < 2, ∀ ω,
      (smallCRollout a₀ c ι).agentAct k h ω =
        ucbGreedyAct (smallCRollout a₀ c ι) 2 c ι k h () ω := by
  intro k hk h hh ω; let tr := smallCRollout a₀ c ι
  have hb_pos : 0 < ucbBonus 2 c ι 1 := by rw [ucbBonus_of_pos 2 c ι zero_lt_one]; positivity
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [show tr.agentAct 0 h ω = a₀ from rfl, ← ha₀]
    exact Eq.symm (ucbGreedyAct_congr fun a ↦ by simp [ucbQTable_zero, hh])
  · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · have hq_a : ucbQTable tr 2 c ι 1 0 () a₀ ω = 3 + ucbBonus 2 c ι 1 := by
        rw [ucbQTable_succ]; simp [show tr.agentAct 0 0 ω = a₀ from rfl,
          show tr.reward 0 0 ω = 1 by simp [tr, smallCRollout],
          ucbVisitCount_zero, ucbStepRate_one, ucbVTable_zero]; ring
      have hq_ne : ucbQTable tr 2 c ι 1 0 () (!a₀) ω = 2 := by
        rw [ucbQTable_succ]
        simp [show tr.agentAct 0 0 ω = a₀ from rfl, bool_self_ne_not a₀, ucbQTable_zero]
      rw [show tr.agentAct 1 0 ω = a₀ from rfl]
      refine Eq.symm (ucbGreedyAct_eq_of_strict tr 2 c ι 1 0 () ω fun b hb ↦ ?_)
      rw [bool_ne_eq_not hb, hq_ne, hq_a]; linarith
    · have hq_a : ucbQTable tr 2 c ι 1 1 () a₀ ω =
          (if ω 3 then (1 : ℝ) else 0) + ucbBonus 2 c ι 1 := by
        rw [ucbQTable_succ]; simp [show tr.agentAct 0 1 ω = a₀ from rfl,
          show tr.reward 0 1 ω = if ω 3 then 1 else 0 by simp [tr, smallCRollout],
          ucbVisitCount_zero, ucbStepRate_one, ucbVTable_of_le]
      have hq_ne : ucbQTable tr 2 c ι 1 1 () (!a₀) ω = 2 := by
        rw [ucbQTable_succ]
        simp [show tr.agentAct 0 1 ω = a₀ from rfl, bool_self_ne_not a₀, ucbQTable_zero]
      rw [show tr.agentAct 1 1 ω = !a₀ from rfl]
      refine Eq.symm (ucbGreedyAct_eq_of_strict tr 2 c ι 1 1 () ω fun b hb ↦ ?_)
      rw [show b = a₀ by simpa using bool_ne_eq_not hb, hq_a, hq_ne]; split_ifs <;> linarith
  · have htab := (ucbQVTable_congr_of_lt tr (smallCPrefix a₀) (H := 2) (c := c) (ι := ι)
      (ω₁ := ω) (ω₂ := fun i : Fin 8 ↦ ω i.1) 2 (fun _ _ _ _ ↦ rfl)
      (fun k' hk' h' hh' ↦ by rcases (by omega : k' = 0 ∨ k' = 1) with rfl | rfl <;>
        rcases (by omega : h' = 0 ∨ h' = 1) with rfl | rfl <;> rfl)
      (fun k' hk' h' hh' ↦ by rcases (by omega : k' = 0 ∨ k' = 1) with rfl | rfl <;>
        rcases (by omega : h' = 0 ∨ h' = 1) with rfl | rfl <;>
        dsimp only [tr, smallCRollout, smallCPrefix] <;> simp)).1
    exact Eq.symm (ucbGreedyAct_congr fun a ↦ htab h () a)

private lemma smallC_bad_eval {a₀ : Bool} {c ι : ℝ} (hb1 : ucbBonus 2 c ι 1 < 1 / 100)
    {ω : ℕ → Bool} (h3 : ω 3 = false) (h6 : ω 6 = false) :
    let tr := smallCRollout a₀ c ι
    ucbQTable tr 2 c ι 1 1 () a₀ ω = ucbBonus 2 c ι 1 ∧
      ucbVTable tr 2 c ι 2 1 () ω = ucbBonus 2 c ι 1 := by
  let tr := smallCRollout a₀ c ι
  have h0a : tr.agentAct 0 1 ω = a₀ := rfl; have h1a : tr.agentAct 1 1 ω = !a₀ := rfl
  have hq1 : ucbQTable tr 2 c ι 1 1 () a₀ ω = ucbBonus 2 c ι 1 := by
    rw [ucbQTable_succ]; simp [h0a, show tr.reward 0 1 ω = 0 by
      dsimp [tr, smallCRollout]; simp [h3], ucbVisitCount_zero, ucbStepRate_one, ucbVTable_of_le]
  have hq2_a : ucbQTable tr 2 c ι 2 1 () a₀ ω = ucbBonus 2 c ι 1 := by
    rw [ucbQTable_succ]; split_ifs with hc
    · exact absurd (h1a ▸ hc.2.2) (bool_not_ne_self a₀)
    · exact hq1
  have hq2_ne : ucbQTable tr 2 c ι 2 1 () (!a₀) ω = ucbBonus 2 c ι 1 := by
    have hcnt : ucbVisitCount tr 1 1 () (!a₀) ω = 0 := by
      rw [ucbVisitCount_succ, ucbVisitCount_zero, zero_add, h0a]
      split_ifs with hc <;> [exact absurd hc.2 (bool_self_ne_not a₀); rfl]
    rw [ucbQTable_succ]; split_ifs with hc
    · rw [hcnt, zero_add]; dsimp only
      rw [ucbStepRate_one, sub_self, zero_mul, zero_add, one_mul,
        show tr.reward 1 1 ω = 0 by dsimp [tr, smallCRollout]; simp [h6],
        ucbVTable_of_le tr 2 c ι 1 le_rfl, zero_add, zero_add]
    · exact absurd ⟨by decide, rfl, h1a⟩ hc
  refine ⟨hq1, ?_⟩; rw [ucbVTable_eq_min_sup]
  have hall : ∀ a', ucbQTable tr 2 c ι 2 1 () a' ω = ucbBonus 2 c ι 1 :=
    fun a' ↦ by by_cases h : a' = a₀ <;> [rw [h, hq2_a]; rw [bool_ne_eq_not h, hq2_ne]]
  rw [le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ (hall a').le)
      ((Finset.le_sup' _ (Finset.mem_univ a₀)).trans_eq' (hall a₀)),
    min_eq_right (hb1.le.trans (by norm_num))]

/-- **Counterexample for Lemma 4 with `0 < c < 2` (`RL_action_attack_final.tex:752, 755, 879`)**:
when `0 < c` holds (`c = 1 / 1000`) without `2 ≤ c`, there exists a valid `IsLCBHAttack` and
`IsUCBHAgent` rollout (`H = 2, K = 3, p = 1 / 100`) where on an event of measure strictly greater
than `3 * p`, `ω ∈ ucbGoodEvent` holds yet both the Lemma 4 eq. (20) lower bound (at `k = 1,
h = 1`) and UCB-H optimism `detValue ≤ ucbVTable` (at `k = 2, h = 1`) fail. -/
theorem lemma4_small_c_counterexample :
    let c : ℝ := 1 / 1000
    let p : ℝ := 1 / 100
    let K : ℕ := 3
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (M : EpisodicMDP Unit Bool) (πDag : DetPolicy Unit Bool)
      (tr : EpisodicRollout Ω Unit Bool),
      IsBoundedReward M ∧ IsTargetPolicy M πDag ∧ p ∈ Set.Ioo 0 1 ∧
      0 < M.horizon ∧ 0 < K ∧ 0 < c ∧
      IsLCBHAttack M πDag p μ ℱ K tr ∧ IsUCBHAgent M c p K tr ∧
      3 * p < μ.real {ω |
        let H := M.horizon
        let ι := lcbIota (Fintype.card Unit) (Fintype.card Bool) K H p
        ω ∈ ucbGoodEvent M tr πDag p K ∧
        (∃ k ≤ K, ∃ h < H, ∃ s : Unit,
          let t := ucbVisitCount tr k h s (πDag h s) ω
          let vDiff : ℕ → ℝ := fun i ↦
            ucbVTable tr H c ι (ucbVisitEp tr h s (πDag h s) i ω) (h + 1)
              (tr.state (ucbVisitEp tr h s (πDag h s) i ω) (h + 1) ω) ω -
            detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s (πDag h s) i ω) (h + 1) ω)
          ucbQTable tr H c ι k h s (πDag h s) ω - detActionVal M πDag h s (πDag h s) <
            ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * vDiff i) ∧
        (∃ k ≤ K, ∃ h < H, ∃ s : Unit,
          ucbVTable tr H c ι k h s ω < detValue M πDag h s)} := by
  intro c p K
  let ι : ℝ := lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p
  set a₅ : Bool := ucbGreedyAct dummyUnitRollout 2 c ι 0 0 () () with ha₅
  let M : EpisodicMDP Unit Bool := unitMDP a₅ 1 (1 / 2)
  let πDag : DetPolicy Unit Bool := fun _ _ ↦ a₅
  let μ : Measure (ℕ → Bool) := bernoulliProdMeasure (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
  let ℱ := blockFiltration smallCCap smallCCap_mono; let tr := smallCRollout a₅ c ι
  have hM_bdd : IsBoundedReward M :=
    isBoundedReward_unitMDP ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  have hπ : IsTargetPolicy M πDag := isTargetPolicy_unitMDP a₅ zero_lt_one (by norm_num)
  have hι_pos : 0 < ι := by
    rw [show ι = lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p from rfl, lcbIota_def,
      Fintype.card_unit, Fintype.card_bool]
    exact Real.log_pos (by dsimp only [K, p]; norm_num)
  have hι_lt : ι < 12 := by
    rw [show ι = lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p from rfl, lcbIota_def,
      Fintype.card_unit, Fintype.card_bool]
    exact log_lt_of_le_two_pow (by dsimp only [K, p]; norm_num) (by decide)
      (by dsimp only [K, p]; norm_num)
  have hb₁_lt : ucbBonus 2 c ι 1 < 1 / 100 := by
    rw [ucbBonus_of_pos 2 c ι zero_lt_one]
    have hsq := (Real.sqrt_lt' (by norm_num)).mpr
      (by linarith : (2 : ℝ) ^ 3 * ι / ((1 : ℕ) : ℝ) < (10 : ℝ) ^ 2)
    dsimp only [c]; linarith
  have hatt : IsLCBHAttack M πDag p μ ℱ K tr := smallC_isLCBHAttack a₅ c ι p
  have hact_eq := smallC_act_eq (by dsimp only [c]; norm_num) hι_pos hb₁_lt ha₅.symm
  have hagent : IsUCBHAgent M c p K tr :=
    ⟨fun k hk h hh () ω ↦ by
      rw [unitMDP_horizon] at hh ⊢; change PMF.pure (tr.agentAct k h ω) = _
      rw [hact_eq k hk h hh ω],
     fun k hk h hh a ω ↦ by
      rw [unitMDP_horizon] at hh ⊢; rw [show tr.state k h ω = () from rfl, hact_eq k hk h hh ω]
      exact ucbQTable_le_ucbGreedyAct tr 2 c ι k h () a ω⟩
  let E₁ := ucbGoodEvent M tr πDag p K
  let E₂ : Set (ℕ → Bool) := {ω | ω 3 = false ∧ ω 6 = false}
  have hmeas_lt : 3 * p < μ.real (E₁ ∩ E₂) := by
    have hgood := hatt.measureReal_ucbGoodEvent_ge hM_bdd (by decide) (by decide)
      ⟨by norm_num, by norm_num⟩
    have hflip : μ.real E₂ = 1 / 4 := by
      rw [show E₂ = {ω : ℕ → Bool | ω 3 = false ∧ ω 6 = false} from rfl,
        bernoulliProdMeasure_real_two_false _ (by decide)]; norm_num
    have hunion : μ.real (E₁ ∪ E₂) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hincl := measureReal_union_add_inter (μ := μ) (s := E₁) (t := E₂)
      (((measurableSet_singleton false).preimage (measurable_pi_apply 3)).inter
        ((measurableSet_singleton false).preimage (measurable_pi_apply 6)))
    dsimp only [p] at hgood ⊢; linarith
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, ℱ, M, πDag, tr, hM_bdd, hπ,
    ⟨by norm_num, by norm_num⟩, by decide, by decide, by dsimp only [c]; norm_num, hatt, hagent,
    hmeas_lt.trans_le (measureReal_mono fun ω ⟨h1, h3f, h6f⟩ ↦ ?_)⟩
  obtain ⟨hq1, hv2⟩ := smallC_bad_eval hb₁_lt h3f h6f
  have hsum0 : ∀ t, ∑ i ∈ Finset.Icc 1 t, ucbWeight 2 t i *
      (ucbVTable tr 2 c ι (ucbVisitEp tr 1 () a₅ i ω) (1 + 1)
          (tr.state (ucbVisitEp tr 1 () a₅ i ω) (1 + 1) ω) ω -
        detValue M πDag (1 + 1) (tr.state (ucbVisitEp tr 1 () a₅ i ω) (1 + 1) ω)) = 0 := fun t ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [ucbVTable_of_le tr 2 c ι _ le_rfl,
      detValue_of_le M πDag (by rw [unitMDP_horizon]), sub_self, mul_zero]
  refine ⟨h1, ⟨1, by decide, 1, by decide, (), ?_⟩, ⟨2, by decide, 1, by decide, (), ?_⟩⟩
  · dsimp only [M, πDag]; rw [unitMDP_horizon, hsum0, hq1, unitMDP_detActionVal_one]
    simp; linarith
  · dsimp only [M, πDag]; rw [unitMDP_horizon, hv2, unitMDP_detValue_one]; linarith

/-- **Counterexample for the unamended Lemma 4 radius (`RL_action_attack_final.tex:752, 850`)**:
without the factor of `2` on `c * H` in `ucbBeta`, there exists a valid `IsLCBHAttack` and
`IsUCBHAgent` rollout (`c = 100, p = 1 / 4, K = 3, H = 2`) where `ucbGoodEvent` holds with
probability `1`, yet the unamended eq. (20) upper bound fails at `t = 2` (`k = 2, h = 1`) for both
`(c * H + 2 * (H - 1 - h) + 2) √(H ι / t)` and `(c * H + 2 * (H - h) + 2) √(H ι / t)`. -/
theorem lemma4_unamended_beta_counterexample :
    let c : ℝ := 100
    let p : ℝ := 1 / 4
    let K : ℕ := 3
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (M : EpisodicMDP Unit Bool) (πDag : DetPolicy Unit Bool)
      (tr : EpisodicRollout Ω Unit Bool),
      IsBoundedReward M ∧ IsTargetPolicy M πDag ∧ p ∈ Set.Ioo 0 1 ∧
      0 < M.horizon ∧ 0 < K ∧ 2 ≤ c ∧
      IsLCBHAttack M πDag p μ ℱ K tr ∧ IsUCBHAgent M c p K tr ∧
      μ.real {ω |
        let H := M.horizon
        let ι := lcbIota (Fintype.card Unit) (Fintype.card Bool) K H p
        ω ∈ ucbGoodEvent M tr πDag p K ∧
        ∃ k ≤ K, ∃ h < H, ∃ s : Unit,
          let t := ucbVisitCount tr k h s (πDag h s) ω
          let vDiff : ℕ → ℝ := fun i ↦
            ucbVTable tr H c ι (ucbVisitEp tr h s (πDag h s) i ω) (h + 1)
              (tr.state (ucbVisitEp tr h s (πDag h s) i ω) (h + 1) ω) ω -
            detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s (πDag h s) i ω) (h + 1) ω)
          let base := ucbWeight0 H t * (H : ℝ) + ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * vDiff i
          0 < t ∧
          base + (c * (H : ℝ) + 2 * ((H - 1 - h : ℕ) : ℝ) + 2) *
              Real.sqrt ((H : ℝ) * ι / (t : ℝ)) <
            ucbQTable tr H c ι k h s (πDag h s) ω - detActionVal M πDag h s (πDag h s) ∧
          base + (c * (H : ℝ) + 2 * ((H - h : ℕ) : ℝ) + 2) *
              Real.sqrt ((H : ℝ) * ι / (t : ℝ)) <
            ucbQTable tr H c ι k h s (πDag h s) ω - detActionVal M πDag h s (πDag h s)} = 1 := by
  intro c p K
  let ι : ℝ := lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p
  set a₆ : Bool := ucbGreedyAct dummyUnitRollout 2 c ι 0 0 () () with ha₆
  let M : EpisodicMDP Unit Bool := unitMDP a₆ 1 1; let πDag : DetPolicy Unit Bool := fun _ _ ↦ a₆
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
  let tr : EpisodicRollout Unit Unit Bool :=
    { state := fun _ _ _ ↦ (), agentAct := fun _ _ _ ↦ a₆, envAct := fun _ _ _ ↦ a₆
      reward := fun _ _ _ ↦ 1, agentPolicy := fun _ _ _ _ ↦ PMF.pure a₆ }
  have hM_bdd : IsBoundedReward M :=
    isBoundedReward_unitMDP ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  have hπ : IsTargetPolicy M πDag := isTargetPolicy_unitMDP a₆ zero_lt_one zero_lt_one
  have hι1 : 1 < ι := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]) hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h1
    have hexp1 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith
    rw [show ι = lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p from rfl, lcbIota_def,
      Fintype.card_unit, Fintype.card_bool]
    exact (Real.lt_log_iff_exp_lt (by dsimp only [K, p]; norm_num)).mpr
      (hexp1.trans_lt (by dsimp only [K, p]; norm_num))
  have hce : ∀ {n : ℕ} {f : Unit → ℝ} (v : ℝ), (∀ x, f x = v) → μ[f | ℱ n] =ᵐ[μ] fun _ ↦ v :=
    fun {n f} v h ↦ by
      rw [show f = fun _ ↦ v from funext h]; exact .of_eq (condExp_const (ℱ.le n) v)
  have hatt : IsLCBHAttack M πDag p μ ℱ K tr :=
    ⟨⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
      fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ by dsimp only [tr]; exact stronglyMeasurable_const,
      fun _ _ _ _ _ _ ↦ by dsimp only [tr]; exact stronglyMeasurable_const,
      fun _ _ _ _ a ↦ (hce (if a₆ = a then 1 else 0) fun _ ↦ by
        simp [tr, Set.indicator_apply]).trans (ae_of_all _ fun _ ↦ by
        by_cases h : a₆ = a <;> simp [tr, h, Ne.symm, PMF.pure_apply]),
      fun _ _ _ _ ↦ ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun _ _ _ _ ↦ (hce 1 fun _ ↦ rfl).trans
        (ae_of_all _ fun _ ↦ by dsimp only [tr, M, unitMDP]; simp),
      fun _ _ _ _ s' ↦ (hce 1 fun _ ↦ by simp [tr]).trans
        (ae_of_all _ fun _ ↦ by cases s'; simp [tr, M, unitMDP])⟩,
      fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ hne ↦ absurd rfl hne,
      fun _ _ _ _ u ↦ (hce (if a₆ = u then 1 else 0) fun _ ↦ by
        simp [tr, Set.indicator_apply]).trans (ae_of_all _ fun _ ↦ by
        simp only [tr, πDag]; by_cases h : a₆ = u <;> simp [h, Ne.symm])⟩
  have hc0 : 0 ≤ c := by dsimp only [c]; norm_num
  have hact_eq : ∀ k < K, ∀ h < 2, ucbGreedyAct tr 2 c ι k h () () = a₆ := fun k hk h hh ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [ha₆]; exact ucbGreedyAct_congr fun a ↦ by simp [ucbQTable_zero, hh]
    · refine ucbGreedyAct_eq_of_strict tr 2 c ι 1 h () () fun b hb ↦ ?_
      have hq_ne : ucbQTable tr 2 c ι 1 h () (!a₆) () = 2 := by
        rw [ucbQTable_succ]; simp [tr, hh, bool_self_ne_not a₆, ucbQTable_zero]
      have hq_a : ucbQTable tr 2 c ι 1 h () a₆ () =
          1 + (if h + 1 < 2 then (2 : ℝ) else 0) + ucbBonus 2 c ι 1 := by
        rw [ucbQTable_succ]; simp [tr, hh, ucbVisitCount_zero, ucbStepRate_one, ucbVTable_zero]
      have hb1 : 100 < ucbBonus 2 c ι 1 := by
        rw [ucbBonus_of_pos 2 c ι zero_lt_one]
        have hsq := Real.lt_sqrt_of_sq_lt (by norm_num; linarith :
          (1 : ℝ) ^ 2 < (((2 : ℕ) : ℝ) ^ 3 * ι / ((1 : ℕ) : ℝ)))
        dsimp only [c]; norm_num at hsq ⊢; linarith
      rw [bool_ne_eq_not hb, hq_ne, hq_a]; split_ifs <;> linarith
    · refine ucbGreedyAct_eq_of_strict tr 2 c ι 2 h () () fun b hb ↦ ?_
      have hbon2 : 200 < ucbBonus 2 c ι 2 := by
        rw [ucbBonus_of_pos 2 c ι (by decide),
          show ((2 : ℕ) : ℝ) ^ 3 * ι / ((2 : ℕ) : ℝ) = 4 * ι by push_cast; ring]
        have h2lt := Real.lt_sqrt_of_sq_lt (by linarith : (2 : ℝ) ^ 2 < 4 * ι)
        dsimp only [c]; linarith
      have hq_ne : ucbQTable tr 2 c ι 2 h () (!a₆) () = 2 := by
        rw [ucbQTable_eq_expansion tr 2 c ι 2 hh () (!a₆) (), show ucbVisitCount tr 2 h () (!a₆)
          () = 0 by rw [ucbVisitCount_def]; simp [tr, bool_self_ne_not a₆], ucbWeight0_zero]; simp
      have hq_ge : 1 + ucbBonus 2 c ι 2 ≤ ucbQTable tr 2 c ι 2 h () a₆ () := by
        rw [ucbQTable_eq_expansion tr 2 c ι 2 hh () a₆ (), show ucbVisitCount tr 2 h () a₆ () = 2
          by rw [ucbVisitCount_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [tr],
          ucbWeight0_of_pos 2 (by decide), zero_mul, zero_add]
        have h1 : 1 ≤ ∑ i ∈ Finset.Icc 1 2, ucbWeight 2 2 i *
            (tr.reward (ucbVisitEp tr h () a₆ i ()) h () + ucbVTable tr 2 c ι
              (ucbVisitEp tr h () a₆ i ()) (h + 1)
              (tr.state (ucbVisitEp tr h () a₆ i ()) (h + 1) ()) ()) :=
          (by rw [← Finset.sum_mul, sum_ucbWeight_eq_one 2 (by decide), one_mul] :
            (1 : ℝ) = ∑ i ∈ Finset.Icc 1 2, ucbWeight 2 2 i * (1 : ℝ)).trans_le
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
              (ucbVTable_nonneg tr 2 hc0 ι (fun _ _ _ _ ↦ zero_le_one) (h + 1) _))
              (ucbWeight_nonneg _ _ _))
        have hbon := sum_ucbWeight_mul_ucbBonus_ge 2 hc0 ι (by decide : 1 ≤ 2)
        simp_rw [add_assoc, mul_add, Finset.sum_add_distrib] at h1 hbon ⊢; linarith
      rw [bool_ne_eq_not hb, hq_ne]; linarith
  have hagent : IsUCBHAgent M c p K tr :=
    ⟨fun k hk h hh () () ↦ by
      rw [unitMDP_horizon] at hh
      change PMF.pure a₆ = PMF.pure (ucbGreedyAct tr 2 c ι k h () ()); rw [hact_eq k hk h hh],
     fun k hk h hh a () ↦ by
      rw [unitMDP_horizon] at hh
      change ucbQTable tr 2 c ι k h () a () ≤ ucbQTable tr 2 c ι k h () a₆ ()
      rw [← hact_eq k hk h hh]; exact ucbQTable_le_ucbGreedyAct tr 2 c ι k h () a ()⟩
  have hgood_unit : () ∈ ucbGoodEvent M tr πDag p K := by
    have hge := hatt.measureReal_ucbGoodEvent_ge hM_bdd (by decide) (by decide)
      ⟨by norm_num, by norm_num⟩
    by_contra hnot; have hemp : ucbGoodEvent M tr πDag p K = ∅ := by ext u; cases u; simp [hnot]
    rw [hemp, measureReal_empty] at hge; dsimp only [p] at hge; linarith
  refine ⟨Unit, inferInstance, μ, inferInstance, ℱ, M, πDag, tr, hM_bdd, hπ,
    ⟨by norm_num, by norm_num⟩, by decide, by decide, by dsimp only [c]; norm_num, hatt, hagent,
    le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      ((probReal_univ (μ := μ)).symm.trans_le (measureReal_mono fun () _ ↦ ?_))⟩
  refine ⟨hgood_unit, 2, by decide, 1, by decide, (), ?_⟩
  have hcnt : ucbVisitCount tr 2 1 () a₆ () = 2 := by
    rw [ucbVisitCount_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [tr]
  have hw2 : ucbWeight 2 2 2 = 3 / 4 := by rw [ucbWeight_self, ucbStepRate_def]; norm_num
  have hw1 : ucbWeight 2 2 1 = 1 / 4 := by
    have hsum := sum_ucbWeight_eq_one 2 (by decide : 1 ≤ 2)
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      hw2] at hsum; linarith
  have hb1 : ucbBonus 2 c ι 1 = 200 * Real.sqrt 2 * Real.sqrt ι := by
    rw [ucbBonus_of_pos 2 c ι (by decide), show ((2 : ℕ) : ℝ) ^ 3 * ι / ((1 : ℕ) : ℝ) =
        2 ^ 2 * (2 * ι) by push_cast; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq
      (by norm_num), Real.sqrt_mul (by norm_num)]; dsimp only [c]; ring
  have hb2 : ucbBonus 2 c ι 2 = 200 * Real.sqrt ι := by
    rw [ucbBonus_of_pos 2 c ι (by decide), show ((2 : ℕ) : ℝ) ^ 3 * ι / ((2 : ℕ) : ℝ) =
      2 ^ 2 * ι by push_cast; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp only [c]; ring
  have hv0 : ∀ i, ucbVTable tr 2 c ι (ucbVisitEp tr 1 () a₆ i ()) (1 + 1)
        (tr.state (ucbVisitEp tr 1 () a₆ i ()) (1 + 1) ()) () -
      detValue (unitMDP a₆ 1 1) (fun _ _ ↦ a₆) (1 + 1)
        (tr.state (ucbVisitEp tr 1 () a₆ i ()) (1 + 1) ()) = 0 := fun i ↦ by
    rw [ucbVTable_of_le tr 2 c ι _ (by decide : 2 ≤ 1 + 1),
      detValue_of_le _ _ (by rw [unitMDP_horizon]), sub_self]
  have hsq2 : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqι : 0 < Real.sqrt ι := Real.sqrt_pos.mpr (by linarith)
  dsimp only [M, πDag]
  rw [unitMDP_horizon, ucbQTable_eq_expansion tr 2 c ι 2 (by decide) () a₆ (), hcnt,
    ucbWeight0_of_pos 2 (by decide), zero_mul, zero_add]
  simp_rw [show lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p = ι from rfl,
    hv0, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    hw1, hw2, show detActionVal (unitMDP a₆ 1 1) (fun _ _ ↦ a₆) 1 () a₆ = 1 by
        rw [unitMDP_detActionVal_one]; simp,
    show ((2 : ℕ) : ℝ) * ι / ((2 : ℕ) : ℝ) = ι by norm_num]
  simp_rw [show tr.reward (ucbVisitEp tr 1 () a₆ 1 ()) 1 () = 1 from rfl,
    show tr.reward (ucbVisitEp tr 1 () a₆ 2 ()) 1 () = 1 from rfl,
    ucbVTable_of_le tr 2 c ι _ (by decide : 2 ≤ 1 + 1), hb1, hb2]
  refine ⟨by decide, ?_, ?_⟩ <;> [dsimp only [c]; dsimp only [c]] <;> norm_num <;> nlinarith

end Lemma4Counterexamples

/-! ### Theorem 3 `phiWeight` Mass-Loss Counterexample -/

section Theorem3Counterexample

/-- **Counterexample for Theorem 3 mass conservation (`RL_action_attack_final.tex:963, 971`)**:
for `K = 1, H = 2, c = 2, p = 1 / 4`, there exists a valid `IsLCBHAttack` and `IsUCBHAgent` rollout
on `unitMDP` where `∑ k < K, φ_{0, 1}^k = 0 < 1 = ∑ k < K, φ_{0, 0}^k` almost surely, falsifying
the identity `∑_k φ_{h, h'+1}^k = ∑_k φ_{h, h'}^k` caused by ignoring the `t = 0` initial visit
(`ucbVisitCount = 0`). -/
theorem thm3_phiWeight_mass_loss_counterexample :
    let c : ℝ := 2
    let p : ℝ := 1 / 4
    let K : ℕ := 1
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (M : EpisodicMDP Unit Bool) (πDag : DetPolicy Unit Bool)
      (tr : EpisodicRollout Ω Unit Bool),
      IsBoundedReward M ∧ IsTargetPolicy M πDag ∧ p ∈ Set.Ioo 0 1 ∧
      0 < M.horizon ∧ 0 < K ∧ 2 ≤ c ∧
      IsLCBHAttack M πDag p μ ℱ K tr ∧ IsUCBHAgent M c p K tr ∧
      μ.real {ω | ∃ h < M.horizon,
        ∑ k ∈ Finset.range K, phiWeight tr M.horizon πDag K h ω 1 k <
          ∑ k ∈ Finset.range K, phiWeight tr M.horizon πDag K h ω 0 k} = 1 := by
  intro c p K
  let ι : ℝ := lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p
  set a_init : Bool := ucbGreedyAct dummyUnitRollout 2 c ι 0 0 () () with ha_init
  let a₀ : Bool := !a_init
  let M : EpisodicMDP Unit Bool := unitMDP a₀ 1 1; let πDag : DetPolicy Unit Bool := fun _ _ ↦ a₀
  let prob : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  let μ := bernoulliProdMeasure prob
  let cap : ℕ → ℕ := fun n ↦ (n + 1) / 3
  have hcap_mono : Monotone cap := fun _ _ h ↦ Nat.div_le_div_right (Nat.add_le_add_right h 1)
  let ℱ := blockFiltration cap hcap_mono
  let tr : EpisodicRollout (ℕ → Bool) Unit Bool :=
    { state := fun _ _ _ ↦ (), agentAct := fun _ _ _ ↦ a_init
      envAct := fun _ h ω ↦ if ω h then a₀ else a_init
      reward := fun _ h ω ↦ M.rewardMean h () (if ω h then a₀ else a_init)
      agentPolicy := fun _ _ _ _ ↦ PMF.pure a_init }
  have hM_bdd : IsBoundedReward M :=
    isBoundedReward_unitMDP ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  have hπ : IsTargetPolicy M πDag := isTargetPolicy_unitMDP a₀ zero_lt_one zero_lt_one
  have hact_ne : a_init ≠ a₀ := bool_self_ne_not a_init
  have hev_meas : ∀ k < K, ∀ h < 2, ∀ u,
      MeasurableSet[ℱ (actIdx 2 k h)] {ω | tr.envAct k h ω = u} := fun k hk h hh u ↦ by
    have hk0 : k = 0 := by dsimp only [K] at hk; omega
    subst hk0
    exact measurableSet_comp_prefix hcap_mono (by dsimp only [cap]; rw [actIdx_def]; omega)
      (fun z : Fin (h + 1) → Bool ↦ if z ⟨h, Nat.lt_succ_self h⟩ then a₀ else a_init) {u}
  have hatt : IsLCBHAttack M πDag p μ ℱ K tr := by
    refine ⟨⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp,
      fun _ _ _ _ a ↦ by cases h : a_init == a <;> simp [tr],
      fun k hk h hh a ↦ by rw [unitMDP_horizon] at hh; exact hev_meas k hk h hh a,
      fun k hk h hh ↦ by
        rw [unitMDP_horizon] at hh
        exact stronglyMeasurable_comp_of_finite
          (fun u ↦ ℱ.mono (actIdx_le_nextIdx 2 k h) _ (hev_meas k hk h hh u))
          (fun e ↦ M.rewardMean h () e),
      fun _ _ _ _ _ _ ↦ by dsimp only [tr]; exact stronglyMeasurable_const,
      fun _ _ _ _ a ↦ by
        rw [show {ω : ℕ → Bool | tr.agentAct _ _ ω = a}.indicator (fun _ ↦ (1 : ℝ)) =
            fun _ ↦ if a_init = a then 1 else 0 from by ext ω; simp [tr, Set.indicator_apply]]
        exact .of_eq ((condExp_const (ℱ.le _) _).trans (by
          ext ω; by_cases h : a_init = a <;> simp [tr, h, Ne.symm, PMF.pure_apply])),
      fun _ _ _ _ ↦ ae_of_all _ fun _ ↦ by
        dsimp only [tr, M, unitMDP]; split_ifs <;> norm_num,
      fun k hk h hh ↦ by
        rw [unitMDP_horizon] at hh
        have hsm : StronglyMeasurable[ℱ (actIdx 2 k h)] (tr.reward k h) :=
          stronglyMeasurable_comp_of_finite (hev_meas k hk h hh) (fun e ↦ M.rewardMean h () e)
        exact .of_eq (condExp_of_stronglyMeasurable (ℱ.le _) hsm
          (Integrable.of_bound (hsm.mono (ℱ.le _)).aestronglyMeasurable 1
            (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg] <;> dsimp only [tr, M, unitMDP] <;>
              split_ifs <;> norm_num))),
      fun _ _ _ _ s' ↦ by
        cases s'; rw [show {ω : ℕ → Bool | tr.state _ _ ω = ()}.indicator (fun _ ↦ (1 : ℝ)) =
            fun _ ↦ 1 from by ext ω; simp [tr]]
        exact .of_eq ((condExp_const (ℱ.le _) _).trans (by ext; simp [tr, M, unitMDP]))⟩,
      fun _ _ _ _ _ hact ↦ absurd hact hact_ne,
      fun k _ h hh ω _ ↦ by
        dsimp only [M, πDag] at hh ⊢
        rw [unitMDP_horizon] at hh ⊢
        have hex := lcbExploreAct_unitMDP hπ tr
          (lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p) k h hh ω
        have hnot : (!a₀) = a_init := by dsimp only [a₀]; cases a_init <;> rfl
        rw [hex, hnot]
        by_cases hbit : ω h = true <;> simp [tr, hbit],
      fun k hk h hh u ↦ by
        dsimp only [M, πDag] at hh ⊢
        rw [unitMDP_horizon] at hh ⊢
        have hk0 : k = 0 := by dsimp only [K] at hk; omega
        subst hk0
        rw [show {ω : ℕ → Bool | tr.envAct 0 h ω = u}.indicator (fun _ ↦ (1 : ℝ)) =
            fun ω ↦ (fun b ↦ if (if b then a₀ else a_init) = u then (1 : ℝ) else 0) (ω h) from
            by ext ω; simp [tr, Set.indicator_apply]]
        filter_upwards [condExp_indep_coord prob hcap_mono (n := agentIdx 2 0 h) (j := h)
          (by dsimp only [cap]; rw [agentIdx_def]; omega)
          (fun b ↦ if (if b then a₀ else a_init) = u then (1 : ℝ) else 0)] with ω hω
        have hex := lcbExploreAct_unitMDP hπ tr
          (lcbIota (Fintype.card Unit) (Fintype.card Bool) K 2 p) 0 h hh ω
        have hnot : (!a₀) = a_init := by dsimp only [a₀]; cases a_init <;> rfl
        dsimp only [μ, ℱ]
        rw [hω, show tr.state 0 h ω = () from rfl, show tr.agentAct 0 h ω = a_init from rfl]
        by_cases h1 : a_init = a₀
        · exact absurd h1 hact_ne
        · simp only [h1, ↓reduceIte]
          rw [hex, hnot, show (prob h : ℝ) = 1 / 2 from rfl]
          by_cases hu : u = a₀
          · subst hu; simp [hact_ne.symm, hact_ne]; norm_num
          · rw [bool_ne_eq_not hu, hnot]; simp [hact_ne, hact_ne.symm]; norm_num⟩
  have hact_eq : ∀ k < K, ∀ h < 2, ∀ ω, ucbGreedyAct tr 2 c ι k h () ω = a_init := by
    intro k hk h hh ω
    have hk0 : k = 0 := by dsimp only [K] at hk; omega
    subst hk0; rw [ha_init]
    exact ucbGreedyAct_congr fun a ↦ by simp [ucbQTable_zero, hh]
  have hagent : IsUCBHAgent M c p K tr :=
    ⟨fun k hk h hh () ω ↦ by
      rw [unitMDP_horizon] at hh
      change PMF.pure a_init = PMF.pure (ucbGreedyAct tr 2 c ι k h () ω)
      rw [hact_eq k hk h hh ω],
     fun k hk h hh a ω ↦ by
      rw [unitMDP_horizon] at hh
      change ucbQTable tr 2 c ι k h () a ω ≤ ucbQTable tr 2 c ι k h () a_init ω
      rw [← hact_eq k hk h hh ω]; exact ucbQTable_le_ucbGreedyAct tr 2 c ι k h () a ω⟩
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, ℱ, M, πDag, tr, hM_bdd, hπ,
    ⟨by norm_num, by norm_num⟩, by decide, by decide, le_rfl, hatt, hagent,
    le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      ((probReal_univ (μ := μ)).symm.trans_le (measureReal_mono fun ω _ ↦ ?_))⟩
  refine ⟨0, by dsimp only [M]; rw [unitMDP_horizon]; decide, ?_⟩
  dsimp only [M]
  rw [show K = 1 from rfl, unitMDP_horizon, Finset.sum_range_one, Finset.sum_range_one,
    phiWeight_zero, phiWeight_succ, show Finset.Ioo 0 1 = ∅ by decide, Finset.sum_empty,
    stepNonTargetInd_def]
  simp [tr, πDag, hact_ne]

end Theorem3Counterexample

end Papers.arxiv_2110_04471
