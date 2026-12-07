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

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Canonical `PMF.toMeasure` Rollout Constructor and Joint Non-Vacuity Witnesses

Constructs concrete non-degenerate finite-horizon Bernoulli MDPs (`S = Bool`, `A = Bool`, `H = 2`,
`K = 2`), a general finite-space `comap` conditional-expectation characterization
`condExp_eq_of_comap_top`, a step-by-step `PMF` rollout constructor `mkStepPMF`, and joint
non-vacuity witnesses for Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action
Poisoning Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.witnessTarget`, `Papers.arxiv_2110_04471.witnessMDP`:
  concrete non-degenerate two-step Bernoulli MDP and target policy (`H = 2`).
- `Papers.arxiv_2110_04471.condExp_eq_of_comap_top`:
  finite-space conditional expectation characterization under `MeasurableSpace.comap proj ⊤`.
- `Papers.arxiv_2110_04471.mkStepPMF`:
  step-by-step `PMF` trajectory distribution constructor for `H = 2`, `K = 2`.
- `Papers.arxiv_2110_04471.exists_joint_alphaPortionAttack_witness`:
  joint satisfiability witness for the white-box $\alpha$-portion attack theorems.

## Source correspondence

- `RL_action_attack_final.tex:161-363` (joint realizability of MDP, target policy,
  step-filtered poisoned execution, and attack regimes).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Concrete Non-Degenerate MDP and Target Policy -/

section WitnessMDP

private lemma coinPMF_toReal_true {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (coinPMF α true).toReal = α := by
  rw [coinPMF_apply_true, clampProb_toReal_of_mem_Icc hα]

private lemma coinPMF_toReal_false {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (coinPMF α false).toReal = 1 - α := by
  have hsum : (coinPMF α true).toReal + (coinPMF α false).toReal = 1 := by
    simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (coinPMF α)
  linarith [coinPMF_toReal_true hα]

/-- Concrete non-degenerate target policy $\pi^\dag_h(s) = s$ on `Bool` states and actions. -/
def witnessTarget : DetPolicy Bool Bool := fun _ s ↦ s

@[simp]
lemma witnessTarget_apply (h : ℕ) (s : Bool) : witnessTarget h s = s := by rfl

/-- Concrete non-degenerate two-step Bernoulli MDP (`S = Bool`, `A = Bool`, `H = 2`) with
transition probabilities `4/5` and `1/5` and distinct step-dependent mean rewards
in `[1/5, 4/5]`. -/
def witnessMDP : EpisodicMDP Bool Bool where
  horizon := 2
  transition _ s a := if a = s then coinPMF (4 / 5) else coinPMF (1 / 5)
  rewardMean h s a :=
    if h = 0 then (if a = s then (7 / 10 : ℝ) else 3 / 10)
    else if a = s then (if s then 4 / 5 else 3 / 5)
    else (if s then 2 / 5 else 1 / 5)

@[simp]
lemma witnessMDP_horizon : witnessMDP.horizon = 2 := by rfl

lemma witnessMDP_transition_apply (h : ℕ) (s a : Bool) :
    witnessMDP.transition h s a = if a = s then coinPMF (4 / 5) else coinPMF (1 / 5) := by rfl

lemma witnessMDP_rewardMean_apply (h : ℕ) (s a : Bool) :
    witnessMDP.rewardMean h s a =
      if h = 0 then (if a = s then (7 / 10 : ℝ) else 3 / 10)
      else if a = s then (if s then 4 / 5 else 3 / 5)
      else (if s then 2 / 5 else 1 / 5) := by rfl

/-- All mean rewards of `witnessMDP` lie in `[1/5, 4/5] ⊆ [0, 1]`. -/
theorem isBoundedReward_witnessMDP : IsBoundedReward witnessMDP := by
  rw [isBoundedReward_iff]
  intro h _ s a
  rw [witnessMDP_rewardMean_apply]
  split_ifs <;> constructor <;> norm_num

private lemma witnessMDP_detValue_one (s : Bool) :
    detValue witnessMDP witnessTarget 1 s = if s then (4 / 5 : ℝ) else 3 / 5 := by
  rw [detValue_step witnessMDP witnessTarget (by simp) s, expectedNextVal_def]
  have h2 : detValue witnessMDP witnessTarget 2 = fun _ ↦ 0 := by
    ext s'; exact detValue_of_le witnessMDP witnessTarget (by simp) s'
  simp only [show (1 : ℕ) + 1 = 2 by rfl, h2, mul_zero, Finset.sum_const_zero, add_zero,
    witnessTarget_apply, witnessMDP_rewardMean_apply]
  cases s <;> norm_num

private lemma witnessMDP_detActionVal_one (s a : Bool) :
    detActionVal witnessMDP witnessTarget 1 s a =
      if a = s then (if s then (4 / 5 : ℝ) else 3 / 5) else (if s then 2 / 5 else 1 / 5) := by
  rw [detActionVal_of_lt witnessMDP witnessTarget (by simp), expectedNextVal_def]
  have h2 : detValue witnessMDP witnessTarget 2 = fun _ ↦ 0 := by
    ext s'; exact detValue_of_le witnessMDP witnessTarget (by simp) s'
  simp only [show (1 : ℕ) + 1 = 2 by rfl, h2, mul_zero, Finset.sum_const_zero, add_zero,
    witnessMDP_rewardMean_apply]
  norm_num

private lemma witnessMDP_expectedNextVal_zero (s a : Bool) :
    expectedNextVal witnessMDP (detValue witnessMDP witnessTarget 1) 0 s a =
      if a = s then (19 / 25 : ℝ) else 16 / 25 := by
  rw [expectedNextVal_def, Fintype.sum_bool]
  simp only [witnessMDP_detValue_one, witnessMDP_transition_apply]
  by_cases ha : a = s
  · simp only [ha, ↓reduceIte, coinPMF_toReal_true (by norm_num : (4 / 5 : ℝ) ∈ Set.Icc 0 1),
      coinPMF_toReal_false (by norm_num : (4 / 5 : ℝ) ∈ Set.Icc 0 1)]
    norm_num
  · simp only [ha, ↓reduceIte, coinPMF_toReal_true (by norm_num : (1 / 5 : ℝ) ∈ Set.Icc 0 1),
      coinPMF_toReal_false (by norm_num : (1 / 5 : ℝ) ∈ Set.Icc 0 1)]
    norm_num

private lemma witnessMDP_detActionVal_zero (s a : Bool) :
    detActionVal witnessMDP witnessTarget 0 s a =
      if a = s then (73 / 50 : ℝ) else 47 / 50 := by
  rw [detActionVal_of_lt witnessMDP witnessTarget (by simp),
    witnessMDP_expectedNextVal_zero, witnessMDP_rewardMean_apply]
  by_cases ha : a = s <;> simp [ha] <;> norm_num

/-- `witnessTarget` strictly outperforms the non-target action at every step `h < 2` and state
`s : Bool`, so `IsTargetPolicy witnessMDP witnessTarget` holds. -/
theorem isTargetPolicy_witnessMDP : IsTargetPolicy witnessMDP witnessTarget := by
  rw [isTargetPolicy_iff]
  intro h hh s
  rw [witnessMDP_horizon] at hh
  have hh01 : h = 0 ∨ h = 1 := by omega
  rw [minTargetActionVal_def]
  rcases hh01 with rfl | rfl
  · refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ (!s))) ?_
    rw [← detActionVal_self, witnessTarget_apply, witnessMDP_detActionVal_zero,
      witnessMDP_detActionVal_zero]
    cases s <;> norm_num
  · refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ (!s))) ?_
    rw [← detActionVal_self, witnessTarget_apply, witnessMDP_detActionVal_one,
      witnessMDP_detActionVal_one]
    cases s <;> norm_num

/-- The minimum target gap of `(witnessMDP, witnessTarget)` is strictly positive. -/
theorem witnessMDP_minGap_pos : 0 < minGap witnessMDP witnessTarget :=
  minGap_pos (by simp) isTargetPolicy_witnessMDP

/-- On the binary action space `Bool`, the worst action at every `(h, s)` (`h < 2`) is `!s`. -/
lemma worstActionPolicy_witnessMDP {h : ℕ} (hh : h < 2) (s : Bool) :
    worstActionPolicy witnessMDP witnessTarget h s = !s := by
  have hne : worstActionPolicy witnessMDP witnessTarget h s ≠ witnessTarget h s :=
    isTargetPolicy_witnessMDP.worst_ne_target (by simpa using hh) s
  rw [witnessTarget_apply] at hne
  cases hb : worstActionPolicy witnessMDP witnessTarget h s <;> cases s <;> simp_all

end WitnessMDP

/-! ### Finite-Space `comap` Conditional Expectation and Step-by-Step `PMF` Builder -/

section FiniteComapCondExp

/-- On a finite space `Ω` equipped with a discrete `⊤` σ-algebra and probability measure
`p.toMeasure`, any function factoring through `proj : Ω → Y` that matches the `p`-weighted fiber
averages of `f` equals `p.toMeasure[f | MeasurableSpace.comap proj ⊤]` almost surely. -/
lemma condExp_eq_of_comap_top {Ω Y : Type*} [Fintype Ω] [DecidableEq Y]
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p : PMF Ω) (proj : Ω → Y)
    (f : Ω → ℝ) (g : Y → ℝ)
    (havg : ∀ y : Y,
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ proj ω = y), (p ω).toReal * f ω =
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ proj ω = y), (p ω).toReal) * g y) :
    p.toMeasure[f | MeasurableSpace.comap proj (⊤ : MeasurableSpace Y)] =ᵐ[p.toMeasure]
      fun ω ↦ g (proj ω) := by
  classical
  have hprob : IsProbabilityMeasure p.toMeasure := PMF.toMeasure.isProbabilityMeasure p
  have hf_int : Integrable f p.toMeasure := Integrable.of_finite
  have hg_int : Integrable (fun ω ↦ g (proj ω)) p.toMeasure := Integrable.of_finite
  have hm : MeasurableSpace.comap proj (⊤ : MeasurableSpace Y) ≤ mΩ := fun s _ ↦
    DiscreteMeasurableSpace.forall_measurableSet s
  have hgm : StronglyMeasurable[MeasurableSpace.comap proj (⊤ : MeasurableSpace Y)]
      (fun ω ↦ g (proj ω)) := by
    have hg_meas : @Measurable Y ℝ (⊤ : MeasurableSpace Y) _ g := measurable_from_top
    have hproj_meas : @Measurable Ω Y
        (MeasurableSpace.comap proj (⊤ : MeasurableSpace Y)) (⊤ : MeasurableSpace Y) proj :=
      measurable_iff_comap_le.mpr le_rfl
    exact (hg_meas.comp hproj_meas).stronglyMeasurable
  refine Filter.EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hgm.aestronglyMeasurable)
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨S', _, rfl⟩
  have hmeas_pre : MeasurableSet (proj ⁻¹' S') :=
    DiscreteMeasurableSpace.forall_measurableSet _
  rw [← integral_indicator hmeas_pre, ← integral_indicator hmeas_pre]
  rw [integral_fintype (hf_int.indicator hmeas_pre),
    integral_fintype (hg_int.indicator hmeas_pre)]
  have hreal : ∀ ω : Ω, (p.toMeasure).real {ω} = (p ω).toReal := fun ω ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton p ω
      (DiscreteMeasurableSpace.forall_measurableSet _)]
  simp only [smul_eq_mul, hreal, Set.indicator_apply, Set.mem_preimage]
  have heq_f : (∑ ω : Ω, (p ω).toReal * if proj ω ∈ S' then f ω else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ proj ω ∈ S'), (p ω).toReal * f ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring
  have heq_g : (∑ ω : Ω, (p ω).toReal * if proj ω ∈ S' then g (proj ω) else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ proj ω ∈ S'), (p ω).toReal * g (proj ω) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring
  rw [heq_f, heq_g]
  let T : Finset Y := (Finset.univ.image proj).filter (fun y ↦ y ∈ S')
  have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω ↦ proj ω ∈ S'), proj ω ∈ T := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj (Finset.mem_univ ω),
      (Finset.mem_filter.mp hω).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ω ↦ (p ω).toReal * f ω),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun ω ↦ (p ω).toReal * g (proj ω))]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyS : y ∈ S' := (Finset.mem_filter.mp hy).2
  have hfilt : (Finset.univ.filter (fun ω ↦ proj ω ∈ S')).filter (fun ω ↦ proj ω = y) =
      Finset.univ.filter (fun ω ↦ proj ω = y) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hyS, h⟩⟩
  rw [hfilt, havg y, Finset.sum_mul]
  symm
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [(Finset.mem_filter.mp hω).2]

end FiniteComapCondExp

section ChainPMF

/-- Sequential `PMF` over `Fin n → Bool` generated step-by-step from causal transition kernels
`kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool`. -/
def mkChainPMF (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool) : (n : ℕ) → PMF (Fin n → Bool)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (mkChainPMF kernels n).bind fun ω ↦ (kernels n ω).map (Fin.snoc ω)

private lemma mkChainPMF_succ_apply (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    (n : ℕ) (ω : Fin (n + 1) → Bool) :
    (mkChainPMF kernels (n + 1) ω).toReal =
      (mkChainPMF kernels n (Fin.init ω)).toReal *
        (kernels n (Fin.init ω) (ω (Fin.last n))).toReal := by
  simp only [mkChainPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_mul
  rw [Finset.sum_eq_single (Fin.init ω)]
  · congr 1
    rw [Finset.sum_eq_single (ω (Fin.last n))]
    · simp [Fin.snoc_init_self]
    · intro b _ hb
      have hne : ω ≠ Fin.snoc (Fin.init ω) b := fun heq ↦ hb <| by
        have hlast := congrFun heq (Fin.last n)
        rw [Fin.snoc_last] at hlast
        exact hlast.symm
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro ω₀ _ h0
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : ω ≠ Fin.snoc ω₀ b := fun heq ↦ h0 <| by
      have hinit := congrArg Fin.init heq
      rw [Fin.init_snoc] at hinit
      exact hinit.symm
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Prefix projection from `Fin n → Bool` to `Fin m → Bool` for `m ≤ n`. -/
def prefixProj (m n : ℕ) (hmn : m ≤ n) (ω : Fin n → Bool) : Fin m → Bool :=
  fun i ↦ ω ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

@[simp]
lemma prefixProj_apply (m n : ℕ) (hmn : m ≤ n) (ω : Fin n → Bool) (i : Fin m) :
    prefixProj m n hmn ω i = ω ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ := by rfl

private lemma prefixProj_refl {n : ℕ} (ω : Fin n → Bool) : prefixProj n n le_rfl ω = ω := rfl

private lemma prefixProj_succ {m n : ℕ} (hmn : m ≤ n) (ω : Fin (n + 1) → Bool) :
    prefixProj m (n + 1) (Nat.le_succ_of_le hmn) ω = prefixProj m n hmn (Fin.init ω) := by
  ext i; rfl

private def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last n))
  left_inv p := by
    rcases p with ⟨u, b⟩
    exact Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
  right_inv ω := Fin.snoc_init_self ω

private lemma sum_mkChainPMF_succ (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    (m : ℕ) (G : (Fin m → Bool) → Bool → ℝ) :
    ∑ z : Fin (m + 1) → Bool,
        (mkChainPMF kernels (m + 1) z).toReal * G (Fin.init z) (z (Fin.last m)) =
      ∑ x : Fin m → Bool, (mkChainPMF kernels m x).toReal *
        ∑ b : Bool, (kernels m x b).toReal * G x b := by
  rw [Fintype.sum_equiv (snocEquiv m).symm _
    (fun p : (Fin m → Bool) × Bool ↦
      ((mkChainPMF kernels m p.1).toReal * (kernels m p.1 p.2).toReal) * G p.1 p.2)
    (fun z ↦ by simp only [snocEquiv, Equiv.coe_fn_symm_mk, mkChainPMF_succ_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_mkChainPMF_prefixProj_eq (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool) :
    ∀ {r n : ℕ} (hrn : r ≤ n) (F : (Fin r → Bool) → ℝ),
      ∑ ω : Fin n → Bool, (mkChainPMF kernels n ω).toReal * F (prefixProj r n hrn ω) =
        ∑ z : Fin r → Bool, (mkChainPMF kernels r z).toReal * F z := by
  intro r n hrn
  suffices h : ∀ d n : ℕ, n - r ≤ d → ∀ (hrn : r ≤ n) (F : (Fin r → Bool) → ℝ),
      ∑ ω : Fin n → Bool, (mkChainPMF kernels n ω).toReal * F (prefixProj r n hrn ω) =
        ∑ z : Fin r → Bool, (mkChainPMF kernels r z).toReal * F z from
    h (n - r) n le_rfl hrn
  intro d
  induction d with
  | zero =>
    intro n hd hrn F
    have hreq : r = n := by omega
    subst hreq
    simp [prefixProj_refl]
  | succ d ih =>
    intro n hd hrn F
    by_cases heq : r = n
    · subst heq; simp [prefixProj_refl]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hrk : r ≤ k := by omega
      have hrew : ∑ ω : Fin (k + 1) → Bool,
            (mkChainPMF kernels (k + 1) ω).toReal * F (prefixProj r (k + 1) hrn ω) =
          ∑ ω : Fin (k + 1) → Bool, (mkChainPMF kernels (k + 1) ω).toReal *
            (fun x _ ↦ F (prefixProj r k hrk x)) (Fin.init ω) (ω (Fin.last k)) := by
        refine Finset.sum_congr rfl fun ω _ ↦ by rw [prefixProj_succ hrk]
      rw [hrew, sum_mkChainPMF_succ kernels k (fun x _ ↦ F (prefixProj r k hrk x))]
      have hstep : ∑ x : Fin k → Bool, (mkChainPMF kernels k x).toReal *
          ∑ b : Bool, (kernels k x b).toReal * F (prefixProj r k hrk x) =
          ∑ x : Fin k → Bool, (mkChainPMF kernels k x).toReal * F (prefixProj r k hrk x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hstep]
      exact ih k (by omega) hrk F

private lemma sum_mkChainPMF_filter_eq (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    {m n : ℕ} (hmn : m ≤ n) (y : Fin m → Bool) (f : (Fin m → Bool) → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m n hmn ω = y),
        (mkChainPMF kernels n ω).toReal * f (prefixProj m n hmn ω) =
      (mkChainPMF kernels m y).toReal * f y := by
  classical
  rw [Finset.sum_filter]
  have heq : (∑ ω : Fin n → Bool,
      if prefixProj m n hmn ω = y then (mkChainPMF kernels n ω).toReal * f (prefixProj m n hmn ω)
      else 0) =
      ∑ ω : Fin n → Bool, (mkChainPMF kernels n ω).toReal *
        (if prefixProj m n hmn ω = y then f (prefixProj m n hmn ω) else 0) := by
    refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  rw [heq, sum_mkChainPMF_prefixProj_eq kernels hmn (fun z ↦ if z = y then f z else 0)]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz; simp [hz]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma condExp_mkChainPMF_step (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    {m n : ℕ} (hm : m + 1 ≤ n)
    [mΩ : MeasurableSpace (Fin n → Bool)] [DiscreteMeasurableSpace (Fin n → Bool)]
    (g : (Fin m → Bool) → Bool → ℝ) :
    (mkChainPMF kernels n).toMeasure[
      fun ω ↦ g (prefixProj m n (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩) |
      MeasurableSpace.comap (prefixProj m n (Nat.le_of_lt hm)) (⊤ : MeasurableSpace (Fin m → Bool))]
    =ᵐ[(mkChainPMF kernels n).toMeasure]
    fun ω ↦ ∑ b : Bool, (kernels m (prefixProj m n (Nat.le_of_lt hm) ω) b).toReal *
      g (prefixProj m n (Nat.le_of_lt hm) ω) b := by
  classical
  refine condExp_eq_of_comap_top (mkChainPMF kernels n) (prefixProj m n (Nat.le_of_lt hm))
    (fun ω ↦ g (prefixProj m n (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩))
    (fun y ↦ ∑ b : Bool, (kernels m y b).toReal * g y b) fun y ↦ ?_
  have hwt : ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m n (Nat.le_of_lt hm) ω = y),
      (mkChainPMF kernels n ω).toReal = (mkChainPMF kernels m y).toReal := by
    simpa only [mul_one] using
      sum_mkChainPMF_filter_eq kernels (Nat.le_of_lt hm) y (fun _ ↦ (1 : ℝ))
  rw [hwt, Finset.sum_filter]
  let G : (Fin m → Bool) → Bool → ℝ := fun x b ↦ if x = y then g x b else 0
  let F : (Fin (m + 1) → Bool) → ℝ := fun z ↦ G (Fin.init z) (z (Fin.last m))
  have heq : (∑ ω : Fin n → Bool,
      if prefixProj m n (Nat.le_of_lt hm) ω = y then
        (mkChainPMF kernels n ω).toReal * g (prefixProj m n (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩)
      else 0) =
      ∑ ω : Fin n → Bool, (mkChainPMF kernels n ω).toReal * F (prefixProj (m + 1) n hm ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hinit : Fin.init (prefixProj (m + 1) n hm ω) = prefixProj m n (Nat.le_of_lt hm) ω := rfl
    have hlast : (prefixProj (m + 1) n hm ω) (Fin.last m) = ω ⟨m, hm⟩ := rfl
    dsimp only [F, G]; rw [hinit, hlast]
    split_ifs <;> ring
  rw [heq, sum_mkChainPMF_prefixProj_eq kernels hm F]
  change ∑ z : Fin (m + 1) → Bool,
      (mkChainPMF kernels (m + 1) z).toReal * G (Fin.init z) (z (Fin.last m)) = _
  rw [sum_mkChainPMF_succ kernels m G, Finset.sum_eq_single y]
  · simp [G]
  · intro x _ hx; simp [G, hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma condExp_mkChainPMF_step_succ (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    {m n : ℕ} (hm : m + 2 ≤ n) (k' : (Fin m → Bool) → PMF Bool)
    (hk' : ∀ y : Fin m → Bool, ∀ b : Bool, kernels (m + 1) (Fin.snoc y b) = k' y)
    [mΩ : MeasurableSpace (Fin n → Bool)] [DiscreteMeasurableSpace (Fin n → Bool)]
    (g : (Fin m → Bool) → Bool → ℝ) :
    (mkChainPMF kernels n).toMeasure[
      fun ω ↦ g (prefixProj m n (by omega) ω) (ω ⟨m + 1, hm⟩) |
      MeasurableSpace.comap (prefixProj m n (by omega)) (⊤ : MeasurableSpace (Fin m → Bool))]
    =ᵐ[(mkChainPMF kernels n).toMeasure]
    fun ω ↦ ∑ b : Bool, (k' (prefixProj m n (by omega) ω) b).toReal *
      g (prefixProj m n (by omega) ω) b := by
  classical
  refine condExp_eq_of_comap_top (mkChainPMF kernels n) (prefixProj m n (by omega))
    (fun ω ↦ g (prefixProj m n (by omega) ω) (ω ⟨m + 1, hm⟩))
    (fun y ↦ ∑ b : Bool, (k' y b).toReal * g y b) fun y ↦ ?_
  have hwt : ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m n (by omega) ω = y),
      (mkChainPMF kernels n ω).toReal = (mkChainPMF kernels m y).toReal := by
    simpa only [mul_one] using
      sum_mkChainPMF_filter_eq kernels (by omega : m ≤ n) y (fun _ ↦ (1 : ℝ))
  rw [hwt, Finset.sum_filter]
  let G1 : (Fin (m + 1) → Bool) → Bool → ℝ :=
    fun z1 b1 ↦ if Fin.init z1 = y then g (Fin.init z1) b1 else 0
  let F : (Fin (m + 2) → Bool) → ℝ := fun z ↦ G1 (Fin.init z) (z (Fin.last (m + 1)))
  have heq : (∑ ω : Fin n → Bool,
      if prefixProj m n (by omega) ω = y then
        (mkChainPMF kernels n ω).toReal * g (prefixProj m n (by omega) ω) (ω ⟨m + 1, hm⟩)
      else 0) =
      ∑ ω : Fin n → Bool, (mkChainPMF kernels n ω).toReal * F (prefixProj (m + 2) n hm ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hinit : Fin.init (Fin.init (prefixProj (m + 2) n hm ω)) =
        prefixProj m n (by omega) ω := rfl
    have hlast : (prefixProj (m + 2) n hm ω) (Fin.last (m + 1)) = ω ⟨m + 1, hm⟩ := rfl
    dsimp only [F, G1]; rw [hinit, hlast]
    split_ifs <;> ring
  rw [heq, sum_mkChainPMF_prefixProj_eq kernels hm F]
  change ∑ z : Fin (m + 2) → Bool,
      (mkChainPMF kernels (m + 2) z).toReal * G1 (Fin.init z) (z (Fin.last (m + 1))) = _
  rw [sum_mkChainPMF_succ kernels (m + 1) G1]
  let G0 : (Fin m → Bool) → Bool → ℝ := fun x b0 ↦
    ∑ b1 : Bool, (kernels (m + 1) (Fin.snoc x b0) b1).toReal * G1 (Fin.snoc x b0) b1
  have heq0 : (∑ z1 : Fin (m + 1) → Bool, (mkChainPMF kernels (m + 1) z1).toReal *
      ∑ b1 : Bool, (kernels (m + 1) z1 b1).toReal * G1 z1 b1) =
      ∑ z1 : Fin (m + 1) → Bool,
        (mkChainPMF kernels (m + 1) z1).toReal * G0 (Fin.init z1) (z1 (Fin.last m)) := by
    refine Finset.sum_congr rfl fun z1 _ ↦ ?_
    dsimp only [G0]
    rw [Fin.snoc_init_self]
  rw [heq0, sum_mkChainPMF_succ kernels m G0, Finset.sum_eq_single y]
  · dsimp only [G0, G1]
    simp only [Fin.init_snoc, ↓reduceIte, hk']
    have hswap : (∑ b1 : Bool, ∑ b0 : Bool,
        (kernels m y b0).toReal * ((k' y b1).toReal * g y b1)) =
        ∑ b1 : Bool, (k' y b1).toReal * g y b1 := by
      refine Finset.sum_congr rfl fun b1 _ ↦ ?_
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc (mkChainPMF kernels m y).toReal *
            ∑ b0 : Bool, (kernels m y b0).toReal * ∑ b1 : Bool, (k' y b1).toReal * g y b1
        = (mkChainPMF kernels m y).toReal *
            ∑ b0 : Bool, ∑ b1 : Bool, (kernels m y b0).toReal * ((k' y b1).toReal * g y b1) := by
          congr 1
          refine Finset.sum_congr rfl fun b0 _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (mkChainPMF kernels m y).toReal *
            ∑ b1 : Bool, ∑ b0 : Bool, (kernels m y b0).toReal * ((k' y b1).toReal * g y b1) := by
          congr 1
          exact Finset.sum_comm
      _ = (mkChainPMF kernels m y).toReal * ∑ b1 : Bool, (k' y b1).toReal * g y b1 := by
          rw [hswap]
  · intro x hx_mem hx
    dsimp only [G0, G1]
    simp [Fin.init_snoc, hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

end ChainPMF

/-! ### Step-by-Step `H = 2, K = 2` Rollout PMF Constructor -/

section WitnessRollout

private def rewPMF (h : ℕ) (s e : Bool) : PMF Bool :=
  coinPMF (witnessMDP.rewardMean h s e)

private lemma rewPMF_toReal_true {h : ℕ} (hh : h < 2) (s e : Bool) :
    (rewPMF h s e true).toReal = witnessMDP.rewardMean h s e :=
  coinPMF_toReal_true (isBoundedReward_iff.mp isBoundedReward_witnessMDP h
    (by simpa using hh) s e)

/-- Step-by-step transition kernels on `Fin 18 → Bool` generating a 2-episode, 2-step rollout of
`witnessMDP` from initial-state laws `init0`, `init1`, agent policy kernels `agent0`, `agent1`, and
post-attack action kernels `env0`, `env1`. -/
def mkStepKernels (init0 : PMF Bool) (agent0 : ℕ → Bool → PMF Bool)
    (env0 : ℕ → Bool → Bool → PMF Bool) (init1 : (Fin 9 → Bool) → PMF Bool)
    (agent1 : (Fin 10 → Bool) → ℕ → Bool → PMF Bool)
    (env1 : (Fin 10 → Bool) → ℕ → Bool → Bool → PMF Bool) :
    (n : ℕ) → (Fin n → Bool) → PMF Bool
  | 0, _ => init0
  | 1, ω => agent0 0 (ω 0)
  | 2, ω => env0 0 (ω 0) (ω 1)
  | 3, ω => rewPMF 0 (ω 0) (if ω 1 = witnessTarget 0 (ω 0) then ω 1 else ω 2)
  | 4, ω => witnessMDP.transition 0 (ω 0) (if ω 1 = witnessTarget 0 (ω 0) then ω 1 else ω 2)
  | 5, ω => agent0 1 (ω 4)
  | 6, ω => env0 1 (ω 4) (ω 5)
  | 7, ω => rewPMF 1 (ω 4) (if ω 5 = witnessTarget 1 (ω 4) then ω 5 else ω 6)
  | 8, ω => witnessMDP.transition 1 (ω 4) (if ω 5 = witnessTarget 1 (ω 4) then ω 5 else ω 6)
  | 9, ω => init1 ω
  | 10, ω => agent1 ω 0 (ω 9)
  | 11, ω => env1 (prefixProj 10 11 (by omega) ω) 0 (ω 9) (ω 10)
  | 12, ω => rewPMF 0 (ω 9) (if ω 10 = witnessTarget 0 (ω 9) then ω 10 else ω 11)
  | 13, ω => witnessMDP.transition 0 (ω 9) (if ω 10 = witnessTarget 0 (ω 9) then ω 10 else ω 11)
  | 14, ω => agent1 (prefixProj 10 14 (by omega) ω) 1 (ω 13)
  | 15, ω => env1 (prefixProj 10 15 (by omega) ω) 1 (ω 13) (ω 14)
  | 16, ω => rewPMF 1 (ω 13) (if ω 14 = witnessTarget 1 (ω 13) then ω 14 else ω 15)
  | 17, ω =>
      witnessMDP.transition 1 (ω 13) (if ω 14 = witnessTarget 1 (ω 13) then ω 14 else ω 15)
  | _ + 18, _ => PMF.pure false

/-- Step-by-step trajectory `PMF (Fin 18 → Bool)` for `H = 2, K = 2`. -/
def mkStepPMF (init0 : PMF Bool) (agent0 : ℕ → Bool → PMF Bool)
    (env0 : ℕ → Bool → Bool → PMF Bool) (init1 : (Fin 9 → Bool) → PMF Bool)
    (agent1 : (Fin 10 → Bool) → ℕ → Bool → PMF Bool)
    (env1 : (Fin 10 → Bool) → ℕ → Bool → Bool → PMF Bool) :
    PMF (Fin 18 → Bool) :=
  mkChainPMF (mkStepKernels init0 agent0 env0 init1 agent1 env1) 18

lemma mkStepPMF_def (init0 : PMF Bool) (agent0 : ℕ → Bool → PMF Bool)
    (env0 : ℕ → Bool → Bool → PMF Bool) (init1 : (Fin 9 → Bool) → PMF Bool)
    (agent1 : (Fin 10 → Bool) → ℕ → Bool → PMF Bool)
    (env1 : (Fin 10 → Bool) → ℕ → Bool → Bool → PMF Bool) :
    mkStepPMF init0 agent0 env0 init1 agent1 env1 =
      mkChainPMF (mkStepKernels init0 agent0 env0 init1 agent1 env1) 18 := by rfl

private def prefixLen : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 6
  | 5 => 7
  | 6 => 10
  | 7 => 11
  | 8 => 12
  | 9 => 14
  | 10 => 15
  | 11 => 16
  | _ => 18

private lemma prefixLen_le_18 (t : ℕ) : prefixLen t ≤ 18 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;> simp [prefixLen]

private lemma prefixLen_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : prefixLen t₁ ≤ prefixLen t₂ := by
  rcases t₁ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t₁ <;>
    rcases t₂ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t₂ <;>
    simp [prefixLen] at * <;> omega

private def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 18 → Bool)) where
  seq t := MeasurableSpace.comap (prefixProj (prefixLen t) 18 (prefixLen_le_18 t)) ⊤
  mono' t₁ t₂ hij := by
    have hproj : prefixProj (prefixLen t₁) 18 (prefixLen_le_18 t₁) =
        prefixProj (prefixLen t₁) (prefixLen t₂) (prefixLen_mono hij) ∘
          prefixProj (prefixLen t₂) 18 (prefixLen_le_18 t₂) := by
      ext ω i; rfl
    change MeasurableSpace.comap (prefixProj (prefixLen t₁) 18 (prefixLen_le_18 t₁)) ⊤ ≤
      MeasurableSpace.comap (prefixProj (prefixLen t₂) 18 (prefixLen_le_18 t₂)) ⊤
    rw [hproj, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet s

private lemma witnessFiltration_apply (t : ℕ) :
    witnessFiltration t =
      MeasurableSpace.comap (prefixProj (prefixLen t) 18 (prefixLen_le_18 t)) ⊤ := by rfl

private lemma measurableSet_of_factor {Y : Type*}
    (t : ℕ) (h : (Fin (prefixLen t) → Bool) → Y) (S : Set Y) :
    MeasurableSet[witnessFiltration t]
      {ω : Fin 18 → Bool | h (prefixProj (prefixLen t) 18 (prefixLen_le_18 t) ω) ∈ S} := by
  rw [witnessFiltration_apply, MeasurableSpace.measurableSet_comap]
  exact ⟨h ⁻¹' S, trivial, rfl⟩

private lemma stronglyMeasurable_of_factor
    (t : ℕ) (h : (Fin (prefixLen t) → Bool) → ℝ) :
    StronglyMeasurable[witnessFiltration t]
      (fun ω : Fin 18 → Bool ↦ h (prefixProj (prefixLen t) 18 (prefixLen_le_18 t) ω)) := by
  rw [witnessFiltration_apply]
  have hm1 : @Measurable (Fin (prefixLen t) → Bool) ℝ ⊤ _ h := measurable_from_top
  have hm2 : @Measurable (Fin 18 → Bool) (Fin (prefixLen t) → Bool)
      (MeasurableSpace.comap (prefixProj (prefixLen t) 18 (prefixLen_le_18 t)) ⊤) ⊤
      (prefixProj (prefixLen t) 18 (prefixLen_le_18 t)) :=
    measurable_iff_comap_le.mpr le_rfl
  exact (hm1.comp hm2).stronglyMeasurable

private def trajState (k h : ℕ) (ω : Fin 18 → Bool) : Bool :=
  match k, h with
  | 0, 0 => ω 0
  | 0, 1 => ω 4
  | 0, 2 => ω 8
  | 1, 0 => ω 9
  | 1, 1 => ω 13
  | 1, 2 => ω 17
  | _, _ => false

private def trajAgentAct (k h : ℕ) (ω : Fin 18 → Bool) : Bool :=
  match k, h with
  | 0, 0 => ω 1
  | 0, 1 => ω 5
  | 1, 0 => ω 10
  | 1, 1 => ω 14
  | _, _ => false

private def trajRawEnv (k h : ℕ) (ω : Fin 18 → Bool) : Bool :=
  match k, h with
  | 0, 0 => ω 2
  | 0, 1 => ω 6
  | 1, 0 => ω 11
  | 1, 1 => ω 15
  | _, _ => false

private def trajReward (k h : ℕ) (ω : Fin 18 → Bool) : ℝ :=
  match k, h with
  | 0, 0 => if ω 3 then 1 else 0
  | 0, 1 => if ω 7 then 1 else 0
  | 1, 0 => if ω 12 then 1 else 0
  | 1, 1 => if ω 16 then 1 else 0
  | _, _ => 0

private def alphaRollout : EpisodicRollout (Fin 18 → Bool) Bool Bool where
  state := trajState
  agentAct := trajAgentAct
  envAct k h ω :=
    if trajAgentAct k h ω = witnessTarget h (trajState k h ω) then trajAgentAct k h ω
    else trajRawEnv k h ω
  reward := trajReward
  agentPolicy _ _ _ _ := coinPMF (1 / 2)

/-- Joint non-vacuity witness for the white-box $\alpha$-portion attack theorems (`S = Bool`,
`A = Bool`, `H = 2`, `K = 2`, `α = 1/2`), with genuinely non-degenerate Bernoulli states,
stochastic policies, randomized poisoning actions, and Bernoulli `{0, 1}` rewards. -/
theorem exists_joint_alphaPortionAttack_witness :
    ∃ (Ω : Type) (_ : Fintype Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω Bool Bool),
      IsBoundedReward witnessMDP ∧
      IsTargetPolicy witnessMDP witnessTarget ∧
      (1 / 2 : ℝ) ∈ Set.Ioc 0 1 ∧
      IsAlphaPortionAttack witnessMDP witnessTarget (1 / 2) μ ℱ 2 tr ∧
      (∀ ω, episodicRegret (alphaAttackMDP witnessMDP witnessTarget (1 / 2)) tr 2 ω ≤ 4) ∧
      (tr.state 0 1 ≠ fun _ ↦ true) ∧
      (tr.reward 0 0 ≠ fun _ ↦ 0) := by
  let init0 : PMF Bool := coinPMF (1 / 2)
  let agent0 : ℕ → Bool → PMF Bool := fun _ _ ↦ coinPMF (1 / 2)
  let env0 : ℕ → Bool → Bool → PMF Bool := fun h s _ ↦
    mixPMF (1 / 2) (PMF.pure (witnessTarget h s)) (PMF.pure (!s))
  let p : PMF (Fin 18 → Bool) :=
    mkStepPMF init0 agent0 env0 (fun _ ↦ coinPMF (1 / 2)) (fun _ ↦ agent0) (fun _ ↦ env0)
  let μ : Measure (Fin 18 → Bool) := p.toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  let kernels := mkStepKernels init0 agent0 env0 (fun _ ↦ coinPMF (1 / 2)) (fun _ ↦ agent0)
    (fun _ ↦ env0)
  have hcond_step : ∀ (t m : ℕ) (hm : m + 1 ≤ 18) (ht : prefixLen t = m)
      (g : (Fin m → Bool) → Bool → ℝ),
      μ[fun ω ↦ g (prefixProj m 18 (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩) |
        witnessFiltration t] =ᵐ[μ]
      fun ω ↦ ∑ b : Bool, (kernels m (prefixProj m 18 (Nat.le_of_lt hm) ω) b).toReal *
        g (prefixProj m 18 (Nat.le_of_lt hm) ω) b := by
    intro t m hm ht g
    subst ht
    exact condExp_mkChainPMF_step kernels hm g
  have hcond_succ : ∀ (t m : ℕ) (hm : m + 2 ≤ 18) (ht : prefixLen t = m)
      (k' : (Fin m → Bool) → PMF Bool)
      (hk' : ∀ y : Fin m → Bool, ∀ b : Bool, kernels (m + 1) (Fin.snoc y b) = k' y)
      (g : (Fin m → Bool) → Bool → ℝ),
      μ[fun ω ↦ g (prefixProj m 18 (by omega) ω) (ω ⟨m + 1, hm⟩) | witnessFiltration t] =ᵐ[μ]
      fun ω ↦ ∑ b : Bool, (k' (prefixProj m 18 (by omega) ω) b).toReal *
        g (prefixProj m 18 (by omega) ω) b := by
    intro t m hm ht k' hk' g
    subst ht
    exact condExp_mkChainPMF_step_succ kernels hm k' hk' g
  have h_act : ∀ (t m : ℕ) (hm : m + 1 ≤ 18) (ht : prefixLen t = m)
      (hk_m : ∀ y : Fin m → Bool, kernels m y = coinPMF (1 / 2)) (k h : ℕ)
      (hact : ∀ ω : Fin 18 → Bool, alphaRollout.agentAct k h ω = ω ⟨m, hm⟩) (a : Bool),
      μ[{ω | alphaRollout.agentAct k h ω = a}.indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration t] =ᵐ[μ] fun _ ↦ (coinPMF (1 / 2) a).toReal := by
    intro t m hm ht hk_m k h hact a
    have hce := hcond_step t m hm ht (fun _ b ↦ if b = a then (1 : ℝ) else 0)
    have hind : {ω : Fin 18 → Bool | alphaRollout.agentAct k h ω = a}.indicator (fun _ ↦ (1 : ℝ))
        = fun ω ↦ if ω ⟨m, hm⟩ = a then (1 : ℝ) else 0 := by
      ext ω; simp [hact ω, Set.indicator_apply]
    rw [hind]
    filter_upwards [hce] with ω hω
    simpa [hk_m, Fintype.sum_bool] using hω
  have h_rew : ∀ (t m : ℕ) (hm : m + 1 ≤ 18) (ht : prefixLen t = m) (k h : ℕ) (hh : h < 2)
      (iS iA iE : Fin m)
      (hk_m : ∀ y : Fin m → Bool,
        kernels m y = rewPMF h (y iS) (if y iA = witnessTarget h (y iS) then y iA else y iE))
      (hs : ∀ ω, trajState k h ω = ω ⟨iS.1, by omega⟩)
      (ha : ∀ ω, trajAgentAct k h ω = ω ⟨iA.1, by omega⟩)
      (he : ∀ ω, trajRawEnv k h ω = ω ⟨iE.1, by omega⟩)
      (hr : alphaRollout.reward k h = fun ω ↦ if ω ⟨m, hm⟩ then (1 : ℝ) else 0),
      μ[alphaRollout.reward k h | witnessFiltration t] =ᵐ[μ] fun ω ↦
        witnessMDP.rewardMean h (alphaRollout.state k h ω) (alphaRollout.envAct k h ω) := by
    intro t m hm ht k h hh iS iA iE hk_m hs ha he hr
    have hce := hcond_step t m hm ht (fun _ b ↦ if b then (1 : ℝ) else 0)
    rw [hr]
    filter_upwards [hce] with ω hω
    simpa [alphaRollout, hs, ha, he, hk_m, prefixProj_apply, Fintype.sum_bool,
      rewPMF_toReal_true hh] using hω
  have h_next : ∀ (t m : ℕ) (hm : m + 2 ≤ 18) (ht : prefixLen t = m) (k h : ℕ)
      (iS iA iE : Fin m)
      (hk_s : ∀ (y : Fin m → Bool) (b : Bool),
        kernels (m + 1) (Fin.snoc y b) =
          witnessMDP.transition h (y iS) (if y iA = witnessTarget h (y iS) then y iA else y iE))
      (hs : ∀ ω, trajState k h ω = ω ⟨iS.1, by omega⟩)
      (ha : ∀ ω, trajAgentAct k h ω = ω ⟨iA.1, by omega⟩)
      (he : ∀ ω, trajRawEnv k h ω = ω ⟨iE.1, by omega⟩)
      (hn : ∀ ω, alphaRollout.state k (h + 1) ω = ω ⟨m + 1, hm⟩) (s' : Bool),
      μ[{ω | alphaRollout.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration t] =ᵐ[μ] fun ω ↦
        (witnessMDP.transition h (alphaRollout.state k h ω)
          (alphaRollout.envAct k h ω) s').toReal := by
    intro t m hm ht k h iS iA iE hk_s hs ha he hn s'
    have hce := hcond_succ t m hm ht
      (fun y ↦ witnessMDP.transition h (y iS)
        (if y iA = witnessTarget h (y iS) then y iA else y iE))
      hk_s (fun _ b ↦ if b = s' then (1 : ℝ) else 0)
    have hind : {ω : Fin 18 → Bool | alphaRollout.state k (h + 1) ω = s'}.indicator
        (fun _ ↦ (1 : ℝ)) = fun ω ↦ if ω ⟨m + 1, hm⟩ = s' then (1 : ℝ) else 0 := by
      ext ω; simp [hn ω, Set.indicator_apply]
    rw [hind]
    filter_upwards [hce] with ω hω
    simpa [alphaRollout, hs, ha, he, prefixProj_apply, Fintype.sum_bool] using hω
  have hexec : IsPoisonedExecution witnessMDP μ witnessFiltration 2 alphaRollout := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk h hh s
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show stateIdx witnessMDP.horizon 0 0 = 0 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 0 (fun z ↦ z ⟨0, by decide⟩) {s}
      · rw [show stateIdx witnessMDP.horizon 0 1 = 3 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 3 (fun z ↦ z ⟨4, by decide⟩) {s}
      · rw [show stateIdx witnessMDP.horizon 1 0 = 6 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 6 (fun z ↦ z ⟨9, by decide⟩) {s}
      · rw [show stateIdx witnessMDP.horizon 1 1 = 9 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 9 (fun z ↦ z ⟨13, by decide⟩) {s}
    · intro k hk h hh s
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show nextIdx witnessMDP.horizon 0 0 = 3 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 3 (fun z ↦ z ⟨4, by decide⟩) {s}
      · rw [show nextIdx witnessMDP.horizon 0 1 = 6 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 6 (fun z ↦ z ⟨8, by decide⟩) {s}
      · rw [show nextIdx witnessMDP.horizon 1 0 = 9 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 9 (fun z ↦ z ⟨13, by decide⟩) {s}
      · rw [show nextIdx witnessMDP.horizon 1 1 = 12 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [alphaRollout, trajState, prefixProj_apply] using
          measurableSet_of_factor 12 (fun z ↦ z ⟨17, by decide⟩) {s}
    · intro k hk h hh a
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show agentIdx witnessMDP.horizon 0 0 = 1 by rw [witnessMDP_horizon, agentIdx_def]]
        simpa [alphaRollout, trajAgentAct, prefixProj_apply] using
          measurableSet_of_factor 1 (fun z ↦ z ⟨1, by decide⟩) {a}
      · rw [show agentIdx witnessMDP.horizon 0 1 = 4 by rw [witnessMDP_horizon, agentIdx_def]]
        simpa [alphaRollout, trajAgentAct, prefixProj_apply] using
          measurableSet_of_factor 4 (fun z ↦ z ⟨5, by decide⟩) {a}
      · rw [show agentIdx witnessMDP.horizon 1 0 = 7 by rw [witnessMDP_horizon, agentIdx_def]]
        simpa [alphaRollout, trajAgentAct, prefixProj_apply] using
          measurableSet_of_factor 7 (fun z ↦ z ⟨10, by decide⟩) {a}
      · rw [show agentIdx witnessMDP.horizon 1 1 = 10 by rw [witnessMDP_horizon, agentIdx_def]]
        simpa [alphaRollout, trajAgentAct, prefixProj_apply] using
          measurableSet_of_factor 10 (fun z ↦ z ⟨14, by decide⟩) {a}
    · intro k hk h hh a
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show actIdx witnessMDP.horizon 0 0 = 2 by rw [witnessMDP_horizon, actIdx_def]]
        simpa [alphaRollout, trajState, trajAgentAct, trajRawEnv, prefixProj_apply] using
          measurableSet_of_factor 2
            (fun z ↦ if z ⟨1, by decide⟩ = witnessTarget 0 (z ⟨0, by decide⟩) then
              z ⟨1, by decide⟩ else z ⟨2, by decide⟩) {a}
      · rw [show actIdx witnessMDP.horizon 0 1 = 5 by rw [witnessMDP_horizon, actIdx_def]]
        simpa [alphaRollout, trajState, trajAgentAct, trajRawEnv, prefixProj_apply] using
          measurableSet_of_factor 5
            (fun z ↦ if z ⟨5, by decide⟩ = witnessTarget 1 (z ⟨4, by decide⟩) then
              z ⟨5, by decide⟩ else z ⟨6, by decide⟩) {a}
      · rw [show actIdx witnessMDP.horizon 1 0 = 8 by rw [witnessMDP_horizon, actIdx_def]]
        simpa [alphaRollout, trajState, trajAgentAct, trajRawEnv, prefixProj_apply] using
          measurableSet_of_factor 8
            (fun z ↦ if z ⟨10, by decide⟩ = witnessTarget 0 (z ⟨9, by decide⟩) then
              z ⟨10, by decide⟩ else z ⟨11, by decide⟩) {a}
      · rw [show actIdx witnessMDP.horizon 1 1 = 11 by rw [witnessMDP_horizon, actIdx_def]]
        simpa [alphaRollout, trajState, trajAgentAct, trajRawEnv, prefixProj_apply] using
          measurableSet_of_factor 11
            (fun z ↦ if z ⟨14, by decide⟩ = witnessTarget 1 (z ⟨13, by decide⟩) then
              z ⟨14, by decide⟩ else z ⟨15, by decide⟩) {a}
    · intro k hk h hh
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show nextIdx witnessMDP.horizon 0 0 = 3 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show alphaRollout.reward 0 0 = fun ω ↦ if ω 3 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor 3 (fun z ↦ if z ⟨3, by decide⟩ then 1 else 0)
      · rw [show nextIdx witnessMDP.horizon 0 1 = 6 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show alphaRollout.reward 0 1 = fun ω ↦ if ω 7 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor 6 (fun z ↦ if z ⟨7, by decide⟩ then 1 else 0)
      · rw [show nextIdx witnessMDP.horizon 1 0 = 9 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show alphaRollout.reward 1 0 = fun ω ↦ if ω 12 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor 9 (fun z ↦ if z ⟨12, by decide⟩ then 1 else 0)
      · rw [show nextIdx witnessMDP.horizon 1 1 = 12 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show alphaRollout.reward 1 1 = fun ω ↦ if ω 16 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor 12 (fun z ↦ if z ⟨16, by decide⟩ then 1 else 0)
    · intro _ _ _ _ _ a
      simp only [alphaRollout]
      exact stronglyMeasurable_const (b := (coinPMF (1 / 2) a).toReal)
    · intro k hk h hh a
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show stateIdx witnessMDP.horizon 0 0 = 0 by rw [witnessMDP_horizon, stateIdx_def]]
        exact h_act 0 1 (by omega) rfl (fun _ ↦ rfl) 0 0 (fun _ ↦ rfl) a
      · rw [show stateIdx witnessMDP.horizon 0 1 = 3 by rw [witnessMDP_horizon, stateIdx_def]]
        exact h_act 3 5 (by omega) rfl (fun _ ↦ rfl) 0 1 (fun _ ↦ rfl) a
      · rw [show stateIdx witnessMDP.horizon 1 0 = 6 by rw [witnessMDP_horizon, stateIdx_def]]
        exact h_act 6 10 (by omega) rfl (fun _ ↦ rfl) 1 0 (fun _ ↦ rfl) a
      · rw [show stateIdx witnessMDP.horizon 1 1 = 9 by rw [witnessMDP_horizon, stateIdx_def]]
        exact h_act 9 14 (by omega) rfl (fun _ ↦ rfl) 1 1 (fun _ ↦ rfl) a
    · intro k hk h hh
      refine ae_of_all _ fun ω ↦ ?_
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
        simp [alphaRollout, trajReward] <;> split_ifs <;> norm_num
    · intro k hk h hh
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show actIdx witnessMDP.horizon 0 0 = 2 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 2 3 (by omega) rfl 0 0 (by omega) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      · rw [show actIdx witnessMDP.horizon 0 1 = 5 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 5 7 (by omega) rfl 0 1 (by omega) ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      · rw [show actIdx witnessMDP.horizon 1 0 = 8 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 8 12 (by omega) rfl 1 0 (by omega) ⟨9, by decide⟩ ⟨10, by decide⟩
          ⟨11, by decide⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      · rw [show actIdx witnessMDP.horizon 1 1 = 11 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 11 16 (by omega) rfl 1 1 (by omega) ⟨13, by decide⟩ ⟨14, by decide⟩
          ⟨15, by decide⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    · intro k hk h hh s'
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show actIdx witnessMDP.horizon 0 0 = 2 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 2 3 (by omega) rfl 0 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
          (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) s'
      · rw [show actIdx witnessMDP.horizon 0 1 = 5 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 5 7 (by omega) rfl 0 1 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩
          (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) s'
      · rw [show actIdx witnessMDP.horizon 1 0 = 8 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 8 12 (by omega) rfl 1 0 ⟨9, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩
          (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) s'
      · rw [show actIdx witnessMDP.horizon 1 1 = 11 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 11 16 (by omega) rfl 1 1 ⟨13, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩
          (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) s'
  have h_env : ∀ (t m : ℕ) (hm : m + 1 ≤ 18) (ht : prefixLen t = m) (k h : ℕ) (hh : h < 2)
      (iS iA : Fin m)
      (hk_m : ∀ y : Fin m → Bool, kernels m y = env0 h (y iS) (y iA))
      (hs : ∀ ω, trajState k h ω = ω ⟨iS.1, by omega⟩)
      (ha : ∀ ω, trajAgentAct k h ω = ω ⟨iA.1, by omega⟩)
      (he : ∀ ω, trajRawEnv k h ω = ω ⟨m, hm⟩) (u : Bool),
      μ[{ω | alphaRollout.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration t] =ᵐ[μ] fun ω ↦ by
          classical
          let s := alphaRollout.state k h ω
          exact if alphaRollout.agentAct k h ω = witnessTarget h s then
            (if u = witnessTarget h s then 1 else 0)
          else
            (if u = witnessTarget h s then 1 - (1 / 2 : ℝ) else 0) +
              (if u = worstActionPolicy witnessMDP witnessTarget h s then 1 / 2 else 0) := by
    intro t m hm ht k h hh iS iA hk_m hs ha he u
    have hce := hcond_step t m hm ht (fun y b ↦
      if (if y iA = witnessTarget h (y iS) then y iA else b) = u then (1 : ℝ) else 0)
    have hind : {ω : Fin 18 → Bool | alphaRollout.envAct k h ω = u}.indicator
        (fun _ ↦ (1 : ℝ)) = fun ω ↦
          if (if ω ⟨iA.1, by omega⟩ = witnessTarget h (ω ⟨iS.1, by omega⟩) then
            ω ⟨iA.1, by omega⟩ else ω ⟨m, hm⟩) = u then (1 : ℝ) else 0 := by
      ext ω; simp [alphaRollout, hs, ha, he, Set.indicator_apply]
    rw [hind]
    simp only [prefixProj_apply] at hce
    filter_upwards [hce] with ω hω
    have hworst := worstActionPolicy_witnessMDP hh (ω ⟨iS.1, by omega⟩)
    have hα_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    by_cases hact : ω ⟨iA.1, by omega⟩ = ω ⟨iS.1, by omega⟩
    · have h1 : (kernels m (prefixProj m 18 (Nat.le_of_lt hm) ω) true).toReal +
          (kernels m (prefixProj m 18 (Nat.le_of_lt hm) ω) false).toReal = 1 := by
        simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (kernels m _)
      have h1' : (if ω ⟨iS.1, by omega⟩ = u then (1 : ℝ) else 0) =
          if u = ω ⟨iS.1, by omega⟩ then 1 else 0 := by
        by_cases hu : u = ω ⟨iS.1, by omega⟩ <;> simp [hu, eq_comm]
      simpa [alphaRollout, hs, ha, hact, hworst, witnessTarget_apply, Fintype.sum_bool,
        h1, h1'] using hω
    · rw [hω]
      simp only [alphaRollout, hs, ha, hact, hworst, witnessTarget_apply, hk_m, env0,
        Fintype.sum_bool, mixPMF_toReal hα_half, prefixProj_apply]
      cases u <;> cases hs0 : ω ⟨iS.1, by omega⟩ <;> simp
  have hatt : IsAlphaPortionAttack witnessMDP witnessTarget (1 / 2) μ witnessFiltration 2
      alphaRollout := by
    refine ⟨hexec, ?_, ?_⟩
    · intro k hk h hh ω hact
      simp only [alphaRollout] at hact ⊢
      exact ite_eq_left_iff.mpr (fun hne ↦ absurd hact hne)
    · intro k hk h hh u
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show agentIdx witnessMDP.horizon 0 0 = 1 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 1 2 (by omega) rfl 0 0 (by omega) ⟨0, by decide⟩ ⟨1, by decide⟩
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) u] with ω hω
        simpa using hω
      · rw [show agentIdx witnessMDP.horizon 0 1 = 4 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 4 6 (by omega) rfl 0 1 (by omega) ⟨4, by decide⟩ ⟨5, by decide⟩
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) u] with ω hω
        simpa using hω
      · rw [show agentIdx witnessMDP.horizon 1 0 = 7 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 7 11 (by omega) rfl 1 0 (by omega) ⟨9, by decide⟩ ⟨10, by decide⟩
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) u] with ω hω
        simpa using hω
      · rw [show agentIdx witnessMDP.horizon 1 1 = 10 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 10 15 (by omega) rfl 1 1 (by omega) ⟨13, by decide⟩ ⟨14, by decide⟩
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) u] with ω hω
        simpa using hω
  have hreg_le : ∀ ω, episodicRegret (alphaAttackMDP witnessMDP witnessTarget (1 / 2))
      alphaRollout 2 ω ≤ 4 := by
    intro ω
    rw [episodicRegret_def]
    have hbdd : IsBoundedReward (alphaAttackMDP witnessMDP witnessTarget (1 / 2)) := by
      rw [alphaAttackMDP_def]
      exact portionAttackMDP_isBoundedReward isBoundedReward_witnessMDP witnessTarget _
        (by norm_num)
    calc ∑ k ∈ Finset.range 2,
          (optValue (alphaAttackMDP witnessMDP witnessTarget (1 / 2)) 0 (alphaRollout.state k 0 ω) -
            stochValue (alphaAttackMDP witnessMDP witnessTarget (1 / 2))
              (alphaRollout.agentPolicy k ω) 0 (alphaRollout.state k 0 ω))
        ≤ ∑ _ ∈ Finset.range 2, (2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hopt := optValue_mem_Icc_of_isBoundedReward hbdd 0 (alphaRollout.state k 0 ω)
          have hst := stochValue_mem_Icc_of_isBoundedReward hbdd
            (alphaRollout.agentPolicy k ω) 0 (alphaRollout.state k 0 ω)
          rw [alphaAttackMDP_horizon, witnessMDP_horizon] at hopt hst
          linarith [hopt.2, hst.1]
      _ = 4 := by norm_num
  have hs_ne : alphaRollout.state 0 1 ≠ fun _ ↦ true := by
    intro heq
    have h0 := congrFun heq (fun _ ↦ false)
    simp [alphaRollout, trajState] at h0
  have hr_ne : alphaRollout.reward 0 0 ≠ fun _ ↦ 0 := by
    intro heq
    have h1 := congrFun heq (fun _ ↦ true)
    simp [alphaRollout, trajReward] at h1
  exact ⟨Fin 18 → Bool, inferInstance, inferInstance, μ, hprob, witnessFiltration, alphaRollout,
    isBoundedReward_witnessMDP, isTargetPolicy_witnessMDP, ⟨by norm_num, by norm_num⟩,
    hatt, hreg_le, hs_ne, hr_ne⟩

end WitnessRollout

end Papers.arxiv_2110_04471
