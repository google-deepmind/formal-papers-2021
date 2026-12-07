module

/- Source paper attribution (adapted work):
Source: Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram,
"Planning for Package Deliveries in Risky Environments Over Multiple Epochs",
arXiv:2110.09917 (arXiv:2110.09917v1, 2021-10-19), https://arxiv.org/abs/2110.09917.
Copyright © 2021 Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided as-is without warranties (CC BY 4.0 Section 5).
This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
No endorsement by the original authors or arXiv is implied. -/

public import Papers.arxiv_2110_09917.CompactActionMdp
public import Papers.arxiv_2110_09917.MarkovProjection

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2110_09917.CompactActionBellman
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cited External Theorem 1: Stationary Optimality for Compact-Action Total-Reward MDPs

Formalizes cited external Theorem 1 (`variants.tex` lines 213–222, Cavazos-Cadena–Feinberg–
Montes-De-Oca, *Math. Oper. Res.* 25(4), 2000) of `arXiv:2110.09917v1` in full compact-metric
state-dependent action-space generality under standard Lean axioms:

* Finite state space `S`, metric action space `A`, nonempty compact state-dependent action sets
  `avail x ⊆ A`.
* Continuous transition probabilities `a ↦ (M.trans x a y).toReal` on `avail x`.
* Extended-real upper-semicontinuous rewards `a ↦ M.reward x a ∈ [−∞, ∞)` on `avail x`.
* Continuous number of positive recurrent classes `τ ↦ numPosRecurrentClasses (τ.transMatrix M)`.
* Uniformly finite total expected positive reward `∑' t, compactStagePos M π x t < ⊤`.

Also establishes the literal `h = 1` corollary when immediate rewards at the initial state vanish,
and constructs an explicit `Fin 2 × ℝ` witness attaining `⊥` with discontinuous USC `EReal` rewards
and constant `numPosRecurrentClasses ≡ 1`.

## Main declarations

* `Papers.arxiv_2110_09917.compactAction_stationary_optimal_totalReward`: Theorem 1 (finite-state
  compact-metric total-reward stationary optimality for `compactTotalRewardFromZero`).
* `Papers.arxiv_2110_09917.compactAction_stationary_optimal_totalReward_from_one`: literal `h = 1`
  (`compactTotalReward`) corollary when immediate rewards at `x` vanish.
* `Papers.arxiv_2110_09917.exists_compactAction_usc_ereal_witness`: concrete `Fin 2 × ℝ` witness
  with discontinuous USC `EReal` reward attaining `⊥`.
-/

public section
noncomputable section

open Filter Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2110_09917

/-! ### Cesàro Mean and Subharmonic Matrix Helpers -/

section CesaroAndDomHelpers

private lemma tendsto_cesaro_mean_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, u t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  let B : ℝ := ∑ t ∈ Finset.range N, |u t - L|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (2 * B / ε + (N : ℝ) + 1)
  refine ⟨max N T₀, fun T hT ↦ ?_⟩
  have hTN : N ≤ T := (le_max_left N T₀).trans hT
  have hTT₀ : (T₀ : ℝ) ≤ T := Nat.cast_le.mpr ((le_max_right N T₀).trans hT)
  have hTpos : (0 : ℝ) < T := by
    have : (0 : ℝ) ≤ 2 * B / ε + (N : ℝ) + 1 := by positivity
    linarith
  have hdiff : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, u t - L =
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range N, (u t - L) + ∑ t ∈ Finset.Ico N T, (u t - L)) := by
    rw [Finset.sum_range_add_sum_Ico (fun t ↦ u t - L) hTN, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hTpos.ne']
  have htail : |∑ t ∈ Finset.Ico N T, (u t - L)| ≤ (T : ℝ) * (ε / 2) := calc
    |∑ t ∈ Finset.Ico N T, (u t - L)| ≤ ∑ t ∈ Finset.Ico N T, |u t - L| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.Ico N T, (ε / 2) :=
      Finset.sum_le_sum fun t ht ↦ (Real.dist_eq (u t) L ▸ hN t (Finset.mem_Ico.mp ht).1).le
    _ = ((T - N : ℕ) : ℝ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (T : ℝ) * (ε / 2) := by gcongr; exact Nat.cast_le.mpr (Nat.sub_le T N)
  have hsum_le : |∑ t ∈ Finset.range N, (u t - L) + ∑ t ∈ Finset.Ico N T, (u t - L)| ≤
      B + (T : ℝ) * (ε / 2) :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) htail)
  have hBT : B / T < ε / 2 := by
    rw [div_lt_iff₀ hTpos]
    have hmul : (2 * B / ε) * ε < (T : ℝ) * ε := mul_lt_mul_of_pos_right (by linarith) hε
    have heq : (2 * B / ε) * ε = 2 * B := by field_simp [hε.ne']
    linarith
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (1 / (T : ℝ)) * |∑ t ∈ Finset.range N, (u t - L) + ∑ t ∈ Finset.Ico N T, (u t - L)|
      ≤ (1 / (T : ℝ)) * (B + (T : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = B / T + ε / 2 := by field_simp [hTpos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma le_pow_mulVec_of_le_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {v : S → ℝ} (hv : ∀ x, v x ≤ (P *ᵥ v) x) :
    ∀ t : ℕ, ∀ x : S, v x ≤ ((P ^ t) *ᵥ v) x := by
  intro t
  induction t with
  | zero => intro x; simp
  | succ t ih =>
    intro x
    calc
      v x ≤ (P *ᵥ v) x := hv x
      _ = ∑ y : S, P x y * v y := rfl
      _ ≤ ∑ y : S, P x y * ((P ^ t) *ᵥ v) y :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (hP.1 x y)
      _ = (P *ᵥ ((P ^ t) *ᵥ v)) x := rfl
      _ = ((P ^ (t + 1)) *ᵥ v) x := by rw [pow_succ', Matrix.mulVec_mulVec]

private lemma le_cesaroLimit_mulVec_of_le_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {v : S → ℝ} (hv : ∀ x, v x ≤ (P *ᵥ v) x)
    (x : S) :
    v x ≤ (hP.cesaroLimit *ᵥ v) x := by
  have hlim := tendsto_pi_nhds.mp (hP.tendsto_cesaro_mulVec_pow v) x
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum : (T : ℝ) * v x ≤ ∑ t ∈ Finset.range T, ((P ^ t) *ᵥ v) x := by
    calc
      (T : ℝ) * v x = ∑ _t ∈ Finset.range T, v x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, ((P ^ t) *ᵥ v) x :=
        Finset.sum_le_sum fun t _ ↦ le_pow_mulVec_of_le_mulVec hP hv t x
  calc
    v x = (1 / (T : ℝ)) * ((T : ℝ) * v x) := by field_simp [hTpos.ne']
    _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ((P ^ t) *ᵥ v) x :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (P ^ t) *ᵥ v) x := by simp [Finset.sum_apply]

private lemma pow_apply_eq_zero_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {S₀ : Set S} (hClosed : ∀ x ∈ S₀, ∀ y ∉ S₀, P x y = 0) :
    ∀ t : ℕ, ∀ x ∈ S₀, ∀ y ∉ S₀, (P ^ t) x y = 0 := by
  intro t
  induction t with
  | zero =>
    intro x hx y hy
    have hxy : x ≠ y := fun heq ↦ hy (heq ▸ hx)
    simp [hxy]
  | succ t ih =>
    intro x hx y hy
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ S₀
    · rw [ih z hz y hy, mul_zero]
    · rw [hClosed x hx z hz, zero_mul]

private lemma cesaroLimit_apply_eq_zero_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {S₀ : Set S}
    (hClosed : ∀ x ∈ S₀, ∀ y ∉ S₀, P x y = 0) {x : S} (hx : x ∈ S₀) {y : S} (hy : y ∉ S₀) :
    hP.cesaroLimit x y = 0 := by
  have hlim := hP.tendsto_cesaro_pow x y
  have hzero : ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (P ^ t) x y = 0 :=
    fun T _ ↦ by
      rw [Finset.sum_eq_zero fun t _ ↦ pow_apply_eq_zero_of_closed hClosed t x hx y hy, mul_zero]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  exact (hzero T hT).symm

end CesaroAndDomHelpers

/-! ### Uniform Bounds on `optValSFin` and Blow-Up Argument -/

section UniformBoundsAndBlowUp

variable {S A : Type*} [Fintype S] [MetricSpace A]

private lemma optValSFin_lower_bound (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤) :
    ∃ L : ℝ, ∀ {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : SFin M),
      L ≤ optValSFin M hβ₀ hβ₁ x := by
  classical
  let negBound : SFin M → ℝ := fun x ↦
    ∑' t : ℕ, (compactStageNeg M (mem_SFin_iff M x.1 |>.mp x.2).choose x.1 t).toReal
  refine ⟨-∑ y : SFin M, negBound y, fun {β} hβ₀ hβ₁ x ↦ ?_⟩
  let π := (mem_SFin_iff M x.1 |>.mp x.2).choose
  have hneg : ∑' t : ℕ, compactStageNeg M π x.1 t < ⊤ :=
    (mem_SFin_iff M x.1 |>.mp x.2).choose_spec
  have hs_pos : Summable fun t : ℕ ↦ (compactStagePos M π x.1 t).toReal :=
    ENNReal.summable_toReal (hPos x.1 π).ne
  have hs_neg : Summable fun t : ℕ ↦ (compactStageNeg M π x.1 t).toReal :=
    ENNReal.summable_toReal hneg.ne
  have hs_bpos : Summable fun t : ℕ ↦ β ^ t * (compactStagePos M π x.1 t).toReal :=
    Summable.of_norm_bounded hs_pos.norm fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ₀, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ₀ hβ₁.le)
  have hs_bneg : Summable fun t : ℕ ↦ β ^ t * (compactStageNeg M π x.1 t).toReal :=
    Summable.of_norm_bounded hs_neg.norm fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ₀, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ₀ hβ₁.le)
  have hsplit : ∑' t : ℕ, β ^ t * stageRealVal M π x.1 t =
      (∑' t : ℕ, β ^ t * (compactStagePos M π x.1 t).toReal) -
        ∑' t : ℕ, β ^ t * (compactStageNeg M π x.1 t).toReal := by
    simp_rw [stageRealVal_def, mul_sub]
    exact hs_bpos.tsum_sub hs_bneg
  have hpos_nn : 0 ≤ ∑' t : ℕ, β ^ t * (compactStagePos M π x.1 t).toReal :=
    tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ₀ t) ENNReal.toReal_nonneg
  have hneg_le : ∑' t : ℕ, β ^ t * (compactStageNeg M π x.1 t).toReal ≤ negBound x :=
    hs_bneg.tsum_le_tsum
      (fun t ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ hβ₀ hβ₁.le)) hs_neg
  have hbx : negBound x ≤ ∑ y : SFin M, negBound y :=
    Finset.single_le_sum (f := negBound)
      (fun y _ ↦ tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hdisc := discounted_tsum_le_optValSFin M hPos hβ₀ hβ₁ π hneg
  linarith

private lemma exists_reward_upper_bound (M : CompactActionMDP S A) :
    ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ (x : S), ∀ a ∈ M.avail x, M.reward x a ≤ (M_r : EReal) := by
  let box : S → ℝ := fun x ↦
    let h := (M.reward_usc x).exists_isMaxOn (M.avail_nonempty x) (M.avail_compact x)
    max 0 (M.reward x h.choose).toReal
  refine ⟨∑ x : S, box x, Finset.sum_nonneg fun x _ ↦ le_max_left _ _, fun x a ha ↦ ?_⟩
  let h := (M.reward_usc x).exists_isMaxOn (M.avail_nonempty x) (M.avail_compact x)
  have hle : M.reward x a ≤ M.reward x h.choose := h.choose_spec.2 ha
  have hlt : M.reward x h.choose < ⊤ := M.reward_lt_top x h.choose h.choose_spec.1
  have hcoe : M.reward x h.choose ≤ ((box x : ℝ) : EReal) := by
    by_cases hbot : M.reward x h.choose = ⊥
    · simp [hbot]
    · rw [← EReal.coe_toReal hlt.ne hbot, EReal.coe_le_coe_iff]
      exact le_max_right _ _
  have hsum : box x ≤ ∑ y : S, box y :=
    Finset.single_le_sum (f := box) (fun y _ ↦ le_max_left _ _) (Finset.mem_univ x)
  exact hle.trans (hcoe.trans (EReal.coe_le_coe_iff.mpr hsum))

private lemma detStationary_historyPMF_mem_sfin (M : CompactActionMDP S A)
    (τ : StationaryPolicy M) (hclosed : ∀ x : SFin M, τ.1 x.1 ∈ availSFin M x) :
    ∀ (t : ℕ) (x : SFin M) (h : Fin (t + 1) → S),
      historyPMF M.trans (detStationaryAdmissiblePolicy M τ).act x.1 t h ≠ 0 →
        h (Fin.last t) ∈ SFin M := by
  intro t
  induction t with
  | zero =>
    intro x h hh
    rw [historyPMF_zero, PMF.pure_apply] at hh
    split_ifs at hh with heq
    · simp [heq, x.2]
    · exact absurd rfl hh
  | succ t ih =>
    intro x h hh
    rw [← PMF.mem_support_iff, historyPMF_succ, PMF.mem_support_bind_iff] at hh
    obtain ⟨hp, hhp, ha_mem⟩ := hh
    rw [PMF.mem_support_bind_iff] at ha_mem
    obtain ⟨a, ha, hy_mem⟩ := ha_mem
    rw [PMF.mem_support_bind_iff] at hy_mem
    obtain ⟨y, hy, hpure⟩ := hy_mem
    rw [PMF.mem_support_iff] at hhp hy
    have heq_h : h = Fin.snoc hp y := by
      simpa [PMF.mem_support_iff, PMF.pure_apply] using hpure
    have hlast_p : hp (Fin.last t) ∈ SFin M := ih x hp hhp
    have ha_eq : a = τ.1 (hp (Fin.last t)) := by
      rw [PMF.mem_support_iff, detStationaryAdmissiblePolicy_act,
        detStationaryHistoryPolicy_apply, PMF.pure_apply] at ha
      split_ifs at ha with heq
      · exact heq
      · exact absurd rfl ha
    subst ha_eq
    rw [heq_h, Fin.snoc_last]
    by_contra hnot
    exact hy (trans_eq_zero_of_availSFin (hclosed ⟨hp (Fin.last t), hlast_p⟩) hnot)

private lemma historyPMF_detStationary_sum_eq_pow [DecidableEq S] (M : CompactActionMDP S A)
    (τ : StationaryPolicy M) (x y : S) (t : ℕ) :
    ∑ h : Fin (t + 1) → S,
        (if h (Fin.last t) = y then
          (historyPMF M.trans (detStationaryAdmissiblePolicy M τ).act x t h).toReal
        else 0) =
      ((τ.transMatrix M) ^ t) x y := by
  classical
  let π := detStationaryAdmissiblePolicy M τ
  induction t generalizing y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, historyPMF_zero]
    rw [Finset.sum_eq_single (fun _ ↦ x)]
    · simp [PMF.pure_apply]
    · intro h _ hh
      simp [PMF.pure_apply, hh]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [← ih, StationaryPolicy.transMatrix_apply]
    let g : S → ℝ := fun w ↦ if w = y then 1 else 0
    have hstep_b : ∀ (p : PMF (Fin (t + 1) → S))
        (f : (Fin (t + 1) → S) → PMF (Fin (t + 2) → S)),
        ∑ h' : Fin (t + 2) → S, ((p.bind f) h').toReal * g (h' (Fin.last (t + 1))) =
          ∑ h : Fin (t + 1) → S, (p h).toReal *
            ∑ h' : Fin (t + 2) → S, (f h h').toReal * g (h' (Fin.last (t + 1))) := by
      intro p f
      have ht : ∀ h', ((p.bind f) h').toReal =
          ∑ h, (p h).toReal * (f h h').toReal := fun h' ↦ by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
          fun h _ ↦ ENNReal.mul_ne_top (p.apply_ne_top h) ((f h).apply_ne_top h')]
        exact Finset.sum_congr rfl fun h _ ↦ ENNReal.toReal_mul
      simp_rw [ht, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h' _ ↦ by ring
    have hperm : ∀ h' : Fin (t + 2) → S,
        (if h' (Fin.last (t + 1)) = y then
          (historyPMF M.trans π.act x (t + 1) h').toReal else 0) =
          (historyPMF M.trans π.act x (t + 1) h').toReal * g (h' (Fin.last (t + 1))) :=
      fun h' ↦ by dsimp [g]; split_ifs <;> simp
    have hlhs : ∑ h' : Fin (t + 2) → S,
          (if h' (Fin.last (t + 1)) = y then
            (historyPMF M.trans π.act x (t + 1) h').toReal else 0) =
        ∑ h' : Fin (t + 2) → S,
          (((historyPMF M.trans π.act x t).bind fun hp ↦
            (π.act t hp).bind fun a ↦
              (M.trans (hp (Fin.last t)) a).bind fun w ↦
                PMF.pure (Fin.snoc (α := fun _ ↦ S) hp w)) h').toReal *
            g (h' (Fin.last (t + 1))) :=
      Finset.sum_congr rfl fun h' _ ↦ by rw [hperm h', historyPMF_succ]
    rw [hlhs, hstep_b]
    have hact_sum : ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x t h).toReal *
        ∑ h' : Fin (t + 2) → S,
          (((π.act t h).bind fun a ↦
            (M.trans (h (Fin.last t)) a).bind fun w ↦
              PMF.pure (Fin.snoc (α := fun _ ↦ S) h w)) h').toReal *
            g (h' (Fin.last (t + 1))) =
        ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x t h).toReal *
          (M.trans (h (Fin.last t)) (τ.1 (h (Fin.last t))) y).toReal := by
      refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
      have hact : π.act t h = PMF.pure (τ.1 (h (Fin.last t))) := by
        dsimp [π]; rw [detStationaryAdmissiblePolicy_act, detStationaryHistoryPolicy_apply]
      simp_rw [hact, PMF.pure_bind]
      have ht2 : ∀ h' : Fin (t + 2) → S,
          (((M.trans (h (Fin.last t)) (τ.1 (h (Fin.last t)))).bind fun w ↦
            PMF.pure (Fin.snoc (α := fun _ ↦ S) h w)) h').toReal =
            ∑ w : S, (M.trans (h (Fin.last t)) (τ.1 (h (Fin.last t))) w).toReal *
              (PMF.pure (Fin.snoc (α := fun _ ↦ S) h w) h').toReal := fun h' ↦ by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun w _ ↦
          ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top w) ((PMF.pure _).apply_ne_top h')]
        exact Finset.sum_congr rfl fun w _ ↦ ENNReal.toReal_mul
      simp_rw [ht2, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single (Fin.snoc (α := fun _ ↦ S) h y)]
        · simp [PMF.pure_apply, Fin.snoc_last, g]
        · intro h' _ hh'; simp [PMF.pure_apply, hh']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro w _ hw
        rw [Finset.sum_eq_single (Fin.snoc (α := fun _ ↦ S) h w)]
        · simp [PMF.pure_apply, Fin.snoc_last, g, hw]
        · intro h' _ hh'; simp [PMF.pure_apply, hh']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hact_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single (h (Fin.last t))]
    · dsimp [π]; simp
    · intro w _ hw; simp [hw.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma stageRealVal_detStationary_eq_pow_mulVec [DecidableEq S]
    (M : CompactActionMDP S A)
    (τ : StationaryPolicy M) (hclosed : ∀ x : SFin M, τ.1 x.1 ∈ availSFin M x)
    (hrew : ∀ x : SFin M, M.reward x.1 (τ.1 x.1) ≠ ⊥)
    (r_ext : S → ℝ) (hr : ∀ x : SFin M, r_ext x.1 = (M.reward x.1 (τ.1 x.1)).toReal)
    (x : SFin M) (t : ℕ) :
    stageRealVal M (detStationaryAdmissiblePolicy M τ) x.1 t =
      (((τ.transMatrix M) ^ t) *ᵥ r_ext) x.1 := by
  classical
  let π := detStationaryAdmissiblePolicy M τ
  let P := τ.transMatrix M
  have hterm_pos : ∀ h : Fin (t + 1) → S,
      historyPMF M.trans π.act x.1 t h *
        ∑' a : A, π.act t h a * (M.reward (h (Fin.last t)) a).toENNReal =
        if h (Fin.last t) ∈ SFin M then
          historyPMF M.trans π.act x.1 t h *
            ENNReal.ofReal (max (r_ext (h (Fin.last t))) 0)
        else 0 := fun h ↦ by
    have hact_eq : ∑' a : A, π.act t h a * (M.reward (h (Fin.last t)) a).toENNReal =
        (M.reward (h (Fin.last t)) (τ.1 (h (Fin.last t)))).toENNReal := by
      rw [tsum_eq_single (τ.1 (h (Fin.last t)))]
      · simp [π]
      · intro a ha; simp [π, ha]
    rw [hact_eq]
    by_cases hh : historyPMF M.trans π.act x.1 t h = 0
    · simp [hh]
    · have hm : h (Fin.last t) ∈ SFin M := detStationary_historyPMF_mem_sfin M τ hclosed t x h hh
      simp only [hm, ↓reduceIte]
      have htop := (M.reward_lt_top (h (Fin.last t)) _ (τ.2 _)).ne
      have hbot := hrew ⟨h (Fin.last t), hm⟩
      have hr_eq :
          r_ext (h (Fin.last t)) = (M.reward (h (Fin.last t)) (τ.1 (h (Fin.last t)))).toReal :=
        hr ⟨h (Fin.last t), hm⟩
      rw [← EReal.coe_toReal htop hbot, EReal.real_coe_toENNReal, ← hr_eq]
      by_cases hnn : 0 ≤ r_ext (h (Fin.last t))
      · rw [max_eq_left hnn]
      · have hle : r_ext (h (Fin.last t)) ≤ 0 := le_of_not_ge hnn
        rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
  have hterm_neg : ∀ h : Fin (t + 1) → S,
      historyPMF M.trans π.act x.1 t h *
        ∑' a : A, π.act t h a * (-M.reward (h (Fin.last t)) a).toENNReal =
        if h (Fin.last t) ∈ SFin M then
          historyPMF M.trans π.act x.1 t h *
            ENNReal.ofReal (max (-r_ext (h (Fin.last t))) 0)
        else 0 := fun h ↦ by
    have hact_eq : ∑' a : A, π.act t h a * (-M.reward (h (Fin.last t)) a).toENNReal =
        (-M.reward (h (Fin.last t)) (τ.1 (h (Fin.last t)))).toENNReal := by
      rw [tsum_eq_single (τ.1 (h (Fin.last t)))]
      · simp [π]
      · intro a ha; simp [π, ha]
    rw [hact_eq]
    by_cases hh : historyPMF M.trans π.act x.1 t h = 0
    · simp [hh]
    · have hm : h (Fin.last t) ∈ SFin M := detStationary_historyPMF_mem_sfin M τ hclosed t x h hh
      simp only [hm, ↓reduceIte]
      have htop := (M.reward_lt_top (h (Fin.last t)) _ (τ.2 _)).ne
      have hbot := hrew ⟨h (Fin.last t), hm⟩
      have hr_eq :
          r_ext (h (Fin.last t)) = (M.reward (h (Fin.last t)) (τ.1 (h (Fin.last t)))).toReal :=
        hr ⟨h (Fin.last t), hm⟩
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg, EReal.real_coe_toENNReal, ← hr_eq]
      by_cases hnn : 0 ≤ -r_ext (h (Fin.last t))
      · rw [max_eq_left hnn]
      · have hle : -r_ext (h (Fin.last t)) ≤ 0 := le_of_not_ge hnn
        rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
  have hpos_real : (compactStagePos M π x.1 t).toReal =
      ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x.1 t h).toReal *
        if h (Fin.last t) ∈ SFin M then max (r_ext (h (Fin.last t))) 0 else 0 := by
    rw [compactStagePos_def, tsum_fintype]
    simp_rw [hterm_pos]
    rw [ENNReal.toReal_sum fun h _ ↦ by
      split_ifs
      · exact ENNReal.mul_ne_top ((historyPMF _ _ _ _).apply_ne_top h) ENNReal.ofReal_ne_top
      · simp]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    split_ifs <;> simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  have hneg_real : (compactStageNeg M π x.1 t).toReal =
      ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x.1 t h).toReal *
        if h (Fin.last t) ∈ SFin M then max (-r_ext (h (Fin.last t))) 0 else 0 := by
    rw [compactStageNeg_def, tsum_fintype]
    simp_rw [hterm_neg]
    rw [ENNReal.toReal_sum fun h _ ↦ by
      split_ifs
      · exact ENNReal.mul_ne_top ((historyPMF _ _ _ _).apply_ne_top h) ENNReal.ofReal_ne_top
      · simp]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    split_ifs <;> simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  rw [stageRealVal_def, hpos_real, hneg_real, ← Finset.sum_sub_distrib]
  have hsub_h : ∀ h : Fin (t + 1) → S,
      (historyPMF M.trans π.act x.1 t h).toReal *
          (if h (Fin.last t) ∈ SFin M then max (r_ext (h (Fin.last t))) 0 else 0) -
        (historyPMF M.trans π.act x.1 t h).toReal *
          (if h (Fin.last t) ∈ SFin M then max (-r_ext (h (Fin.last t))) 0 else 0) =
        (historyPMF M.trans π.act x.1 t h).toReal *
          if h (Fin.last t) ∈ SFin M then r_ext (h (Fin.last t)) else 0 := fun h ↦ by
    split_ifs
    · rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
    · simp
  simp_rw [hsub_h]
  have hgroup :
      ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x.1 t h).toReal *
          (if h (Fin.last t) ∈ SFin M then r_ext (h (Fin.last t)) else 0) =
        ∑ y : S,
          (∑ h : Fin (t + 1) → S,
            if h (Fin.last t) = y then (historyPMF M.trans π.act x.1 t h).toReal else 0) *
            if y ∈ SFin M then r_ext y else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single (h (Fin.last t))]
    · simp
    · intro y _ hy
      simp [eq_comm, hy]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [hgroup]
  dsimp [π]
  simp_rw [historyPMF_detStationary_sum_eq_pow]
  change ∑ y : S, (P ^ t) x.1 y * (if y ∈ SFin M then r_ext y else 0) = (P ^ t *ᵥ r_ext) x.1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ SFin M
  · simp [hy]
  · have hP_closed : ∀ u ∈ SFin M, ∀ v ∉ SFin M, P u v = 0 := fun u hu v hv ↦ by
      dsimp [P]; rw [StationaryPolicy.transMatrix_apply]
      exact (mem_availSFin_iff M _ _ |>.mp (hclosed ⟨u, hu⟩)).2 v hv
    have hp0 : (P ^ t) x.1 y = 0 := pow_apply_eq_zero_of_closed hP_closed t x.1 x.2 y hy
    simp [hy, hp0]

private lemma cesaroLimit_reward_nonpos [DecidableEq S]
    (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    (τ : StationaryPolicy M) (hclosed : ∀ x : SFin M, τ.1 x.1 ∈ availSFin M x)
    (hrew : ∀ x : SFin M, M.reward x.1 (τ.1 x.1) ≠ ⊥)
    (r_ext : S → ℝ) (hr : ∀ x : SFin M, r_ext x.1 = (M.reward x.1 (τ.1 x.1)).toReal)
    (x : SFin M) :
    ((τ.isStochasticMatrix_transMatrix M).cesaroLimit *ᵥ r_ext) x.1 ≤ 0 := by
  let π := detStationaryAdmissiblePolicy M τ
  let P := τ.transMatrix M
  let hP := τ.isStochasticMatrix_transMatrix M
  let C : ℝ := (∑' t : ℕ, compactStagePos M π x.1 t).toReal
  have hs_pos : Summable fun t : ℕ ↦ (compactStagePos M π x.1 t).toReal :=
    ENNReal.summable_toReal (hPos x.1 π).ne
  have hsum_pos : ∑' t : ℕ, (compactStagePos M π x.1 t).toReal = C := by
    rw [← ENNReal.tsum_toReal_eq fun t ↦
      (lt_of_le_of_lt (le_tsum (fun k ↦ compactStagePos M π x.1 k) t) (hPos x.1 π)).ne]
  have hL : Tendsto (fun T : ℕ ↦ ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (P ^ t) *ᵥ r_ext) x.1)
      atTop (𝓝 ((hP.cesaroLimit *ᵥ r_ext) x.1)) :=
    tendsto_pi_nhds.mp (hP.tendsto_cesaro_mulVec_pow r_ext) x.1
  have hR : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mul_const C
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have havg : ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (P ^ t) *ᵥ r_ext) x.1 =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ((P ^ t) *ᵥ r_ext) x.1 := by
    simp [Finset.sum_apply]
  rw [havg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∑ t ∈ Finset.range T, ((P ^ t) *ᵥ r_ext) x.1
      = ∑ t ∈ Finset.range T, stageRealVal M π x.1 t := by
        refine Finset.sum_congr rfl fun t _ ↦
          (stageRealVal_detStationary_eq_pow_mulVec M τ hclosed hrew r_ext hr x t).symm
    _ ≤ ∑ t ∈ Finset.range T, (compactStagePos M π x.1 t).toReal := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [stageRealVal_def]
        linarith [ENNReal.toReal_nonneg (a := compactStageNeg M π x.1 t)]
    _ ≤ ∑' t : ℕ, (compactStagePos M π x.1 t).toReal :=
        hs_pos.sum_le_tsum (Finset.range T) fun _ _ ↦ ENNReal.toReal_nonneg
    _ = C := hsum_pos

private lemma cesaroLimit_optValSFin_nonpos [DecidableEq S]
    (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : SFin M) :
    let τ := greedyStationaryPolicy M hβ₀ hβ₁
    let V_ext : S → ℝ := fun z ↦
      @dite ℝ (z ∈ SFin M) (Classical.propDecidable _)
        (fun hz ↦ optValSFin M hβ₀ hβ₁ ⟨z, hz⟩) (fun _ ↦ 0)
    ((τ.isStochasticMatrix_transMatrix M).cesaroLimit *ᵥ V_ext) x.1 ≤ 0 := by
  classical
  let τ := greedyStationaryPolicy M hβ₀ hβ₁
  let P := τ.transMatrix M
  let hP := τ.isStochasticMatrix_transMatrix M
  let V_ext : S → ℝ := fun z ↦ if hz : z ∈ SFin M then optValSFin M hβ₀ hβ₁ ⟨z, hz⟩ else 0
  let r_ext : S → ℝ := fun z ↦ if z ∈ SFin M then (M.reward z (τ.1 z)).toReal else 0
  have hclosed : ∀ z : SFin M, τ.1 z.1 ∈ availSFin M z := fun z ↦
    (greedyStationaryPolicy_spec M hβ₀ hβ₁ z).1
  have hrew : ∀ z : SFin M, M.reward z.1 (τ.1 z.1) ≠ ⊥ := fun z ↦
    (greedyStationaryPolicy_spec M hβ₀ hβ₁ z).2.1
  have hr : ∀ z : SFin M, r_ext z.1 = (M.reward z.1 (τ.1 z.1)).toReal := fun z ↦ by
    simp [r_ext, z.2]
  have hP_closed : ∀ u ∈ SFin M, ∀ v ∉ SFin M, P u v = 0 := fun u hu v hv ↦ by
    dsimp [P]; rw [StationaryPolicy.transMatrix_apply]
    exact (mem_availSFin_iff M _ _ |>.mp (hclosed ⟨u, hu⟩)).2 v hv
  have hbell : ∀ z : SFin M, V_ext z.1 = r_ext z.1 + β * (P *ᵥ V_ext) z.1 := fun z ↦ by
    have hsp := (greedyStationaryPolicy_spec M hβ₀ hβ₁ z).2.2
    simpa [P, StationaryPolicy.transMatrix_apply, V_ext, r_ext, z.2, Matrix.mulVec, dotProduct]
      using hsp
  have hces_eq : (hP.cesaroLimit *ᵥ V_ext) x.1 =
      (hP.cesaroLimit *ᵥ r_ext) x.1 + β * (hP.cesaroLimit *ᵥ V_ext) x.1 := by
    have hces_closed : ∀ y ∉ SFin M, hP.cesaroLimit x.1 y = 0 := fun y hy ↦
      cesaroLimit_apply_eq_zero_of_closed hP hP_closed x.2 hy
    have hdrop : ∀ g : S → ℝ,
        (∑ z ∈ Finset.univ.filter (· ∉ SFin M), hP.cesaroLimit x.1 z * g z) = 0 :=
      fun g ↦ Finset.sum_eq_zero fun z hz ↦ by
        rw [hces_closed z (Finset.mem_filter.mp hz).2, zero_mul]
    calc
      (hP.cesaroLimit *ᵥ V_ext) x.1
        = ∑ z ∈ Finset.univ.filter (· ∈ SFin M), hP.cesaroLimit x.1 z * V_ext z := by
          rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (· ∈ SFin M) (fun z ↦ hP.cesaroLimit x.1 z * V_ext z), hdrop, add_zero]
      _ = ∑ z ∈ Finset.univ.filter (· ∈ SFin M),
            hP.cesaroLimit x.1 z * (r_ext z + β * (P *ᵥ V_ext) z) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [hbell ⟨z, (Finset.mem_filter.mp hz).2⟩]
      _ = ∑ z : S, hP.cesaroLimit x.1 z * (r_ext z + β * (P *ᵥ V_ext) z) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ SFin M)
            (fun z ↦ hP.cesaroLimit x.1 z * (r_ext z + β * (P *ᵥ V_ext) z)), hdrop, add_zero]
      _ = ∑ z : S,
            (hP.cesaroLimit x.1 z * r_ext z + β * (hP.cesaroLimit x.1 z * (P *ᵥ V_ext) z)) :=
          Finset.sum_congr rfl fun z _ ↦ by ring
      _ = (hP.cesaroLimit *ᵥ r_ext) x.1 + β * (hP.cesaroLimit *ᵥ (P *ᵥ V_ext)) x.1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ = (hP.cesaroLimit *ᵥ r_ext) x.1 + β * (hP.cesaroLimit *ᵥ V_ext) x.1 := by
          rw [Matrix.mulVec_mulVec, hP.cesaroLimit_mul]
  have hcr := cesaroLimit_reward_nonpos M hPos τ hclosed hrew r_ext hr x
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  nlinarith

private lemma exists_bdd_above_optValSFin_seq [DecidableEq S] (M : CompactActionMDP S A)
    (hNum : Continuous (fun τ : StationaryPolicy M ↦ numPosRecurrentClasses (τ.transMatrix M)))
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤) :
    ∃ U : ℝ, ∀ j : ℕ, ∀ x : SFin M,
      let β : ℝ := 1 - 1 / ((j : ℝ) + 2)
      have hβ₀ : 0 ≤ β := by
        have hk : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
        linarith [div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)]
      have hβ₁ : β < 1 := by
        have : 0 < 1 / ((j : ℝ) + 2) := by positivity
        linarith
      optValSFin M hβ₀ hβ₁ x ≤ U := by
  classical
  by_cases hne : Nonempty (SFin M)
  · have := hne
    let β : ℕ → ℝ := fun j ↦ 1 - 1 / ((j : ℝ) + 2)
    have hβ₀ : ∀ j : ℕ, 0 ≤ β j := fun j ↦ by
      dsimp [β]
      have hk : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
      linarith [div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)]
    have hβ₁ : ∀ j : ℕ, β j < 1 := fun j ↦ by
      dsimp [β]
      have : 0 < 1 / ((j : ℝ) + 2) := by positivity
      linarith
    have hβ_tend : Tendsto β atTop (𝓝 1) := by
      have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa only [β, sub_zero] using tendsto_const_nhds.sub hinv
    let maxV : ℕ → ℝ := fun j ↦
      Finset.univ.sup' Finset.univ_nonempty (optValSFin M (hβ₀ j) (hβ₁ j))
    by_contra hno
    push Not at hno
    have hstep_ex : ∀ (m : ℕ) (K : ℝ), ∃ j : ℕ, m ≤ j ∧ K < maxV j := fun m K ↦ by
      let U : ℝ := max K (∑ i ∈ Finset.range m, |maxV i|)
      obtain ⟨j, x, hjx⟩ := hno U
      rw [not_le] at hjx
      have hmax_gt : U < maxV j := lt_of_lt_of_le hjx
        (Finset.le_sup' (f := optValSFin M (hβ₀ j) (hβ₁ j)) (Finset.mem_univ x))
      refine ⟨j, ?_, lt_of_le_of_lt (le_max_left K _) hmax_gt⟩
      by_contra hjm
      rw [not_le] at hjm
      have hle : maxV j ≤ ∑ i ∈ Finset.range m, |maxV i| :=
        (le_abs_self _).trans
          (Finset.single_le_sum (f := fun i ↦ |maxV i|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hjm))
      linarith [le_max_right K (∑ i ∈ Finset.range m, |maxV i|)]
    let ψ : ℕ → ℕ := Nat.rec
      (hstep_ex 0 1).choose
      fun k prev ↦ (hstep_ex (prev + 1) ((k : ℝ) + 2)).choose
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      (hstep_ex (ψ k + 1) ((k : ℝ) + 2)).choose_spec.1
    have hψ_gt : ∀ k : ℕ, (k : ℝ) + 1 < maxV (ψ k) := fun k ↦ by
      cases k with
      | zero => simpa [ψ] using (hstep_ex 0 1).choose_spec.2
      | succ k =>
        simpa [ψ, Nat.cast_add, add_assoc, one_add_one_eq_two] using
          (hstep_ex (ψ k + 1) ((k : ℝ) + 2)).choose_spec.2
    obtain ⟨L, hL⟩ := optValSFin_lower_bound M hPos
    let xSeq : ℕ → SFin M := fun k ↦
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (optValSFin M (hβ₀ (ψ k)) (hβ₁ (ψ k)))).choose
    have hxSeq : ∀ k : ℕ, optValSFin M (hβ₀ (ψ k)) (hβ₁ (ψ k)) (xSeq k) = maxV (ψ k) := fun k ↦
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (optValSFin M (hβ₀ (ψ k)) (hβ₁ (ψ k)))).choose_spec.2.symm
    obtain ⟨x₀, hx₀_inf⟩ := Finite.exists_infinite_fiber xSeq
    have hx₀_freq : ∃ᶠ k in atTop, xSeq k = x₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hx₀_inf)
    obtain ⟨φ₁, hφ₁_strict, hx₀_eq⟩ := extraction_of_frequently_atTop hx₀_freq
    let τSeq : ℕ → StationaryPolicy M := fun k ↦
      greedyStationaryPolicy M (hβ₀ (ψ (φ₁ k))) (hβ₁ (ψ (φ₁ k)))
    obtain ⟨τ_lim, hτ_lim_mem, φ₂, hφ₂_strict, hτ_tend⟩ :=
      (isCompact_univ_pi fun x ↦ M.avail_compact x).tendsto_subseq
        (x := fun k ↦ (τSeq k).1) fun k x _ ↦ (τSeq k).2 x
    let τstar : StationaryPolicy M := ⟨τ_lim, fun x ↦ hτ_lim_mem x (Set.mem_univ x)⟩
    have hτstar_tend : Tendsto (fun m ↦ τSeq (φ₂ m)) atTop (𝓝 τstar) :=
      tendsto_subtype_rng.mpr hτ_tend
    let vSeq : ℕ → (SFin M → ℝ) := fun m x ↦
      optValSFin M (hβ₀ (ψ (φ₁ (φ₂ m)))) (hβ₁ (ψ (φ₁ (φ₂ m)))) x / maxV (ψ (φ₁ (φ₂ m)))
    have hvSeq_mem : ∀ m : ℕ, vSeq m ∈ Set.univ.pi fun _ : SFin M ↦ Set.Icc (min L 0) 1 := by
      intro m x _
      have hmax_ge1 : 1 ≤ maxV (ψ (φ₁ (φ₂ m))) := by
        have hk := hψ_gt (φ₁ (φ₂ m))
        have h0 : (0 : ℝ) ≤ (φ₁ (φ₂ m) : ℝ) := Nat.cast_nonneg _
        linarith
      have hmax_pos : 0 < maxV (ψ (φ₁ (φ₂ m))) := by linarith
      have hVx_le : optValSFin M (hβ₀ (ψ (φ₁ (φ₂ m)))) (hβ₁ (ψ (φ₁ (φ₂ m)))) x ≤
          maxV (ψ (φ₁ (φ₂ m))) :=
        Finset.le_sup' (f := optValSFin M (hβ₀ (ψ (φ₁ (φ₂ m)))) (hβ₁ (ψ (φ₁ (φ₂ m)))))
          (Finset.mem_univ x)
      have hVx_ge : L ≤ optValSFin M (hβ₀ (ψ (φ₁ (φ₂ m)))) (hβ₁ (ψ (φ₁ (φ₂ m)))) x :=
        hL (hβ₀ (ψ (φ₁ (φ₂ m)))) (hβ₁ (ψ (φ₁ (φ₂ m)))) x
      constructor
      · have hmin_le : min L 0 ≤ L / maxV (ψ (φ₁ (φ₂ m))) := by
          by_cases hL0 : 0 ≤ L
          · exact (min_le_right L 0).trans (div_nonneg hL0 hmax_pos.le)
          · push Not at hL0
            have : L ≤ L / maxV (ψ (φ₁ (φ₂ m))) := by
              rw [le_div_iff₀ hmax_pos]; nlinarith
            exact (min_le_left L 0).trans this
        exact hmin_le.trans (div_le_div_of_nonneg_right hVx_ge hmax_pos.le)
      · exact (div_le_one hmax_pos).mpr hVx_le
    obtain ⟨v_lim, _, φ₃, hφ₃_strict, hv_tend⟩ :=
      (isCompact_univ_pi fun _ : SFin M ↦ isCompact_Icc (a := min L 0) (b := 1)).tendsto_subseq
        hvSeq_mem
    let φ : ℕ → ℕ := fun n ↦ ψ (φ₁ (φ₂ (φ₃ n)))
    have hφ_strict : StrictMono φ :=
      hψ_strict.comp (hφ₁_strict.comp (hφ₂_strict.comp hφ₃_strict))
    have hφ_tend_top : Tendsto (fun n ↦ maxV (φ n)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt b
      refine ⟨N, fun n hn ↦ ?_⟩
      have hidx : N ≤ φ₁ (φ₂ (φ₃ n)) :=
        hn.trans ((hφ₁_strict.comp (hφ₂_strict.comp hφ₃_strict)).id_le n)
      have h1 := hψ_gt (φ₁ (φ₂ (φ₃ n)))
      have h2 : (N : ℝ) ≤ (φ₁ (φ₂ (φ₃ n)) : ℝ) := Nat.cast_le.mpr hidx
      linarith
    have hmax_pos : ∀ n : ℕ, 0 < maxV (φ n) := fun n ↦ by
      have hk := hψ_gt (φ₁ (φ₂ (φ₃ n)))
      have h0 : (0 : ℝ) ≤ (φ₁ (φ₂ (φ₃ n)) : ℝ) := Nat.cast_nonneg _
      linarith
    let τₙ : ℕ → StationaryPolicy M := fun n ↦ greedyStationaryPolicy M (hβ₀ (φ n)) (hβ₁ (φ n))
    have hτₙ_tend : Tendsto τₙ atTop (𝓝 τstar) := hτstar_tend.comp hφ₃_strict.tendsto_atTop
    let Pₙ : ℕ → Matrix S S ℝ := fun n ↦ (τₙ n).transMatrix M
    have hPₙ_stoch : ∀ n, IsStochasticMatrix (Pₙ n) := fun n ↦
      (τₙ n).isStochasticMatrix_transMatrix M
    let Pstar : Matrix S S ℝ := τstar.transMatrix M
    have hPstar_stoch : IsStochasticMatrix Pstar := τstar.isStochasticMatrix_transMatrix M
    have hPₙ_tend : Tendsto Pₙ atTop (𝓝 Pstar) :=
      ((StationaryPolicy.continuous_transMatrix M).tendsto τstar).comp hτₙ_tend
    have hNₙ_tend : Tendsto (fun n ↦ numPosRecurrentClasses (Pₙ n)) atTop
        (𝓝 (numPosRecurrentClasses Pstar)) :=
      (hNum.tendsto τstar).comp hτₙ_tend
    have hCes_tend :
        Tendsto (fun n ↦ (hPₙ_stoch n).cesaroLimit) atTop (𝓝 hPstar_stoch.cesaroLimit) :=
      tendsto_cesaroLimit_of_tendsto_numPosRecurrentClasses hPₙ_stoch hPstar_stoch hPₙ_tend hNₙ_tend
    have hτstar_closed : ∀ x : SFin M, τstar.1 x.1 ∈ availSFin M x := fun x ↦ by
      have hmem : ∀ n : ℕ, (τₙ n).1 x.1 ∈ availSFin M x := fun n ↦
        (greedyStationaryPolicy_spec M (hβ₀ (φ n)) (hβ₁ (φ n)) x).1
      have htx : Tendsto (fun n ↦ (τₙ n).1 x.1) atTop (𝓝 (τstar.1 x.1)) :=
        (continuous_apply x.1).comp continuous_subtype_val |>.tendsto τstar |>.comp hτₙ_tend
      exact (isCompact_availSFin M x).isClosed.mem_of_tendsto htx (Eventually.of_forall hmem)
    have hPstar_closed : ∀ x ∈ SFin M, ∀ y ∉ SFin M, Pstar x y = 0 := fun x hx y hy ↦ by
      dsimp [Pstar]; rw [StationaryPolicy.transMatrix_apply]
      exact (mem_availSFin_iff M _ _ |>.mp (hτstar_closed ⟨x, hx⟩)).2 y hy
    have hv_nonneg : ∀ x : SFin M, 0 ≤ v_lim x := fun x ↦ by
      have hL_tend : Tendsto (fun n ↦ L / maxV (φ n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hφ_tend_top
      have hvx_tend : Tendsto (fun n ↦ vSeq (φ₃ n) x) atTop (𝓝 (v_lim x)) :=
        (continuous_apply x).tendsto v_lim |>.comp hv_tend
      exact le_of_tendsto_of_tendsto hL_tend hvx_tend (Eventually.of_forall fun n ↦
        div_le_div_of_nonneg_right (hL _ _ x) (hmax_pos n).le)
    have hv_x0 : v_lim x₀ = 1 := by
      have hvx_tend : Tendsto (fun n ↦ vSeq (φ₃ n) x₀) atTop (𝓝 (v_lim x₀)) :=
        (continuous_apply x₀).tendsto v_lim |>.comp hv_tend
      have hconst : ∀ n : ℕ, vSeq (φ₃ n) x₀ = 1 := fun n ↦ by
        dsimp [vSeq, φ]
        rw [← hx₀_eq (φ₂ (φ₃ n)), hxSeq, div_self (hmax_pos n).ne']
      exact tendsto_nhds_unique hvx_tend
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hconst n).symm))
    let v_ext : S → ℝ := fun z ↦ if hz : z ∈ SFin M then v_lim ⟨z, hz⟩ else 0
    have hv_ext_nonneg : ∀ z : S, 0 ≤ v_ext z := fun z ↦ by
      dsimp [v_ext]
      split_ifs with hz
      · exact hv_nonneg ⟨z, hz⟩
      · exact le_rfl
    obtain ⟨M_r, _, hM_r⟩ := exists_reward_upper_bound M
    have hv_subharm : ∀ z : S, v_ext z ≤ (Pstar *ᵥ v_ext) z := fun z ↦ by
      by_cases hz : z ∈ SFin M
      · let xz : SFin M := ⟨z, hz⟩
        have hL_tend : Tendsto (fun n ↦ vSeq (φ₃ n) xz) atTop (𝓝 (v_ext z)) := by
          have h := (continuous_apply xz).tendsto v_lim |>.comp hv_tend
          exact h.trans_eq (by simp [v_ext, hz, xz])
        have hβφ_tend : Tendsto (fun n ↦ β (φ n)) atTop (𝓝 1) :=
          hβ_tend.comp hφ_strict.tendsto_atTop
        have hMr_tend : Tendsto (fun n ↦ M_r / maxV (φ n)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hφ_tend_top
        let vₙ_loc : ℕ → S → ℝ := fun n y ↦
          if hy : y ∈ SFin M then vSeq (φ₃ n) ⟨y, hy⟩ else 0
        have hv_loc_tend : ∀ y : S, Tendsto (fun n ↦ vₙ_loc n y) atTop (𝓝 (v_ext y)) := fun y ↦ by
          by_cases hy : y ∈ SFin M
          · let xy : SFin M := ⟨y, hy⟩
            have h : Tendsto (fun n ↦ vₙ_loc n y) atTop (𝓝 (v_lim xy)) := by
              have h0 := (continuous_apply xy).tendsto v_lim |>.comp hv_tend
              exact h0.congr fun n ↦ by simp [vₙ_loc, hy, xy]
            exact h.trans_eq (by simp [v_ext, hy, xy])
          · simp [vₙ_loc, v_ext, hy]
        have hsum_tend : Tendsto (fun n ↦ M_r / maxV (φ n) +
            β (φ n) * ∑ y : S, Pₙ n z y * vₙ_loc n y) atTop
            (𝓝 (0 + 1 * ∑ y : S, Pstar z y * v_ext y)) := by
          refine hMr_tend.add (hβφ_tend.mul (tendsto_finsetSum _ fun y _ ↦ ?_))
          exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hPₙ_tend) z)) y).mul (hv_loc_tend y)
        have hR_eq : 0 + 1 * ∑ y : S, Pstar z y * v_ext y = (Pstar *ᵥ v_ext) z := by
          simp [Matrix.mulVec, dotProduct]
        rw [hR_eq] at hsum_tend
        refine le_of_tendsto_of_tendsto hL_tend hsum_tend (Eventually.of_forall fun n ↦ ?_)
        have hsp := greedyStationaryPolicy_spec M (hβ₀ (φ n)) (hβ₁ (φ n)) xz
        have hrew_le : (M.reward z ((τₙ n).1 z)).toReal ≤ M_r := by
          have hm : M.reward z ((τₙ n).1 z) ≤ (M_r : EReal) := hM_r z _ ((τₙ n).2 z)
          rwa [← EReal.coe_toReal (M.reward_lt_top z _ ((τₙ n).2 z)).ne hsp.2.1,
            EReal.coe_le_coe_iff] at hm
        have hbell_le : optValSFin M (hβ₀ (φ n)) (hβ₁ (φ n)) xz ≤
            M_r + β (φ n) * ∑ y : S,
              Pₙ n z y * if hy : y ∈ SFin M then optValSFin M (hβ₀ (φ n)) (hβ₁ (φ n)) ⟨y, hy⟩
                else 0 := by
          have hbe := hsp.2.2
          simp_rw [Pₙ, τₙ, StationaryPolicy.transMatrix_apply]
          linarith
        have hdiv := div_le_div_of_nonneg_right hbell_le (hmax_pos n).le
        have hdiv_eq : (M_r + β (φ n) * ∑ y : S, Pₙ n z y *
            if hy : y ∈ SFin M then optValSFin M (hβ₀ (φ n)) (hβ₁ (φ n)) ⟨y, hy⟩ else 0) /
              maxV (φ n) = M_r / maxV (φ n) + β (φ n) * ∑ y : S, Pₙ n z y * vₙ_loc n y := by
          simp only [vₙ_loc, vSeq, φ, add_div, mul_div_assoc, Finset.sum_div]
          congr 2
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
        exact hdiv.trans_eq hdiv_eq
      · have hve : v_ext z = 0 := by simp [v_ext, hz]
        rw [hve, Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hPstar_stoch.1 z y) (hv_ext_nonneg y)
    have hge_one : 1 ≤ (hPstar_stoch.cesaroLimit *ᵥ v_ext) x₀.1 := by
      have hx0_eq : v_ext x₀.1 = 1 := by simp [v_ext, x₀.2, hv_x0]
      simpa only [hx0_eq] using le_cesaroLimit_mulVec_of_le_mulVec hPstar_stoch hv_subharm x₀.1
    let vₙ_ext : ℕ → S → ℝ := fun n z ↦
      if hz : z ∈ SFin M then
        optValSFin M (hβ₀ (φ n)) (hβ₁ (φ n)) ⟨z, hz⟩ / maxV (φ n)
      else 0
    have hces_tend : Tendsto (fun n ↦ ((hPₙ_stoch n).cesaroLimit *ᵥ vₙ_ext n) x₀.1)
        atTop (𝓝 ((hPstar_stoch.cesaroLimit *ᵥ v_ext) x₀.1)) := by
      simp_rw [Matrix.mulVec, dotProduct]
      refine tendsto_finsetSum _ fun y _ ↦ ?_
      have hQ_y : Tendsto (fun n ↦ (hPₙ_stoch n).cesaroLimit x₀.1 y) atTop
          (𝓝 (hPstar_stoch.cesaroLimit x₀.1 y)) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hCes_tend) x₀.1)) y
      have hv_y : Tendsto (fun n ↦ vₙ_ext n y) atTop (𝓝 (v_ext y)) := by
        by_cases hy : y ∈ SFin M
        · let xy : SFin M := ⟨y, hy⟩
          have h : Tendsto (fun n ↦ vₙ_ext n y) atTop (𝓝 (v_lim xy)) := by
            have h0 := (continuous_apply xy).tendsto v_lim |>.comp hv_tend
            exact h0.congr fun n ↦ by simp [vₙ_ext, vSeq, φ, hy, xy]
          exact h.trans_eq (by simp [v_ext, hy, xy])
        · simp [vₙ_ext, v_ext, hy]
      exact hQ_y.mul hv_y
    have hces_le0 : ∀ n : ℕ, ((hPₙ_stoch n).cesaroLimit *ᵥ vₙ_ext n) x₀.1 ≤ 0 := fun n ↦ by
      let Vₙ_ext : S → ℝ := fun z ↦
        if hz : z ∈ SFin M then optValSFin M (hβ₀ (φ n)) (hβ₁ (φ n)) ⟨z, hz⟩ else 0
      have hle := cesaroLimit_optValSFin_nonpos M hPos (hβ₀ (φ n)) (hβ₁ (φ n)) x₀
      have hmul : ((hPₙ_stoch n).cesaroLimit *ᵥ vₙ_ext n) x₀.1 =
          ((hPₙ_stoch n).cesaroLimit *ᵥ Vₙ_ext) x₀.1 / maxV (φ n) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp [vₙ_ext, Vₙ_ext]
        split_ifs <;> ring
      rw [hmul]
      exact div_nonpos_of_nonpos_of_nonneg hle (hmax_pos n).le
    have hle_zero : (hPstar_stoch.cesaroLimit *ᵥ v_ext) x₀.1 ≤ 0 :=
      le_of_tendsto hces_tend (Eventually.of_forall hces_le0)
    linarith
  · refine ⟨0, fun _ x ↦ False.elim (hne ⟨x⟩)⟩

end UniformBoundsAndBlowUp

/-! ### Main Theorem (`Theorem 1`), Literal `h = 1` Corollary, and USC Witness -/

section MainTheorem

variable {S A : Type*} [Fintype S] [DecidableEq S] [MetricSpace A]

/-- **Cited External Theorem 1 (`variants.tex` lines 213–222,
Cavazos-Cadena–Feinberg–Montes-De-Oca 2000)**: for a finite-state MDP with metric action space `A`,
nonempty compact state-dependent action sets `M.avail x ⊆ A`, continuous transition probabilities,
upper-semicontinuous extended-real rewards `M.reward x a ∈ [−∞, ∞)`, continuous number of positive
recurrent classes `N^τ`, and finite total expected positive reward `∑' t, compactStagePos M π x t
< ⊤` for every initial state and admissible policy, there exists a deterministic stationary policy
`τ : StationaryPolicy M` maximizing `compactTotalRewardFromZero` simultaneously over all initial
states and all history-dependent randomized admissible policies. -/
theorem compactAction_stationary_optimal_totalReward
    (M : CompactActionMDP S A)
    (hNum : Continuous (fun τ : StationaryPolicy M ↦ numPosRecurrentClasses (τ.transMatrix M)))
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤) :
    ∃ τ : StationaryPolicy M, ∀ (x : S) (π : AdmissiblePolicy M),
      compactTotalRewardFromZero M π x ≤
        compactTotalRewardFromZero M (detStationaryAdmissiblePolicy M τ) x := by
  classical
  let β : ℕ → ℝ := fun j ↦ 1 - 1 / ((j : ℝ) + 2)
  have hβ₀ : ∀ j : ℕ, 0 ≤ β j := fun j ↦ by
    dsimp [β]
    have hk : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
    linarith [div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)]
  have hβ₁ : ∀ j : ℕ, β j < 1 := fun j ↦ by
    dsimp [β]
    have : 0 < 1 / ((j : ℝ) + 2) := by positivity
    linarith
  have hβ_tend : Tendsto β atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [β, sub_zero] using tendsto_const_nhds.sub hinv
  obtain ⟨L, hL⟩ := optValSFin_lower_bound M hPos
  obtain ⟨U, hU⟩ := exists_bdd_above_optValSFin_seq M hNum hPos
  let VSeq : ℕ → (SFin M → ℝ) := fun j ↦ optValSFin M (hβ₀ j) (hβ₁ j)
  let τSeq : ℕ → StationaryPolicy M := fun j ↦ greedyStationaryPolicy M (hβ₀ j) (hβ₁ j)
  have hV_mem : ∀ j : ℕ, VSeq j ∈ Set.univ.pi fun _ : SFin M ↦ Set.Icc (min L U) U := fun j x _ ↦
    ⟨(min_le_left L U).trans (hL (hβ₀ j) (hβ₁ j) x), hU j x⟩
  obtain ⟨Vstar, _, φ₁, hφ₁_strict, hV_tend⟩ :=
    (isCompact_univ_pi fun _ : SFin M ↦ isCompact_Icc (a := min L U) (b := U)).tendsto_subseq
      hV_mem
  obtain ⟨τ_lim, hτ_lim_mem, φ₂, hφ₂_strict, hτ_tend⟩ :=
    (isCompact_univ_pi fun x ↦ M.avail_compact x).tendsto_subseq
      (x := fun k ↦ (τSeq (φ₁ k)).1) fun k x _ ↦ (τSeq (φ₁ k)).2 x
  let τstar : StationaryPolicy M := ⟨τ_lim, fun x ↦ hτ_lim_mem x (Set.mem_univ x)⟩
  let φ : ℕ → ℕ := fun m ↦ φ₁ (φ₂ m)
  have hφ_strict : StrictMono φ := hφ₁_strict.comp hφ₂_strict
  have hτₙ_tend : Tendsto (fun m ↦ τSeq (φ m)) atTop (𝓝 τstar) :=
    tendsto_subtype_rng.mpr hτ_tend
  have hVₙ_tend : Tendsto (fun m ↦ VSeq (φ m)) atTop (𝓝 Vstar) :=
    hV_tend.comp hφ₂_strict.tendsto_atTop
  have hτstar_closed : ∀ x : SFin M, τstar.1 x.1 ∈ availSFin M x := fun x ↦ by
    have hmem : ∀ m : ℕ, (τSeq (φ m)).1 x.1 ∈ availSFin M x := fun m ↦
      (greedyStationaryPolicy_spec M (hβ₀ (φ m)) (hβ₁ (φ m)) x).1
    have htx : Tendsto (fun m ↦ (τSeq (φ m)).1 x.1) atTop (𝓝 (τstar.1 x.1)) :=
      (continuous_apply x.1).comp continuous_subtype_val |>.tendsto τstar |>.comp hτₙ_tend
    exact (isCompact_availSFin M x).isClosed.mem_of_tendsto htx (Eventually.of_forall hmem)
  let Pₙ : ℕ → Matrix S S ℝ := fun m ↦ (τSeq (φ m)).transMatrix M
  have hPₙ_stoch : ∀ m, IsStochasticMatrix (Pₙ m) := fun m ↦
    (τSeq (φ m)).isStochasticMatrix_transMatrix M
  let Pstar : Matrix S S ℝ := τstar.transMatrix M
  have hPstar_stoch : IsStochasticMatrix Pstar := τstar.isStochasticMatrix_transMatrix M
  have hPₙ_tend : Tendsto Pₙ atTop (𝓝 Pstar) :=
    ((StationaryPolicy.continuous_transMatrix M).tendsto τstar).comp hτₙ_tend
  have hNₙ_tend : Tendsto (fun m ↦ numPosRecurrentClasses (Pₙ m)) atTop
      (𝓝 (numPosRecurrentClasses Pstar)) :=
    (hNum.tendsto τstar).comp hτₙ_tend
  have hCes_tend :
      Tendsto (fun m ↦ (hPₙ_stoch m).cesaroLimit) atTop (𝓝 hPstar_stoch.cesaroLimit) :=
    tendsto_cesaroLimit_of_tendsto_numPosRecurrentClasses hPₙ_stoch hPstar_stoch hPₙ_tend hNₙ_tend
  have hPstar_closed : ∀ x ∈ SFin M, ∀ y ∉ SFin M, Pstar x y = 0 := fun x hx y hy ↦ by
    dsimp [Pstar]; rw [StationaryPolicy.transMatrix_apply]
    exact (mem_availSFin_iff M _ _ |>.mp (hτstar_closed ⟨x, hx⟩)).2 y hy
  let Vstar_ext : S → ℝ := fun z ↦ if hz : z ∈ SFin M then Vstar ⟨z, hz⟩ else 0
  let Vₙ_loc : ℕ → S → ℝ := fun m y ↦ if hy : y ∈ SFin M then VSeq (φ m) ⟨y, hy⟩ else 0
  have hbell_star : ∀ x : SFin M,
      (Vstar x : EReal) ≤ M.reward x.1 (τstar.1 x.1) +
        (((Pstar *ᵥ Vstar_ext) x.1 : ℝ) : EReal) := by
    intro x
    set b : ℝ := (Pstar *ᵥ Vstar_ext) x.1
    by_contra hlt
    rw [not_le] at hlt
    have hlt_sub : M.reward x.1 (τstar.1 x.1) < ((Vstar x - b : ℝ) : EReal) := by
      have htop : M.reward x.1 (τstar.1 x.1) ≠ ⊤ := (M.reward_lt_top x.1 _ (τstar.2 x.1)).ne
      by_cases hbot : M.reward x.1 (τstar.1 x.1) = ⊥
      · rw [hbot]; exact EReal.bot_lt_coe _
      · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
        linarith
    let c : ℝ :=
      if M.reward x.1 (τstar.1 x.1) = ⊥ then Vstar x - b - 1
      else ((M.reward x.1 (τstar.1 x.1)).toReal + (Vstar x - b)) / 2
    have hmc : M.reward x.1 (τstar.1 x.1) < (c : EReal) := by
      dsimp [c]
      split_ifs with hbot
      · rw [hbot]; exact EReal.bot_lt_coe _
      · have htop : M.reward x.1 (τstar.1 x.1) ≠ ⊤ := (M.reward_lt_top x.1 _ (τstar.2 x.1)).ne
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt_sub ⊢
        simp only [EReal.toReal_coe] at hlt_sub ⊢
        linarith
    have hcb : c < Vstar x - b := by
      dsimp [c]
      split_ifs with hbot
      · linarith
      · have htop : M.reward x.1 (τstar.1 x.1) ≠ ⊤ := (M.reward_lt_top x.1 _ (τstar.2 x.1)).ne
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt_sub
        linarith
    let δ : ℝ := (Vstar x - b) - c
    have hδ : 0 < δ := sub_pos.mpr hcb
    have hax_tend : Tendsto (fun m ↦ (τSeq (φ m)).1 x.1) atTop (𝓝[M.avail x.1] (τstar.1 x.1)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_apply x.1).comp continuous_subtype_val |>.tendsto τstar |>.comp hτₙ_tend,
          Eventually.of_forall fun m ↦ (τSeq (φ m)).2 x.1⟩
    have hev_r : ∀ᶠ m in atTop, M.reward x.1 ((τSeq (φ m)).1 x.1) < (c : EReal) :=
      hax_tend.eventually ((M.reward_usc x.1 (τstar.1 x.1) (τstar.2 x.1)) (c : EReal) hmc)
    have hev_V : ∀ᶠ m in atTop, Vstar x - δ / 3 < VSeq (φ m) x :=
      ((continuous_apply x).tendsto Vstar |>.comp hVₙ_tend).eventually (lt_mem_nhds (by linarith))
    have hV_loc_tend : ∀ y : S, Tendsto (fun m ↦ Vₙ_loc m y) atTop (𝓝 (Vstar_ext y)) := fun y ↦ by
      by_cases hy : y ∈ SFin M
      · let xy : SFin M := ⟨y, hy⟩
        have h : Tendsto (fun m ↦ Vₙ_loc m y) atTop (𝓝 (Vstar xy)) := by
          have h0 := (continuous_apply xy).tendsto Vstar |>.comp hVₙ_tend
          exact h0.congr fun m ↦ by simp [Vₙ_loc, hy, xy]
        exact h.trans_eq (by simp [Vstar_ext, hy, xy])
      · simp [Vₙ_loc, Vstar_ext, hy]
    have htail_tend : Tendsto
        (fun m ↦ β (φ m) * ∑ y : S, Pₙ m x.1 y * Vₙ_loc m y) atTop (𝓝 b) := by
      have hb_eq : (1 : ℝ) * ∑ y : S, Pstar x.1 y * Vstar_ext y = b := by
        simp [b, Matrix.mulVec, dotProduct]
      rw [← hb_eq]
      exact (hβ_tend.comp hφ_strict.tendsto_atTop).mul (tendsto_finsetSum _ fun y _ ↦
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hPₙ_tend) x.1)) y).mul (hV_loc_tend y))
    have hev_tail : ∀ᶠ m in atTop,
        β (φ m) * ∑ y : S, Pₙ m x.1 y * Vₙ_loc m y < b + δ / 3 :=
      htail_tend.eventually (gt_mem_nhds (by linarith))
    obtain ⟨m, hm_r, hm_V, hm_tail⟩ := (hev_r.and (hev_V.and hev_tail)).exists
    have hsp := greedyStationaryPolicy_spec M (hβ₀ (φ m)) (hβ₁ (φ m)) x
    have hm_eq : (VSeq (φ m) x : EReal) = M.reward x.1 ((τSeq (φ m)).1 x.1) +
        ((β (φ m) * ∑ y : S, Pₙ m x.1 y * Vₙ_loc m y : ℝ) : EReal) := by
      dsimp [VSeq, τSeq, Pₙ, Vₙ_loc]
      simp_rw [StationaryPolicy.transMatrix_apply]
      rw [hsp.2.2, EReal.coe_add, EReal.coe_toReal (M.reward_lt_top x.1 _
        ((τSeq (φ m)).2 x.1)).ne hsp.2.1]
      rfl
    have hm_lt : (VSeq (φ m) x : EReal) < ((c + (b + δ / 3) : ℝ) : EReal) := by
      rw [hm_eq, EReal.coe_add]
      exact EReal.add_lt_add hm_r (EReal.coe_lt_coe_iff.mpr hm_tail)
    rw [EReal.coe_lt_coe_iff] at hm_lt
    dsimp [δ] at hm_lt hm_V
    linarith
  have hrew_star : ∀ x : SFin M, M.reward x.1 (τstar.1 x.1) ≠ ⊥ := fun x hbot ↦ by
    have hb := hbell_star x
    simp only [hbot, EReal.bot_add] at hb
    exact (EReal.bot_lt_coe (Vstar x)).not_ge hb
  let πstar : AdmissiblePolicy M := detStationaryAdmissiblePolicy M τstar
  let rstar_ext : S → ℝ := fun z ↦ if z ∈ SFin M then (M.reward z (τstar.1 z)).toReal else 0
  have hrstar : ∀ x : SFin M, rstar_ext x.1 = (M.reward x.1 (τstar.1 x.1)).toReal := fun x ↦ by
    simp [rstar_ext, x.2]
  have hV_ineq : ∀ x : SFin M, Vstar_ext x.1 ≤ rstar_ext x.1 + (Pstar *ᵥ Vstar_ext) x.1 := by
    intro x
    have hb := hbell_star x
    rw [← EReal.coe_toReal (M.reward_lt_top x.1 _ (τstar.2 x.1)).ne (hrew_star x),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
    simpa [Vstar_ext, rstar_ext, x.2] using hb
  have hV_iter : ∀ T : ℕ, ∀ x : SFin M,
      Vstar_ext x.1 ≤
        ∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1 +
          ((Pstar ^ T) *ᵥ Vstar_ext) x.1 := by
    intro T
    induction T with
    | zero => intro x; simp
    | succ T ih =>
      intro x
      have hstep : (Pstar *ᵥ Vstar_ext) x.1 ≤
          ∑ t ∈ Finset.range T, ((Pstar ^ (t + 1)) *ᵥ rstar_ext) x.1 +
            ((Pstar ^ (T + 1)) *ᵥ Vstar_ext) x.1 := by
        have hdrop : ∀ g : S → ℝ, (∑ z ∈ Finset.univ.filter (· ∉ SFin M), Pstar x.1 z * g z) = 0 :=
          fun g ↦ Finset.sum_eq_zero fun z hz ↦ by
            rw [hPstar_closed x.1 x.2 z (Finset.mem_filter.mp hz).2, zero_mul]
        calc
          (Pstar *ᵥ Vstar_ext) x.1
            = ∑ z ∈ Finset.univ.filter (· ∈ SFin M), Pstar x.1 z * Vstar_ext z := by
                rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (· ∈ SFin M) (fun z ↦ Pstar x.1 z * Vstar_ext z), hdrop, add_zero]
          _ ≤ ∑ z ∈ Finset.univ.filter (· ∈ SFin M), Pstar x.1 z *
                (∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) z +
                  ((Pstar ^ T) *ᵥ Vstar_ext) z) := Finset.sum_le_sum fun z hz ↦
                mul_le_mul_of_nonneg_left
                  (ih ⟨z, (Finset.mem_filter.mp hz).2⟩) (hPstar_stoch.1 x.1 z)
          _ = ∑ z : S, Pstar x.1 z * (∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) z +
                ((Pstar ^ T) *ᵥ Vstar_ext) z) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ SFin M)
                  (fun z ↦ Pstar x.1 z * _), hdrop, add_zero]
          _ = ∑ t ∈ Finset.range T, ((Pstar ^ (t + 1)) *ᵥ rstar_ext) x.1 +
                ((Pstar ^ (T + 1)) *ᵥ Vstar_ext) x.1 := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ ↦ ?_
                  change (Pstar *ᵥ ((Pstar ^ t) *ᵥ rstar_ext)) x.1 = _
                  rw [Matrix.mulVec_mulVec, ← pow_succ']
                · change (Pstar *ᵥ ((Pstar ^ T) *ᵥ Vstar_ext)) x.1 = _
                  rw [Matrix.mulVec_mulVec, ← pow_succ']
      calc
        Vstar_ext x.1 ≤ rstar_ext x.1 + (Pstar *ᵥ Vstar_ext) x.1 := hV_ineq x
        _ ≤ ((Pstar ^ 0) *ᵥ rstar_ext) x.1 +
              (∑ t ∈ Finset.range T, ((Pstar ^ (t + 1)) *ᵥ rstar_ext) x.1 +
                ((Pstar ^ (T + 1)) *ᵥ Vstar_ext) x.1) := by
              have h0 : rstar_ext x.1 = ((Pstar ^ 0) *ᵥ rstar_ext) x.1 := by simp
              linarith
        _ = ∑ t ∈ Finset.range (T + 1), ((Pstar ^ t) *ᵥ rstar_ext) x.1 +
              ((Pstar ^ (T + 1)) *ᵥ Vstar_ext) x.1 := by rw [Finset.sum_range_succ']; ring
  have hneg_star : ∀ x : SFin M, ∑' t : ℕ, compactStageNeg M πstar x.1 t < ⊤ := fun x ↦ by
    let M_V : ℝ := ∑ y : SFin M, |Vstar_ext y.1|
    have hPV_le : ∀ T : ℕ, ((Pstar ^ T) *ᵥ Vstar_ext) x.1 ≤ M_V := fun T ↦ by
      have h0 : ∑ y ∈ Finset.univ.filter (· ∉ SFin M), (Pstar ^ T) x.1 y * Vstar_ext y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [pow_apply_eq_zero_of_closed hPstar_closed T x.1 x.2 y
            (Finset.mem_filter.mp hy).2, zero_mul]
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (· ∈ SFin M) (fun y ↦ (Pstar ^ T) x.1 y * Vstar_ext y), h0, add_zero]
      calc
        ∑ y ∈ Finset.univ.filter (· ∈ SFin M), (Pstar ^ T) x.1 y * Vstar_ext y
          ≤ ∑ y ∈ Finset.univ.filter (· ∈ SFin M), (Pstar ^ T) x.1 y * M_V :=
            Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (Finset.single_le_sum (f := fun y : SFin M ↦ |Vstar_ext y.1|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨y, (Finset.mem_filter.mp hy).2⟩)))
              ((hPstar_stoch.pow T).1 x.1 y)
        _ ≤ (∑ y : S, (Pstar ^ T) x.1 y) * M_V := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun y _ _ ↦ (hPstar_stoch.pow T).1 x.1 y)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = M_V := by rw [(hPstar_stoch.pow T).2 x.1, one_mul]
    have hpos_summ : Summable fun t : ℕ ↦ (compactStagePos M πstar x.1 t).toReal :=
      ENNReal.summable_toReal (hPos x.1 πstar).ne
    have hneg_range : ∀ T : ℕ, ∑ t ∈ Finset.range T, (compactStageNeg M πstar x.1 t).toReal ≤
        (∑' t : ℕ, (compactStagePos M πstar x.1 t).toReal) + M_V - Vstar x := fun T ↦ by
      have h1 := hV_iter T x
      have h2 := hPV_le T
      have h3 : ∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1 =
          ∑ t ∈ Finset.range T, (compactStagePos M πstar x.1 t).toReal -
            ∑ t ∈ Finset.range T, (compactStageNeg M πstar x.1 t).toReal := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← stageRealVal_detStationary_eq_pow_mulVec M τstar hτstar_closed hrew_star
          rstar_ext hrstar x t, stageRealVal_def]
      have h4 := hpos_summ.sum_le_tsum (Finset.range T) fun _ _ ↦ ENNReal.toReal_nonneg
      have hVx : Vstar_ext x.1 = Vstar x := by simp [Vstar_ext, x.2]
      linarith
    have hs_neg := summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) hneg_range
    have hneg_fin : ∀ t : ℕ, compactStageNeg M πstar x.1 t ≠ ⊤ := fun t ↦ by
      rw [compactStageNeg_def, tsum_fintype]
      refine ENNReal.sum_ne_top.mpr fun h _ ↦ ?_
      by_cases hh : historyPMF M.trans πstar.act x.1 t h = 0
      · simp [hh]
      · have hm := detStationary_historyPMF_mem_sfin M τstar hτstar_closed t x h hh
        have hact : ∑' a : A, πstar.act t h a * (-M.reward (h (Fin.last t)) a).toENNReal =
            (-M.reward (h (Fin.last t)) (τstar.1 (h (Fin.last t)))).toENNReal := by
          rw [tsum_eq_single (τstar.1 (h (Fin.last t)))]
          · simp [πstar]
          · intro a ha; simp [πstar, ha]
        rw [hact]
        refine ENNReal.mul_ne_top ((historyPMF _ _ _ _).apply_ne_top h) ?_
        rw [EReal.toENNReal_ne_top_iff]; simpa using hrew_star ⟨h (Fin.last t), hm⟩
    have htsum_eq : ∑' t : ℕ, compactStageNeg M πstar x.1 t =
        ENNReal.ofReal (∑' t : ℕ, (compactStageNeg M πstar x.1 t).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hs_neg]
      exact tsum_congr fun t ↦ (ENNReal.ofReal_toReal (hneg_fin t)).symm
    rw [htsum_eq]; exact ENNReal.ofReal_lt_top
  have hstar_ge : ∀ x : SFin M,
      (Vstar x : EReal) ≤ compactTotalRewardFromZero M πstar x.1 := fun x ↦ by
    rw [compactTotalRewardFromZero_eq_tsum_stageRealVal M hPos πstar (hneg_star x),
      EReal.coe_le_coe_iff]
    let L_val : ℝ := ∑' t : ℕ, stageRealVal M πstar x.1 t
    have hu_lim : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1)
        atTop (𝓝 L_val) := by
      have heq : (fun T : ℕ ↦ ∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1) =
          fun T : ℕ ↦ ∑ t ∈ Finset.range T, stageRealVal M πstar x.1 t := by
        ext T
        exact Finset.sum_congr rfl fun t _ ↦
          (stageRealVal_detStationary_eq_pow_mulVec M τstar hτstar_closed hrew_star
            rstar_ext hrstar x t).symm
      rw [heq]
      exact (summable_stageRealVal M hPos πstar (hneg_star x)).hasSum.tendsto_sum_nat
    have hsum_tend := (tendsto_cesaro_mean_of_tendsto hu_lim).add
      (tendsto_pi_nhds.mp (hPstar_stoch.tendsto_cesaro_mulVec_pow Vstar_ext) x.1)
    have hV_le_ces : Vstar x ≤ L_val + (hPstar_stoch.cesaroLimit *ᵥ Vstar_ext) x.1 := by
      refine ge_of_tendsto hsum_tend ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have havg : (1 / (N : ℝ)) * ∑ T ∈ Finset.range N,
            (∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1) +
          ((1 / (N : ℝ)) • ∑ T ∈ Finset.range N, (Pstar ^ T) *ᵥ Vstar_ext) x.1 =
          (1 / (N : ℝ)) * ∑ T ∈ Finset.range N,
            (∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1 +
              ((Pstar ^ T) *ᵥ Vstar_ext) x.1) := by
        have h2 : ((1 / (N : ℝ)) • ∑ T ∈ Finset.range N, (Pstar ^ T) *ᵥ Vstar_ext) x.1 =
            (1 / (N : ℝ)) * ∑ T ∈ Finset.range N, ((Pstar ^ T) *ᵥ Vstar_ext) x.1 := by
          simp [Finset.sum_apply]
        rw [h2, ← mul_add, ← Finset.sum_add_distrib]
      rw [havg]
      have hsum_ge : (N : ℝ) * Vstar x ≤ ∑ T ∈ Finset.range N,
          (∑ t ∈ Finset.range T, ((Pstar ^ t) *ᵥ rstar_ext) x.1 +
            ((Pstar ^ T) *ᵥ Vstar_ext) x.1) := by
        calc
          (N : ℝ) * Vstar x = ∑ _T ∈ Finset.range N, Vstar x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun T _ ↦ by simpa [Vstar_ext, x.2] using hV_iter T x
      calc
        Vstar x = (1 / (N : ℝ)) * ((N : ℝ) * Vstar x) := by field_simp [hNpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hces_le0 : (hPstar_stoch.cesaroLimit *ᵥ Vstar_ext) x.1 ≤ 0 := by
      let Vₙ_ext : ℕ → S → ℝ := fun m z ↦
        if hz : z ∈ SFin M then VSeq (φ m) ⟨z, hz⟩ else 0
      have hces_tend : Tendsto (fun m ↦ ((hPₙ_stoch m).cesaroLimit *ᵥ Vₙ_ext m) x.1)
          atTop (𝓝 ((hPstar_stoch.cesaroLimit *ᵥ Vstar_ext) x.1)) := by
        simp_rw [Matrix.mulVec, dotProduct]
        refine tendsto_finsetSum _ fun y _ ↦ ?_
        have hQ_y : Tendsto (fun m ↦ (hPₙ_stoch m).cesaroLimit x.1 y) atTop
            (𝓝 (hPstar_stoch.cesaroLimit x.1 y)) :=
          (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hCes_tend) x.1)) y
        have hV_y : Tendsto (fun m ↦ Vₙ_ext m y) atTop (𝓝 (Vstar_ext y)) := by
          by_cases hy : y ∈ SFin M
          · let xy : SFin M := ⟨y, hy⟩
            have h : Tendsto (fun m ↦ Vₙ_ext m y) atTop (𝓝 (Vstar xy)) :=
              ((continuous_apply xy).tendsto Vstar |>.comp hVₙ_tend).congr
                fun m ↦ by simp [Vₙ_ext, hy, xy]
            exact h.trans_eq (by simp [Vstar_ext, hy, xy])
          · simp [Vₙ_ext, Vstar_ext, hy]
        exact hQ_y.mul hV_y
      exact le_of_tendsto hces_tend (Eventually.of_forall fun m ↦
        cesaroLimit_optValSFin_nonpos M hPos (hβ₀ (φ m)) (hβ₁ (φ m)) x)
    linarith
  refine ⟨τstar, fun x π ↦ ?_⟩
  by_cases hx : x ∈ SFin M
  · by_cases hneg : ∑' t : ℕ, compactStageNeg M π x t < ⊤
    · let xs : SFin M := ⟨x, hx⟩
      have horig := summable_stageRealVal M hPos π hneg
      have hdisc_lim : Tendsto
          (fun m : ℕ ↦ ∑' t : ℕ, (β (φ m)) ^ t * stageRealVal M π x t)
          atTop (𝓝 (∑' t : ℕ, stageRealVal M π x t)) := by
        refine tendsto_tsum_of_dominated_convergence
          (bound := fun t : ℕ ↦ ‖stageRealVal M π x t‖) horig.norm ?_ ?_
        · intro t
          have hpow : Tendsto (fun m : ℕ ↦ (β (φ m)) ^ t * stageRealVal M π x t) atTop
              (𝓝 (1 ^ t * stageRealVal M π x t)) :=
            ((hβ_tend.comp hφ_strict.tendsto_atTop).pow t).mul tendsto_const_nhds
          simpa using hpow
        · refine Eventually.of_forall fun m t ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hβ₀ (φ m)), Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hβ₀ (φ m)) (hβ₁ (φ m)).le)
      have hV_lim : Tendsto (fun m : ℕ ↦ VSeq (φ m) xs) atTop (𝓝 (Vstar xs)) :=
        (continuous_apply xs).tendsto Vstar |>.comp hVₙ_tend
      have hle_Vstar : ∑' t : ℕ, stageRealVal M π x t ≤ Vstar xs :=
        le_of_tendsto_of_tendsto hdisc_lim hV_lim (Eventually.of_forall fun m ↦
          discounted_tsum_le_optValSFin M hPos (hβ₀ (φ m)) (hβ₁ (φ m)) π (x := xs) hneg)
      rw [compactTotalRewardFromZero_eq_tsum_stageRealVal M hPos π hneg]
      exact (EReal.coe_le_coe_iff.mpr hle_Vstar).trans (hstar_ge xs)
    · have hneg_top : ∑' t : ℕ, compactStageNeg M π x t = ⊤ := by
        by_contra hne
        exact hneg (lt_top_iff_ne_top.mpr hne)
      rw [compactTotalRewardFromZero_def, hneg_top, EReal.coe_ennreal_top]
      have hne : ((∑' t : ℕ, compactStagePos M π x t : ℝ≥0∞) : EReal) ≠ ⊤ := by
        simpa using (hPos x π).ne
      rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  · rw [compactTotalRewardFromZero_eq_bot_of_not_mem_SFin M hPos hx π]
    exact bot_le

/-- Literal Eq. (20) (`h = 1`) corollary of `compactAction_stationary_optimal_totalReward` for any
initial state `x` at which every admissible immediate reward vanishes (`M.reward x a = 0`). -/
theorem compactAction_stationary_optimal_totalReward_from_one
    (M : CompactActionMDP S A)
    (hNum : Continuous (fun τ : StationaryPolicy M ↦ numPosRecurrentClasses (τ.transMatrix M)))
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤) :
    ∃ τ : StationaryPolicy M, ∀ (x : S), (∀ a ∈ M.avail x, M.reward x a = 0) →
      ∀ π : AdmissiblePolicy M,
        compactTotalReward M π x ≤
          compactTotalReward M (detStationaryAdmissiblePolicy M τ) x := by
  obtain ⟨τ, hτ⟩ := compactAction_stationary_optimal_totalReward M hNum hPos
  refine ⟨τ, fun x hx0 π ↦ ?_⟩
  rw [compactTotalReward_eq_compactTotalRewardFromZero_of_reward_zero M π x hx0,
    compactTotalReward_eq_compactTotalRewardFromZero_of_reward_zero M
      (detStationaryAdmissiblePolicy M τ) x hx0]
  exact hτ x π

/-! ### Non-Vacuity Witness with Discontinuous USC `EReal` Reward Attaining `⊥` -/

private def witAvail : Fin 2 → Set ℝ
  | 0 => Set.Icc 0 1
  | 1 => Set.Icc 2 3

private def witTrans : Fin 2 → ℝ → PMF (Fin 2) := fun _ _ ↦ PMF.pure 1

private def witReward : Fin 2 → ℝ → EReal
  | 0, a => if a = 0 then (1 : ℝ) else if a ≤ (1 / 2 : ℝ) then (0 : ℝ) else ⊥
  | 1, _ => (0 : ℝ)

private lemma witReward_zero_usc : UpperSemicontinuous (witReward 0) := by
  intro a y hay
  by_cases ha0 : a = 0
  · subst ha0
    simp only [witReward, ↓reduceIte] at hay
    refine Eventually.of_forall fun z ↦ lt_of_le_of_lt ?_ hay
    dsimp [witReward]; split_ifs
    · exact le_rfl
    · exact EReal.coe_le_coe_iff.mpr zero_le_one
    · exact bot_le
  · by_cases ha_half : a ≤ (1 / 2 : ℝ)
    · simp only [witReward, ha0, ↓reduceIte, ha_half] at hay
      refine Eventually.mono (isOpen_compl_singleton.mem_nhds ha0) fun z hz ↦ ?_
      refine lt_of_le_of_lt ?_ hay
      have hz0 : z ≠ 0 := hz
      dsimp [witReward]; simp only [hz0, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact bot_le
    · simp only [witReward, ha0, ↓reduceIte, ha_half] at hay
      refine Eventually.mono (isOpen_Ioi.mem_nhds (lt_of_not_ge ha_half)) fun z hz ↦ ?_
      dsimp [witReward]
      split_ifs with h0 hle
      · exact absurd h0 (by linarith)
      · exact absurd hle (not_le.mpr hz)
      · exact hay

private def witMDP : CompactActionMDP (Fin 2) ℝ where
  avail := witAvail
  avail_nonempty x := by
    fin_cases x; exacts [⟨0, by norm_num [witAvail]⟩, ⟨2, by norm_num [witAvail]⟩]
  avail_compact x := by fin_cases x <;> simp [witAvail, isCompact_Icc]
  trans := witTrans
  trans_continuous x y := by simp only [witTrans]; exact continuousOn_const
  reward := witReward
  reward_lt_top x a _ := by
    fin_cases x
    · dsimp [witReward]; split_ifs <;> first | exact EReal.coe_lt_top _ | exact bot_lt_top
    · exact EReal.coe_lt_top _
  reward_usc x := by
    fin_cases x
    · exact witReward_zero_usc.upperSemicontinuousOn _
    · exact continuousOn_const.upperSemicontinuousOn

private lemma witMDP_stagePos_one (k : ℕ) (π : AdmissiblePolicy witMDP) :
    compactStagePos witMDP π 1 k = 0 := by
  induction k generalizing π with
  | zero =>
    rw [compactStagePos_zero]
    exact tsum_eq_zero_iff.mpr fun a ↦ by simp [witMDP, witReward]
  | succ m ih =>
    rw [compactStagePos_succ]
    refine tsum_eq_zero_iff.mpr fun b ↦ mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun z ↦ ?_)
    by_cases hz : z = 1
    · subst hz; rw [ih, mul_zero]
    · simp [witMDP, witTrans, PMF.pure_apply, hz]

private lemma witMDP_stageNeg_one (k : ℕ) (π : AdmissiblePolicy witMDP) :
    compactStageNeg witMDP π 1 k = 0 := by
  induction k generalizing π with
  | zero =>
    rw [compactStageNeg_zero]
    exact tsum_eq_zero_iff.mpr fun a ↦ by simp [witMDP, witReward]
  | succ m ih =>
    rw [compactStageNeg_succ]
    refine tsum_eq_zero_iff.mpr fun b ↦ mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun z ↦ ?_)
    by_cases hz : z = 1
    · subst hz; rw [ih, mul_zero]
    · simp [witMDP, witTrans, PMF.pure_apply, hz]

private lemma witMDP_stagePos_succ (π : AdmissiblePolicy witMDP) (x : Fin 2) (k : ℕ) :
    compactStagePos witMDP π x (k + 1) = 0 := by
  rw [compactStagePos_succ]
  refine tsum_eq_zero_iff.mpr fun a₀ ↦ mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun x₁ ↦ ?_)
  by_cases hx₁ : x₁ = 1
  · subst hx₁; rw [witMDP_stagePos_one, mul_zero]
  · simp [witMDP, witTrans, PMF.pure_apply, hx₁]

private lemma witMDP_stageNeg_succ (π : AdmissiblePolicy witMDP) (x : Fin 2) (k : ℕ) :
    compactStageNeg witMDP π x (k + 1) = 0 := by
  rw [compactStageNeg_succ]
  refine tsum_eq_zero_iff.mpr fun a₀ ↦ mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun x₁ ↦ ?_)
  by_cases hx₁ : x₁ = 1
  · subst hx₁; rw [witMDP_stageNeg_one, mul_zero]
  · simp [witMDP, witTrans, PMF.pure_apply, hx₁]

/-- Non-vacuity witness for `compactAction_stationary_optimal_totalReward`: on `Fin 2 × ℝ` with
distinct state-dependent compact action intervals `[0, 1]` and `[2, 3]`, discontinuous
upper-semicontinuous `EReal` reward attaining `⊥` at `(0, 1)`, and constant `numPosRecurrentClasses
≡ 1`, the stationary policy returned by `compactAction_stationary_optimal_totalReward` attains
exact optimal total reward `(1 : EReal)` from state `0`, strictly above `⊥`. -/
theorem exists_compactAction_usc_ereal_witness :
    ∃ (M : CompactActionMDP (Fin 2) ℝ),
      M.avail 0 ≠ M.avail 1 ∧
      M.reward 0 1 = ⊥ ∧
      ¬ ContinuousOn (M.reward 0) (M.avail 0) ∧
      Continuous (fun τ : StationaryPolicy M ↦ numPosRecurrentClasses (τ.transMatrix M)) ∧
      (∀ (x : Fin 2) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤) ∧
      ∃ τ : StationaryPolicy M,
        (∀ (x : Fin 2) (π : AdmissiblePolicy M),
          compactTotalRewardFromZero M π x ≤
            compactTotalRewardFromZero M (detStationaryAdmissiblePolicy M τ) x) ∧
        compactTotalRewardFromZero M (detStationaryAdmissiblePolicy M τ) 0 = (1 : ℝ) := by
  have hdisj : witMDP.avail 0 ≠ witMDP.avail 1 := by
    intro heq
    have h0 : (0 : ℝ) ∈ witMDP.avail 0 := by simp [witMDP, witAvail]
    rw [heq] at h0
    simp [witMDP, witAvail] at h0
    norm_num at h0
  have hbot : witMDP.reward 0 1 = ⊥ := by
    simp [witMDP, witReward]; norm_num
  have hnot_cont : ¬ ContinuousOn (witMDP.reward 0) (witMDP.avail 0) := by
    intro hcont
    have hc0 : ContinuousWithinAt (witMDP.reward 0) (Set.Icc 0 1) 0 :=
      hcont 0 (by simp [witMDP, witAvail])
    have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝[Set.Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ⟨by positivity, ?_⟩⟩
      · exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
      · exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hlim := hc0.tendsto.comp hseq
    have hconst : ∀ n : ℕ, witMDP.reward 0 (1 / ((n : ℝ) + 3)) = (0 : ℝ) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      have hle : 1 / ((n : ℝ) + 3) ≤ (1 / 2 : ℝ) := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      change witReward 0 (1 / ((n : ℝ) + 3)) = (0 : ℝ)
      dsimp [witReward]
      split_ifs with h0
      · exact absurd h0 hpos.ne'
      · rfl
    have h01 := tendsto_nhds_unique (hlim.congr fun n ↦ hconst n) tendsto_const_nhds
    simp [witMDP, witReward] at h01
  have hNum :
      Continuous (fun τ : StationaryPolicy witMDP ↦
        numPosRecurrentClasses (τ.transMatrix witMDP)) := by
    have hconst : (fun τ : StationaryPolicy witMDP ↦
        numPosRecurrentClasses (τ.transMatrix witMDP)) =
        fun _ ↦ numPosRecurrentClasses (Matrix.of fun (_ j : Fin 2) ↦ if j = 1 then 1 else 0) := by
      ext τ; congr 1; ext x j
      rw [StationaryPolicy.transMatrix_apply]
      dsimp [witMDP, witTrans]
      simp [apply_ite ENNReal.toReal]
    rw [hconst]
    exact continuous_const
  have hPos : ∀ (x : Fin 2) (π : AdmissiblePolicy witMDP),
      ∑' t : ℕ, compactStagePos witMDP π x t < ⊤ := fun x π ↦ by
    have hpos0 : compactStagePos witMDP π x 0 ≤ 1 := by
      rw [compactStagePos_zero]
      have hterm : ∀ a : ℝ, π.act 0 (fun _ ↦ x) a * (witMDP.reward x a).toENNReal ≤
          π.act 0 (fun _ ↦ x) a := fun a ↦ by
        change π.act 0 (fun _ ↦ x) a * (witReward x a).toENNReal ≤ π.act 0 (fun _ ↦ x) a
        fin_cases x
        · dsimp [witReward]; split_ifs
          · rw [← EReal.coe_one, EReal.real_coe_toENNReal, ENNReal.ofReal_one, mul_one]
          · simp
          · simp
        · simp [witReward]
      calc
        ∑' a : ℝ, π.act 0 (fun _ ↦ x) a * (witMDP.reward x a).toENNReal
          ≤ ∑' a : ℝ, π.act 0 (fun _ ↦ x) a := tsum_le_tsum hterm
        _ = 1 := (π.act 0 (fun _ ↦ x)).tsum_coe
    rw [tsum_eq_single 0 (fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht; exact witMDP_stagePos_succ π x k)]
    exact lt_of_le_of_lt hpos0 ENNReal.one_lt_top
  obtain ⟨τ, hτ⟩ := compactAction_stationary_optimal_totalReward witMDP hNum hPos
  have hval_opt : compactTotalRewardFromZero witMDP (detStationaryAdmissiblePolicy witMDP τ) 0 =
      (1 : ℝ) := by
    let τ0 : StationaryPolicy witMDP :=
      ⟨fun x ↦ if x = 0 then 0 else 2, fun x ↦ by fin_cases x <;> norm_num [witMDP, witAvail]⟩
    have hτ0 : compactTotalRewardFromZero witMDP (detStationaryAdmissiblePolicy witMDP τ0) 0 =
        (1 : ℝ) := by
      let π0 := detStationaryAdmissiblePolicy witMDP τ0
      have hpos0 : compactStagePos witMDP π0 0 0 = 1 := by
        rw [compactStagePos_zero, tsum_eq_single (0 : ℝ)]
        · simp only [π0, detStationaryAdmissiblePolicy_act, detStationaryHistoryPolicy_apply,
            τ0, ↓reduceIte, PMF.pure_apply, one_mul]
          change (witReward 0 0).toENNReal = 1
          dsimp [witReward]
          simp only [↓reduceIte, ← EReal.coe_one, EReal.real_coe_toENNReal, ENNReal.ofReal_one]
        · intro a ha; simp [π0, τ0, ha]
      have hneg0 : compactStageNeg witMDP π0 0 0 = 0 := by
        rw [compactStageNeg_zero, tsum_eq_single (0 : ℝ)]
        · simp [π0, τ0, witMDP, witReward]
        · intro a ha; simp [π0, τ0, ha]
      rw [compactTotalRewardFromZero_def,
        tsum_eq_single 0 (fun t ht ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht; exact witMDP_stagePos_succ π0 0 k),
        tsum_eq_single 0 (fun t ht ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht; exact witMDP_stageNeg_succ π0 0 k),
        hpos0, hneg0]
      simp
    have hge := hτ 0 (detStationaryAdmissiblePolicy witMDP τ0)
    rw [hτ0] at hge
    have hle : compactTotalRewardFromZero witMDP (detStationaryAdmissiblePolicy witMDP τ) 0 ≤
        (1 : ℝ) := by
      have hpos_le :
          ∑' t : ℕ, compactStagePos witMDP (detStationaryAdmissiblePolicy witMDP τ) 0 t ≤ 1 := by
        rw [tsum_eq_single 0 (fun t ht ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
          exact witMDP_stagePos_succ (detStationaryAdmissiblePolicy witMDP τ) 0 k),
          compactStagePos_zero, tsum_eq_single (τ.1 0)]
        · simp only [detStationaryAdmissiblePolicy_act, detStationaryHistoryPolicy_apply,
            PMF.pure_apply, ↓reduceIte, one_mul]
          change (witReward 0 (τ.1 0)).toENNReal ≤ 1
          dsimp [witReward]; split_ifs
          · rw [← EReal.coe_one, EReal.real_coe_toENNReal, ENNReal.ofReal_one]
          · simp
          · simp
        · intro a ha; simp [ha]
      rw [compactTotalRewardFromZero_def]
      simpa using EReal.sub_le_sub
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos_le) (EReal.coe_ennreal_nonneg _)
    exact le_antisymm hle hge
  exact ⟨witMDP, hdisj, hbot, hnot_cont, hNum, hPos, τ, hτ, hval_opt⟩

end MainTheorem

end Papers.arxiv_2110_09917
end
end
