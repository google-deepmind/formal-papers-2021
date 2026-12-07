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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Bellman Operator on Finite-Negative-Reward States (`CompactActionMDP`)

Constructs the finite-negative-reward invariant subspace `SFin M`, proves compactness and
nonemptiness of the restricted action sets `availSFin M x`, defines the discounted Bellman
optimality operator `bellmanObj` and its Banach fixed point `optValSFin M hβ₀ hβ₁` together with
a greedy stationary selector `greedyStationaryPolicy M hβ₀ hβ₁`, and proves that every admissible
policy's discounted expected real return is bounded above by `optValSFin`.

## Main declarations

* `Papers.arxiv_2110_09917.SFin`, `Papers.arxiv_2110_09917.availSFin`: invariant finite
  negative-reward state subset and closed-support compact action sets.
* `Papers.arxiv_2110_09917.optValSFin`, `Papers.arxiv_2110_09917.greedyStationaryPolicy`:
  discounted optimal value function and greedy stationary policy on `SFin M`.
* `Papers.arxiv_2110_09917.stageRealVal`,
  `Papers.arxiv_2110_09917.discounted_tsum_le_optValSFin`: real stage expected reward and
  finite-horizon / infinite-horizon discounted upper bound across admissible policies.
-/

public section
noncomputable section

open Filter Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2110_09917

/-! ### Finite Negative-Reward Subspace `SFin` -/

section SFinDecomposition

variable {S A : Type*} [Fintype S] [MetricSpace A]

/-- States admitting at least one admissible policy with finite total negative expected reward. -/
def SFin (M : CompactActionMDP S A) : Set S :=
  { x : S | ∃ π : AdmissiblePolicy M, ∑' t : ℕ, compactStageNeg M π x t < ⊤ }

/-- Membership characterization for `SFin M`. -/
lemma mem_SFin_iff (M : CompactActionMDP S A) (x : S) :
    x ∈ SFin M ↔ ∃ π : AdmissiblePolicy M, ∑' t : ℕ, compactStageNeg M π x t < ⊤ := by rfl

/-- Any state outside `SFin M` yields `compactTotalRewardFromZero = ⊥` under every admissible
policy whenever positive expected rewards are finite. -/
lemma compactTotalRewardFromZero_eq_bot_of_not_mem_SFin (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    {x : S} (hx : x ∉ SFin M) (π : AdmissiblePolicy M) :
    compactTotalRewardFromZero M π x = ⊥ := by
  have hneg_top : ∑' t : ℕ, compactStageNeg M π x t = ⊤ := by
    by_contra hne
    exact hx ⟨π, lt_top_iff_ne_top.mpr hne⟩
  rw [compactTotalRewardFromZero_def, hneg_top, EReal.coe_ennreal_top]
  have hne : ((∑' t : ℕ, compactStagePos M π x t : ℝ≥0∞) : EReal) ≠ ⊤ := by
    simpa using (hPos x π).ne
  rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]

/-- Actions at `x ∈ SFin M` keeping transition support inside `SFin M`. -/
def availSFin (M : CompactActionMDP S A) (x : SFin M) : Set A :=
  { a ∈ M.avail x.1 | ∀ y : S, y ∉ SFin M → (M.trans x.1 a y).toReal = 0 }

/-- Membership characterization for `availSFin M x`. -/
lemma mem_availSFin_iff (M : CompactActionMDP S A) (x : SFin M) (a : A) :
    a ∈ availSFin M x ↔
      a ∈ M.avail x.1 ∧ ∀ y : S, y ∉ SFin M → (M.trans x.1 a y).toReal = 0 := by rfl

/-- Every action in `availSFin M x` lies in `M.avail x.1`. -/
lemma availSFin_subset (M : CompactActionMDP S A) (x : SFin M) :
    availSFin M x ⊆ M.avail x.1 := fun a ha ↦ ((mem_availSFin_iff M x a).mp ha).1

/-- `availSFin M x` is compact for each `x : SFin M`. -/
lemma isCompact_availSFin (M : CompactActionMDP S A) (x : SFin M) :
    IsCompact (availSFin M x) := by
  have : CompactSpace (M.avail x.1) := isCompact_iff_compactSpace.mp (M.avail_compact x.1)
  let subSet : Set (M.avail x.1) :=
    ⋂ (y : S) (_hy : y ∉ SFin M),
      (fun a : M.avail x.1 ↦ (M.trans x.1 a.1 y).toReal) ⁻¹' {0}
  have hclosed : IsClosed subSet := by
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_singleton.preimage
      (continuousOn_iff_continuous_domRestrict.mp (M.trans_continuous x.1 y))
  have himg : Subtype.val '' subSet = availSFin M x := by
    ext a
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      availSFin, Set.mem_ofPred_eq, subSet, Subtype.exists]
    constructor
    · rintro ⟨a', ha', h0, rfl⟩
      exact ⟨ha', h0⟩
    · rintro ⟨ha', h0⟩
      exact ⟨a, ha', h0, rfl⟩
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtype_val

private lemma support_action_mem_availSFin {M : CompactActionMDP S A}
    {π : AdmissiblePolicy M} {x : SFin M}
    (hneg : ∑' t : ℕ, compactStageNeg M π x.1 t < ⊤)
    {a₀ : A} (ha₀ : π.act 0 (fun _ ↦ x.1) a₀ ≠ 0) :
    a₀ ∈ availSFin M x ∧ M.reward x.1 a₀ ≠ ⊥ ∧
      ∀ y : S, M.trans x.1 a₀ y ≠ 0 →
        y ∈ SFin M ∧ ∑' t : ℕ, compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t < ⊤ := by
  have hav : a₀ ∈ M.avail x.1 := by simpa using π.mem_avail 0 (fun _ ↦ x.1) a₀ ha₀
  have hneg0 : compactStageNeg M π x.1 0 < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun t ↦ compactStageNeg M π x.1 t) 0) hneg
  have hrew_ne_bot : M.reward x.1 a₀ ≠ ⊥ := by
    intro hbot
    have hle : π.act 0 (fun _ ↦ x.1) a₀ * (-M.reward x.1 a₀).toENNReal ≤
        compactStageNeg M π x.1 0 := by
      rw [compactStageNeg_zero]
      exact le_tsum (fun a ↦ π.act 0 (fun _ ↦ x.1) a * (-M.reward x.1 a).toENNReal) a₀
    rw [hbot, EReal.neg_bot, EReal.toENNReal_top, ENNReal.mul_top ha₀] at hle
    exact not_lt_of_ge hle hneg0
  have hy_fin : ∀ y : S, M.trans x.1 a₀ y ≠ 0 →
      y ∈ SFin M ∧ ∑' t : ℕ, compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t < ⊤ := by
    intro y hy0
    have hstep : ∀ t : ℕ,
        π.act 0 (fun _ ↦ x.1) a₀ *
          (M.trans x.1 a₀ y * compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t) ≤
          compactStageNeg M π x.1 (t + 1) := fun t ↦ by
      rw [compactStageNeg_succ]
      refine le_trans ?_
        (le_tsum (fun a ↦ π.act 0 (fun _ ↦ x.1) a *
          ∑' x₁ : S, M.trans x.1 a x₁ * compactStageNeg M (shiftAdmissiblePolicy M π x.1) x₁ t)
          a₀)
      exact mul_le_mul_right
        (le_tsum (fun x₁ ↦ M.trans x.1 a₀ x₁ *
          compactStageNeg M (shiftAdmissiblePolicy M π x.1) x₁ t) y) _
    have hsum_le : π.act 0 (fun _ ↦ x.1) a₀ * (M.trans x.1 a₀ y *
        ∑' t : ℕ, compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t) ≤
        ∑' t : ℕ, compactStageNeg M π x.1 t := by
      calc
        π.act 0 (fun _ ↦ x.1) a₀ * (M.trans x.1 a₀ y *
            ∑' t : ℕ, compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t)
          = ∑' t : ℕ, π.act 0 (fun _ ↦ x.1) a₀ * (M.trans x.1 a₀ y *
              compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t) := by
            simp_rw [ENNReal.tsum_mul_left]
        _ ≤ ∑' t : ℕ, compactStageNeg M π x.1 (t + 1) := tsum_le_tsum hstep
        _ ≤ ∑' t : ℕ, compactStageNeg M π x.1 t := by
            nth_rw 2 [tsum_eq_zero_add' CompleteLattice.summable]
            exact le_add_self
    have hlt : ∑' t : ℕ, compactStageNeg M (shiftAdmissiblePolicy M π x.1) y t < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hy0, ENNReal.mul_top ha₀] at hsum_le
      exact not_lt_of_ge hsum_le hneg
    exact ⟨⟨shiftAdmissiblePolicy M π x.1, hlt⟩, hlt⟩
  refine ⟨⟨hav, fun y hy ↦ ?_⟩, hrew_ne_bot, hy_fin⟩
  by_contra hne
  have htr : M.trans x.1 a₀ y ≠ 0 := fun h0 ↦ hne (by simp [h0])
  exact hy (hy_fin y htr).1

private lemma exists_good_action_availSFin (M : CompactActionMDP S A) (x : SFin M) :
    ∃ a₀ ∈ availSFin M x, M.reward x.1 a₀ ≠ ⊥ := by
  obtain ⟨π, hπ⟩ := x.2
  have htsum : (∑' a : A, π.act 0 (fun _ ↦ x.1) a) = 1 := (π.act 0 (fun _ ↦ x.1)).tsum_coe
  have hex : ∃ a₀ : A, π.act 0 (fun _ ↦ x.1) a₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    simp [hno] at htsum
  obtain ⟨a₀, ha₀⟩ := hex
  have hs := support_action_mem_availSFin hπ ha₀
  exact ⟨a₀, hs.1, hs.2.1⟩

private lemma availSFin_nonempty (M : CompactActionMDP S A) (x : SFin M) :
    (availSFin M x).Nonempty := by
  obtain ⟨a₀, ha₀, _⟩ := exists_good_action_availSFin M x
  exact ⟨a₀, ha₀⟩

/-- Any action in `availSFin M x` assigns zero probability to states outside `SFin M`. -/
lemma trans_eq_zero_of_availSFin {M : CompactActionMDP S A} {x : SFin M} {a : A}
    (ha : a ∈ availSFin M x) {y : S} (hy : y ∉ SFin M) :
    M.trans x.1 a y = 0 := by
  have hto : (M.trans x.1 a y).toReal = 0 := ha.2 y hy
  exact (ENNReal.toReal_eq_zero_iff (M.trans x.1 a y)).mp hto |>.resolve_right
    ((M.trans x.1 a).apply_ne_top y)

private lemma trans_sfin_continuousOn (M : CompactActionMDP S A) (x : SFin M) (V : SFin M → ℝ) :
    ContinuousOn (fun a : A ↦
      ∑ y : S, (M.trans x.1 a y).toReal *
        @dite ℝ (y ∈ SFin M) (Classical.propDecidable _) (fun hy ↦ V ⟨y, hy⟩) (fun _ ↦ 0))
      (availSFin M x) := by
  refine continuousOn_finsetSum _ fun y _ ↦ ?_
  exact ((M.trans_continuous x.1 y).mono (availSFin_subset M x)).mul continuousOn_const

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) : Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal (by simp [p.tsum_coe])

private lemma pmf_tsum_toReal_eq_one {α : Type*} (p : PMF α) : ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← p.tsum_coe]
  exact (ENNReal.tsum_toReal_eq fun a ↦ p.apply_ne_top a).symm

end SFinDecomposition

/-! ### Discounted Bellman Operator and Optimal Value on `SFin` -/

section DiscountedBellmanSFin

variable {S A : Type*} [Fintype S] [MetricSpace A]

/-- One-step extended-real discounted Bellman objective on `SFin M`. -/
def bellmanObj (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) (a : A) : EReal := by
  classical
  exact M.reward x.1 a +
    ((β * ∑ y : S, (M.trans x.1 a y).toReal * if hy : y ∈ SFin M then V ⟨y, hy⟩ else 0 : ℝ) :
      EReal)

private lemma bellmanObj_eq (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) (a : A) :
    bellmanObj M β V x a = M.reward x.1 a +
      ((β * ∑ y : S, (M.trans x.1 a y).toReal *
        @dite ℝ (y ∈ SFin M) (Classical.propDecidable _) (fun hy ↦ V ⟨y, hy⟩) (fun _ ↦ 0) : ℝ) :
        EReal) := by
  classical
  rfl

private lemma upperSemicontinuousOn_bellmanObj (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) :
    UpperSemicontinuousOn (bellmanObj M β V x) (availSFin M x) := by
  classical
  have hrew : UpperSemicontinuousOn (M.reward x.1) (availSFin M x) :=
    (M.reward_usc x.1).mono (availSFin_subset M x)
  have hcontR : ContinuousOn
      (fun a : A ↦ β * ∑ y : S, (M.trans x.1 a y).toReal *
        if hy : y ∈ SFin M then V ⟨y, hy⟩ else 0)
      (availSFin M x) :=
    continuousOn_const.mul (trans_sfin_continuousOn M x V)
  have hcontE : ContinuousOn
      (fun a : A ↦ ((β * ∑ y : S, (M.trans x.1 a y).toReal *
        if hy : y ∈ SFin M then V ⟨y, hy⟩ else 0 : ℝ) : EReal))
      (availSFin M x) :=
    continuous_coe_real_ereal.comp_continuousOn hcontR
  have hadd := hrew.add' hcontE.upperSemicontinuousOn fun a _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  convert hadd using 1
  ext a
  exact bellmanObj_eq M β V x a

private lemma exists_max_bellmanObj (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) :
    ∃ a ∈ availSFin M x, IsMaxOn (bellmanObj M β V x) (availSFin M x) a :=
  (upperSemicontinuousOn_bellmanObj M β V x).exists_isMaxOn
    (availSFin_nonempty M x) (isCompact_availSFin M x)

private lemma bellmanObj_max_ne_top_ne_bot (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) {a : A} (ha : a ∈ availSFin M x)
    (hmax : IsMaxOn (bellmanObj M β V x) (availSFin M x) a) :
    bellmanObj M β V x a ≠ ⊤ ∧ bellmanObj M β V x a ≠ ⊥ ∧ M.reward x.1 a ≠ ⊥ := by
  classical
  have hlt_top : bellmanObj M β V x a < ⊤ := by
    rw [bellmanObj_eq]
    exact EReal.add_lt_top (M.reward_lt_top x.1 a (availSFin_subset M x ha)).ne (EReal.coe_ne_top _)
  obtain ⟨a₀, ha₀, ha₀_bot⟩ := exists_good_action_availSFin M x
  have hbot_lt : ⊥ < bellmanObj M β V x a₀ := by
    rw [bellmanObj_eq,
      ← EReal.coe_toReal (M.reward_lt_top x.1 a₀ (availSFin_subset M x ha₀)).ne ha₀_bot,
      ← EReal.coe_add]
    exact EReal.bot_lt_coe _
  have hbot_lt_a : ⊥ < bellmanObj M β V x a := lt_of_lt_of_le hbot_lt (hmax ha₀)
  have hrew_bot : M.reward x.1 a ≠ ⊥ := by
    intro hbot
    have : bellmanObj M β V x a = ⊥ := by simp [bellmanObj_eq, hbot, EReal.bot_add]
    exact hbot_lt_a.ne' this
  exact ⟨hlt_top.ne, hbot_lt_a.ne', hrew_bot⟩

private def compactOptBellmanOp (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) : ℝ :=
  (bellmanObj M β V x (exists_max_bellmanObj M β V x).choose).toReal

private lemma compactOptBellmanOp_ge (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) {a : A} (ha : a ∈ availSFin M x) :
    bellmanObj M β V x a ≤ (compactOptBellmanOp M β V x : EReal) := by
  have hc := (exists_max_bellmanObj M β V x).choose_spec
  obtain ⟨htop, hbot, _⟩ := bellmanObj_max_ne_top_ne_bot M β V x hc.1 hc.2
  rw [compactOptBellmanOp, EReal.coe_toReal htop hbot]
  exact hc.2 ha

private lemma compactOptBellmanOp_attained (M : CompactActionMDP S A) (β : ℝ) (V : SFin M → ℝ)
    (x : SFin M) :
    ∃ a ∈ availSFin M x, M.reward x.1 a ≠ ⊥ ∧
      (compactOptBellmanOp M β V x : EReal) = bellmanObj M β V x a ∧
      compactOptBellmanOp M β V x =
        (M.reward x.1 a).toReal +
          β * ∑ y : S, (M.trans x.1 a y).toReal *
            @dite ℝ (y ∈ SFin M) (Classical.propDecidable _) (fun hy ↦ V ⟨y, hy⟩) (fun _ ↦ 0) := by
  classical
  let a := (exists_max_bellmanObj M β V x).choose
  have hc := (exists_max_bellmanObj M β V x).choose_spec
  obtain ⟨htop, hbot, hrew⟩ := bellmanObj_max_ne_top_ne_bot M β V x hc.1 hc.2
  refine ⟨a, hc.1, hrew, ?_, ?_⟩
  · rw [compactOptBellmanOp, EReal.coe_toReal htop hbot]
  · rw [compactOptBellmanOp, bellmanObj_eq]
    have hcoe : M.reward x.1 a = ((M.reward x.1 a).toReal : EReal) :=
      (EReal.coe_toReal (M.reward_lt_top x.1 a (availSFin_subset M x hc.1)).ne hrew).symm
    conv_lhs => rw [hcoe, ← EReal.coe_add, EReal.toReal_coe]

private lemma dist_compactOptBellmanOp_le (M : CompactActionMDP S A) [Fintype (SFin M)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (V₁ V₂ : SFin M → ℝ) :
    dist (compactOptBellmanOp M β V₁) (compactOptBellmanOp M β V₂) ≤ β * dist V₁ V₂ := by
  classical
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]
  intro x
  have hone : ∀ (U₁ U₂ : SFin M → ℝ),
      compactOptBellmanOp M β U₁ x - compactOptBellmanOp M β U₂ x ≤ β * dist U₁ U₂ := by
    intro U₁ U₂
    obtain ⟨a, ha, hrew, _, hreal⟩ := compactOptBellmanOp_attained M β U₁ x
    have hle := compactOptBellmanOp_ge M β U₂ x ha
    rw [bellmanObj_eq,
      ← EReal.coe_toReal (M.reward_lt_top x.1 a (availSFin_subset M x ha)).ne hrew,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hdiff : compactOptBellmanOp M β U₁ x - compactOptBellmanOp M β U₂ x ≤
        β * ∑ y : S, (M.trans x.1 a y).toReal *
          ((if hy : y ∈ SFin M then U₁ ⟨y, hy⟩ else 0) -
            (if hy : y ∈ SFin M then U₂ ⟨y, hy⟩ else 0)) := by
      have hsub :
          ∑ y : S, (M.trans x.1 a y).toReal *
            ((if hy : y ∈ SFin M then U₁ ⟨y, hy⟩ else 0) -
              (if hy : y ∈ SFin M then U₂ ⟨y, hy⟩ else 0)) =
            (∑ y : S, (M.trans x.1 a y).toReal * if hy : y ∈ SFin M then U₁ ⟨y, hy⟩ else 0) -
              ∑ y : S, (M.trans x.1 a y).toReal * if hy : y ∈ SFin M then U₂ ⟨y, hy⟩ else 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub, mul_sub]
      linarith
    have hsum_le :
        ∑ y : S, (M.trans x.1 a y).toReal *
          ((if hy : y ∈ SFin M then U₁ ⟨y, hy⟩ else 0) -
            (if hy : y ∈ SFin M then U₂ ⟨y, hy⟩ else 0)) ≤ dist U₁ U₂ := by
      calc
        ∑ y : S, (M.trans x.1 a y).toReal * _
          ≤ ∑ y : S, (M.trans x.1 a y).toReal * dist U₁ U₂ := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with hy
            · exact (le_abs_self _).trans
                ((Real.dist_eq (U₁ ⟨y, hy⟩) (U₂ ⟨y, hy⟩)) ▸ dist_le_pi_dist U₁ U₂ ⟨y, hy⟩)
            · simp [dist_nonneg]
        _ = (∑ y : S, (M.trans x.1 a y).toReal) * dist U₁ U₂ := by rw [← Finset.sum_mul]
        _ = dist U₁ U₂ := by rw [PMF.sum_toReal_eq_one, one_mul]
    exact hdiff.trans (mul_le_mul_of_nonneg_left hsum_le hβ₀)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hone V₁ V₂, (hone V₂ V₁).trans_eq (by rw [dist_comm])⟩

private lemma contractingWith_compactOptBellmanOp (M : CompactActionMDP S A) [Fintype (SFin M)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (compactOptBellmanOp M β) :=
  ⟨hβ₁, LipschitzWith.of_dist_le_mul (dist_compactOptBellmanOp_le M hβ₀)⟩

/-- Unique `β`-discounted optimal value function on `SFin M`. -/
def optValSFin (M : CompactActionMDP S A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    SFin M → ℝ := by
  classical
  let : Fintype (SFin M) := Subtype.fintype _
  exact (contractingWith_compactOptBellmanOp M hβ₀ hβ₁).fixedPoint (compactOptBellmanOp M β)

private lemma optValSFin_fixed (M : CompactActionMDP S A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    compactOptBellmanOp M β (optValSFin M hβ₀ hβ₁) = optValSFin M hβ₀ hβ₁ := by
  classical
  let : Fintype (SFin M) := Subtype.fintype _
  exact (contractingWith_compactOptBellmanOp M hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Bellman optimality inequality for `optValSFin` over all `a ∈ availSFin M x`. -/
lemma bellmanObj_optValSFin_le (M : CompactActionMDP S A) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : SFin M) {a : A} (ha : a ∈ availSFin M x) :
    bellmanObj M β (optValSFin M hβ₀ hβ₁) x a ≤ (optValSFin M hβ₀ hβ₁ x : EReal) := by
  have hfix : compactOptBellmanOp M β (optValSFin M hβ₀ hβ₁) x = optValSFin M hβ₀ hβ₁ x :=
    congrFun (optValSFin_fixed M hβ₀ hβ₁) x
  simpa only [hfix] using compactOptBellmanOp_ge M β (optValSFin M hβ₀ hβ₁) x ha

/-- Stationary policy achieving `optValSFin` at every `x ∈ SFin M`. -/
def greedyStationaryPolicy (M : CompactActionMDP S A) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : StationaryPolicy M := by
  classical
  exact
    ⟨fun x : S ↦
      if hx : x ∈ SFin M then
        (compactOptBellmanOp_attained M β (optValSFin M hβ₀ hβ₁) ⟨x, hx⟩).choose
      else
        (M.avail_nonempty x).choose,
     fun x ↦ by
      by_cases hx : x ∈ SFin M
      · simp only [hx, ↓reduceDIte]
        exact availSFin_subset M ⟨x, hx⟩
          (compactOptBellmanOp_attained M β (optValSFin M hβ₀ hβ₁) ⟨x, hx⟩).choose_spec.1
      · simp only [hx, ↓reduceDIte]
        exact (M.avail_nonempty x).choose_spec⟩

/-- Bellman equality and closedness properties of `greedyStationaryPolicy` on `SFin M`. -/
lemma greedyStationaryPolicy_spec (M : CompactActionMDP S A) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : SFin M) :
    (greedyStationaryPolicy M hβ₀ hβ₁).1 x.1 ∈ availSFin M x ∧
      M.reward x.1 ((greedyStationaryPolicy M hβ₀ hβ₁).1 x.1) ≠ ⊥ ∧
      optValSFin M hβ₀ hβ₁ x =
        (M.reward x.1 ((greedyStationaryPolicy M hβ₀ hβ₁).1 x.1)).toReal +
          β * ∑ y : S,
            (M.trans x.1 ((greedyStationaryPolicy M hβ₀ hβ₁).1 x.1) y).toReal *
              @dite ℝ (y ∈ SFin M) (Classical.propDecidable _)
                (fun hy ↦ optValSFin M hβ₀ hβ₁ ⟨y, hy⟩) (fun _ ↦ 0) := by
  classical
  have hx : x.1 ∈ SFin M := x.2
  have hsp := (compactOptBellmanOp_attained M β (optValSFin M hβ₀ hβ₁) x).choose_spec
  have hfix : compactOptBellmanOp M β (optValSFin M hβ₀ hβ₁) x = optValSFin M hβ₀ hβ₁ x :=
    congrFun (optValSFin_fixed M hβ₀ hβ₁) x
  have hpol : (greedyStationaryPolicy M hβ₀ hβ₁).1 x.1 =
      (compactOptBellmanOp_attained M β (optValSFin M hβ₀ hβ₁) x).choose := by
    simp [greedyStationaryPolicy, hx]
  rw [hpol]
  refine ⟨hsp.1, hsp.2.1, ?_⟩
  rw [← hfix]
  exact hsp.2.2.2

end DiscountedBellmanSFin

/-! ### Policy Value Upper Bound via Finite-Horizon Truncation -/

section PolicyValueUpperBound

variable {S A : Type*} [Fintype S] [MetricSpace A]

/-- Net real stage expected reward `(compactStagePos).toReal - (compactStageNeg).toReal`. -/
def stageRealVal (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) : ℝ :=
  (compactStagePos M π x t).toReal - (compactStageNeg M π x t).toReal

/-- Definitional formula for `stageRealVal`. -/
lemma stageRealVal_def (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) :
    stageRealVal M π x t =
      (compactStagePos M π x t).toReal - (compactStageNeg M π x t).toReal := by rfl

/-- When both positive and negative total expectations are finite, `stageRealVal` is summable. -/
lemma summable_stageRealVal (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    (π : AdmissiblePolicy M) {x : S} (hneg : ∑' t : ℕ, compactStageNeg M π x t < ⊤) :
    Summable (stageRealVal M π x) :=
  show Summable fun t ↦ (compactStagePos M π x t).toReal - (compactStageNeg M π x t).toReal from
    (ENNReal.summable_toReal (hPos x π).ne).sub (ENNReal.summable_toReal hneg.ne)

/-- Coincidence between `compactTotalRewardFromZero` and
`((∑' t, stageRealVal M π x t : ℝ) : EReal)` when both positive and negative total expectations
are finite. -/
lemma compactTotalRewardFromZero_eq_tsum_stageRealVal (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    (π : AdmissiblePolicy M) {x : S} (hneg : ∑' t : ℕ, compactStageNeg M π x t < ⊤) :
    compactTotalRewardFromZero M π x =
      ((∑' t : ℕ, stageRealVal M π x t : ℝ) : EReal) := by
  have hs_pos : Summable fun t : ℕ ↦ (compactStagePos M π x t).toReal :=
    ENNReal.summable_toReal (hPos x π).ne
  have hs_neg : Summable fun t : ℕ ↦ (compactStageNeg M π x t).toReal :=
    ENNReal.summable_toReal hneg.ne
  have hpos_eq : (∑' t : ℕ, compactStagePos M π x t) =
      ENNReal.ofReal (∑' t : ℕ, (compactStagePos M π x t).toReal) := by
    rw [← ENNReal.toReal_eq_toReal_iff' (hPos x π).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.tsum_toReal_eq fun t ↦ ne_top_of_tsum_ne_top (hPos x π).ne t]
  have hneg_eq : (∑' t : ℕ, compactStageNeg M π x t) =
      ENNReal.ofReal (∑' t : ℕ, (compactStageNeg M π x t).toReal) := by
    rw [← ENNReal.toReal_eq_toReal_iff' hneg.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.tsum_toReal_eq fun t ↦ ne_top_of_tsum_ne_top hneg.ne t]
  rw [compactTotalRewardFromZero_def, hpos_eq, hneg_eq,
    EReal.coe_ennreal_ofReal, max_eq_left (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    EReal.coe_ennreal_ofReal, max_eq_left (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ← EReal.coe_sub, ← hs_pos.tsum_sub hs_neg]
  rfl

private lemma summable_act_mul_trans (p : PMF A) (M : CompactActionMDP S A) (x : S) (g : S → ℝ) :
    Summable fun a₀ : A ↦ (p a₀).toReal * ∑ y : S, (M.trans x a₀ y).toReal * g y := by
  let C : ℝ := ∑ y : S, |g y|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Summable.of_norm_bounded (g := fun a₀ ↦ (p a₀).toReal * C)
    ((pmf_summable_toReal p).mul_right C) fun a₀ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ y : S, |(M.trans x a₀ y).toReal * g y|
      ≤ ∑ y : S, (M.trans x a₀ y).toReal * C := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun z : S ↦ |g z|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y))
          ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma stageRealVal_zero (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    (π : AdmissiblePolicy M) {x : SFin M} (hneg : ∑' t : ℕ, compactStageNeg M π x.1 t < ⊤) :
    stageRealVal M π x.1 0 =
      ∑' a : A, (π.act 0 (fun _ ↦ x.1) a).toReal * (M.reward x.1 a).toReal := by
  have hpos0 : compactStagePos M π x.1 0 < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun t ↦ compactStagePos M π x.1 t) 0) (hPos x.1 π)
  have hneg0 : compactStageNeg M π x.1 0 < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun t ↦ compactStageNeg M π x.1 t) 0) hneg
  have hfin_pos : ∀ a : A, π.act 0 (fun _ ↦ x.1) a * (M.reward x.1 a).toENNReal ≠ ⊤ := fun a ↦ by
    by_cases ha : π.act 0 (fun _ ↦ x.1) a = 0
    · simp [ha]
    · have hav : a ∈ M.avail x.1 := by simpa using π.mem_avail 0 (fun _ ↦ x.1) a ha
      exact ENNReal.mul_ne_top ((π.act 0 _).apply_ne_top a)
        (EReal.toENNReal_ne_top_iff.mpr (M.reward_lt_top x.1 a hav).ne)
  have hfin_neg : ∀ a : A, π.act 0 (fun _ ↦ x.1) a * (-M.reward x.1 a).toENNReal ≠ ⊤ :=
    fun a ↦ by
      by_cases ha : π.act 0 (fun _ ↦ x.1) a = 0
      · simp [ha]
      · have hbot := (support_action_mem_availSFin hneg ha).2.1
        refine ENNReal.mul_ne_top ((π.act 0 _).apply_ne_top a)
          (EReal.toENNReal_ne_top_iff.mpr ?_)
        simp [hbot]
  have hs_pos : Summable fun a : A ↦
      (π.act 0 (fun _ ↦ x.1) a * (M.reward x.1 a).toENNReal).toReal :=
    ENNReal.summable_toReal (by rw [← compactStagePos_zero]; exact hpos0.ne)
  have hs_neg : Summable fun a : A ↦
      (π.act 0 (fun _ ↦ x.1) a * (-M.reward x.1 a).toENNReal).toReal :=
    ENNReal.summable_toReal (by rw [← compactStageNeg_zero]; exact hneg0.ne)
  have hdiff : ∀ a : A,
      (π.act 0 (fun _ ↦ x.1) a * (M.reward x.1 a).toENNReal).toReal -
        (π.act 0 (fun _ ↦ x.1) a * (-M.reward x.1 a).toENNReal).toReal =
        (π.act 0 (fun _ ↦ x.1) a).toReal * (M.reward x.1 a).toReal := fun a ↦ by
    by_cases ha : π.act 0 (fun _ ↦ x.1) a = 0
    · simp [ha]
    · have hav : a ∈ M.avail x.1 := by simpa using π.mem_avail 0 (fun _ ↦ x.1) a ha
      have htop := (M.reward_lt_top x.1 a hav).ne
      have hbot := (support_action_mem_availSFin hneg ha).2.1
      have hcoe : M.reward x.1 a = ((M.reward x.1 a).toReal : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      have hp : (M.reward x.1 a).toENNReal = ENNReal.ofReal (M.reward x.1 a).toReal := by
        conv_lhs => rw [hcoe, EReal.real_coe_toENNReal]
      have hn : (-M.reward x.1 a).toENNReal = ENNReal.ofReal (-(M.reward x.1 a).toReal) := by
        conv_lhs => rw [hcoe, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      rw [hp, hn, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
        ENNReal.toReal_ofReal', ← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  rw [stageRealVal, compactStagePos_zero, compactStageNeg_zero,
    ENNReal.tsum_toReal_eq hfin_pos, ENNReal.tsum_toReal_eq hfin_neg, ← hs_pos.tsum_sub hs_neg]
  simp_rw [hdiff]

private lemma stageRealVal_succ (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    (π : AdmissiblePolicy M) {x : SFin M} (hneg : ∑' t : ℕ, compactStageNeg M π x.1 t < ⊤)
    (t : ℕ) :
    stageRealVal M π x.1 (t + 1) =
      ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
        ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
          stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t := by
  classical
  have hpos_s : compactStagePos M π x.1 (t + 1) < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun k ↦ compactStagePos M π x.1 k) (t + 1)) (hPos x.1 π)
  have hneg_s : compactStageNeg M π x.1 (t + 1) < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun k ↦ compactStageNeg M π x.1 k) (t + 1)) hneg
  let Fpos : A → ℝ≥0∞ := fun a₀ ↦ π.act 0 (fun _ ↦ x.1) a₀ *
    ∑' x₁ : S, M.trans x.1 a₀ x₁ * compactStagePos M (shiftAdmissiblePolicy M π x.1) x₁ t
  let Fneg : A → ℝ≥0∞ := fun a₀ ↦ π.act 0 (fun _ ↦ x.1) a₀ *
    ∑' x₁ : S, M.trans x.1 a₀ x₁ * compactStageNeg M (shiftAdmissiblePolicy M π x.1) x₁ t
  have hFpos_ne : ∀ a₀, Fpos a₀ ≠ ⊤ := fun a₀ ↦ by
    by_cases ha : π.act 0 (fun _ ↦ x.1) a₀ = 0
    · simp [Fpos, ha]
    · refine ENNReal.mul_ne_top ((π.act 0 _).apply_ne_top a₀) ?_
      rw [tsum_fintype]
      refine ENNReal.sum_ne_top.mpr fun x₁ _ ↦
        ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top x₁) ?_
      exact (lt_of_le_of_lt
        (le_tsum (fun k ↦ compactStagePos M (shiftAdmissiblePolicy M π x.1) x₁ k) t)
        (hPos x₁ _)).ne
  have hFneg_ne : ∀ a₀, Fneg a₀ ≠ ⊤ := fun a₀ ↦ by
    by_cases ha : π.act 0 (fun _ ↦ x.1) a₀ = 0
    · simp [Fneg, ha]
    · refine ENNReal.mul_ne_top ((π.act 0 _).apply_ne_top a₀) ?_
      rw [tsum_fintype]
      refine ENNReal.sum_ne_top.mpr fun x₁ _ ↦ ?_
      by_cases htr : M.trans x.1 a₀ x₁ = 0
      · simp [htr]
      · obtain ⟨_, hneg_y⟩ := (support_action_mem_availSFin hneg ha).2.2 x₁ htr
        exact ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top x₁)
          (lt_of_le_of_lt
            (le_tsum (fun k ↦ compactStageNeg M (shiftAdmissiblePolicy M π x.1) x₁ k) t)
            hneg_y).ne
  have hs_pos : Summable fun a₀ ↦ (Fpos a₀).toReal :=
    ENNReal.summable_toReal (by
      have heq : ∑' a₀, Fpos a₀ = compactStagePos M π x.1 (t + 1) :=
        (compactStagePos_succ M π x.1 t).symm
      rw [heq]; exact hpos_s.ne)
  have hs_neg : Summable fun a₀ ↦ (Fneg a₀).toReal :=
    ENNReal.summable_toReal (by
      have heq : ∑' a₀, Fneg a₀ = compactStageNeg M π x.1 (t + 1) :=
        (compactStageNeg_succ M π x.1 t).symm
      rw [heq]; exact hneg_s.ne)
  rw [stageRealVal, compactStagePos_succ, compactStageNeg_succ]
  change (∑' a₀, Fpos a₀).toReal - (∑' a₀, Fneg a₀).toReal = _
  rw [ENNReal.tsum_toReal_eq hFpos_ne, ENNReal.tsum_toReal_eq hFneg_ne, ← hs_pos.tsum_sub hs_neg]
  refine tsum_congr fun a₀ ↦ ?_
  by_cases ha : π.act 0 (fun _ ↦ x.1) a₀ = 0
  · simp [Fpos, Fneg, ha]
  · have hpos_fin : ∀ x₁ : S,
        M.trans x.1 a₀ x₁ * compactStagePos M (shiftAdmissiblePolicy M π x.1) x₁ t ≠ ⊤ :=
      fun x₁ ↦ ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top x₁)
        (lt_of_le_of_lt
          (le_tsum (fun k ↦ compactStagePos M (shiftAdmissiblePolicy M π x.1) x₁ k) t)
          (hPos x₁ _)).ne
    have hneg_fin : ∀ x₁ : S,
        M.trans x.1 a₀ x₁ * compactStageNeg M (shiftAdmissiblePolicy M π x.1) x₁ t ≠ ⊤ :=
      fun x₁ ↦ by
        by_cases htr : M.trans x.1 a₀ x₁ = 0
        · simp [htr]
        · obtain ⟨_, hneg_y⟩ := (support_action_mem_availSFin hneg ha).2.2 x₁ htr
          exact ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top x₁)
            (lt_of_le_of_lt
              (le_tsum (fun k ↦ compactStageNeg M (shiftAdmissiblePolicy M π x.1) x₁ k) t)
              hneg_y).ne
    simp only [Fpos, Fneg, ENNReal.toReal_mul, tsum_fintype,
      ENNReal.toReal_sum fun x₁ _ ↦ hpos_fin x₁, ENNReal.toReal_sum fun x₁ _ ↦ hneg_fin x₁,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1

private def termExpect (M : CompactActionMDP S A) (V : SFin M → ℝ) (N : ℕ)
    (π : AdmissiblePolicy M) (x : S) : ℝ := by
  classical
  exact ∑ h : Fin (N + 1) → S, (historyPMF M.trans π.act x N h).toReal *
    if hx : h (Fin.last N) ∈ SFin M then V ⟨h (Fin.last N), hx⟩ else 0

private lemma abs_termExpect_le (M : CompactActionMDP S A) (V : SFin M → ℝ) (N : ℕ)
    (π : AdmissiblePolicy M) (x : S) :
    |termExpect M V N π x| ≤
      ∑ y : S, @dite ℝ (y ∈ SFin M) (Classical.propDecidable _) (fun hy ↦ |V ⟨y, hy⟩|)
        (fun _ ↦ 0) := by
  classical
  let M_V : ℝ := ∑ y : S, if hy : y ∈ SFin M then |V ⟨y, hy⟩| else 0
  have hM_V : 0 ≤ M_V := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity
  rw [termExpect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ h : Fin (N + 1) → S, |(historyPMF M.trans π.act x N h).toReal *
        if hx : h (Fin.last N) ∈ SFin M then V ⟨h (Fin.last N), hx⟩ else 0|
      ≤ ∑ h : Fin (N + 1) → S, (historyPMF M.trans π.act x N h).toReal * M_V := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hx
        · have hle := Finset.single_le_sum
            (f := fun y : S ↦ if hy : y ∈ SFin M then |V ⟨y, hy⟩| else 0)
            (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (h (Fin.last N)))
          simpa [hx] using hle
        · simp [hM_V]
    _ = M_V := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma termExpect_zero (M : CompactActionMDP S A) (V : SFin M → ℝ)
    (π : AdmissiblePolicy M) (x : SFin M) :
    termExpect M V 0 π x.1 = V x := by
  classical
  rw [termExpect, Finset.sum_eq_single (fun _ ↦ x.1)]
  · simp [historyPMF_zero, PMF.pure_apply, x.2]
  · intro h _ hh
    simp [historyPMF_zero, PMF.pure_apply, hh]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private lemma termExpect_succ (M : CompactActionMDP S A) (V : SFin M → ℝ) (N : ℕ)
    (π : AdmissiblePolicy M) (x : SFin M) :
    termExpect M V (N + 1) π x.1 =
      ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
        ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
          termExpect M V N (shiftAdmissiblePolicy M π x.1) x₁ := by
  classical
  let g : S → ℝ := fun z ↦ if hz : z ∈ SFin M then V ⟨z, hz⟩ else 0
  have houter_fin : ∀ h' : Fin (N + 2) → S,
      (historyPMF M.trans π.act x.1 (N + 1) h').toReal * g (h' (Fin.last (N + 1))) =
        ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
          ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
            ∑ h : Fin (N + 1) → S,
              (historyPMF M.trans (shiftAdmissiblePolicy M π x.1).act x₁ N h).toReal *
                ((PMF.pure (Fin.cons (α := fun _ ↦ S) x.1 h) h').toReal *
                  g (h' (Fin.last (N + 1)))) := by
    intro h'
    rw [historyPMF_succ_eq_cons]
    simp only [PMF.bind_apply, ← shiftAdmissiblePolicy_act M π x.1]
    have hfin_a : ∀ a₀ : A, π.act 0 (fun _ ↦ x.1) a₀ *
        ∑' x₁ : S, M.trans x.1 a₀ x₁ *
          ∑' h : Fin (N + 1) → S,
            historyPMF M.trans (shiftAdmissiblePolicy M π x.1).act x₁ N h *
              PMF.pure (Fin.cons (α := fun _ ↦ S) x.1 h) h' ≠ ⊤ := fun a₀ ↦
      ENNReal.mul_ne_top ((π.act 0 _).apply_ne_top a₀) <| by
        rw [tsum_fintype]
        refine ENNReal.sum_ne_top.mpr fun x₁ _ ↦
          ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top x₁) ?_
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun h _ ↦ ENNReal.mul_ne_top
          ((historyPMF _ _ _ _).apply_ne_top h) ((PMF.pure _).apply_ne_top h')
    rw [ENNReal.tsum_toReal_eq hfin_a, ← tsum_mul_right]
    refine tsum_congr fun a₀ ↦ ?_
    have hfin_x : ∀ x₁ : S, M.trans x.1 a₀ x₁ *
        ∑' h : Fin (N + 1) → S,
          historyPMF M.trans (shiftAdmissiblePolicy M π x.1).act x₁ N h *
            PMF.pure (Fin.cons (α := fun _ ↦ S) x.1 h) h' ≠ ⊤ := fun x₁ ↦
      ENNReal.mul_ne_top ((M.trans _ _).apply_ne_top x₁) <| by
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun h _ ↦ ENNReal.mul_ne_top
          ((historyPMF _ _ _ _).apply_ne_top h) ((PMF.pure _).apply_ne_top h')
    rw [ENNReal.toReal_mul, tsum_fintype, ENNReal.toReal_sum fun x₁ _ ↦ hfin_x x₁,
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    have hfin_h : ∀ h : Fin (N + 1) → S,
        historyPMF M.trans (shiftAdmissiblePolicy M π x.1).act x₁ N h *
          PMF.pure (Fin.cons (α := fun _ ↦ S) x.1 h) h' ≠ ⊤ := fun h ↦
      ENNReal.mul_ne_top ((historyPMF _ _ _ _).apply_ne_top h) ((PMF.pure _).apply_ne_top h')
    rw [ENNReal.toReal_mul, tsum_fintype, ENNReal.toReal_sum fun h _ ↦ hfin_h h,
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_assoc]
  have hs_h' : ∀ h' : Fin (N + 2) → S, Summable fun a₀ : A ↦
      (π.act 0 (fun _ ↦ x.1) a₀).toReal *
        ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
          ∑ h : Fin (N + 1) → S,
            (historyPMF M.trans (shiftAdmissiblePolicy M π x.1).act x₁ N h).toReal *
              ((PMF.pure (Fin.cons (α := fun _ ↦ S) x.1 h) h').toReal *
                g (h' (Fin.last (N + 1)))) := fun h' ↦ by
    let M_V : ℝ := ∑ y : S, if hy : y ∈ SFin M then |V ⟨y, hy⟩| else 0
    have hM_V : 0 ≤ M_V := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity
    refine Summable.of_norm_bounded (g := fun a₀ ↦ (π.act 0 (fun _ ↦ x.1) a₀).toReal * M_V)
      ((pmf_summable_toReal (π.act 0 (fun _ ↦ x.1))).mul_right M_V) fun a₀ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ x₁ : S, |(M.trans x.1 a₀ x₁).toReal * _|
        ≤ ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal * M_V := by
          refine Finset.sum_le_sum fun x₁ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ h : Fin (N + 1) → S, |(historyPMF _ _ x₁ N h).toReal * _|
              ≤ ∑ h : Fin (N + 1) → S, (historyPMF _ _ x₁ N h).toReal * M_V := by
                refine Finset.sum_le_sum fun h _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
                  abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hp : (PMF.pure (Fin.cons (α := fun _ ↦ S) x.1 h) h').toReal ≤ 1 := by
                  simp only [PMF.pure_apply]; split_ifs <;> simp
                have hg : |g (h' (Fin.last (N + 1)))| ≤ M_V := by
                  dsimp [g]
                  split_ifs with hz
                  · have hle := Finset.single_le_sum
                      (f := fun y : S ↦ if hy : y ∈ SFin M then |V ⟨y, hy⟩| else 0)
                      (fun y _ ↦ by split_ifs <;> positivity)
                      (Finset.mem_univ (h' (Fin.last (N + 1))))
                    simpa [hz] using hle
                  · simpa using hM_V
                calc
                  (PMF.pure _ h').toReal * |g _| ≤ 1 * M_V :=
                    mul_le_mul hp hg (abs_nonneg _) zero_le_one
                  _ = M_V := one_mul M_V
            _ = M_V := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = M_V := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [termExpect]
  change ∑ h' : Fin (N + 2) → S, (historyPMF M.trans π.act x.1 (N + 1) h').toReal *
      g (h' (Fin.last (N + 1))) = _
  simp_rw [houter_fin]
  rw [← Summable.tsum_finsetSum fun h' _ ↦ hs_h' h']
  refine tsum_congr fun a₀ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, termExpect]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (Fin.cons (α := fun _ ↦ S) x.1 h)]
  · simp [PMF.pure_apply, Fin.cons_last, g]
  · intro h' _ hh'; simp [PMF.pure_apply, hh']
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma discounted_fin_range_plus_termExpect_le_optValSFin
    (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) :
    ∀ (π : AdmissiblePolicy M) (x : SFin M),
      (∑' t : ℕ, compactStageNeg M π x.1 t < ⊤) →
      ∑ t ∈ Finset.range N, β ^ t * stageRealVal M π x.1 t +
          β ^ N * termExpect M (optValSFin M hβ₀ hβ₁) N π x.1 ≤
        optValSFin M hβ₀ hβ₁ x := by
  classical
  induction N with
  | zero => intro π x _; simp [termExpect_zero]
  | succ N ih =>
    intro π x hneg
    have h0 := stageRealVal_zero M hPos π hneg
    have hsplit : ∑ t ∈ Finset.range (N + 1), β ^ t * stageRealVal M π x.1 t =
        stageRealVal M π x.1 0 +
          β * ∑ t ∈ Finset.range N, β ^ t * stageRealVal M π x.1 (t + 1) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ', mul_assoc]
    have hstep_sum :
        ∑ t ∈ Finset.range N, β ^ t * stageRealVal M π x.1 (t + 1) =
          ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
            ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
              ∑ t ∈ Finset.range N, β ^ t *
                stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t := by
      have hs_t : ∀ t ∈ Finset.range N, Summable fun a₀ : A ↦
          (π.act 0 (fun _ ↦ x.1) a₀).toReal *
            ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
              (β ^ t * stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t) := fun t _ ↦
        summable_act_mul_trans (π.act 0 (fun _ ↦ x.1)) M x.1 _
      calc
        ∑ t ∈ Finset.range N, β ^ t * stageRealVal M π x.1 (t + 1)
          = ∑ t ∈ Finset.range N, ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
              ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                (β ^ t * stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [stageRealVal_succ M hPos π hneg t, ← tsum_mul_left]
            refine tsum_congr fun a₀ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun x₁ _ ↦ by ring
        _ = ∑' a₀ : A, ∑ t ∈ Finset.range N, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
              ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                (β ^ t * stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t) :=
            (Summable.tsum_finsetSum hs_t).symm
        _ = ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal *
              ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                ∑ t ∈ Finset.range N, β ^ t *
                  stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t := by
            refine tsum_congr fun a₀ ↦ ?_
            rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₁ _ ↦ (Finset.mul_sum ..).symm
    have hrew_summ : Summable fun a₀ : A ↦
        (π.act 0 (fun _ ↦ x.1) a₀).toReal * (M.reward x.1 a₀).toReal := by
      have hpos0 : compactStagePos M π x.1 0 < ⊤ :=
        lt_of_le_of_lt (le_tsum (fun t ↦ compactStagePos M π x.1 t) 0) (hPos x.1 π)
      have hneg0 : compactStageNeg M π x.1 0 < ⊤ :=
        lt_of_le_of_lt (le_tsum (fun t ↦ compactStageNeg M π x.1 t) 0) hneg
      have hs_pos : Summable fun a₀ : A ↦
          (π.act 0 (fun _ ↦ x.1) a₀ * (M.reward x.1 a₀).toENNReal).toReal :=
        ENNReal.summable_toReal (by rw [← compactStagePos_zero]; exact hpos0.ne)
      have hs_neg : Summable fun a₀ : A ↦
          (π.act 0 (fun _ ↦ x.1) a₀ * (-M.reward x.1 a₀).toENNReal).toReal :=
        ENNReal.summable_toReal (by rw [← compactStageNeg_zero]; exact hneg0.ne)
      refine (hs_pos.sub hs_neg).congr fun a₀ ↦ ?_
      by_cases ha : π.act 0 (fun _ ↦ x.1) a₀ = 0
      · simp [ha]
      · have hav : a₀ ∈ M.avail x.1 := by simpa using π.mem_avail 0 (fun _ ↦ x.1) a₀ ha
        have htop := (M.reward_lt_top x.1 a₀ hav).ne
        have hbot := (support_action_mem_availSFin hneg ha).2.1
        have hcoe : M.reward x.1 a₀ = ((M.reward x.1 a₀).toReal : EReal) :=
          (EReal.coe_toReal htop hbot).symm
        have hp : (M.reward x.1 a₀).toENNReal = ENNReal.ofReal (M.reward x.1 a₀).toReal := by
          conv_lhs => rw [hcoe, EReal.real_coe_toENNReal]
        have hn : (-M.reward x.1 a₀).toENNReal = ENNReal.ofReal (-(M.reward x.1 a₀).toReal) := by
          conv_lhs => rw [hcoe, ← EReal.coe_neg, EReal.real_coe_toENNReal]
        rw [hp, hn, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
          ENNReal.toReal_ofReal', ← mul_sub, max_zero_sub_max_neg_zero_eq_self]
    have hs_tail := summable_act_mul_trans (π.act 0 (fun _ ↦ x.1)) M x.1
      fun x₁ ↦ ∑ t ∈ Finset.range N, β ^ t * stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t
    have hs_term := summable_act_mul_trans (π.act 0 (fun _ ↦ x.1)) M x.1
      fun x₁ ↦ termExpect M (optValSFin M hβ₀ hβ₁) N (shiftAdmissiblePolicy M π x.1) x₁
    have hβ_pow : β ^ (N + 1) = β * β ^ N := pow_succ' β N
    rw [hsplit, h0, hstep_sum, termExpect_succ M _ N π x, hβ_pow,
      ← tsum_mul_left, ← tsum_mul_left, ← hrew_summ.tsum_add (hs_tail.mul_left β),
      ← (hrew_summ.add (hs_tail.mul_left β)).tsum_add (hs_term.mul_left (β * β ^ N))]
    have hconst_summ : Summable fun a₀ : A ↦
        (π.act 0 (fun _ ↦ x.1) a₀).toReal * optValSFin M hβ₀ hβ₁ x :=
      (pmf_summable_toReal (π.act 0 (fun _ ↦ x.1))).mul_right _
    have htsum_le :
        ∑' a₀ : A,
          ((π.act 0 (fun _ ↦ x.1) a₀).toReal * (M.reward x.1 a₀).toReal +
            β * ((π.act 0 (fun _ ↦ x.1) a₀).toReal *
              ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                ∑ t ∈ Finset.range N, β ^ t *
                  stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t) +
            β * β ^ N * ((π.act 0 (fun _ ↦ x.1) a₀).toReal *
              ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                termExpect M (optValSFin M hβ₀ hβ₁) N (shiftAdmissiblePolicy M π x.1) x₁)) ≤
          ∑' a₀ : A, (π.act 0 (fun _ ↦ x.1) a₀).toReal * optValSFin M hβ₀ hβ₁ x := by
      refine Summable.tsum_le_tsum (fun a₀ ↦ ?_)
        ((hrew_summ.add (hs_tail.mul_left β)).add (hs_term.mul_left (β * β ^ N))) hconst_summ
      by_cases ha : π.act 0 (fun _ ↦ x.1) a₀ = 0
      · simp [ha]
      · have hs := support_action_mem_availSFin hneg ha
        have hbell : (M.reward x.1 a₀).toReal +
            β * ∑ y : S, (M.trans x.1 a₀ y).toReal *
                (if hy : y ∈ SFin M then optValSFin M hβ₀ hβ₁ ⟨y, hy⟩ else 0) ≤
              optValSFin M hβ₀ hβ₁ x := by
          have hb := bellmanObj_optValSFin_le M hβ₀ hβ₁ x hs.1
          rw [bellmanObj_eq, ← EReal.coe_toReal
            (M.reward_lt_top x.1 a₀ (availSFin_subset M x hs.1)).ne hs.2.1,
            ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
          exact hb
        have hsum_y : β * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
              ∑ t ∈ Finset.range N, β ^ t *
                stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t +
            β * β ^ N * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
              termExpect M (optValSFin M hβ₀ hβ₁) N (shiftAdmissiblePolicy M π x.1) x₁ ≤
            β * ∑ y : S, (M.trans x.1 a₀ y).toReal *
              if hy : y ∈ SFin M then optValSFin M hβ₀ hβ₁ ⟨y, hy⟩ else 0 := by
          have hcomb : β * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                ∑ t ∈ Finset.range N, β ^ t *
                  stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t +
              β * β ^ N * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                termExpect M (optValSFin M hβ₀ hβ₁) N (shiftAdmissiblePolicy M π x.1) x₁ =
              β * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                (∑ t ∈ Finset.range N, β ^ t *
                  stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t +
                β ^ N * termExpect M (optValSFin M hβ₀ hβ₁) N
                  (shiftAdmissiblePolicy M π x.1) x₁) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hcomb]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦ ?_) hβ₀
          by_cases htr : M.trans x.1 a₀ x₁ = 0
          · simp [htr]
          · obtain ⟨hy, hneg_y⟩ := hs.2.2 x₁ htr
            simp only [hy, ↓reduceDIte]
            exact mul_le_mul_of_nonneg_left
              (ih (shiftAdmissiblePolicy M π x.1) ⟨x₁, hy⟩ hneg_y) ENNReal.toReal_nonneg
        calc
          (π.act 0 (fun _ ↦ x.1) a₀).toReal * (M.reward x.1 a₀).toReal +
              β * ((π.act 0 (fun _ ↦ x.1) a₀).toReal *
                ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                  ∑ t ∈ Finset.range N, β ^ t *
                    stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t) +
              β * β ^ N * ((π.act 0 (fun _ ↦ x.1) a₀).toReal *
                ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                  termExpect M (optValSFin M hβ₀ hβ₁) N (shiftAdmissiblePolicy M π x.1) x₁)
            = (π.act 0 (fun _ ↦ x.1) a₀).toReal *
                ((M.reward x.1 a₀).toReal +
                  (β * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                    ∑ t ∈ Finset.range N, β ^ t *
                      stageRealVal M (shiftAdmissiblePolicy M π x.1) x₁ t +
                  β * β ^ N * ∑ x₁ : S, (M.trans x.1 a₀ x₁).toReal *
                    termExpect M (optValSFin M hβ₀ hβ₁) N
                      (shiftAdmissiblePolicy M π x.1) x₁)) := by ring
          _ ≤ (π.act 0 (fun _ ↦ x.1) a₀).toReal * optValSFin M hβ₀ hβ₁ x :=
              mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
    refine htsum_le.trans_eq ?_
    rw [tsum_mul_right, pmf_tsum_toReal_eq_one, one_mul]

/-- For every admissible policy `π` and state `x : SFin M` with finite total negative expected
reward, the discounted expected return is bounded above by `optValSFin M hβ₀ hβ₁ x`. -/
lemma discounted_tsum_le_optValSFin (M : CompactActionMDP S A)
    (hPos : ∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : AdmissiblePolicy M) {x : SFin M} (hneg : ∑' t : ℕ, compactStageNeg M π x.1 t < ⊤) :
    ∑' t : ℕ, β ^ t * stageRealVal M π x.1 t ≤ optValSFin M hβ₀ hβ₁ x := by
  classical
  have hs_orig := summable_stageRealVal M hPos π hneg
  have hs_disc : Summable fun t : ℕ ↦ β ^ t * stageRealVal M π x.1 t := by
    refine Summable.of_norm_bounded hs_orig.norm fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ₀, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ₀ hβ₁.le)
  have hL : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, β ^ t * stageRealVal M π x.1 t)
      atTop (𝓝 (∑' t : ℕ, β ^ t * stageRealVal M π x.1 t)) :=
    hs_disc.hasSum.tendsto_sum_nat
  let M_V : ℝ := ∑ y : S, if hy : y ∈ SFin M then |optValSFin M hβ₀ hβ₁ ⟨y, hy⟩| else 0
  have hR : Tendsto (fun N : ℕ ↦ β ^ N * termExpect M (optValSFin M hβ₀ hβ₁) N π x.1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const M_V)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ₀]
    exact mul_le_mul_of_nonneg_left (abs_termExpect_le M _ N π x.1) (pow_nonneg hβ₀ N)
  have hsum := hL.add hR
  rw [add_zero] at hsum
  exact le_of_tendsto hsum (Eventually.of_forall fun N ↦
    discounted_fin_range_plus_termExpect_le_optValSFin M hPos hβ₀ hβ₁ N π x hneg)

end PolicyValueUpperBound

end Papers.arxiv_2110_09917
end
end
