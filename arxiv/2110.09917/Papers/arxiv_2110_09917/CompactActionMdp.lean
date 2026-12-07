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

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2110_09917.MarkovProjection
public import Papers.arxiv_2110_09917.TotalRewardMdp

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Compact-Action Total-Reward MDPs and Eq. (20) Indexing Counterexample

Formalizes Definitions 3–4 (`variants.tex` lines 143–155) of `arXiv:2110.09917v1` in compact-metric
state-dependent action-space generality (finite state space `S`, metric action space `A`, nonempty
compact state-dependent action sets `A(x) ⊆ A`, continuous transition probabilities, and
extended-real upper-semicontinuous rewards `R(x, a) ∈ [−∞, ∞)`), defines both `t = 0` and literal
`h = 1` (Eq. (20)) extended-real expected total rewards, and proves an explicit 2-state
counterexample showing literal `h = 1` indexing fails stationary optimality when `R(X_0, ·) ≠ 0`.
See `CompactActionTheorem1.lean` for cited external Theorem 1
(Cavazos-Cadena–Feinberg–Montes-De-Oca).

## Main declarations

* `Papers.arxiv_2110_09917.CompactActionMDP`,
  `Papers.arxiv_2110_09917.StationaryPolicy`,
  `Papers.arxiv_2110_09917.AdmissiblePolicy`: MDP with compact state-dependent action sets
  `avail x ⊆ A` and admissible history-dependent randomized policies.
* `Papers.arxiv_2110_09917.compactStagePos`,
  `Papers.arxiv_2110_09917.compactStageNeg`,
  `Papers.arxiv_2110_09917.compactTotalRewardFromZero`,
  `Papers.arxiv_2110_09917.compactTotalReward`: extended-real trajectory expectations summed from
  `t = 0` and from `h = 1` (Eq. (20)).
* `Papers.arxiv_2110_09917.compactTotalReward_eq_compactTotalRewardFromZero_of_reward_zero`,
  `Papers.arxiv_2110_09917.compactTotalRewardFromZero_eq_totalReward`: coincidence lemmas.
* `Papers.arxiv_2110_09917.exists_finite_compact_no_optimal_stationary_from_one`: 2-state
  counterexample to stationary optimality under literal `h = 1` indexing when `R(X_0, ·) ≠ 0`.
-/

public section
noncomputable section

open Filter Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2110_09917

section CompactActionDefs

/-- Finite-state total-reward Markov decision process with metric action space `A`, nonempty compact
state-dependent action sets `avail x ⊆ A`, continuous transition probabilities on `avail x`, and
extended-real upper-semicontinuous rewards `reward x a ∈ [−∞, ∞)` on `avail x` (Definition 3,
`variants.tex` lines 143–145). -/
structure CompactActionMDP (S A : Type*) [Fintype S] [MetricSpace A] where
  /-- State-dependent admissible action set $A(x) \subseteq A$. -/
  avail : S → Set A
  avail_nonempty : ∀ x : S, (avail x).Nonempty
  avail_compact : ∀ x : S, IsCompact (avail x)
  /-- Transition probability kernel $p_{xy}(a)$ from state `x` under action `a`. -/
  trans : S → A → PMF S
  trans_continuous : ∀ x y : S, ContinuousOn (fun a ↦ (trans x a y).toReal) (avail x)
  /-- Extended-real stage reward $R(x, a) \in [-\infty, \infty)$. -/
  reward : S → A → EReal
  reward_lt_top : ∀ x : S, ∀ a ∈ avail x, reward x a < ⊤
  reward_usc : ∀ x : S, UpperSemicontinuousOn (reward x) (avail x)

/-- Set of deterministic stationary policies
$\mathbb{F} = \{\tau : S \to A \mid \tau(x) \in A(x)\}$, inheriting the product subspace topology
from `S → A`. -/
abbrev StationaryPolicy {S A : Type*} [Fintype S] [MetricSpace A] (M : CompactActionMDP S A) :
    Type _ :=
  { τ : S → A // ∀ x : S, τ x ∈ M.avail x }

/-- One-step transition matrix $P_\tau(x, y) = p_{xy}(\tau(x))$ of a stationary policy `τ`. -/
def StationaryPolicy.transMatrix {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (τ : StationaryPolicy M) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ (M.trans x (τ.1 x) y).toReal

lemma StationaryPolicy.transMatrix_def {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (τ : StationaryPolicy M) :
    τ.transMatrix M = Matrix.of fun x y ↦ (M.trans x (τ.1 x) y).toReal := by rfl

@[simp]
lemma StationaryPolicy.transMatrix_apply {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (τ : StationaryPolicy M) (x y : S) :
    τ.transMatrix M x y = (M.trans x (τ.1 x) y).toReal := by rfl

/-- `τ.transMatrix M` is a row-stochastic matrix. -/
lemma StationaryPolicy.isStochasticMatrix_transMatrix {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (τ : StationaryPolicy M) :
    IsStochasticMatrix (τ.transMatrix M) := by
  refine ⟨fun x y ↦ ENNReal.toReal_nonneg, fun x ↦ ?_⟩
  change ∑ y : S, (M.trans x (τ.1 x) y).toReal = 1
  exact PMF.sum_toReal_eq_one (M.trans x (τ.1 x))

/-- Entrywise continuity of `τ ↦ τ.transMatrix M` on `StationaryPolicy M`. -/
lemma StationaryPolicy.continuous_transMatrix {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) :
    Continuous (fun τ : StationaryPolicy M ↦ τ.transMatrix M) := by
  refine continuous_pi fun x ↦ continuous_pi fun y ↦ ?_
  have hc : Continuous (fun a : M.avail x ↦ (M.trans x a.1 y).toReal) :=
    continuousOn_iff_continuous_domRestrict.mp (M.trans_continuous x y)
  have heval : Continuous (fun τ : StationaryPolicy M ↦ (⟨τ.1 x, τ.2 x⟩ : M.avail x)) :=
    ((continuous_apply x).comp continuous_subtype_val).subtype_mk fun (τ : StationaryPolicy M) ↦
      τ.2 x
  exact hc.comp heval

/-- History-dependent randomized policy choosing action distributions supported in `M.avail`. -/
structure AdmissiblePolicy {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) where
  /-- Randomized action selection `PMF A` given horizon step `t` and state history. -/
  act : (t : ℕ) → (Fin (t + 1) → S) → PMF A
  mem_avail : ∀ (t : ℕ) (h : Fin (t + 1) → S) (a : A),
    act t h a ≠ 0 → a ∈ M.avail (h (Fin.last t))

/-- Embeds a deterministic stationary policy `τ : StationaryPolicy M` as an `AdmissiblePolicy`. -/
def detStationaryAdmissiblePolicy {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (τ : StationaryPolicy M) : AdmissiblePolicy M where
  act := detStationaryHistoryPolicy τ.1
  mem_avail t h a ha := by
    rw [detStationaryHistoryPolicy_apply, PMF.pure_apply] at ha
    split_ifs at ha with heq
    · subst heq; exact τ.2 _
    · exact absurd rfl ha

/-- Act map of `detStationaryAdmissiblePolicy` is `detStationaryHistoryPolicy`. -/
@[simp]
lemma detStationaryAdmissiblePolicy_act {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (τ : StationaryPolicy M) :
    (detStationaryAdmissiblePolicy M τ).act = detStationaryHistoryPolicy τ.1 := by rfl

/-- Embeds a randomized stationary policy supported in `M.avail` as an `AdmissiblePolicy`. -/
def stationaryAdmissiblePolicy {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : S → PMF A)
    (hπ : ∀ (x : S) (a : A), π x a ≠ 0 → a ∈ M.avail x) : AdmissiblePolicy M where
  act := stationaryHistoryPolicy π
  mem_avail t h a ha := by
    rw [stationaryHistoryPolicy_apply] at ha
    exact hπ (h (Fin.last t)) a ha

/-- Act map of `stationaryAdmissiblePolicy` is `stationaryHistoryPolicy`. -/
@[simp]
lemma stationaryAdmissiblePolicy_act {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : S → PMF A)
    (hπ : ∀ (x : S) (a : A), π x a ≠ 0 → a ∈ M.avail x) :
    (stationaryAdmissiblePolicy M π hπ).act = stationaryHistoryPolicy π := by rfl

/-- One-step tail shift of an admissible policy after initial state `x₀`. -/
def shiftAdmissiblePolicy {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x₀ : S) : AdmissiblePolicy M where
  act := shiftHistoryPolicy π.act x₀
  mem_avail t h a ha := by
    rw [shiftHistoryPolicy_apply] at ha
    have hmem := π.mem_avail (t + 1) (Fin.cons x₀ h) a ha
    simpa [Fin.cons_last] using hmem

/-- Act map of `shiftAdmissiblePolicy` is `shiftHistoryPolicy`. -/
@[simp]
lemma shiftAdmissiblePolicy_act {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x₀ : S) :
    (shiftAdmissiblePolicy M π x₀).act = shiftHistoryPolicy π.act x₀ := by rfl

/-- Expected positive part $\mathbb{E}_x^\pi[R(X_t, A_t)^+]$ at step `t` in `ℝ≥0∞`. -/
def compactStagePos {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) : ℝ≥0∞ :=
  ∑' h : Fin (t + 1) → S, historyPMF M.trans π.act x t h *
    ∑' a : A, π.act t h a * (M.reward (h (Fin.last t)) a).toENNReal

/-- Expected negative part $\mathbb{E}_x^\pi[R(X_t, A_t)^-]$ at step `t` in `ℝ≥0∞`. -/
def compactStageNeg {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) : ℝ≥0∞ :=
  ∑' h : Fin (t + 1) → S, historyPMF M.trans π.act x t h *
    ∑' a : A, π.act t h a * (-M.reward (h (Fin.last t)) a).toENNReal

/-- Extended-real expected total reward $\mathbb{E}_x^\pi[\sum_{t=0}^\infty R(X_t, A_t)]$. -/
def compactTotalRewardFromZero {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) : EReal :=
  ((∑' t : ℕ, compactStagePos M π x t : ℝ≥0∞) : EReal) -
    ((∑' t : ℕ, compactStageNeg M π x t : ℝ≥0∞) : EReal)

/-- Literal Eq. (20) (`variants.tex` line 152) expected total reward
$V(x, \pi) = \mathbb{E}_x^\pi[\sum_{h=1}^\infty R(X_h, A_h)]$. -/
def compactTotalReward {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) : EReal :=
  ((∑' k : ℕ, compactStagePos M π x (k + 1) : ℝ≥0∞) : EReal) -
    ((∑' k : ℕ, compactStageNeg M π x (k + 1) : ℝ≥0∞) : EReal)

lemma compactStagePos_def {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) :
    compactStagePos M π x t =
      ∑' h : Fin (t + 1) → S, historyPMF M.trans π.act x t h *
        ∑' a : A, π.act t h a * (M.reward (h (Fin.last t)) a).toENNReal := by rfl

lemma compactStageNeg_def {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) :
    compactStageNeg M π x t =
      ∑' h : Fin (t + 1) → S, historyPMF M.trans π.act x t h *
        ∑' a : A, π.act t h a * (-M.reward (h (Fin.last t)) a).toENNReal := by rfl

lemma compactTotalRewardFromZero_def {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) :
    compactTotalRewardFromZero M π x =
      ((∑' t : ℕ, compactStagePos M π x t : ℝ≥0∞) : EReal) -
        ((∑' t : ℕ, compactStageNeg M π x t : ℝ≥0∞) : EReal) := by rfl

lemma compactTotalReward_def {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) :
    compactTotalReward M π x =
      ((∑' k : ℕ, compactStagePos M π x (k + 1) : ℝ≥0∞) : EReal) -
        ((∑' k : ℕ, compactStageNeg M π x (k + 1) : ℝ≥0∞) : EReal) := by rfl

private lemma compactStageENN_zero {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (g : S → A → ℝ≥0∞) :
    (∑' h : Fin (0 + 1) → S, historyPMF M.trans π.act x 0 h *
      ∑' a : A, π.act 0 h a * g (h (Fin.last 0)) a) =
      ∑' a : A, π.act 0 (fun _ ↦ x) a * g x a := by
  rw [tsum_eq_single (fun _ : Fin (0 + 1) ↦ x)]
  · simp [historyPMF_zero, PMF.pure_apply]
  · intro h hh
    simp [historyPMF_zero, PMF.pure_apply, hh]

/-- Step-`0` formula for `compactStagePos`. -/
lemma compactStagePos_zero {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) :
    compactStagePos M π x 0 = ∑' a : A, π.act 0 (fun _ ↦ x) a * (M.reward x a).toENNReal :=
  compactStageENN_zero M π x fun s a ↦ (M.reward s a).toENNReal

/-- Step-`0` formula for `compactStageNeg`. -/
lemma compactStageNeg_zero {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) :
    compactStageNeg M π x 0 = ∑' a : A, π.act 0 (fun _ ↦ x) a * (-M.reward x a).toENNReal :=
  compactStageENN_zero M π x fun s a ↦ (-M.reward s a).toENNReal

private lemma compactStageENN_succ {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) (g : S → A → ℝ≥0∞) :
    (∑' h : Fin (t + 2) → S, historyPMF M.trans π.act x (t + 1) h *
      ∑' a : A, π.act (t + 1) h a * g (h (Fin.last (t + 1))) a) =
      ∑' a₀ : A, π.act 0 (fun _ ↦ x) a₀ *
        ∑' x₁ : S, M.trans x a₀ x₁ *
          ∑' h : Fin (t + 1) → S,
            historyPMF M.trans (shiftAdmissiblePolicy M π x).act x₁ t h *
              ∑' a : A, (shiftAdmissiblePolicy M π x).act t h a * g (h (Fin.last t)) a := by
  have hswap : ∀ h' : Fin (t + 2) → S,
      historyPMF M.trans π.act x (t + 1) h' *
          (∑' a : A, π.act (t + 1) h' a * g (h' (Fin.last (t + 1))) a) =
        ∑' a₀ : A, π.act 0 (fun _ ↦ x) a₀ *
          ∑' x₁ : S, M.trans x a₀ x₁ *
            ∑' h : Fin (t + 1) → S,
              historyPMF M.trans (shiftAdmissiblePolicy M π x).act x₁ t h *
                (PMF.pure (Fin.cons (α := fun _ ↦ S) x h) h' *
                  ∑' a : A, π.act (t + 1) h' a * g (h' (Fin.last (t + 1))) a) := by
    intro h'
    rw [historyPMF_succ_eq_cons]
    simp_rw [PMF.bind_apply, shiftAdmissiblePolicy]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a₀ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x₁ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun h ↦ ?_
    rw [mul_assoc]
  simp_rw [hswap]
  rw [tsum_comm]
  refine tsum_congr fun a₀ ↦ ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_comm]
  refine tsum_congr fun x₁ ↦ ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_comm]
  refine tsum_congr fun h ↦ ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_single (Fin.cons (α := fun _ ↦ S) x h)]
  · simp [PMF.pure_apply, Fin.cons_last, shiftAdmissiblePolicy, shiftHistoryPolicy_apply]
  · intro h' hh'
    simp [PMF.pure_apply, hh']

/-- One-step Markov recursion for `compactStagePos`. -/
lemma compactStagePos_succ {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) :
    compactStagePos M π x (t + 1) =
      ∑' a₀ : A, π.act 0 (fun _ ↦ x) a₀ *
        ∑' x₁ : S, M.trans x a₀ x₁ *
          compactStagePos M (shiftAdmissiblePolicy M π x) x₁ t :=
  compactStageENN_succ M π x t fun s a ↦ (M.reward s a).toENNReal

/-- One-step Markov recursion for `compactStageNeg`. -/
lemma compactStageNeg_succ {S A : Type*} [Fintype S] [MetricSpace A]
    (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S) (t : ℕ) :
    compactStageNeg M π x (t + 1) =
      ∑' a₀ : A, π.act 0 (fun _ ↦ x) a₀ *
        ∑' x₁ : S, M.trans x a₀ x₁ *
          compactStageNeg M (shiftAdmissiblePolicy M π x) x₁ t :=
  compactStageENN_succ M π x t fun s a ↦ (-M.reward s a).toENNReal

/-- When every admissible reward at state `x` vanishes, `compactTotalReward` (`∑_{h=1}^∞`)
coincides with `compactTotalRewardFromZero` (`∑_{t=0}^∞`). -/
theorem compactTotalReward_eq_compactTotalRewardFromZero_of_reward_zero {S A : Type*} [Fintype S]
    [MetricSpace A] (M : CompactActionMDP S A) (π : AdmissiblePolicy M) (x : S)
    (hx0 : ∀ a ∈ M.avail x, M.reward x a = 0) :
    compactTotalReward M π x = compactTotalRewardFromZero M π x := by
  have hpos0 : compactStagePos M π x 0 = 0 := by
    rw [compactStagePos_def, compactStageENN_zero M π x fun s a ↦ (M.reward s a).toENNReal]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases ha : π.act 0 (fun _ ↦ x) a = 0
    · simp [ha]
    · have hav : a ∈ M.avail x := by simpa using π.mem_avail 0 (fun _ ↦ x) a ha
      simp [hx0 a hav]
  have hneg0 : compactStageNeg M π x 0 = 0 := by
    rw [compactStageNeg_def, compactStageENN_zero M π x fun s a ↦ (-M.reward s a).toENNReal]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases ha : π.act 0 (fun _ ↦ x) a = 0
    · simp [ha]
    · have hav : a ∈ M.avail x := by simpa using π.mem_avail 0 (fun _ ↦ x) a ha
      simp [hx0 a hav]
  have hsplit_pos :
      ∑' t : ℕ, compactStagePos M π x t = ∑' k : ℕ, compactStagePos M π x (k + 1) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, hpos0, zero_add]
  have hsplit_neg :
      ∑' t : ℕ, compactStageNeg M π x t = ∑' k : ℕ, compactStageNeg M π x (k + 1) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, hneg0, zero_add]
  rw [compactTotalReward_def, compactTotalRewardFromZero_def, hsplit_pos, hsplit_neg]

/-- On finite state and finite uniform action spaces with real-valued rewards and finite positive
and negative total expectations, `compactTotalRewardFromZero` equals
`((totalReward M.trans r π.act x : ℝ) : EReal)`. -/
theorem compactTotalRewardFromZero_eq_totalReward {S A : Type*} [Fintype S] [Fintype A]
    [MetricSpace A] (M : CompactActionMDP S A) (r : S → A → ℝ)
    (hrew : ∀ x a, M.reward x a = (r x a : EReal))
    (π : AdmissiblePolicy M) (x : S)
    (hpos : ∑' t : ℕ, compactStagePos M π x t < ⊤)
    (hneg : ∑' t : ℕ, compactStageNeg M π x t < ⊤) :
    compactTotalRewardFromZero M π x =
      ((totalReward M.trans r π.act x : ℝ) : EReal) := by
  classical
  have hfin_pos : ∀ (t : ℕ) (h : Fin (t + 1) → S) (a : A),
      π.act t h a * (M.reward (h (Fin.last t)) a).toENNReal ≠ ⊤ := fun t h a ↦
    ENNReal.mul_ne_top ((π.act t h).apply_ne_top a)
      (by rw [hrew, EReal.real_coe_toENNReal]; exact ENNReal.ofReal_ne_top)
  have hfin_neg : ∀ (t : ℕ) (h : Fin (t + 1) → S) (a : A),
      π.act t h a * (-M.reward (h (Fin.last t)) a).toENNReal ≠ ⊤ := fun t h a ↦
    ENNReal.mul_ne_top ((π.act t h).apply_ne_top a)
      (by rw [hrew, ← EReal.coe_neg, EReal.real_coe_toENNReal]; exact ENNReal.ofReal_ne_top)
  have hpos_stage : ∀ t : ℕ, (compactStagePos M π x t).toReal =
      ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x t h).toReal *
        ∑ a : A, (π.act t h a).toReal * max (r (h (Fin.last t)) a) 0 := by
    intro t
    rw [compactStagePos_def]
    simp_rw [tsum_fintype]
    rw [ENNReal.toReal_sum fun h _ ↦ ENNReal.mul_ne_top ((historyPMF _ _ _ _).apply_ne_top h)
      (ENNReal.sum_ne_top.mpr fun a _ ↦ hfin_pos t h a)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun a _ ↦ hfin_pos t h a]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, hrew, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
  have hneg_stage : ∀ t : ℕ, (compactStageNeg M π x t).toReal =
      ∑ h : Fin (t + 1) → S, (historyPMF M.trans π.act x t h).toReal *
        ∑ a : A, (π.act t h a).toReal * max (-r (h (Fin.last t)) a) 0 := by
    intro t
    rw [compactStageNeg_def]
    simp_rw [tsum_fintype]
    rw [ENNReal.toReal_sum fun h _ ↦ ENNReal.mul_ne_top ((historyPMF _ _ _ _).apply_ne_top h)
      (ENNReal.sum_ne_top.mpr fun a _ ↦ hfin_neg t h a)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun a _ ↦ hfin_neg t h a]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, hrew, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ENNReal.toReal_ofReal']
  have hdiff : ∀ t : ℕ,
      (compactStagePos M π x t).toReal - (compactStageNeg M π x t).toReal =
        stageExpectedReward M.trans r π.act x t := fun t ↦ by
    rw [hpos_stage t, hneg_stage t, stageExpectedReward_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  have hs_pos : Summable fun t : ℕ ↦ (compactStagePos M π x t).toReal :=
    ENNReal.summable_toReal hpos.ne
  have hs_neg : Summable fun t : ℕ ↦ (compactStageNeg M π x t).toReal :=
    ENNReal.summable_toReal hneg.ne
  have hpos_eq : (∑' t : ℕ, compactStagePos M π x t) =
      ENNReal.ofReal (∑' t : ℕ, (compactStagePos M π x t).toReal) := by
    rw [← ENNReal.toReal_eq_toReal_iff' hpos.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.tsum_toReal_eq fun t ↦ (ne_top_of_tsum_ne_top hpos.ne t)]
  have hneg_eq : (∑' t : ℕ, compactStageNeg M π x t) =
      ENNReal.ofReal (∑' t : ℕ, (compactStageNeg M π x t).toReal) := by
    rw [← ENNReal.toReal_eq_toReal_iff' hneg.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.tsum_toReal_eq fun t ↦ (ne_top_of_tsum_ne_top hneg.ne t)]
  rw [compactTotalRewardFromZero_def, hpos_eq, hneg_eq,
    EReal.coe_ennreal_ofReal, max_eq_left (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    EReal.coe_ennreal_ofReal, max_eq_left (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ← EReal.coe_sub, ← hs_pos.tsum_sub hs_neg]
  simp_rw [hdiff, ← totalReward_def]

end CompactActionDefs

/-! ### Literal `h = 1` Summation Counterexample (`Eq. (20)`) -/

section LiteralFromOneCounterexample

private inductive LitBool : Type
  | ff : LitBool
  | tt : LitBool
  deriving DecidableEq

private local instance instNonemptyLitBool : Nonempty LitBool := ⟨.ff⟩

private local instance instFintypeLitBool : Fintype LitBool :=
  ⟨{.ff, .tt}, fun a ↦ by cases a <;> simp⟩

private local instance instMetricSpaceLitBool : MetricSpace LitBool :=
  MetricSpace.induced (fun b : LitBool ↦ match b with | .ff => (0 : ℝ) | .tt => 1)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all) (inferInstance : MetricSpace ℝ)

private local instance instDiscreteTopologyLitBool : DiscreteTopology LitBool :=
  discreteTopology_iff_isOpen_singleton.mpr fun b ↦ by
    have hb : ({b} : Set LitBool) = Metric.ball b (1 / 2) := by
      ext c
      cases b <;> cases c <;> simp [Metric.ball, dist] <;> norm_num
    rw [hb]
    exact Metric.isOpen_ball

private lemma sum_litBool {M : Type*} [AddCommMonoid M] (f : LitBool → M) :
    ∑ a : LitBool, f a = f .ff + f .tt := by
  change ∑ a ∈ ({.ff, .tt} : Finset LitBool), f a = f .ff + f .tt
  rw [Finset.sum_pair (by intro hc; cases hc)]

private def litKernel : Fin 2 → LitBool → PMF (Fin 2)
  | 0, .ff => PMF.pure 1
  | 0, .tt => PMF.pure 0
  | 1, _ => PMF.pure 1

private def litReward : Fin 2 → LitBool → EReal
  | 0, .ff => (1 : ℝ)
  | 0, .tt => (-10 : ℝ)
  | 1, _ => (0 : ℝ)

private lemma litReward_pos_ff : (litReward 0 .ff).toENNReal = 1 := by
  rw [litReward, EReal.real_coe_toENNReal, ENNReal.ofReal_one]

private lemma litReward_pos_tt : (litReward 0 .tt).toENNReal = 0 := by
  rw [litReward, EReal.real_coe_toENNReal, ENNReal.ofReal_of_nonpos (by norm_num)]

private lemma litReward_neg_ff : (-litReward 0 .ff).toENNReal = 0 := by
  rw [litReward, ← EReal.coe_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_of_nonpos (by norm_num)]

private lemma litReward_neg_tt : (-litReward 0 .tt).toENNReal = 10 := by
  rw [litReward, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
  norm_num

private def litMDP : CompactActionMDP (Fin 2) LitBool where
  avail _ := Set.univ
  avail_nonempty _ := Set.univ_nonempty
  avail_compact _ := isCompact_univ
  trans := litKernel
  trans_continuous _ _ := continuous_of_discreteTopology.continuousOn
  reward := litReward
  reward_lt_top x a _ := by
    fin_cases x <;> cases a <;> dsimp [litReward] <;> exact EReal.coe_lt_top _
  reward_usc _ := continuous_of_discreteTopology.continuousOn.upperSemicontinuousOn

private lemma lit_stagePos_sum_le_one (π : AdmissiblePolicy litMDP) (x : Fin 2) :
    ∀ N : ℕ, ∑ t ∈ Finset.range N, compactStagePos litMDP π x t ≤ 1 := by
  have hsum_pos_eq : ∀ t : ℕ,
      compactStagePos litMDP π x t =
        ∑ h : Fin (t + 1) → Fin 2, historyPMF litMDP.trans π.act x t h *
          (if h (Fin.last t) = 0 then π.act t h .ff else 0) := fun t ↦ by
    rw [compactStagePos_def, tsum_fintype]
    refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
    rw [tsum_fintype, sum_litBool]
    have hlast : h (Fin.last t) = 0 ∨ h (Fin.last t) = 1 := by omega
    rcases hlast with hl | hl
    · simp [hl, litMDP, litReward_pos_ff, litReward_pos_tt]
    · simp [hl, litMDP, litReward]
  have hprob1 : ∀ t : ℕ,
      (∑ h : Fin (t + 1) → Fin 2,
        if h (Fin.last t) = 1 then historyPMF litMDP.trans π.act x t h else (0 : ℝ≥0∞)) =
      (if x = 1 then (1 : ℝ≥0∞) else 0) +
        ∑ s ∈ Finset.range t, compactStagePos litMDP π x s := fun t ↦ by
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ x)]
      · simp [historyPMF_zero, PMF.pure_apply]
      · intro h _ hh
        simp [historyPMF_zero, PMF.pure_apply, hh]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    | succ t ih =>
      have hstep :
          ∑ h' : Fin (t + 2) → Fin 2,
              (if h' (Fin.last (t + 1)) = 1 then historyPMF litMDP.trans π.act x (t + 1) h'
                else 0) =
            (∑ h : Fin (t + 1) → Fin 2,
              if h (Fin.last t) = 1 then historyPMF litMDP.trans π.act x t h else 0) +
            compactStagePos litMDP π x t := by
        have hswap :
            ∑ h' : Fin (t + 2) → Fin 2,
              (if h' (Fin.last (t + 1)) = 1 then historyPMF litMDP.trans π.act x (t + 1) h'
                else 0) =
            ∑ h : Fin (t + 1) → Fin 2, historyPMF litMDP.trans π.act x t h *
              ∑ a : LitBool, π.act t h a *
                ∑ y : Fin 2, litMDP.trans (h (Fin.last t)) a y *
                  (if y = 1 then (1 : ℝ≥0∞) else 0) := by
          have h1 : ∀ h' : Fin (t + 2) → Fin 2,
              (if h' (Fin.last (t + 1)) = 1 then historyPMF litMDP.trans π.act x (t + 1) h'
                else 0) =
              ∑ h : Fin (t + 1) → Fin 2, historyPMF litMDP.trans π.act x t h *
                ∑ a : LitBool, π.act t h a *
                  ∑ y : Fin 2, litMDP.trans (h (Fin.last t)) a y *
                    (if h' (Fin.last (t + 1)) = 1 then
                      PMF.pure (Fin.snoc (α := fun _ ↦ Fin 2) h y) h' else 0) := fun h' ↦ by
            rw [historyPMF_succ]
            simp only [PMF.bind_apply, tsum_fintype]
            split_ifs with hh'
            · rfl
            · simp
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single (Fin.snoc (α := fun _ ↦ Fin 2) h y)]
          · simp [Fin.snoc_last, PMF.pure_apply]
          · intro h' _ hh'
            simp [PMF.pure_apply, hh']
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        rw [hswap, hsum_pos_eq t, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hlast : h (Fin.last t) = 0 ∨ h (Fin.last t) = 1 := by omega
        rcases hlast with hl | hl
        · have hf : ∑ y : Fin 2, litMDP.trans 0 .ff y * (if y = 1 then (1 : ℝ≥0∞) else 0) = 1 :=
            by simp [litMDP, litKernel, PMF.pure_apply]
          have ht : ∑ y : Fin 2, litMDP.trans 0 .tt y * (if y = 1 then (1 : ℝ≥0∞) else 0) = 0 :=
            by simp [litMDP, litKernel, PMF.pure_apply]
          simp only [hl, Fin.zero_ne_one, ↓reduceIte, zero_add, sum_litBool, hf, ht,
            mul_one, mul_zero, add_comm]
        · have h1 : ∀ a : LitBool,
              ∑ y : Fin 2, litMDP.trans 1 a y * (if y = 1 then (1 : ℝ≥0∞) else 0) = 1 :=
            fun a ↦ by simp [litMDP, litKernel, PMF.pure_apply]
          have hsum1 : π.act t h .ff + π.act t h .tt = 1 := by
            simpa [tsum_fintype, sum_litBool] using (π.act t h).tsum_coe
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [hl, h10, ↓reduceIte, sum_litBool, h1, mul_one, hsum1, mul_zero, add_zero]
      rw [hstep, ih, add_assoc, ← Finset.sum_range_succ]
  intro N
  calc
    ∑ t ∈ Finset.range N, compactStagePos litMDP π x t
      ≤ (if x = 1 then (1 : ℝ≥0∞) else 0) +
          ∑ t ∈ Finset.range N, compactStagePos litMDP π x t := le_add_self
    _ = ∑ h : Fin (N + 1) → Fin 2,
          if h (Fin.last N) = 1 then historyPMF litMDP.trans π.act x N h else 0 :=
        (hprob1 N).symm
    _ ≤ ∑ h : Fin (N + 1) → Fin 2, historyPMF litMDP.trans π.act x N h :=
        Finset.sum_le_sum fun h _ ↦ by split_ifs <;> simp
    _ = 1 := by rw [← (historyPMF litMDP.trans π.act x N).tsum_coe, tsum_fintype]

private def litOptPolicy : AdmissiblePolicy litMDP where
  act t _ := if t = 0 then PMF.pure .tt else PMF.pure .ff
  mem_avail _ _ _ _ := Set.mem_univ _

private lemma litOptPolicy_val : compactTotalReward litMDP litOptPolicy 0 = (1 : ℝ) := by
  have hhist0 : historyPMF litMDP.trans litOptPolicy.act 0 0 = PMF.pure (fun _ ↦ 0) := by
    rw [historyPMF_zero]
  have hhist1 : historyPMF litMDP.trans litOptPolicy.act 0 1 = PMF.pure (fun _ ↦ 0) := by
    rw [historyPMF_succ, hhist0, PMF.pure_bind]
    change ((if (0 : ℕ) = 0 then PMF.pure LitBool.tt else PMF.pure LitBool.ff).bind _) = _
    simp only [↓reduceIte, PMF.pure_bind]
    have hk : litMDP.trans 0 .tt = PMF.pure 0 := rfl
    rw [hk, PMF.pure_bind]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hhist2 : historyPMF litMDP.trans litOptPolicy.act 0 2 =
      PMF.pure (Fin.snoc (α := fun _ ↦ Fin 2) (fun _ : Fin 2 ↦ 0) 1) := by
    rw [historyPMF_succ, hhist1, PMF.pure_bind]
    change ((if (1 : ℕ) = 0 then PMF.pure LitBool.tt else PMF.pure LitBool.ff).bind _) = _
    simp only [one_ne_zero, ↓reduceIte, PMF.pure_bind]
    have hk : litMDP.trans 0 .ff = PMF.pure 1 := rfl
    rw [hk, PMF.pure_bind]
  have hhist_ge2 : ∀ k : ℕ,
      ∃ h₀ : Fin (k + 3) → Fin 2,
        historyPMF litMDP.trans litOptPolicy.act 0 (k + 2) = PMF.pure h₀ ∧
          h₀ (Fin.last (k + 2)) = 1 := by
    intro k
    induction k with
    | zero =>
      exact ⟨Fin.snoc (fun _ : Fin 2 ↦ 0) 1, hhist2, Fin.snoc_last _ _⟩
    | succ k ih =>
      obtain ⟨h₀, hh₀, hlast⟩ := ih
      refine ⟨Fin.snoc h₀ 1, ?_, Fin.snoc_last _ _⟩
      rw [historyPMF_succ, hh₀, PMF.pure_bind]
      change ((if (k + 2 : ℕ) = 0 then PMF.pure LitBool.tt else PMF.pure LitBool.ff).bind _) = _
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, PMF.pure_bind]
      rw [hlast]
      have hk : litMDP.trans 1 .ff = PMF.pure 1 := rfl
      rw [hk, PMF.pure_bind]
  have hpos1 : compactStagePos litMDP litOptPolicy 0 1 = 1 := by
    rw [compactStagePos_def, hhist1, tsum_eq_single (fun _ ↦ (0 : Fin 2))]
    · simp [PMF.pure_apply, litOptPolicy, litMDP, litReward_pos_ff]
    · intro h hh; simp [PMF.pure_apply, hh]
  have hneg1 : compactStageNeg litMDP litOptPolicy 0 1 = 0 := by
    rw [compactStageNeg_def, hhist1, tsum_eq_single (fun _ ↦ (0 : Fin 2))]
    · simp [PMF.pure_apply, litOptPolicy, litMDP, litReward]
    · intro h hh; simp [PMF.pure_apply, hh]
  have hpos_ge2 : ∀ k : ℕ, compactStagePos litMDP litOptPolicy 0 (k + 2) = 0 := fun k ↦ by
    obtain ⟨h₀, hh₀, hlast⟩ := hhist_ge2 k
    rw [compactStagePos_def, hh₀, tsum_eq_single h₀]
    · simp [PMF.pure_apply, hlast, litMDP, litReward]
    · intro h hh; simp [PMF.pure_apply, hh]
  have hneg_ge2 : ∀ k : ℕ, compactStageNeg litMDP litOptPolicy 0 (k + 2) = 0 := fun k ↦ by
    obtain ⟨h₀, hh₀, hlast⟩ := hhist_ge2 k
    rw [compactStageNeg_def, hh₀, tsum_eq_single h₀]
    · simp [PMF.pure_apply, hlast, litMDP, litReward]
    · intro h hh; simp [PMF.pure_apply, hh]
  have hsum_pos : ∑' k : ℕ, compactStagePos litMDP litOptPolicy 0 (k + 1) = 1 := by
    rw [tsum_eq_single 0]
    · exact hpos1
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact hpos_ge2 m
  have hsum_neg : ∑' k : ℕ, compactStageNeg litMDP litOptPolicy 0 (k + 1) = 0 := by
    rw [tsum_eq_zero_iff]
    intro k
    rcases k with _ | m
    · exact hneg1
    · exact hneg_ge2 m
  simp [compactTotalReward_def, hsum_pos, hsum_neg]

/-- **Counterexample for literal Eq. (20) (`∑_{h=1}^∞`) indexing**: on a finite 2-state, 2-action
MDP satisfying every hypothesis of Theorem 1 (compact discrete metric action space, continuous
transitions, continuous real rewards, continuous `numPosRecurrentClasses`, and uniformly finite
total positive reward `≤ 1`), literal `h = 1` summation (`compactTotalReward`) fails stationary
optimality even against all randomized stationary policies whenever `R(X_0, ·) ≠ 0`. -/
theorem exists_finite_compact_no_optimal_stationary_from_one :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : Type) (_ : MetricSpace A)
      (M : CompactActionMDP S A),
      Continuous (fun τ : StationaryPolicy M ↦ numPosRecurrentClasses (τ.transMatrix M)) ∧
      (∀ (x : S) (π : AdmissiblePolicy M), ∑' t : ℕ, compactStagePos M π x t < ⊤) ∧
      ∃ (x₀ : S) (π₀ : AdmissiblePolicy M),
        ∀ (πs : S → PMF A) (hπs : ∀ x a, πs x a ≠ 0 → a ∈ M.avail x),
          compactTotalReward M (stationaryAdmissiblePolicy M πs hπs) x₀ <
            compactTotalReward M π₀ x₀ := by
  refine ⟨Fin 2, inferInstance, inferInstance, LitBool, instMetricSpaceLitBool, litMDP,
    continuous_of_discreteTopology, fun x π ↦ ?_, 0, litOptPolicy, fun πs hπs ↦ ?_⟩
  · have hle : ∑' t : ℕ, compactStagePos litMDP π x t ≤ 1 := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le (lit_stagePos_sum_le_one π x)
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  · rw [litOptPolicy_val]
    let π := stationaryAdmissiblePolicy litMDP πs hπs
    have hprob0 : ∀ t : ℕ,
        (∑ h : Fin (t + 1) → Fin 2,
          if h (Fin.last t) = 0 then historyPMF litMDP.trans π.act 0 t h else 0) =
          (πs 0 .tt) ^ t := by
      intro t
      induction t with
      | zero =>
        rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 2))]
        · simp [historyPMF_zero, PMF.pure_apply]
        · intro h _ hh
          simp [historyPMF_zero, PMF.pure_apply, hh]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      | succ t ih =>
        have hswap :
            ∑ h' : Fin (t + 2) → Fin 2,
              (if h' (Fin.last (t + 1)) = 0 then historyPMF litMDP.trans π.act 0 (t + 1) h'
                else 0) =
            ∑ h : Fin (t + 1) → Fin 2, historyPMF litMDP.trans π.act 0 t h *
              ∑ a : LitBool, π.act t h a *
                ∑ y : Fin 2, litMDP.trans (h (Fin.last t)) a y *
                  (if y = 0 then (1 : ℝ≥0∞) else 0) := by
          have h1 : ∀ h' : Fin (t + 2) → Fin 2,
              (if h' (Fin.last (t + 1)) = 0 then historyPMF litMDP.trans π.act 0 (t + 1) h'
                else 0) =
              ∑ h : Fin (t + 1) → Fin 2, historyPMF litMDP.trans π.act 0 t h *
                ∑ a : LitBool, π.act t h a *
                  ∑ y : Fin 2, litMDP.trans (h (Fin.last t)) a y *
                    (if h' (Fin.last (t + 1)) = 0 then
                      PMF.pure (Fin.snoc (α := fun _ ↦ Fin 2) h y) h' else 0) := fun h' ↦ by
            rw [historyPMF_succ]
            simp only [PMF.bind_apply, tsum_fintype]
            split_ifs with hh'
            · rfl
            · simp
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single (Fin.snoc (α := fun _ ↦ Fin 2) h y)]
          · simp [Fin.snoc_last, PMF.pure_apply]
          · intro h' _ hh'; simp [PMF.pure_apply, hh']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hswap]
        have hterm : ∀ h : Fin (t + 1) → Fin 2,
            historyPMF litMDP.trans π.act 0 t h *
              ∑ a : LitBool, π.act t h a *
                ∑ y : Fin 2, litMDP.trans (h (Fin.last t)) a y *
                  (if y = 0 then (1 : ℝ≥0∞) else 0) =
              (if h (Fin.last t) = 0 then historyPMF litMDP.trans π.act 0 t h else 0) *
                πs 0 .tt := fun h ↦ by
          have hlast : h (Fin.last t) = 0 ∨ h (Fin.last t) = 1 := by omega
          rcases hlast with hl | hl
          · have hf : ∑ y : Fin 2, litMDP.trans 0 .ff y * (if y = 0 then (1 : ℝ≥0∞) else 0) = 0 :=
              by simp [litMDP, litKernel, PMF.pure_apply]
            have ht : ∑ y : Fin 2, litMDP.trans 0 .tt y * (if y = 0 then (1 : ℝ≥0∞) else 0) = 1 :=
              by simp [litMDP, litKernel, PMF.pure_apply]
            simp only [hl, ↓reduceIte, sum_litBool, hf, ht, mul_zero, mul_one, zero_add,
              π, stationaryAdmissiblePolicy, stationaryHistoryPolicy_apply]
          · have ha : ∀ a : LitBool,
                ∑ y : Fin 2, litMDP.trans 1 a y * (if y = 0 then (1 : ℝ≥0∞) else 0) = 0 :=
              fun a ↦ by simp [litMDP, litKernel, PMF.pure_apply]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [hl, h10, ↓reduceIte, zero_mul, sum_litBool, ha, mul_zero, add_zero]
        simp_rw [hterm, ← Finset.sum_mul, ih, pow_succ]
    have hpos_t : ∀ t : ℕ, compactStagePos litMDP π 0 t = (πs 0 .tt) ^ t * πs 0 .ff := by
      intro t
      rw [compactStagePos_def, tsum_fintype]
      have hterm : ∀ h : Fin (t + 1) → Fin 2,
          historyPMF litMDP.trans π.act 0 t h *
            ∑' a : LitBool, π.act t h a * (litMDP.reward (h (Fin.last t)) a).toENNReal =
            (if h (Fin.last t) = 0 then historyPMF litMDP.trans π.act 0 t h else 0) *
              πs 0 .ff := fun h ↦ by
        rw [tsum_fintype, sum_litBool]
        have hlast : h (Fin.last t) = 0 ∨ h (Fin.last t) = 1 := by omega
        rcases hlast with hl | hl
        · simp [hl, litMDP, litReward_pos_ff, litReward_pos_tt, π, stationaryAdmissiblePolicy]
        · simp [hl, litMDP, litReward]
      simp_rw [hterm, ← Finset.sum_mul, hprob0 t]
    have hneg_t : ∀ t : ℕ,
        compactStageNeg litMDP π 0 t = (πs 0 .tt) ^ (t + 1) * (10 : ℝ≥0∞) := by
      intro t
      rw [compactStageNeg_def, tsum_fintype]
      have hterm : ∀ h : Fin (t + 1) → Fin 2,
          historyPMF litMDP.trans π.act 0 t h *
            ∑' a : LitBool, π.act t h a * (-litMDP.reward (h (Fin.last t)) a).toENNReal =
            (if h (Fin.last t) = 0 then historyPMF litMDP.trans π.act 0 t h else 0) *
              (πs 0 .tt * (10 : ℝ≥0∞)) := fun h ↦ by
        rw [tsum_fintype, sum_litBool]
        have hlast : h (Fin.last t) = 0 ∨ h (Fin.last t) = 1 := by omega
        rcases hlast with hl | hl
        · simp [hl, litMDP, litReward_neg_ff, litReward_neg_tt, π, stationaryAdmissiblePolicy]
        · simp [hl, litMDP, litReward]
      simp_rw [hterm, ← Finset.sum_mul, hprob0 t, pow_succ, mul_assoc]
    let p : ℝ := (πs 0 .ff).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      have : πs 0 .ff ≤ 1 := (πs 0).coe_le_one .ff
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
    have hq_eq : (πs 0 .tt).toReal = 1 - p := by
      have hsum1 : ∑ a : LitBool, (πs 0 a).toReal = 1 := PMF.sum_toReal_eq_one (πs 0)
      rw [sum_litBool] at hsum1
      dsimp [p]
      linarith
    have hq_coe : πs 0 .tt = ENNReal.ofReal (1 - p) := by
      rw [← hq_eq, ENNReal.ofReal_toReal ((πs 0).apply_ne_top .tt)]
    have hp_coe : πs 0 .ff = ENNReal.ofReal p :=
      (ENNReal.ofReal_toReal ((πs 0).apply_ne_top .ff)).symm
    by_cases hpzero : p = 0
    · have hq1 : πs 0 .tt = 1 := by rw [hq_coe, hpzero, sub_zero, ENNReal.ofReal_one]
      have hneg_inf : ∑' k : ℕ, compactStageNeg litMDP π 0 (k + 1) = ⊤ := by
        simp_rw [hneg_t, hq1, one_pow, one_mul]
        exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
      have hpos_lt : ∑' k : ℕ, compactStagePos litMDP π 0 (k + 1) < ⊤ := by
        have hle : ∑' k : ℕ, compactStagePos litMDP π 0 (k + 1) ≤ 1 := by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun N ↦ ?_
          calc
            ∑ k ∈ Finset.range N, compactStagePos litMDP π 0 (k + 1)
              ≤ ∑ t ∈ Finset.range (N + 1), compactStagePos litMDP π 0 t := by
                rw [Finset.sum_range_succ']
                exact le_self_add
            _ ≤ 1 := lit_stagePos_sum_le_one π 0 (N + 1)
        exact lt_of_le_of_lt hle ENNReal.one_lt_top
      rw [compactTotalReward_def, hneg_inf, EReal.coe_ennreal_top]
      have hne : ((∑' k : ℕ, compactStagePos litMDP π 0 (k + 1) : ℝ≥0∞) : EReal) ≠ ⊤ := by
        simpa using hpos_lt.ne
      rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact EReal.bot_lt_coe 1
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpzero)
      by_cases hphalf : p ≤ 1 / 2
      · have hle_term : ∀ k : ℕ,
            compactStagePos litMDP π 0 (k + 1) ≤ compactStageNeg litMDP π 0 (k + 1) := fun k ↦ by
          rw [hpos_t, hneg_t, pow_succ (πs 0 .tt) (k + 1), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [hp_coe, hq_coe, show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
            ← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hle_sum : ∑' k : ℕ, compactStagePos litMDP π 0 (k + 1) ≤
            ∑' k : ℕ, compactStageNeg litMDP π 0 (k + 1) := tsum_le_tsum hle_term
        rw [compactTotalReward_def]
        have hle0 : ((∑' k : ℕ, compactStagePos litMDP π 0 (k + 1) : ℝ≥0∞) : EReal) -
            ((∑' k : ℕ, compactStageNeg litMDP π 0 (k + 1) : ℝ≥0∞) : EReal) ≤ 0 :=
          EReal.sub_nonpos.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_sum)
        exact lt_of_le_of_lt hle0 (EReal.coe_lt_coe_iff.mpr one_pos)
      · have hpgt : 1 / 2 < p := lt_of_not_ge hphalf
        have hq_nn : 0 ≤ 1 - p := by linarith
        have hq_lt1 : 1 - p < 1 := by linarith
        have hgeom : (∑' k : ℕ, compactStagePos litMDP π 0 (k + 1)) = ENNReal.ofReal (1 - p) := by
          have hpow_coe : ∀ k : ℕ,
              compactStagePos litMDP π 0 (k + 1) = ENNReal.ofReal ((1 - p) ^ (k + 1) * p) :=
            fun k ↦ by
              rw [hpos_t, hq_coe, hp_coe, ← ENNReal.ofReal_pow hq_nn,
                ← ENNReal.ofReal_mul (pow_nonneg hq_nn _)]
          simp_rw [hpow_coe]
          have hs : Summable fun k : ℕ ↦ (1 - p) ^ (k + 1) * p :=
            ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (1 - p)).mul_right p |>.congr
              fun k ↦ by rw [pow_succ']
          have hsum_val : ∑' k : ℕ, (1 - p) ^ (k + 1) * p = 1 - p := by
            have h1 : ∑' k : ℕ, (1 - p) ^ (k + 1) * p =
                (1 - p) * p * ∑' k : ℕ, (1 - p) ^ k := by
              rw [← tsum_mul_left]
              refine tsum_congr fun k ↦ ?_
              rw [pow_succ']
              ring
            rw [h1, tsum_geometric_of_lt_one hq_nn hq_lt1]
            have hp0' : p ≠ 0 := hp_pos.ne'
            field_simp [hp0']
            ring
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (pow_nonneg hq_nn _) hp0) hs,
            hsum_val]
        rw [compactTotalReward_def, hgeom, EReal.coe_ennreal_ofReal, max_eq_left hq_nn]
        have hle_pos : ((1 - p : ℝ) : EReal) -
            ((∑' k : ℕ, compactStageNeg litMDP π 0 (k + 1) : ℝ≥0∞) : EReal) ≤
            ((1 - p : ℝ) : EReal) := by
          simpa using EReal.sub_le_sub (le_refl _) (EReal.coe_ennreal_nonneg _)
        exact lt_of_le_of_lt hle_pos (EReal.coe_lt_coe_iff.mpr (by linarith))

end LiteralFromOneCounterexample

end Papers.arxiv_2110_09917

end
end
