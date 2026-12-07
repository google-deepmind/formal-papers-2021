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

public import Papers.arxiv_2110_09917.ProblemFormulation
public import Papers.arxiv_2110_09917.TotalRewardMdp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Infinite-Horizon RSPD Formulation, Lemma 4 Repair, and Countable-MDP Counterexample

Formalizes the infinite-horizon risk-aware package delivery problem (`IHRSPD`), establishes finite
expected reward under strict riskiness alongside the counterexample at $\rho_i = 1$, defines
expected total reward over uniform state-action spaces (specializing Definition 4), proves a
finite-state, finite-action Blackwell deterministic stationary optimality substitute sufficient for
`MIHRSPD`, and constructs an explicit countable-state unichain MDP disproving the unguarded
denumerable-state statement of Theorem 1.

## Main declarations

* `Papers.arxiv_2110_09917.ihrReachProb`,
  `Papers.arxiv_2110_09917.ihrExpectedReward`,
  `Papers.arxiv_2110_09917.ihrPartialSum`: infinite-horizon epoch reachability
  probabilities, expected total reward series, and finite-horizon partial sums.
* `Papers.arxiv_2110_09917.ihrExpectedReward_not_summable_of_survProb_one`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_summable`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_le_bound`: counterexample showing divergence
  when $\rho_i = 1$, and repaired Lemma 4 under `IsStrictlyRisky`.
* `Papers.arxiv_2110_09917.countableStageExpectedReward`,
  `Papers.arxiv_2110_09917.countableTotalReward`,
  `Papers.arxiv_2110_09917.finite_action_stationary_optimal_totalReward`,
  `Papers.arxiv_2110_09917.exists_countable_unichain_no_optimal_stationary_policy`:
  uniform-action total-reward MDP definitions, finite-state finite-action Blackwell stationary
  optimality, and countable unichain counterexample (with compact discrete metric action space
  `Bool`, continuous transitions and rewards, unique absorbing recurrent class `{none}`, and
  summable total rewards $< 1$ for all policies and initial states, yet no optimal stationary
  policy).

## Source correspondence

Corresponds to the first half of Subsection III-B (`variants.tex` lines 104–157 and 211–222) of
`arXiv:2110.09917v1`:
* Problem 2 (`variants.tex` lines 110–117, Eq. (18)): `ihrReachProb`, `ihrExpectedReward`,
  `ihrPartialSum_eq_totalExpectedReward`.
* Lemma 4 (`variants.tex` lines 121–140, Eq. (19)): counterexample
  `ihrExpectedReward_not_summable_of_survProb_one`, repaired statements
  `ihrExpectedReward_summable` and `ihrExpectedReward_le_bound`.
* Definition 4 (`variants.tex` lines 149–155, Eq. (20)) and uniform-action specialization:
  `countableStageExpectedReward`, `countableTotalReward` (see `CompactActionMdp.lean` and
  `CompactActionTheorem1.lean` for the full compact-metric state-dependent `A(x) ⊂ A`,
  extended-real `[−∞, ∞)`, `N^τ`-continuous formulation of Definitions 3–4 and Theorem 1).
* Cited external Theorem 1 (`variants.tex` lines 213–222, Cavazos-Cadena–Feinberg–Montes-De-Oca
  2000): countable unichain disproof `exists_countable_unichain_no_optimal_stationary_policy` and
  finite-state finite-action Blackwell theorem `finite_action_stationary_optimal_totalReward`
  (see `CompactActionTheorem1.lean` for the full compact-metric Theorem 1).

## Formalization Notes

* Lemma 4 (`variants.tex` lines 121–140) requires `P.IsStrictlyRisky`
  ($\forall i, \rho_i < 1$); at $\rho_i = 1$ (permitted by Section II), a stationary singleton plan
  has constant epoch reward $r_i > 0$ and diverges
  (`ihrExpectedReward_not_summable_of_survProb_one`).
* Theorem 1 (`variants.tex` lines 213–222), citing Cavazos-Cadena–Feinberg–Montes-De-Oca
  (2000), omits finite state space and stage-reward summability; on denumerable `Option ℕ` with
  compact `Bool` actions, continuous transitions/rewards, unique absorbing class `{none}`, and
  uniformly summable total rewards $< 1$, no optimal stationary policy exists
  (`exists_countable_unichain_no_optimal_stationary_policy`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2110_09917

/-! ### Problem 2 (`IHRSPD`) and Lemma 4 (Repaired + Counterexample) -/

section IHRSPDFormulation

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Survival probability $P(\alpha_h = 1) = \prod_{l < h} \bar{\rho}(\mathcal{C}_l)$ of reaching
epoch `h : ℕ` under an infinite-horizon plan `C : ℕ → EpochPlan ι`. -/
def ihrReachProb (C : ℕ → EpochPlan ι) (h : ℕ) : ℝ :=
  ∏ l ∈ Finset.range h, epochSurvProb P (C l).1

lemma ihrReachProb_def (C : ℕ → EpochPlan ι) (h : ℕ) :
    ihrReachProb P C h = ∏ l ∈ Finset.range h, epochSurvProb P (C l).1 := by rfl

@[simp]
lemma ihrReachProb_zero (C : ℕ → EpochPlan ι) : ihrReachProb P C 0 = 1 := by
  simp [ihrReachProb_def]

/-- Recursive step `ihrReachProb P C (h + 1) = ihrReachProb P C h * epochSurvProb P (C h).1`. -/
lemma ihrReachProb_succ (C : ℕ → EpochPlan ι) (h : ℕ) :
    ihrReachProb P C (h + 1) = ihrReachProb P C h * epochSurvProb P (C h).1 := by
  rw [ihrReachProb_def, Finset.prod_range_succ, ← ihrReachProb_def]

/-- Nonnegativity of `ihrReachProb`. -/
lemma ihrReachProb_nonneg (C : ℕ → EpochPlan ι) (h : ℕ) : 0 ≤ ihrReachProb P C h :=
  Finset.prod_nonneg fun l _ ↦ epochSurvProb_nonneg P (C l).1

/-- Upper bound `ihrReachProb P C h ≤ 1`. -/
lemma ihrReachProb_le_one (C : ℕ → EpochPlan ι) (h : ℕ) : ihrReachProb P C h ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ ↦ epochSurvProb_nonneg P (C l).1)
    fun l _ ↦ epochSurvProb_le_one P (C l).1

/-- Under a stationary plan `fun _ ↦ C`, reachability probability decays as $\bar{\rho}(C)^h$. -/
@[simp]
lemma ihrReachProb_const (C : EpochPlan ι) (h : ℕ) :
    ihrReachProb P (fun _ ↦ C) h = epochSurvProb P C.1 ^ h := by
  simp [ihrReachProb_def, Finset.prod_const]

/-- Infinite-horizon expected total reward
$E(\mathcal{C}) = \sum_{h=0}^\infty E(\mathcal{C}_h \mid \alpha_h = 1)\,P(\alpha_h = 1)$. -/
def ihrExpectedReward (C : ℕ → EpochPlan ι) : ℝ :=
  ∑' h : ℕ, epochExpectedReward P (C h).1 * ihrReachProb P C h

lemma ihrExpectedReward_def (C : ℕ → EpochPlan ι) :
    ihrExpectedReward P C = ∑' h : ℕ, epochExpectedReward P (C h).1 * ihrReachProb P C h := by rfl

/-- Finite-horizon $N$-epoch partial sum of `ihrExpectedReward`. -/
def ihrPartialSum (C : ℕ → EpochPlan ι) (N : ℕ) : ℝ :=
  ∑ h ∈ Finset.range N, epochExpectedReward P (C h).1 * ihrReachProb P C h

lemma ihrPartialSum_def (C : ℕ → EpochPlan ι) (N : ℕ) :
    ihrPartialSum P C N =
      ∑ h ∈ Finset.range N, epochExpectedReward P (C h).1 * ihrReachProb P C h := by rfl

/-- Coincidence between `ihrPartialSum P C N` and finite-horizon `totalExpectedReward` on
`fun h : Fin N ↦ C h.1`. -/
theorem ihrPartialSum_eq_totalExpectedReward (C : ℕ → EpochPlan ι) (N : ℕ) :
    ihrPartialSum P C N = totalExpectedReward P (fun h : Fin N ↦ C h.1) := by
  rw [ihrPartialSum, totalExpectedReward_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 1
  rw [ihrReachProb_def, epochReachProb_def]
  refine Finset.prod_bij (fun (l : ℕ) (hl : l ∈ Finset.range h.1) ↦
      (⟨l, (Finset.mem_range.mp hl).trans h.isLt⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hl)⟩
  · intro a _ b _ hab
    exact congrArg Fin.val hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hb
    exact ⟨b.1, Finset.mem_range.mpr hb, Fin.ext rfl⟩
  · intro l _
    rfl

/-- Partial sums `ihrPartialSum P C N` converge to `ihrExpectedReward P C` whenever the stage
series is summable. -/
theorem tendsto_ihrPartialSum_ihrExpectedReward {C : ℕ → EpochPlan ι}
    (hsumm : Summable fun h : ℕ ↦ epochExpectedReward P (C h).1 * ihrReachProb P C h) :
    Filter.Tendsto (ihrPartialSum P C) Filter.atTop (𝓝 (ihrExpectedReward P C)) :=
  hsumm.hasSum.tendsto_sum_nat

end IHRSPDFormulation

section Lemma4ErratumAndRepair

/-- Counterexample without strict riskiness: allowing $\rho_0 = 1$ (within $\rho_i \in [0, 1]$)
yields a valid `PackageDeliveryProblem` whose stationary singleton plan has constant stage reward
$1$ and diverges. -/
theorem ihrExpectedReward_not_summable_of_survProb_one :
    ∃ (P : PackageDeliveryProblem (Fin 1)) (C : ℕ → EpochPlan (Fin 1)),
      ¬ Summable fun h : ℕ ↦ epochExpectedReward P (C h).1 * ihrReachProb P C h := by
  let P : PackageDeliveryProblem (Fin 1) :=
    { reward := fun _ ↦ 1
      survProb := fun _ ↦ 1
      failureCost := 0
      reward_pos := fun _ ↦ one_pos
      survProb_nonneg := fun _ ↦ zero_le_one
      survProb_le_one := fun _ ↦ le_rfl
      failureCost_nonneg := le_rfl }
  let C : ℕ → EpochPlan (Fin 1) := fun _ ↦ singletonEpochPlan 0
  refine ⟨P, C, ?_⟩
  have hterm : ∀ h : ℕ, epochExpectedReward P (C h).1 * ihrReachProb P C h = 1 := fun h ↦ by
    simp [C, P]
  simp_rw [hterm]
  intro h
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h.tendsto_atTop_zero)

private def neNilCount {ι : Type*} (C : ℕ → EpochPlan ι) : ℕ → ℕ
  | 0 => 0
  | h + 1 => neNilCount C h + if (C h).1.isEmpty then 0 else 1

private lemma neNilCount_mono {ι : Type*} (C : ℕ → EpochPlan ι) {a b : ℕ} (hab : a ≤ b) :
    neNilCount C a ≤ neNilCount C b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

private lemma neNilCount_lt_of_lt {ι : Type*} (C : ℕ → EpochPlan ι) {a b : ℕ} (hab : a < b)
    (ha : (C a).1 ≠ []) : neNilCount C a < neNilCount C b := by
  have hnot : (C a).1.isEmpty = false := by
    cases hC : (C a).1 with
    | nil => exact absurd hC ha
    | cons _ _ => rfl
  have hstep : neNilCount C a < neNilCount C (a + 1) := by
    rw [neNilCount, hnot]
    simp
  exact Nat.lt_of_lt_of_le hstep (neNilCount_mono C hab)

private lemma ihrReachProb_le_pow_neNilCount {ι : Type*} (P : PackageDeliveryProblem ι)
    (C : ℕ → EpochPlan ι) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_bound : ∀ l : ℕ, (C l).1 ≠ [] → epochSurvProb P (C l).1 ≤ ρ) (h : ℕ) :
    ihrReachProb P C h ≤ ρ ^ neNilCount C h := by
  induction h with
  | zero => simp [neNilCount]
  | succ h ih =>
    rw [ihrReachProb_succ, neNilCount]
    by_cases hC : (C h).1 = []
    · simp [hC, ih]
    · have hnot : (C h).1.isEmpty = false := by
        cases hlst : (C h).1 with
        | nil => exact absurd hlst hC
        | cons _ _ => rfl
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, pow_add, pow_one]
      exact mul_le_mul ih (hρ_bound h hC) (epochSurvProb_nonneg P (C h).1) (pow_nonneg hρ₀ _)

private lemma sum_image_injOn_le_tsum_geom {ι : Type*} (C : ℕ → EpochPlan ι) {M ρ : ℝ}
    (hM₀ : 0 ≤ M) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (f : ℕ → ℝ)
    (hf_le : ∀ h : ℕ, (C h).1 ≠ [] → f h ≤ M * ρ ^ neNilCount C h)
    (hf_zero : ∀ h : ℕ, (C h).1 = [] → f h = 0) (N : ℕ) :
    ∑ h ∈ Finset.range N, f h ≤ M / (1 - ρ) := by
  classical
  have hk_inj : Set.InjOn (neNilCount C) {h : ℕ | (C h).1 ≠ []} := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (neNilCount_lt_of_lt C hlt ha).ne
    · rfl
    · exact absurd hab.symm (neNilCount_lt_of_lt C hgt hb).ne
  let S := (Finset.range N).filter fun h ↦ (C h).1 ≠ []
  have hsplit : ∑ h ∈ Finset.range N, f h = ∑ h ∈ S, f h := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    split_ifs with hh
    · rfl
    · exact hf_zero h (Classical.not_not.mp hh)
  rw [hsplit]
  calc
    ∑ h ∈ S, f h ≤ ∑ h ∈ S, M * ρ ^ neNilCount C h :=
      Finset.sum_le_sum fun h hh ↦ hf_le h (Finset.mem_filter.mp hh).2
    _ = ∑ m ∈ S.image (neNilCount C), M * ρ ^ m := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hk_inj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    _ ≤ ∑' m : ℕ, M * ρ ^ m :=
      Summable.sum_le_tsum (S.image (neNilCount C)) (fun m _ ↦ mul_nonneg hM₀ (pow_nonneg hρ₀ m))
        ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left M)
    _ = M / (1 - ρ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁]
      ring

/-- Maximum single-cycle survival probability $\max_i \rho_i^2$ lies in $[0, 1)$ when `ι` is
nonempty finite and `P.IsStrictlyRisky`. -/
lemma max_survProb_sq_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ P.survProb i ^ 2) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ P.survProb i ^ 2) < 1 := by
  constructor
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (sq_nonneg _).trans (Finset.le_sup' (f := fun i : ι ↦ P.survProb i ^ 2)
      (Finset.mem_univ i₀))
  · rw [Finset.sup'_lt_iff]
    intro i _
    have h0 := P.survProb_nonneg i
    have h1 := hP i
    nlinarith

/-- Any nonempty epoch plan `C` has survival probability bounded above by
$\max_i \rho_i^2$. -/
lemma epochSurvProb_le_max_sq_of_ne_nil {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) {C : List ι} (hC : C ≠ []) :
    epochSurvProb P C ≤ Finset.univ.sup' (by
      cases C with
      | nil => exact absurd rfl hC
      | cons i _ => exact ⟨i, Finset.mem_univ i⟩) (fun i : ι ↦ P.survProb i ^ 2) := by
  cases C with
  | nil => exact absurd rfl hC
  | cons i tl =>
    rw [epochSurvProb_cons]
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hsq : P.survProb i ^ 2 ≤ Finset.univ.sup' hne (fun j : ι ↦ P.survProb j ^ 2) :=
      Finset.le_sup' (f := fun j : ι ↦ P.survProb j ^ 2) (Finset.mem_univ i)
    calc
      P.survProb i ^ 2 * epochSurvProb P tl ≤ P.survProb i ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (epochSurvProb_le_one P tl) (sq_nonneg _)
      _ = P.survProb i ^ 2 := mul_one _
      _ ≤ _ := hsq

/-- Infinite-horizon stage-reward summability: when `ι` is finite and `P.IsStrictlyRisky`
($\forall i, \rho_i < 1$), every infinite-horizon package delivery plan has a summable expected
reward series. -/
theorem ihrExpectedReward_summable {ι : Type*} [Finite ι] (P : PackageDeliveryProblem ι)
    (hP : P.IsStrictlyRisky) (C : ℕ → EpochPlan ι) :
    Summable fun h : ℕ ↦ epochExpectedReward P (C h).1 * ihrReachProb P C h := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun D : EpochPlan ι ↦
      |epochExpectedReward P D.1|
    let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ P.survProb i ^ 2
    have hM₀ : 0 ≤ M := by
      simpa using Finset.le_sup' (f := fun D : EpochPlan ι ↦ |epochExpectedReward P D.1|)
        (Finset.mem_univ (emptyEpochPlan ι))
    obtain ⟨hρ₀, hρ₁⟩ := max_survProb_sq_lt_one P hP
    have hρ_bound : ∀ l : ℕ, (C l).1 ≠ [] → epochSurvProb P (C l).1 ≤ ρ := fun l hl ↦
      epochSurvProb_le_max_sq_of_ne_nil P hl
    have hsum_range : ∀ N : ℕ,
        ∑ h ∈ Finset.range N, |epochExpectedReward P (C h).1 * ihrReachProb P C h| ≤
          M / (1 - ρ) := fun N ↦ by
      refine sum_image_injOn_le_tsum_geom C hM₀ hρ₀ hρ₁ _ (fun h _ ↦ ?_) (fun h hh ↦ by simp [hh]) N
      rw [abs_mul, abs_of_nonneg (ihrReachProb_nonneg P C h)]
      exact mul_le_mul (Finset.le_sup' (f := fun D : EpochPlan ι ↦ |epochExpectedReward P D.1|)
        (Finset.mem_univ (C h))) (ihrReachProb_le_pow_neNilCount P C hρ₀ hρ_bound h)
        (ihrReachProb_nonneg P C h) hM₀
    exact Summable.of_abs (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hsum_range)
  · have hemp : ∀ h : ℕ, (C h).1 = [] := fun h ↦ by
      cases hC : (C h).1 with
      | nil => rfl
      | cons i _ => exact False.elim (hne ⟨i⟩)
    have hzero : ∀ h : ℕ, epochExpectedReward P (C h).1 * ihrReachProb P C h = 0 := fun h ↦ by
      simp [hemp h]
    simp_rw [hzero]
    exact summable_zero

/-- Quantitative upper bound on infinite-horizon expected reward under strict riskiness:
$E(\mathcal{C}) \le \frac{\max_D E(D \mid \alpha = 1)}{1 - \max_i \rho_i^2}$. -/
theorem ihrExpectedReward_le_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) (C : ℕ → EpochPlan ι) :
    ihrExpectedReward P C ≤
      (Finset.univ.sup' Finset.univ_nonempty fun D : EpochPlan ι ↦ epochExpectedReward P D.1) /
        (1 - Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ P.survProb i ^ 2) := by
  set E_max := Finset.univ.sup' Finset.univ_nonempty fun D : EpochPlan ι ↦
    epochExpectedReward P D.1
  set ρ := Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ P.survProb i ^ 2
  have hE₀ : 0 ≤ E_max := by
    simpa using Finset.le_sup' (f := fun D : EpochPlan ι ↦ epochExpectedReward P D.1)
      (Finset.mem_univ (emptyEpochPlan ι))
  obtain ⟨hρ₀, hρ₁⟩ := max_survProb_sq_lt_one P hP
  have hρ_bound : ∀ l : ℕ, (C l).1 ≠ [] → epochSurvProb P (C l).1 ≤ ρ := fun l hl ↦
    epochSurvProb_le_max_sq_of_ne_nil P hl
  have hpart_le : ∀ N : ℕ, ihrPartialSum P C N ≤ E_max / (1 - ρ) := fun N ↦
    sum_image_injOn_le_tsum_geom C hE₀ hρ₀ hρ₁ _ (fun h _ ↦ mul_le_mul
      (Finset.le_sup' (f := fun D : EpochPlan ι ↦ epochExpectedReward P D.1)
        (Finset.mem_univ (C h)))
      (ihrReachProb_le_pow_neNilCount P C hρ₀ hρ_bound h)
      (ihrReachProb_nonneg P C h) hE₀) (fun h hh ↦ by simp [hh]) N
  exact le_of_tendsto (tendsto_ihrPartialSum_ihrExpectedReward P
    (ihrExpectedReward_summable P hP C)) (Filter.Eventually.of_forall hpart_le)

end Lemma4ErratumAndRepair

/-! ### Countable Total-Reward MDPs and Finite-Action Blackwell Substitute -/

section CountableMDPAndTheorem1

/-- Expected stage reward $\mathbb{E}_x^\pi[r(X_t, A_t)]$ at step `t` for an arbitrary
(possibly countable) state-action MDP with uniform action space `A` using `historyPMF`. -/
def countableStageExpectedReward {S A : Type*} (P : S → A → PMF S) (r : S → A → ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) : ℝ :=
  ∑' h : Fin (t + 1) → S, (historyPMF P π x t h).toReal *
    ∑' a : A, (π t h a).toReal * r (h (Fin.last t)) a

/-- Undiscounted expected total reward on an arbitrary uniform state-action MDP (summed from
`t = 0`, matching $\sum_{h=1}^\infty$ whenever the initial-state reward vanishes). -/
def countableTotalReward {S A : Type*} (P : S → A → PMF S) (r : S → A → ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) : ℝ :=
  ∑' t : ℕ, countableStageExpectedReward P r π x t

@[simp]
lemma countableStageExpectedReward_eq_stageExpectedReward {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S)
    (t : ℕ) :
    countableStageExpectedReward P r π x t = stageExpectedReward P r π x t := by
  simp only [countableStageExpectedReward, stageExpectedReward_def, tsum_fintype]

@[simp]
lemma countableTotalReward_eq_totalReward {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    countableTotalReward P r π x = totalReward P r π x := by
  simp only [countableTotalReward, totalReward_def,
    countableStageExpectedReward_eq_stageExpectedReward]

/-- Finite-action Blackwell stationary optimality substitute: on finite state and nonempty finite
uniform action spaces, whenever every history-dependent randomized policy has summable expected
stage rewards from every initial state, there exists a deterministic stationary policy maximizing
`totalReward` over all initial states and all history-dependent policies. -/
theorem finite_action_stationary_optimal_totalReward {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    (hsumm : ∀ (x : S) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A),
      Summable fun t : ℕ ↦ stageExpectedReward P r π x t) :
    ∃ d : S → A, ∀ (x : S) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A),
      totalReward P r π x ≤ totalReward P r (detStationaryHistoryPolicy d) x :=
  exists_detStationary_optimal_totalReward P r hsumm

private def ceKernel : Option ℕ → Bool → PMF (Option ℕ)
  | none, _ => PMF.pure none
  | some _, false => PMF.pure none
  | some n, true => PMF.pure (some (n + 1))

private def ceReward : Option ℕ → Bool → ℝ
  | none, _ => 0
  | some n, false => 1 - (1 / 2 : ℝ) ^ (n + 1)
  | some _, true => 0

private lemma exists_of_ce_history_succ_ne
    {π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool} {x : Option ℕ} {t : ℕ}
    {h : Fin (t + 2) → Option ℕ} (hne : historyPMF ceKernel π x (t + 1) h ≠ 0) :
    ∃ (hp : Fin (t + 1) → Option ℕ) (a : Bool) (y : Option ℕ),
      historyPMF ceKernel π x t hp ≠ 0 ∧ ceKernel (hp (Fin.last t)) a y ≠ 0 ∧
        h = Fin.snoc hp y := by
  rw [← PMF.mem_support_iff, historyPMF_succ, PMF.mem_support_bind_iff] at hne
  obtain ⟨hp, hhp, ha_mem⟩ := hne
  rw [PMF.mem_support_bind_iff] at ha_mem
  obtain ⟨a, _, hy_mem⟩ := ha_mem
  rw [PMF.mem_support_bind_iff] at hy_mem
  obtain ⟨y, hy, hpure⟩ := hy_mem
  rw [PMF.mem_support_iff] at hhp hy
  exact ⟨hp, a, y, hhp, hy, by simpa [PMF.mem_support_iff, PMF.pure_apply] using hpure⟩

private lemma ceKernel_none_history_eq (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool)
    (t : ℕ) (h : Fin (t + 1) → Option ℕ) (hne : historyPMF ceKernel π none t h ≠ 0) :
    h (Fin.last t) = none := by
  induction t with
  | zero =>
    rw [← PMF.mem_support_iff, historyPMF_zero, PMF.mem_support_pure_iff] at hne
    simp [hne]
  | succ t ih =>
    obtain ⟨hp, a, y, hhp, hy, rfl⟩ := exists_of_ce_history_succ_ne hne
    rw [ih hp hhp, ceKernel, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hy
    simp [hy]

private lemma ceKernel_some_history_last (n : ℕ)
    (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (t : ℕ)
    (h : Fin (t + 1) → Option ℕ) (hne : historyPMF ceKernel π (some n) t h ≠ 0) :
    h (Fin.last t) = none ∨ h (Fin.last t) = some (n + t) := by
  induction t with
  | zero =>
    rw [← PMF.mem_support_iff, historyPMF_zero, PMF.mem_support_pure_iff] at hne
    simp [hne]
  | succ t ih =>
    obtain ⟨hp, a, y, hhp, hy, rfl⟩ := exists_of_ce_history_succ_ne hne
    rcases ih hp hhp with hp_none | hp_some
    · rw [hp_none, ceKernel, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hy
      exact Or.inl (by simp [hy])
    · rw [hp_some] at hy
      cases a
      · rw [ceKernel, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hy
        exact Or.inl (by simp [hy])
      · rw [ceKernel, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hy
        exact Or.inr (by simp [hy, add_assoc])

private def ceSurvENN (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (x : Option ℕ)
    (t : ℕ) : ℝ≥0∞ :=
  ∑' h : Fin (t + 1) → Option ℕ,
    if (h (Fin.last t)).isSome then historyPMF ceKernel π x t h else 0

private def ceStopENN (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (x : Option ℕ)
    (t : ℕ) : ℝ≥0∞ :=
  ∑' h : Fin (t + 1) → Option ℕ,
    if (h (Fin.last t)).isSome then historyPMF ceKernel π x t h * π t h false else 0

private lemma ceSurvENN_le_one (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (x : Option ℕ)
    (t : ℕ) : ceSurvENN π x t ≤ 1 := by
  calc
    ceSurvENN π x t ≤ ∑' h : Fin (t + 1) → Option ℕ, historyPMF ceKernel π x t h := by
      refine tsum_le_tsum fun h ↦ ?_
      split_ifs <;> simp
    _ = 1 := (historyPMF ceKernel π x t).tsum_coe

private lemma ceStopENN_le_one (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (x : Option ℕ)
    (t : ℕ) : ceStopENN π x t ≤ 1 := by
  calc
    ceStopENN π x t ≤ ceSurvENN π x t := by
      refine tsum_le_tsum fun h ↦ ?_
      split_ifs
      · exact mul_le_of_le_one_right (by positivity) ((π t h).coe_le_one false)
      · exact le_rfl
    _ ≤ 1 := ceSurvENN_le_one π x t

private lemma ceSurvENN_succ_add_ceStopENN
    (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (x : Option ℕ) (t : ℕ) :
    ceSurvENN π x (t + 1) + ceStopENN π x t = ceSurvENN π x t := by
  have hsucc : ceSurvENN π x (t + 1) =
      ∑' h : Fin (t + 1) → Option ℕ,
        if (h (Fin.last t)).isSome then historyPMF ceKernel π x t h * π t h true else 0 := by
    rw [ceSurvENN]
    simp_rw [historyPMF_succ, PMF.bind_apply]
    have hswap : ∀ h' : Fin (t + 2) → Option ℕ,
        (if (h' (Fin.last (t + 1))).isSome then
          ∑' h : Fin (t + 1) → Option ℕ, historyPMF ceKernel π x t h *
            ∑' a : Bool, π t h a *
              ∑' y : Option ℕ, ceKernel (h (Fin.last t)) a y *
                (PMF.pure (Fin.snoc (α := fun _ ↦ Option ℕ) h y)) h'
        else 0) =
        ∑' h : Fin (t + 1) → Option ℕ, historyPMF ceKernel π x t h *
          ∑' a : Bool, π t h a *
            ∑' y : Option ℕ, ceKernel (h (Fin.last t)) a y *
              (if (h' (Fin.last (t + 1))).isSome then
                (PMF.pure (Fin.snoc (α := fun _ ↦ Option ℕ) h y)) h'
              else 0) := fun h' ↦ by
      split_ifs <;> simp
    simp_rw [hswap]
    rw [tsum_comm]
    refine tsum_congr fun h ↦ ?_
    rw [ENNReal.tsum_mul_left]
    have hinner :
        (∑' h' : Fin (t + 2) → Option ℕ,
          ∑' a : Bool, π t h a *
            ∑' y : Option ℕ, ceKernel (h (Fin.last t)) a y *
              (if (h' (Fin.last (t + 1))).isSome then
                (PMF.pure (Fin.snoc (α := fun _ ↦ Option ℕ) h y)) h'
              else 0)) =
          ∑' a : Bool, π t h a *
            ∑' y : Option ℕ, ceKernel (h (Fin.last t)) a y *
              (if y.isSome then 1 else 0) := by
      rw [tsum_comm]
      refine tsum_congr fun a ↦ ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_comm]
      refine tsum_congr fun y ↦ ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_eq_single (Fin.snoc (α := fun _ ↦ Option ℕ) h y)]
      · simp [PMF.pure_apply, Fin.snoc_last]
      · intro h' hh'
        simp [PMF.pure_apply, hh']
    rw [hinner]
    cases hs : h (Fin.last t)
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro a
      rw [mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro y
      by_cases hy : y = none
      · subst hy; simp
      · simp [ceKernel, PMF.pure_apply, hy]
    · rename_i m
      simp only [Option.isSome_some, ↓reduceIte]
      rw [tsum_fintype, Fintype.sum_bool]
      have htrue : ∑' y : Option ℕ, ceKernel (some m) true y * (if y.isSome then 1 else 0) = 1 := by
        rw [ceKernel, tsum_eq_single (some (m + 1))]
        · simp [PMF.pure_apply]
        · intro y hy
          simp [PMF.pure_apply, hy]
      have hfalse :
          ∑' y : Option ℕ, ceKernel (some m) false y * (if y.isSome then 1 else 0) = 0 := by
        rw [ceKernel, tsum_eq_zero_iff]
        intro y
        by_cases hy : y = none
        · simp [hy]
        · simp [PMF.pure_apply, hy]
      rw [htrue, hfalse, mul_one, mul_zero, add_zero]
  rw [hsucc, ceStopENN, ceSurvENN, ← tsum_add]
  refine tsum_congr fun h ↦ ?_
  by_cases hs : (h (Fin.last t)).isSome
  · simp only [hs, ↓reduceIte, ← mul_add]
    have hsum1 : π t h true + π t h false = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool] using (π t h).tsum_coe
    rw [hsum1, mul_one]
  · simp [hs]

private lemma ce_stage_eq_mul_ceStop (n : ℕ)
    (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (t : ℕ) :
    countableStageExpectedReward ceKernel ceReward π (some n) t =
      (1 - (1 / 2 : ℝ) ^ (n + t + 1)) * (ceStopENN π (some n) t).toReal := by
  rw [countableStageExpectedReward]
  have hterm : ∀ h : Fin (t + 1) → Option ℕ,
      (historyPMF ceKernel π (some n) t h).toReal *
          ∑' a : Bool, (π t h a).toReal * ceReward (h (Fin.last t)) a =
        (1 - (1 / 2 : ℝ) ^ (n + t + 1)) *
          (if (h (Fin.last t)).isSome then
            (historyPMF ceKernel π (some n) t h * π t h false).toReal
          else 0) := by
    intro h
    by_cases hne : historyPMF ceKernel π (some n) t h = 0
    · simp [hne]
    · rcases ceKernel_some_history_last n π t h hne with hp | hp
      · simp [hp, ceReward]
      · rw [hp]
        simp only [Option.isSome_some, ↓reduceIte, tsum_fintype, Fintype.sum_bool, ceReward,
          mul_zero, zero_add, ENNReal.toReal_mul]
        ring
  simp_rw [hterm, tsum_mul_left]
  congr 1
  rw [ceStopENN, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun h ↦ ?_
    split_ifs <;> simp
  · intro h
    split_ifs
    · exact ENNReal.mul_ne_top ((historyPMF ceKernel π (some n) t).apply_ne_top h)
        ((π t h).apply_ne_top false)
    · exact ENNReal.zero_ne_top

private lemma ce_summable_and_lt_one (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool)
    (x : Option ℕ) :
    Summable (fun t ↦ countableStageExpectedReward ceKernel ceReward π x t) ∧
      countableTotalReward ceKernel ceReward π x < 1 := by
  cases x with
  | none =>
    have h0 : ∀ t : ℕ, countableStageExpectedReward ceKernel ceReward π none t = 0 := fun t ↦ by
      rw [countableStageExpectedReward]
      have hzero : ∀ h : Fin (t + 1) → Option ℕ,
          (historyPMF ceKernel π none t h).toReal *
            ∑' a : Bool, (π t h a).toReal * ceReward (h (Fin.last t)) a = 0 := fun h ↦ by
        by_cases hne : historyPMF ceKernel π none t h = 0
        · simp [hne]
        · simp [ceKernel_none_history_eq π t h hne, ceReward]
      simp_rw [hzero, _root_.tsum_zero]
    simp_rw [countableTotalReward, h0, _root_.tsum_zero]
    exact ⟨summable_zero, by norm_num⟩
  | some n =>
    have hdiff : ∀ t : ℕ, (ceStopENN π (some n) t).toReal =
        (ceSurvENN π (some n) t).toReal - (ceSurvENN π (some n) (t + 1)).toReal := fun t ↦ by
      have hadd := congrArg ENNReal.toReal (ceSurvENN_succ_add_ceStopENN π (some n) t)
      rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (ceSurvENN_le_one _ _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (ceStopENN_le_one _ _ _))] at hadd
      linarith
    have hsurv0 : (ceSurvENN π (some n) 0).toReal = 1 := by
      have h0 : ceSurvENN π (some n) 0 = 1 := by
        rw [ceSurvENN, tsum_eq_single (fun _ ↦ some n)]
        · simp [historyPMF_zero, PMF.pure_apply]
        · intro h hh
          have hz : historyPMF ceKernel π (some n) 0 h = 0 := by
            rw [historyPMF_zero, PMF.pure_apply]
            simp [hh]
          rw [hz, ite_self]
      rw [h0, ENNReal.toReal_one]
    have hnonneg : ∀ t : ℕ, 0 ≤ countableStageExpectedReward ceKernel ceReward π (some n) t :=
      fun t ↦ by
        rw [ce_stage_eq_mul_ceStop]
        refine mul_nonneg ?_ ENNReal.toReal_nonneg
        have : (1 / 2 : ℝ) ^ (n + t + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    have hle_stop : ∀ t : ℕ, countableStageExpectedReward ceKernel ceReward π (some n) t ≤
        (ceStopENN π (some n) t).toReal := fun t ↦ by
      rw [ce_stage_eq_mul_ceStop]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + t + 1) := by positivity
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)
    have hstop_sum : ∀ N : ℕ, ∑ t ∈ Finset.range N, (ceStopENN π (some n) t).toReal ≤ 1 :=
      fun N ↦ by
      have htel : ∑ t ∈ Finset.range N,
          ((ceSurvENN π (some n) t).toReal - (ceSurvENN π (some n) (t + 1)).toReal) =
          (ceSurvENN π (some n) 0).toReal - (ceSurvENN π (some n) N).toReal :=
        Finset.sum_range_sub' (fun t ↦ (ceSurvENN π (some n) t).toReal) N
      calc
        ∑ t ∈ Finset.range N, (ceStopENN π (some n) t).toReal
          = ∑ t ∈ Finset.range N,
              ((ceSurvENN π (some n) t).toReal - (ceSurvENN π (some n) (t + 1)).toReal) :=
            Finset.sum_congr rfl fun t _ ↦ hdiff t
        _ = 1 - (ceSurvENN π (some n) N).toReal := by rw [htel, hsurv0]
        _ ≤ 1 := sub_le_self _ ENNReal.toReal_nonneg
    have hsumm_stop : Summable fun t : ℕ ↦ (ceStopENN π (some n) t).toReal :=
      summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) hstop_sum
    have hsumm : Summable fun t : ℕ ↦ countableStageExpectedReward ceKernel ceReward π (some n) t :=
      Summable.of_nonneg_of_le hnonneg hle_stop hsumm_stop
    refine ⟨hsumm, ?_⟩
    have htsum_stop_le : ∑' t : ℕ, (ceStopENN π (some n) t).toReal ≤ 1 :=
      Real.tsum_le_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) hstop_sum
    by_cases hall0 : ∀ t : ℕ, (ceStopENN π (some n) t).toReal = 0
    · have hval0 : countableTotalReward ceKernel ceReward π (some n) = 0 := by
        rw [countableTotalReward]
        simp_rw [ce_stage_eq_mul_ceStop, hall0, mul_zero, _root_.tsum_zero]
      linarith
    · push Not at hall0
      obtain ⟨k, hk0⟩ := hall0
      have hkpos : 0 < (ceStopENN π (some n) k).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk0)
      have hstrict : countableStageExpectedReward ceKernel ceReward π (some n) k <
          (ceStopENN π (some n) k).toReal := by
        rw [ce_stage_eq_mul_ceStop]
        have hlt1 : 1 - (1 / 2 : ℝ) ^ (n + k + 1) < 1 := by
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + k + 1) := by positivity
          linarith
        simpa only [one_mul] using mul_lt_mul_of_pos_right hlt1 hkpos
      have hlt_tsum : countableTotalReward ceKernel ceReward π (some n) <
          ∑' t : ℕ, (ceStopENN π (some n) t).toReal :=
        Summable.tsum_lt_tsum_of_nonneg hnonneg hle_stop hstrict hsumm_stop
      exact hlt_tsum.trans_le htsum_stop_le

private def ceDetPolicy (m : ℕ) : Option ℕ → Bool
  | none => false
  | some k => decide (k < m)

private def ceDetTraj (m t : ℕ) : Fin (t + 1) → Option ℕ :=
  fun i ↦ if i.1 ≤ m then some i.1 else none

private lemma ceDetTraj_historyPMF (m t : ℕ) :
    historyPMF ceKernel (detStationaryHistoryPolicy (ceDetPolicy m)) (some 0) t =
      PMF.pure (ceDetTraj m t) := by
  induction t with
  | zero =>
    rw [historyPMF_zero]
    congr 1
    ext i
    simp [ceDetTraj]
  | succ t ih =>
    rw [historyPMF_succ, ih, PMF.pure_bind]
    simp only [detStationaryHistoryPolicy_apply, PMF.pure_bind]
    have hsnoc : ceKernel (ceDetTraj m t (Fin.last t))
        (ceDetPolicy m (ceDetTraj m t (Fin.last t))) =
        PMF.pure (if t + 1 ≤ m then some (t + 1) else none) := by
      by_cases htm : t ≤ m
      · have hlast : ceDetTraj m t (Fin.last t) = some t := by simp [ceDetTraj, htm]
        rw [hlast, ceDetPolicy]
        rcases Nat.eq_or_lt_of_le htm with rfl | hlt
        · simp [ceKernel]
        · have hle1 : t + 1 ≤ m := hlt
          simp [hlt, hle1, ceKernel]
      · have hlast : ceDetTraj m t (Fin.last t) = none := by simp [ceDetTraj, htm]
        have hgt : ¬ (t + 1 ≤ m) := by omega
        simp [hlast, ceDetPolicy, ceKernel, hgt]
    rw [hsnoc, PMF.pure_bind]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [ceDetTraj]
    · simp [ceDetTraj, Fin.snoc_castSucc]

private lemma ceDetPolicy_totalReward (m : ℕ) :
    countableTotalReward ceKernel ceReward (detStationaryHistoryPolicy (ceDetPolicy m)) (some 0) =
      1 - (1 / 2 : ℝ) ^ (m + 1) := by
  have hstage : ∀ t : ℕ,
      countableStageExpectedReward ceKernel ceReward
          (detStationaryHistoryPolicy (ceDetPolicy m)) (some 0) t =
        if t = m then 1 - (1 / 2 : ℝ) ^ (m + 1) else 0 := fun t ↦ by
    rw [countableStageExpectedReward, ceDetTraj_historyPMF, tsum_eq_single (ceDetTraj m t)]
    · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
        detStationaryHistoryPolicy_apply, tsum_fintype, Fintype.sum_bool]
      by_cases htm : t ≤ m
      · have hlast : ceDetTraj m t (Fin.last t) = some t := by simp [ceDetTraj, htm]
        rw [hlast, ceDetPolicy]
        rcases Nat.eq_or_lt_of_le htm with rfl | hlt
        · simp [ceReward]
        · simp [hlt, ceReward, hlt.ne]
      · have hlast : ceDetTraj m t (Fin.last t) = none := by simp [ceDetTraj, htm]
        have hne : t ≠ m := by omega
        simp [hlast, ceReward, hne]
    · intro h hh
      simp [PMF.pure_apply, hh]
  rw [countableTotalReward]
  simp_rw [hstage, tsum_ite_eq]

/-- Counterexample for countable total-reward MDPs: there exist a denumerable state space
`Option ℕ` and a compact discrete metric action space `Bool` with continuous transition
probabilities, continuous rewards, a unique absorbing positive recurrent class `{none}` (every
`some n` has return probability `0` for all `t ≥ 1` under all policies, so `N^τ ≡ 1`), and
summable bounded expected total rewards `< 1` for every policy and initial state, yet no
stationary policy maximizes `countableTotalReward`. -/
theorem exists_countable_unichain_no_optimal_stationary_policy :
    ∃ (P : Option ℕ → Bool → PMF (Option ℕ)) (r : Option ℕ → Bool → ℝ),
      (∀ x y, Continuous fun a : Bool ↦ (P x a y).toReal) ∧
      (∀ x, Continuous fun a : Bool ↦ r x a) ∧
      (∀ (x : Option ℕ) (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool),
        Summable fun t : ℕ ↦ countableStageExpectedReward P r π x t) ∧
      (∀ (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (x : Option ℕ),
        countableTotalReward P r π x < 1) ∧
      (∀ (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (t : ℕ),
        historyPMF P π none t = PMF.pure (fun _ ↦ none)) ∧
      (∀ (n : ℕ) (π : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool) (t : ℕ),
        t ≥ 1 →
        (∑' h : Fin (t + 1) → Option ℕ,
          if h (Fin.last t) = some n then (historyPMF P π (some n) t h).toReal else 0) = 0) ∧
      (∀ (πs : Option ℕ → PMF Bool),
        ∃ π' : (t : ℕ) → (Fin (t + 1) → Option ℕ) → PMF Bool,
          countableTotalReward P r (stationaryHistoryPolicy πs) (some 0) <
            countableTotalReward P r π' (some 0)) := by
  refine ⟨ceKernel, ceReward, fun _ _ ↦ continuous_of_discreteTopology,
    fun _ ↦ continuous_of_discreteTopology,
    fun x π ↦ (ce_summable_and_lt_one π x).1,
    fun π x ↦ (ce_summable_and_lt_one π x).2, ?_, ?_, ?_⟩
  · intro π t
    have hall : ∀ (k : ℕ) (s : Fin (k + 1) → Option ℕ),
        historyPMF ceKernel π none k s ≠ 0 → s = fun _ ↦ none := by
      intro k
      induction k with
      | zero =>
        intro s hs
        rw [← PMF.mem_support_iff, historyPMF_zero, PMF.mem_support_pure_iff] at hs
        exact hs
      | succ k ih =>
        intro s hs
        obtain ⟨hp, a, y, hhp, hy, rfl⟩ := exists_of_ce_history_succ_ne hs
        have hhp_eq : hp = fun _ ↦ none := ih hp hhp
        rw [hhp_eq, ceKernel, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hy
        funext i
        refine Fin.lastCases (by simp [hy]) (fun j ↦ ?_) i
        simp [hhp_eq, Fin.snoc_castSucc]
    ext h
    by_cases heq : h = fun _ ↦ none
    · subst heq
      have hsum : (∑' h' : Fin (t + 1) → Option ℕ, historyPMF ceKernel π none t h') = 1 :=
        (historyPMF ceKernel π none t).tsum_coe
      rw [tsum_eq_single (fun _ ↦ none)] at hsum
      · simp [hsum, PMF.pure_apply]
      · intro h' hh'
        by_contra h0
        exact hh' (hall t h' h0)
    · have h0 : historyPMF ceKernel π none t h = 0 := by
        by_contra hne0
        exact heq (hall t h hne0)
      simp [h0, PMF.pure_apply, heq]
  · intro n π t ht
    have hzero : ∀ h : Fin (t + 1) → Option ℕ,
        (if h (Fin.last t) = some n then (historyPMF ceKernel π (some n) t h).toReal else 0) = 0 :=
      fun h ↦ by
        split_ifs with heq
        · by_cases hne : historyPMF ceKernel π (some n) t h = 0
          · simp [hne]
          · rcases ceKernel_some_history_last n π t h hne with hnone | hsome
            · simp [hnone] at heq
            · rw [heq] at hsome
              have : n = n + t := Option.some.inj hsome
              omega
        · rfl
    simp_rw [hzero, _root_.tsum_zero]
  · intro πs
    have hlt := (ce_summable_and_lt_one (stationaryHistoryPolicy πs) (some 0)).2
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨detStationaryHistoryPolicy (ceDetPolicy (m + 1)), ?_⟩
    rw [ceDetPolicy_totalReward]
    have hpow : (1 / 2 : ℝ) ^ (m + 1 + 1) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

end CountableMDPAndTheorem1

end Papers.arxiv_2110_09917

end
end
