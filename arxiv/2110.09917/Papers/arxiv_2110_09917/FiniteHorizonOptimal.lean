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

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2110_09917.ProblemFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Horizon Optimal Package Delivery Plans and Greedy Algorithm for RSPD

Formalizes the reward-to-risk ratio, optimal cycle ordering, exact inclusion/exclusion threshold
criteria, epoch subset monotonicity, and the backward greedy algorithm for finite-horizon RSPD,
including the heterogeneous-epoch generalization.

## Main declarations

* `Papers.arxiv_2110_09917.rewardToRiskRatioReal`,
  `Papers.arxiv_2110_09917.rewardToRiskRatio`: real reward-to-risk ratio
  $\gamma_j = r_j \rho_j / (1 - \rho_j^2)$ and its `WithTop ℝ` extension (`⊤` when $\rho_j = 1$).
* `Papers.arxiv_2110_09917.epochValue`: single-epoch Bellman objective
  $E(\mathcal{C}_h \mid \alpha_h = 1) + \bar{\rho}(\mathcal{C}_h) v$.
* `Papers.arxiv_2110_09917.ordering_of_cycles`,
  `Papers.arxiv_2110_09917.ordering_of_cycles_bellman`: every optimal epoch plan orders
  deliveries by non-increasing reward-to-risk ratio.
* `Papers.arxiv_2110_09917.mem_of_optimal_coe_lt_r2r`,
  `Papers.arxiv_2110_09917.notMem_of_optimal_r2r_lt_coe`,
  `Papers.arxiv_2110_09917.epochValue_eq_filter_gt_of_sorted`: strict threshold inclusion
  ($\gamma_j > \theta + V_{h+1}$), exclusion ($\gamma_j < \theta + V_{h+1}$), and tie invariance
  ($\gamma_j = \theta + V_{h+1}$).
* `Papers.arxiv_2110_09917.optimal_plan_of_r2r_threshold`,
  `Papers.arxiv_2110_09917.solveRSPD`,
  `Papers.arxiv_2110_09917.solveRSPD_optimal`,
  `Papers.arxiv_2110_09917.solveRSPD_sublist`,
  `Papers.arxiv_2110_09917.solveRSPD_subset`: backward greedy optimal solver, optimality
  theorem, and epoch-to-epoch subset/sublist monotonicity
  ($\mathcal{C}_h \subseteq \mathcal{C}_{h+1}$).
* `Papers.arxiv_2110_09917.solveHetRSPD`,
  `Papers.arxiv_2110_09917.solveHetRSPD_optimal`: heterogeneous-epoch solver and
  optimality theorem when available package sets $\mathcal{T}_h$ vary across epochs.

## Source correspondence

Corresponds to Section III and Subsection III-A (`2_single_agent_optimal_walks.tex` and
`variants.tex` lines 1–103) of `arXiv:2110.09917v1`:
* Definition 2 (`2_single_agent_optimal_walks.tex` lines 5–13, Eq. (9)):
  `rewardToRiskRatioReal`, `rewardToRiskRatio`.
* Lemma 1 (`2_single_agent_optimal_walks.tex` lines 20–47, Eqs. (10)–(12)):
  `epochValue_swap_adjacent`, `rewardToRiskRatio_lt_iff_cross`, `ordering_of_cycles`,
  `ordering_of_cycles_fin`, `ordering_of_cycles_bellman`.
* Lemma 2 (`variants.tex` lines 2–36, Eqs. (13)–(16)) and tie remark:
  `mem_of_optimal_coe_lt_r2r`, `epochValue_append_singleton_eq_of_r2r_eq`,
  `epochValue_eq_filter_gt_of_sorted`.
* Lemma 3 (`variants.tex` lines 40–49, Eq. (17)):
  `notMem_of_optimal_r2r_lt_coe`.
* Corollary 1 (`variants.tex` lines 51–59):
  `optimal_plan_of_r2r_threshold`, `optimal_plan_of_r2r_threshold_bellman`.
* Corollary 2 (`variants.tex` lines 63–71):
  `r2r_threshold_subset`, `solveRSPD_sublist`, `solveRSPD_subset`.
* Algorithm 1 (`variants.tex` lines 77–95): `sortedPackages`, `thresholdEpochPlan`,
  `algoBellmanValue`, `solveRSPD`, `solveRSPD_optimal` (timed `mergeSort` implementation and
  asymptotic complexity bounds formalized in `TimedAlgorithms`).
* Corollary 3 (`variants.tex` lines 97–102): `PackageDeliveryProblem.restrict`,
  `hetRemainingBellmanValue`, `solveHetRSPD`, `solveHetRSPD_optimal` (timed $Kn + O(n \log n)$
  solver and `CostIsBigO` bound formalized in `AlgorithmComplexity`).

## Formalization Notes

None in Section III / Subsection III-A (`Corollary 2` holds unconditionally for the canonical
threshold-optimal plans constructed by Corollary 1 / Algorithm 1, as well as for arbitrary optimal
plans whenever $V_{h+1} > V_{h+2}$).
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_09917

/-! ### Reward-to-Risk Ratio -/

section RewardToRiskRatio

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Real-valued reward-to-risk ratio $\gamma_j = \frac{r_j \rho_j}{1 - \rho_j^2}$ for package `j`
(intended for $\rho_j < 1$; see `rewardToRiskRatio` for the extended `WithTop ℝ` ratio). -/
def rewardToRiskRatioReal (i : ι) : ℝ :=
  P.reward i * P.survProb i / (1 - P.survProb i ^ 2)

/-- Definitional unfolding of `rewardToRiskRatioReal`. -/
lemma rewardToRiskRatioReal_def (i : ι) :
    rewardToRiskRatioReal P i = P.reward i * P.survProb i / (1 - P.survProb i ^ 2) := by rfl

/-- Extended reward-to-risk ratio in `WithTop ℝ`, taking `⊤` when $\rho_i = 1$ (zero risk) and
`rewardToRiskRatioReal P i` when $\rho_i < 1$. -/
def rewardToRiskRatio (i : ι) : WithTop ℝ :=
  if P.survProb i = 1 then ⊤ else (rewardToRiskRatioReal P i : WithTop ℝ)

/-- Definitional unfolding of `rewardToRiskRatio`. -/
lemma rewardToRiskRatio_def (i : ι) :
    rewardToRiskRatio P i =
      if P.survProb i = 1 then ⊤ else (rewardToRiskRatioReal P i : WithTop ℝ) := by rfl

private lemma one_sub_survProb_sq_nonneg (i : ι) : 0 ≤ 1 - P.survProb i ^ 2 := by
  have h0 := P.survProb_nonneg i
  have h1 := P.survProb_le_one i
  nlinarith

private lemma one_sub_survProb_sq_pos {i : ι} (hi : P.survProb i < 1) :
    0 < 1 - P.survProb i ^ 2 := by
  have h0 := P.survProb_nonneg i
  nlinarith

/-- Nonnegativity of `rewardToRiskRatioReal`. -/
lemma rewardToRiskRatioReal_nonneg (i : ι) : 0 ≤ rewardToRiskRatioReal P i :=
  div_nonneg (mul_nonneg (P.reward_pos i).le (P.survProb_nonneg i))
    (one_sub_survProb_sq_nonneg P i)

/-- Strict positivity of `rewardToRiskRatioReal` when `0 < P.survProb i` and
`P.survProb i < 1`. -/
lemma rewardToRiskRatioReal_pos {i : ι} (h0 : 0 < P.survProb i) (h1 : P.survProb i < 1) :
    0 < rewardToRiskRatioReal P i :=
  div_pos (mul_pos (P.reward_pos i) h0) (one_sub_survProb_sq_pos P h1)

/-- Characterization of when `rewardToRiskRatio P i = ⊤`. -/
@[simp, grind =]
lemma rewardToRiskRatio_eq_top_iff (i : ι) :
    rewardToRiskRatio P i = ⊤ ↔ P.survProb i = 1 := by
  rw [rewardToRiskRatio_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Coercion equality `rewardToRiskRatio P i = rewardToRiskRatioReal P i` whenever `ρ_i < 1`. -/
lemma rewardToRiskRatio_coe_of_lt_one {i : ι} (hi : P.survProb i < 1) :
    rewardToRiskRatio P i = (rewardToRiskRatioReal P i : WithTop ℝ) := by
  simp [rewardToRiskRatio_def, hi.ne]

/-- Nonnegativity of `rewardToRiskRatio`. -/
lemma rewardToRiskRatio_nonneg (i : ι) : (0 : WithTop ℝ) ≤ rewardToRiskRatio P i := by
  rw [rewardToRiskRatio_def]
  split_ifs
  · exact le_top
  · exact WithTop.coe_nonneg.mpr (rewardToRiskRatioReal_nonneg P i)

/-- Cross-multiplication characterization of strict inequality on `rewardToRiskRatio`, valid
uniformly for all $\rho_i, \rho_j \in [0, 1]$. -/
theorem rewardToRiskRatio_lt_iff_cross (i j : ι) :
    rewardToRiskRatio P i < rewardToRiskRatio P j ↔
      P.reward i * P.survProb i + P.reward j * P.survProb j * P.survProb i ^ 2 <
        P.reward j * P.survProb j + P.reward i * P.survProb i * P.survProb j ^ 2 := by
  by_cases hi : P.survProb i = 1 <;> by_cases hj : P.survProb j = 1
  · simp only [rewardToRiskRatio_def, hi, hj, ↓reduceIte, lt_self_iff_false, false_iff,
      one_pow, mul_one, not_lt]
    linarith
  · have hjlt : P.survProb j < 1 := lt_of_le_of_ne (P.survProb_le_one j) hj
    have hdenj : 0 < 1 - P.survProb j ^ 2 := one_sub_survProb_sq_pos P hjlt
    have hri := P.reward_pos i
    simp only [rewardToRiskRatio_def, hi, ↓reduceIte]
    rw [← rewardToRiskRatio_def, rewardToRiskRatio_coe_of_lt_one P hjlt]
    simp only [not_top_lt, false_iff, not_lt, one_pow, mul_one]
    nlinarith
  · have hilt : P.survProb i < 1 := lt_of_le_of_ne (P.survProb_le_one i) hi
    have hdeni : 0 < 1 - P.survProb i ^ 2 := one_sub_survProb_sq_pos P hilt
    have hrj := P.reward_pos j
    rw [rewardToRiskRatio_coe_of_lt_one P hilt]
    simp only [rewardToRiskRatio_def, hj, ↓reduceIte, WithTop.coe_lt_top, true_iff, one_pow,
      mul_one]
    nlinarith
  · have hilt : P.survProb i < 1 := lt_of_le_of_ne (P.survProb_le_one i) hi
    have hjlt : P.survProb j < 1 := lt_of_le_of_ne (P.survProb_le_one j) hj
    have hdeni : 0 < 1 - P.survProb i ^ 2 := one_sub_survProb_sq_pos P hilt
    have hdenj : 0 < 1 - P.survProb j ^ 2 := one_sub_survProb_sq_pos P hjlt
    rw [rewardToRiskRatio_coe_of_lt_one P hilt, rewardToRiskRatio_coe_of_lt_one P hjlt,
      WithTop.coe_lt_coe, rewardToRiskRatioReal_def, rewardToRiskRatioReal_def,
      div_lt_div_iff₀ hdeni hdenj]
    constructor <;> intro h <;> nlinarith

/-- Cross-multiplication characterization of equality on `rewardToRiskRatio`. -/
lemma rewardToRiskRatio_eq_iff_cross (i j : ι) :
    rewardToRiskRatio P i = rewardToRiskRatio P j ↔
      P.reward i * P.survProb i + P.reward j * P.survProb j * P.survProb i ^ 2 =
        P.reward j * P.survProb j + P.reward i * P.survProb i * P.survProb j ^ 2 := by
  constructor
  · intro heq
    have h1 : ¬ rewardToRiskRatio P i < rewardToRiskRatio P j := by simp [heq]
    have h2 : ¬ rewardToRiskRatio P j < rewardToRiskRatio P i := by simp [heq]
    rw [rewardToRiskRatio_lt_iff_cross] at h1 h2
    linarith
  · intro heq
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_) <;>
      rw [rewardToRiskRatio_lt_iff_cross] <;> linarith

/-- Threshold characterization `(v : WithTop ℝ) < rewardToRiskRatio P i`. -/
lemma coe_lt_rewardToRiskRatio_iff (v : ℝ) (i : ι) :
    (v : WithTop ℝ) < rewardToRiskRatio P i ↔
      0 < P.reward i * P.survProb i - v * (1 - P.survProb i ^ 2) := by
  by_cases hi : P.survProb i = 1
  · have hri := P.reward_pos i
    simp [rewardToRiskRatio_def, hi, hri]
  · have hilt : P.survProb i < 1 := lt_of_le_of_ne (P.survProb_le_one i) hi
    have hden : 0 < 1 - P.survProb i ^ 2 := one_sub_survProb_sq_pos P hilt
    rw [rewardToRiskRatio_coe_of_lt_one P hilt, WithTop.coe_lt_coe, rewardToRiskRatioReal_def,
      lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith

/-- Threshold characterization `rewardToRiskRatio P i < (v : WithTop ℝ)`. -/
lemma rewardToRiskRatio_lt_coe_iff (v : ℝ) (i : ι) :
    rewardToRiskRatio P i < (v : WithTop ℝ) ↔
      P.reward i * P.survProb i - v * (1 - P.survProb i ^ 2) < 0 := by
  by_cases hi : P.survProb i = 1
  · have hri := P.reward_pos i
    simp only [rewardToRiskRatio_def, hi, ↓reduceIte, not_top_lt, false_iff, one_pow, mul_one,
      sub_self, mul_zero, sub_zero, not_lt]
    exact hri.le
  · have hilt : P.survProb i < 1 := lt_of_le_of_ne (P.survProb_le_one i) hi
    have hden : 0 < 1 - P.survProb i ^ 2 := one_sub_survProb_sq_pos P hilt
    rw [rewardToRiskRatio_coe_of_lt_one P hilt, WithTop.coe_lt_coe, rewardToRiskRatioReal_def,
      div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith

/-- Threshold characterization `rewardToRiskRatio P i = (v : WithTop ℝ)`. -/
lemma rewardToRiskRatio_eq_coe_iff (v : ℝ) (i : ι) :
    rewardToRiskRatio P i = (v : WithTop ℝ) ↔
      P.reward i * P.survProb i - v * (1 - P.survProb i ^ 2) = 0 := by
  constructor
  · intro heq
    have h1 : ¬ (v : WithTop ℝ) < rewardToRiskRatio P i := by simp [heq]
    have h2 : ¬ rewardToRiskRatio P i < (v : WithTop ℝ) := by simp [heq]
    rw [coe_lt_rewardToRiskRatio_iff] at h1
    rw [rewardToRiskRatio_lt_coe_iff] at h2
    linarith
  · intro heq
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · rw [coe_lt_rewardToRiskRatio_iff]; linarith
    · rw [rewardToRiskRatio_lt_coe_iff]; linarith

end RewardToRiskRatio

/-! ### Single-Epoch Bellman Objective and Adjacent Cycle Swaps -/

section EpochObjective

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Single-epoch Bellman objective $E(C \mid \alpha_h = 1) + \bar{\rho}(C)\,v$ for continuation
value $v \in \mathbb{R}$. -/
def epochValue (v : ℝ) (C : List ι) : ℝ :=
  epochExpectedReward P C + epochSurvProb P C * v

lemma epochValue_def (v : ℝ) (C : List ι) :
    epochValue P v C = epochExpectedReward P C + epochSurvProb P C * v := by rfl

@[simp]
lemma epochValue_nil (v : ℝ) : epochValue P v [] = v := by
  simp [epochValue_def]

@[simp]
lemma epochValue_zero (C : List ι) : epochValue P 0 C = epochExpectedReward P C := by
  simp [epochValue_def]

/-- Concatenation formula for `epochValue`. -/
@[simp]
lemma epochValue_append (v : ℝ) (C₁ C₂ : List ι) :
    epochValue P v (C₁ ++ C₂) =
      epochExpectedReward P C₁ + epochSurvProb P C₁ * epochValue P v C₂ := by
  simp only [epochValue_def, epochExpectedReward_append, epochSurvProb_append]
  ring

/-- Head-tail decomposition of `epochValue` on `i :: C`. -/
lemma epochValue_cons (v : ℝ) (i : ι) (C : List ι) :
    epochValue P v (i :: C) =
      epochExpectedReward P [i] + P.survProb i ^ 2 * epochValue P v C := by
  simpa [epochSurvProb_singleton] using epochValue_append P v [i] C

/-- Appending a single package `i` to `C` changes `epochValue P v` by
$\bar{\rho}(C)\,\bigl(r_i \rho_i - (\theta + v)(1 - \rho_i^2)\bigr)$. -/
lemma epochValue_append_singleton_sub (v : ℝ) (C : List ι) (i : ι) :
    epochValue P v (C ++ [i]) - epochValue P v C =
      epochSurvProb P C *
        (P.reward i * P.survProb i - (P.failureCost + v) * (1 - P.survProb i ^ 2)) := by
  rw [epochValue_append, epochValue_def, epochExpectedReward_singleton, epochSurvProb_singleton,
    epochValue_def]
  ring

/-- Tie invariance: appending a package whose reward-to-risk ratio equals `θ + v` leaves
`epochValue P v` unchanged. -/
theorem epochValue_append_singleton_eq_of_r2r_eq {v : ℝ} (C : List ι) {i : ι}
    (hi : rewardToRiskRatio P i = (P.failureCost + v : WithTop ℝ)) :
    epochValue P v (C ++ [i]) = epochValue P v C := by
  rw [← WithTop.coe_add, rewardToRiskRatio_eq_coe_iff] at hi
  have hdiff := epochValue_append_singleton_sub P v C i
  rw [hi, mul_zero] at hdiff
  linarith

/-- Adjacent cycle-swap identity: swapping adjacent cycles `a` and `b` changes `epochValue P v` by
$\bar{\rho}(\mathrm{pre})\,\bigl((r_b \rho_b + r_a \rho_a \rho_b^2) -
(r_a \rho_a + r_b \rho_b \rho_a^2)\bigr)$. -/
theorem epochValue_swap_adjacent (v : ℝ) (pre : List ι) (a b : ι) (post : List ι) :
    epochValue P v (pre ++ b :: a :: post) - epochValue P v (pre ++ a :: b :: post) =
      epochSurvProb P pre *
        ((P.reward b * P.survProb b + P.reward a * P.survProb a * P.survProb b ^ 2) -
          (P.reward a * P.survProb a + P.reward b * P.survProb b * P.survProb a ^ 2)) := by
  rw [epochValue_append, epochValue_append]
  simp only [epochValue_def, epochExpectedReward_cons, epochSurvProb_cons]
  ring

/-- Moving a package `b` ahead of a zero-survival segment `z :: mid` preserves total survival
probability ($0$) and adds $\bar{\rho}(\mathrm{pre})\,r_b \rho_b$ to `epochValue P v`. -/
lemma epochValue_move_before_zero (v : ℝ) (pre : List ι) {z : ι} (hz : P.survProb z = 0)
    (mid : List ι) (b : ι) (post : List ι) :
    epochValue P v (pre ++ b :: z :: mid ++ post) -
        epochValue P v (pre ++ z :: mid ++ b :: post) =
      epochSurvProb P pre * (P.reward b * P.survProb b) := by
  have h1 : pre ++ b :: z :: mid ++ post = pre ++ b :: z :: (mid ++ post) := by simp
  have h2 : pre ++ z :: mid ++ b :: post = pre ++ z :: (mid ++ b :: post) := by simp
  rw [h1, h2, epochValue_append, epochValue_append]
  simp only [epochValue_def, epochExpectedReward_cons, epochSurvProb_cons, hz]
  ring

end EpochObjective

/-! ### Cycle Ordering, Threshold Inclusion/Exclusion, and Tie Splitting -/

section CycleOptimality

variable {ι : Type*} (P : PackageDeliveryProblem ι)

private lemma take_append_drop_eq {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l.take k ++ l[k] :: l.drop (k + 1) = l := by
  have h1 : l.take k ++ l.drop k = l := List.take_append_drop k l
  have h2 : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [← h2, h1]

private lemma epochSurvProb_take_pos_of_forall {C : List ι} {k : ℕ}
    (hk : ∀ m : ℕ, (hm : m < k) → (hmC : m < C.length) → 0 < P.survProb C[m]) :
    0 < epochSurvProb P (C.take k) := by
  induction k generalizing C with
  | zero => simp
  | succ k ih =>
    cases C with
    | nil => simp
    | cons x xs =>
      rw [List.take_succ_cons, epochSurvProb_cons]
      have hx : 0 < P.survProb x := by
        simpa using hk 0 (Nat.succ_pos k) (Nat.succ_pos xs.length)
      have hxs : 0 < epochSurvProb P (xs.take k) :=
        ih fun m hm hmxs ↦ by
          simpa using hk (m + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hmxs)
      exact mul_pos (sq_pos_of_pos hx) hxs

private lemma exists_zero_survProb_prefix {C : List ι} {n : ℕ} (hn : n ≤ C.length)
    (hnot : ¬ ∀ m, (hm : m < n) → (hmC : m < C.length) → 0 < P.survProb C[m]) :
    ∃ m₀ < n, ∃ (hm₀ : m₀ < C.length),
      P.survProb C[m₀] = 0 ∧ 0 < epochSurvProb P (C.take m₀) := by
  induction n with
  | zero => exact False.elim (hnot fun _ hm _ ↦ absurd hm (Nat.not_lt_zero _))
  | succ n ih =>
    by_cases hprev : ∀ m, (hm : m < n) → (hmC : m < C.length) → 0 < P.survProb C[m]
    · have hnC : n < C.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
      have hn0 : ¬ 0 < P.survProb C[n] := by
        intro hpos
        apply hnot
        intro m hm hmC
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
        · exact hprev m hm' hmC
        · exact hpos
      have heq0 : P.survProb C[n] = 0 :=
        le_antisymm (le_of_not_gt hn0) (P.survProb_nonneg _)
      exact ⟨n, Nat.lt_succ_self n, hnC, heq0, epochSurvProb_take_pos_of_forall P hprev⟩
    · obtain ⟨m₀, hm₀n, hm₀C, hz, hpos⟩ := ih (Nat.le_of_lt hn) hprev
      exact ⟨m₀, Nat.lt_trans hm₀n (Nat.lt_succ_self n), hm₀C, hz, hpos⟩

private lemma exists_adj_lt_of_lt {C : List ι} {i j : ℕ} (hij : i < j) (hj : j < C.length)
    (hlt : rewardToRiskRatio P C[i] < rewardToRiskRatio P C[j]) :
    ∃ k, i ≤ k ∧ k + 1 ≤ j ∧ ∃ (hk : k + 1 < C.length),
      rewardToRiskRatio P C[k] < rewardToRiskRatio P C[k + 1] := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨i, le_rfl, le_rfl, hj, hlt⟩
  | succ j hij ih =>
    by_cases hlast : rewardToRiskRatio P C[j] < rewardToRiskRatio P C[j + 1]
    · exact ⟨j, Nat.le_of_lt (Nat.succ_le_iff.mp hij), le_rfl, hj, hlast⟩
    · have hle : rewardToRiskRatio P C[j + 1] ≤ rewardToRiskRatio P C[j] := le_of_not_gt hlast
      obtain ⟨k, hik, hkj, hk, hklt⟩ := ih (Nat.lt_of_succ_lt hj) (lt_of_lt_of_le hlt hle)
      exact ⟨k, hik, Nat.le_succ_of_le hkj, hk, hklt⟩

private lemma perm_move_elem_before {α : Type*} {l : List α} {m j : ℕ}
    (hm : m < j) (hj : j < l.length) :
    ∃ mid post,
      l = l.take m ++ l[m] :: mid ++ l[j] :: post ∧
      List.Perm (l.take m ++ l[j] :: l[m] :: mid ++ post) l := by
  have hm_lt_len : m < l.length := hm.trans hj
  have h1 : l.take m ++ l[m] :: l.drop (m + 1) = l := take_append_drop_eq l hm_lt_len
  set r := l.drop (m + 1)
  have hjr : j - (m + 1) < r.length := by
    simp only [r, List.length_drop]
    omega
  have hr_eq : r = r.take (j - (m + 1)) ++ r[j - (m + 1)] :: r.drop (j - (m + 1) + 1) :=
    (take_append_drop_eq r hjr).symm
  have hrj : r[j - (m + 1)] = l[j] := by
    simp only [r, List.getElem_drop]
    congr 1
    omega
  rw [hrj] at hr_eq
  have hfull :
      l = l.take m ++ l[m] :: r.take (j - (m + 1)) ++ l[j] :: r.drop (j - (m + 1) + 1) := by
    have h1' : l = l.take m ++ l[m] :: r := h1.symm
    rw [hr_eq] at h1'
    simpa only [List.cons_append, List.append_assoc] using h1'
  refine ⟨r.take (j - (m + 1)), r.drop (j - (m + 1) + 1), hfull, ?_⟩
  have hperm : List.Perm
      (l.take m ++ l[j] :: l[m] :: r.take (j - (m + 1)) ++ r.drop (j - (m + 1) + 1))
      (l.take m ++ l[m] :: r.take (j - (m + 1)) ++ l[j] :: r.drop (j - (m + 1) + 1)) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    have hmid : List.Perm (l[j] :: (l[m] :: r.take (j - (m + 1))))
        ((l[m] :: r.take (j - (m + 1))) ++ [l[j]]) := by
      simpa using (List.perm_append_singleton l[j] (l[m] :: r.take (j - (m + 1)))).symm
    simpa [List.append_assoc] using hmid.append_right (r.drop (j - (m + 1) + 1))
  refine hperm.trans ?_
  conv_rhs => rw [hfull]

private lemma perm_swap_adj {α : Type*} {l : List α} {k : ℕ} (hk : k + 1 < l.length) :
    List.Perm (l.take k ++ l[k + 1] :: l[k] :: l.drop (k + 2)) l ∧
      l = l.take k ++ l[k] :: l[k + 1] :: l.drop (k + 2) := by
  have hk0 : k < l.length := Nat.lt_of_succ_lt hk
  have h1 := take_append_drop_eq l hk0
  have h2 : l.drop (k + 1) = l[k + 1] :: l.drop (k + 2) := List.drop_eq_getElem_cons hk
  have hl : l = l.take k ++ l[k] :: l[k + 1] :: l.drop (k + 2) := by
    have h1' : l = l.take k ++ l[k] :: l.drop (k + 1) := h1.symm
    rwa [h2] at h1'
  have hperm : List.Perm (l.take k ++ l[k + 1] :: l[k] :: l.drop (k + 2)) l := by
    conv_rhs => rw [hl]
    exact (List.Perm.swap l[k] l[k + 1] (l.drop (k + 2))).append_left _
  exact ⟨hperm, hl⟩

/-- Optimal cycle ordering: any epoch plan `C` maximizing `epochValue P v` orders its package
deliveries in non-increasing order of reward-to-risk ratio. -/
theorem ordering_of_cycles {v : ℝ} {C : EpochPlan ι}
    (hopt : ∀ D : EpochPlan ι, epochValue P v D.1 ≤ epochValue P v C.1) :
    C.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  by_contra hlt
  push Not at hlt
  have hρj_pos : 0 < P.survProb C.1[j] := by
    by_contra h0
    have hρj : P.survProb C.1[j] = 0 := le_antisymm (le_of_not_gt h0) (P.survProb_nonneg _)
    have hγj : rewardToRiskRatio P C.1[j] = 0 := by
      rw [rewardToRiskRatio_coe_of_lt_one P (by linarith), rewardToRiskRatioReal_def, hρj]
      simp
    have hge := rewardToRiskRatio_nonneg P C.1[i]
    rw [hγj] at hlt
    exact absurd hlt (not_lt_of_ge hge)
  by_cases hpos : ∀ m, (hm : m < j) → (hmC : m < C.1.length) → 0 < P.survProb C.1[m]
  · obtain ⟨k, _, hkj, hk1, hklt⟩ := exists_adj_lt_of_lt P hij hj hlt
    have hk_lt : k < j := hkj
    have hpre_pos : 0 < epochSurvProb P (C.1.take k) :=
      epochSurvProb_take_pos_of_forall P fun m hm hmC ↦ hpos m (hm.trans hk_lt) hmC
    obtain ⟨hperm, hsplit⟩ := perm_swap_adj hk1
    let C' : EpochPlan ι := ⟨C.1.take k ++ C.1[k + 1] :: C.1[k] :: C.1.drop (k + 2),
      hperm.nodup_iff.mpr C.2⟩
    have hcross := (rewardToRiskRatio_lt_iff_cross P C.1[k] C.1[k + 1]).mp hklt
    have hdiff := epochValue_swap_adjacent P v (C.1.take k) C.1[k] C.1[k + 1] (C.1.drop (k + 2))
    rw [← hsplit] at hdiff
    have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
      have hpos_diff : 0 < epochValue P v C'.1 - epochValue P v C.1 := by
        rw [hdiff]
        exact mul_pos hpre_pos (sub_pos.mpr hcross)
      linarith
    exact absurd (hopt C') (not_le_of_gt hgt)
  · obtain ⟨m₀, hm₀j, hm₀C, hz, hpre_pos⟩ := exists_zero_survProb_prefix P hj.le hpos
    obtain ⟨mid, post, hsplit, hperm⟩ := perm_move_elem_before hm₀j hj
    let C' : EpochPlan ι := ⟨C.1.take m₀ ++ C.1[j] :: C.1[m₀] :: mid ++ post,
      hperm.nodup_iff.mpr C.2⟩
    have hdiff := epochValue_move_before_zero P v (C.1.take m₀) hz mid C.1[j] post
    have hsplit' : C.1 = C.1.take m₀ ++ C.1[m₀] :: mid ++ C.1[j] :: post := hsplit
    rw [← hsplit'] at hdiff
    have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
      have hpos_diff : 0 < epochValue P v C'.1 - epochValue P v C.1 := by
        rw [hdiff]
        exact mul_pos hpre_pos (mul_pos (P.reward_pos _) hρj_pos)
      linarith
    exact absurd (hopt C') (not_le_of_gt hgt)

/-- Index-based optimal cycle ordering: $\forall i < j,\, \gamma_{h,i} \ge \gamma_{h,j}$. -/
theorem ordering_of_cycles_fin {v : ℝ} {C : EpochPlan ι}
    (hopt : ∀ D : EpochPlan ι, epochValue P v D.1 ≤ epochValue P v C.1)
    {i j : Fin C.1.length} (hij : i < j) :
    rewardToRiskRatio P C.1[j] ≤ rewardToRiskRatio P C.1[i] :=
  (List.pairwise_iff_getElem.mp (ordering_of_cycles P hopt)) i.1 j.1 i.isLt j.isLt hij

/-- Bellman-value specialization of optimal cycle ordering for epoch `h : Fin K`. -/
theorem ordering_of_cycles_bellman [Fintype ι] {K : ℕ} (h : Fin K) (hlt : h.1 + 1 < K)
    {C : EpochPlan ι}
    (hopt : epochValue P (epochBellmanValue P K ⟨h.1 + 1, hlt⟩) C.1 = epochBellmanValue P K h) :
    C.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  refine ordering_of_cycles P (v := epochBellmanValue P K ⟨h.1 + 1, hlt⟩) fun D ↦ ?_
  rw [hopt, epochBellmanValue_castSucc P h hlt]
  exact Finset.le_sup' (f := fun E : EpochPlan ι ↦
    epochExpectedReward P E.1 + epochSurvProb P E.1 * epochBellmanValue P K ⟨h.1 + 1, hlt⟩)
    (Finset.mem_univ D)

private lemma exists_longest_pos_prefix (C : List ι) :
    ∃ pre suf : List ι, C = pre ++ suf ∧ 0 < epochSurvProb P pre ∧
      (suf = [] ∨ ∃ z suf', suf = z :: suf' ∧ P.survProb z = 0) := by
  induction C with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons x xs ih =>
    by_cases hx : P.survProb x = 0
    · exact ⟨[], x :: xs, rfl, by simp, Or.inr ⟨x, xs, rfl, hx⟩⟩
    · have hxpos : 0 < P.survProb x := lt_of_le_of_ne (P.survProb_nonneg x) (Ne.symm hx)
      obtain ⟨pre, suf, hsplit, hpre_pos, hsuf⟩ := ih
      refine ⟨x :: pre, suf, by simp [hsplit], ?_, hsuf⟩
      rw [epochSurvProb_cons]
      exact mul_pos (sq_pos_of_pos hxpos) hpre_pos

/-- Strict inclusion criterion: if $v \ge 0$, `C` maximizes `epochValue P v`, and
$\gamma_j > \theta + v$, then $j \in \mathcal{C}$. -/
theorem mem_of_optimal_coe_lt_r2r {v : ℝ} (hv : 0 ≤ v) {C : EpochPlan ι}
    (hopt : ∀ D : EpochPlan ι, epochValue P v D.1 ≤ epochValue P v C.1)
    {j : ι} (hj : (P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P j) :
    j ∈ C.1 := by
  by_contra hjnot
  have hjpos_diff :
      0 < P.reward j * P.survProb j - (P.failureCost + v) * (1 - P.survProb j ^ 2) :=
    (coe_lt_rewardToRiskRatio_iff P (P.failureCost + v) j).mp hj
  have hρj_pos : 0 < P.survProb j := by
    by_contra h0
    have h0' : P.survProb j = 0 := le_antisymm (le_of_not_gt h0) (P.survProb_nonneg _)
    rw [h0', mul_zero, zero_sub, sq, mul_zero, sub_zero, mul_one] at hjpos_diff
    linarith [P.failureCost_nonneg]
  obtain ⟨pre, suf, hsplit, hpre_pos, hsuf⟩ := exists_longest_pos_prefix P C.1
  rcases hsuf with rfl | ⟨z, suf', rfl, hz⟩
  · rw [List.append_nil] at hsplit
    subst hsplit
    let C' : EpochPlan ι := ⟨C.1 ++ [j], C.2.append (List.nodup_singleton j) (by simp [hjnot])⟩
    have hdiff := epochValue_append_singleton_sub P v C.1 j
    have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
      have hpos_diff : 0 < epochValue P v C'.1 - epochValue P v C.1 := by
        rw [hdiff]
        exact mul_pos hpre_pos hjpos_diff
      linarith
    exact absurd (hopt C') (not_le_of_gt hgt)
  · have hnodup : (pre ++ z :: suf').Nodup := hsplit ▸ C.2
    have hpre_nodup : pre.Nodup := (List.nodup_append.mp hnodup).1
    have hj_not_pre : j ∉ pre := fun h ↦ hjnot (hsplit ▸ List.mem_append_left _ h)
    have hC_val :
        epochValue P v C.1 = epochExpectedReward P pre - epochSurvProb P pre * P.failureCost := by
      rw [hsplit, epochValue_append, epochValue_def, epochExpectedReward_cons,
        epochSurvProb_cons, hz]
      ring
    by_cases hθv : 0 < P.failureCost + v
    · let C' : EpochPlan ι := ⟨pre, hpre_nodup⟩
      have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
        rw [hC_val, epochValue_def]
        have hpos_diff : 0 < epochSurvProb P pre * (P.failureCost + v) := mul_pos hpre_pos hθv
        linarith
      exact absurd (hopt C') (not_le_of_gt hgt)
    · have hθv0 : P.failureCost + v = 0 :=
        le_antisymm (le_of_not_gt hθv) (add_nonneg P.failureCost_nonneg hv)
      have hθ0 : P.failureCost = 0 := by linarith [P.failureCost_nonneg]
      let C' : EpochPlan ι :=
        ⟨pre ++ [j], hpre_nodup.append (List.nodup_singleton j) (by simp [hj_not_pre])⟩
      have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
        have hv0 : v = 0 := by linarith
        rw [hC_val, epochValue_append, epochValue_def, epochExpectedReward_singleton,
          epochSurvProb_singleton]
        simp only [hθ0, hv0, mul_zero, zero_mul, add_zero, sub_zero]
        have hpos_diff : 0 < epochSurvProb P pre * (P.reward j * P.survProb j) :=
          mul_pos hpre_pos (mul_pos (P.reward_pos j) hρj_pos)
        linarith
      exact absurd (hopt C') (not_le_of_gt hgt)

/-- Strict exclusion criterion: if `C` maximizes `epochValue P v` and $\gamma_j < \theta + v$,
then $j \notin \mathcal{C}$. -/
theorem notMem_of_optimal_r2r_lt_coe {v : ℝ} {C : EpochPlan ι}
    (hopt : ∀ D : EpochPlan ι, epochValue P v D.1 ≤ epochValue P v C.1)
    {j : ι} (hj : rewardToRiskRatio P j < (P.failureCost + v : WithTop ℝ)) :
    j ∉ C.1 := by
  have hθv_pos : 0 < P.failureCost + v := by
    have h0 := rewardToRiskRatio_nonneg P j
    have hlt : (0 : WithTop ℝ) < (P.failureCost + v : WithTop ℝ) := lt_of_le_of_lt h0 hj
    exact WithTop.coe_lt_coe.mp hlt
  have hno_zero : ∀ x ∈ C.1, 0 < P.survProb x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨pre, suf, hsplit, hpre_pos, hsuf⟩ := exists_longest_pos_prefix P C.1
    rcases hsuf with rfl | ⟨z, suf', rfl, hz⟩
    · rw [List.append_nil] at hsplit
      obtain ⟨x, hx, hx0⟩ := hnot
      have hx' : x ∈ pre := hsplit ▸ hx
      have hpre_zero : ∀ l : List ι, x ∈ l → epochSurvProb P l = 0 := by
        intro l hxl
        induction l with
        | nil => simp at hxl
        | cons a l ih =>
          rw [epochSurvProb_cons]
          rcases List.mem_cons.mp hxl with rfl | hxl'
          · have ha0 : P.survProb x = 0 := le_antisymm hx0 (P.survProb_nonneg x)
            simp [ha0]
          · simp [ih hxl']
      have hz0 := hpre_zero pre hx'
      linarith
    · have hpre_nodup : pre.Nodup := (List.nodup_append.mp (hsplit ▸ C.2)).1
      let C' : EpochPlan ι := ⟨pre, hpre_nodup⟩
      have hC_val :
          epochValue P v C.1 = epochExpectedReward P pre - epochSurvProb P pre * P.failureCost := by
        rw [hsplit, epochValue_append, epochValue_def, epochExpectedReward_cons,
          epochSurvProb_cons, hz]
        ring
      have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
        rw [hC_val, epochValue_def]
        have hpos_diff : 0 < epochSurvProb P pre * (P.failureCost + v) :=
          mul_pos hpre_pos hθv_pos
        linarith
      exact absurd (hopt C') (not_le_of_gt hgt)
  intro hjC
  have hne : C.1 ≠ [] := List.ne_nil_of_mem hjC
  let pre := C.1.dropLast
  let last := C.1.getLast hne
  have hsplit : pre ++ [last] = C.1 := List.dropLast_append_getLast hne
  have hpre_nodup : pre.Nodup := by
    have hnd := C.2
    rw [← hsplit, List.nodup_append] at hnd
    exact hnd.1
  have hpre_pos : 0 < epochSurvProb P pre := by
    have hpos_of : ∀ l : List ι, (∀ x ∈ l, 0 < P.survProb x) → 0 < epochSurvProb P l := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [epochSurvProb_cons]
        exact mul_pos (sq_pos_of_pos (hl a List.mem_cons_self))
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    exact hpos_of pre fun x hx ↦ hno_zero x (hsplit ▸ List.mem_append_left _ hx)
  have hlast_le : rewardToRiskRatio P last ≤ rewardToRiskRatio P j := by
    have hsort := ordering_of_cycles P hopt
    rw [← hsplit, List.pairwise_append] at hsort
    rcases (List.mem_append.mp (hsplit ▸ hjC)) with hjpre | hjlast
    · exact hsort.2.2 j hjpre last (by simp)
    · rw [List.mem_singleton.mp hjlast]
  have hlast_lt : rewardToRiskRatio P last < (P.failureCost + v : WithTop ℝ) :=
    lt_of_le_of_lt hlast_le hj
  have hneg_diff :
      P.reward last * P.survProb last - (P.failureCost + v) * (1 - P.survProb last ^ 2) < 0 :=
    (rewardToRiskRatio_lt_coe_iff P (P.failureCost + v) last).mp hlast_lt
  let C' : EpochPlan ι := ⟨pre, hpre_nodup⟩
  have hdiff := epochValue_append_singleton_sub P v pre last
  rw [hsplit] at hdiff
  have hgt : epochValue P v C.1 < epochValue P v C'.1 := by
    have hmul : epochSurvProb P pre *
        (P.reward last * P.survProb last - (P.failureCost + v) * (1 - P.survProb last ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg hpre_pos hneg_diff
    linarith
  exact absurd (hopt C') (not_le_of_gt hgt)

private lemma epochValue_perm_of_pairwise_rec :
    ∀ (n : ℕ) (v : ℝ) {L₁ L₂ : List ι}, L₁.length = n → List.Perm L₁ L₂ →
      L₁.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) →
      L₂.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) →
      epochValue P v L₁ = epochValue P v L₂
  | 0, _, [], L₂, _, hp, _, _ => by
    have hnil : L₂ = [] := hp.nil_eq.symm
    subst hnil; rfl
  | n + 1, v, a :: L₁', L₂, hlen, hp, hs₁, hs₂ => by
    have haL₂ : a ∈ L₂ := hp.mem_iff.mp List.mem_cons_self
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem haL₂
    have hpre_eq : ∀ x ∈ pre, rewardToRiskRatio P x = rewardToRiskRatio P a := by
      intro x hx
      have hxa : rewardToRiskRatio P a ≤ rewardToRiskRatio P x :=
        (List.pairwise_append.mp hs₂).2.2 x hx a List.mem_cons_self
      have hxL₁ : x ∈ a :: L₁' := hp.mem_iff.mpr (List.mem_append_left _ hx)
      have hax : rewardToRiskRatio P x ≤ rewardToRiskRatio P a := by
        rcases List.mem_cons.mp hxL₁ with rfl | hx'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₁).1 x hx'
      exact le_antisymm hax hxa
    have hmove : ∀ (xs : List ι), (∀ x ∈ xs, rewardToRiskRatio P x = rewardToRiskRatio P a) →
        ∀ post : List ι, epochValue P v (xs ++ a :: post) = epochValue P v (a :: xs ++ post) := by
      intro xs hxs post
      induction xs with
      | nil => rfl
      | cons x xs ihxs =>
        have hxa := (rewardToRiskRatio_eq_iff_cross P x a).mp (hxs x List.mem_cons_self)
        have hswap := epochValue_swap_adjacent P v [] x a (xs ++ post)
        simp only [List.nil_append, epochSurvProb_nil, one_mul] at hswap
        have heq1 : epochValue P v (a :: x :: (xs ++ post)) =
            epochValue P v (x :: a :: (xs ++ post)) := by
          linarith
        have hstep : epochValue P v (x :: (xs ++ a :: post)) =
            epochValue P v (x :: (a :: (xs ++ post))) := by
          rw [epochValue_cons, ihxs fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)]
          exact (epochValue_cons P v x (a :: xs ++ post)).symm
        exact hstep.trans heq1.symm
    have hL₂_eq := hmove pre hpre_eq suf
    have hp' : List.Perm L₁' (pre ++ suf) := by
      have hp2 : List.Perm (a :: L₁') (a :: (pre ++ suf)) :=
        hp.trans (by simp [List.perm_middle])
      exact (List.perm_cons a).mp hp2
    have hs₂' :
        (pre ++ suf).Pairwise (fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x) := by
      have h2 := List.pairwise_append.mp hs₂
      refine List.pairwise_append.mpr ⟨h2.1, (List.pairwise_cons.mp h2.2.1).2, fun x hx y hy ↦ ?_⟩
      exact h2.2.2 x hx y (List.mem_cons_of_mem a hy)
    have hrec := epochValue_perm_of_pairwise_rec n v (Nat.succ.inj hlen) hp'
      (List.pairwise_cons.mp hs₁).2 hs₂'
    have hperm_tail : epochSurvProb P L₁' = epochSurvProb P (pre ++ suf) := epochSurvProb_perm P hp'
    rw [hL₂_eq]
    simp only [List.cons_append, epochValue_def, epochExpectedReward_cons, epochSurvProb_cons] at *
    have hL₁_eq : epochValue P v L₁' = epochValue P v (pre ++ suf) := hrec
    rw [epochValue_def, epochValue_def, hperm_tail] at hL₁_eq
    nlinarith

/-- Permutation invariance of `epochValue P v` among lists sorted non-increasingly by
`rewardToRiskRatio`. -/
lemma epochValue_perm_of_pairwise (v : ℝ) {L₁ L₂ : List ι} (hp : List.Perm L₁ L₂)
    (h₁ : L₁.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a))
    (h₂ : L₂.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)) :
    epochValue P v L₁ = epochValue P v L₂ :=
  epochValue_perm_of_pairwise_rec P L₁.length v rfl hp h₁ h₂

private lemma epochValue_eq_of_forall_r2r_eq (v : ℝ) {C : List ι}
    (hC : ∀ x ∈ C, rewardToRiskRatio P x = (P.failureCost + v : WithTop ℝ)) :
    epochValue P v C = v := by
  induction C with
  | nil => simp
  | cons a l ih =>
    have ha := (rewardToRiskRatio_eq_coe_iff P (P.failureCost + v) a).mp (hC a List.mem_cons_self)
    have hih := ih (fun x hx ↦ hC x (List.mem_cons_of_mem a hx))
    rw [epochValue_cons, hih, epochExpectedReward_singleton]
    linarith

/-- Tie-splitting property: if a non-increasingly sorted list `C` contains only elements with
$\gamma_x \ge \theta + v$, then filtering to the strict threshold $\gamma_x > \theta + v$
preserves `epochValue P v`. -/
theorem epochValue_eq_filter_gt_of_sorted {v : ℝ} {C : List ι}
    (hsort : C.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a))
    (hge : ∀ x ∈ C, (P.failureCost + v : WithTop ℝ) ≤ rewardToRiskRatio P x) :
    epochValue P v C =
      epochValue P v (C.filter fun x ↦
        @decide ((P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P x)
          (Classical.propDecidable _)) := by
  induction C with
  | nil => simp
  | cons a l ih =>
    have hsort_cons := List.pairwise_cons.mp hsort
    have hge_l : ∀ x ∈ l, (P.failureCost + v : WithTop ℝ) ≤ rewardToRiskRatio P x :=
      fun x hx ↦ hge x (List.mem_cons_of_mem a hx)
    have ha_ge := hge a List.mem_cons_self
    rcases lt_or_eq_of_le ha_ge with halt | haeq
    · have hfilt :
          (a :: l).filter (fun x ↦
              @decide ((P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P x)
                (Classical.propDecidable _)) =
            a :: l.filter (fun x ↦
              @decide ((P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P x)
                (Classical.propDecidable _)) := by
        simp [halt]
      rw [hfilt, epochValue_cons, epochValue_cons, ih hsort_cons.2 hge_l]
    · have hall_eq : ∀ x ∈ a :: l, rewardToRiskRatio P x = (P.failureCost + v : WithTop ℝ) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact haeq.symm
        · exact le_antisymm ((hsort_cons.1 x hxl).trans haeq.symm.le) (hge_l x hxl)
      have hfilt_nil :
          (a :: l).filter (fun x ↦
              @decide ((P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P x)
                (Classical.propDecidable _)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hall_eq x hx]
      rw [hfilt_nil, epochValue_nil, epochValue_eq_of_forall_r2r_eq P v hall_eq]

end CycleOptimality

/-! ### Corollary 1, Corollary 2, and Algorithm 1 (`solveRSPD`) -/

section GreedySolver

/-- Threshold optimality criterion: any `EpochPlan` containing precisely the packages with
$\gamma_i > \theta + v$ ($v \ge 0$) in non-increasing order of reward-to-risk ratio maximizes
`epochValue P v`. -/
theorem optimal_plan_of_r2r_threshold {ι : Type*} [Finite ι] (P : PackageDeliveryProblem ι)
    {v : ℝ} (hv : 0 ≤ v) {C : EpochPlan ι}
    (hmem : ∀ i : ι, i ∈ C.1 ↔ (P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P i)
    (hsort : C.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)) :
    ∀ D : EpochPlan ι, epochValue P v D.1 ≤ epochValue P v C.1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Dstar, -, hDstar⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := EpochPlan ι))
    fun D : EpochPlan ι ↦ epochValue P v D.1
  have hopt_Dstar : ∀ D : EpochPlan ι, epochValue P v D.1 ≤ epochValue P v Dstar.1 := fun D ↦ by
    rw [← hDstar]
    exact Finset.le_sup' (fun E : EpochPlan ι ↦ epochValue P v E.1) (Finset.mem_univ D)
  have hsort_Dstar := ordering_of_cycles P hopt_Dstar
  have hge_Dstar : ∀ x ∈ Dstar.1, (P.failureCost + v : WithTop ℝ) ≤ rewardToRiskRatio P x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    exact notMem_of_optimal_r2r_lt_coe P hopt_Dstar hlt hx
  let Dfilt := Dstar.1.filter fun x ↦
    @decide ((P.failureCost + v : WithTop ℝ) < rewardToRiskRatio P x) (Classical.propDecidable _)
  have hfilt_eq := epochValue_eq_filter_gt_of_sorted P hsort_Dstar hge_Dstar
  have hDfilt_nodup : Dfilt.Nodup := Dstar.2.filter _
  have hDfilt_sort : Dfilt.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
    hsort_Dstar.filter _
  have hDfilt_mem : ∀ i : ι, i ∈ Dfilt ↔ i ∈ C.1 := by
    intro i
    rw [hmem]
    simp only [Dfilt, List.mem_filter, decide_eq_true_iff, and_iff_right_iff_imp]
    intro hi
    exact mem_of_optimal_coe_lt_r2r P hv hopt_Dstar hi
  have hperm : List.Perm Dfilt C.1 := (List.perm_ext_iff_of_nodup hDfilt_nodup C.2).mpr hDfilt_mem
  have hval_eq : epochValue P v Dstar.1 = epochValue P v C.1 :=
    hfilt_eq.trans (epochValue_perm_of_pairwise P v hperm hDfilt_sort hsort)
  intro D
  exact (hopt_Dstar D).trans_eq hval_eq

/-- Any threshold plans at thresholds $t_2 \ge t_1$ satisfy inclusion `C₂.1 ⊆ C₁.1`. -/
theorem r2r_threshold_subset {ι : Type*} (P : PackageDeliveryProblem ι) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) {C₁ C₂ : EpochPlan ι}
    (h₁ : ∀ i : ι, i ∈ C₁.1 ↔ (t₁ : WithTop ℝ) < rewardToRiskRatio P i)
    (h₂ : ∀ i : ι, i ∈ C₂.1 ↔ (t₂ : WithTop ℝ) < rewardToRiskRatio P i) :
    C₂.1 ⊆ C₁.1 := by
  intro i hi
  have hlt : (t₂ : WithTop ℝ) < rewardToRiskRatio P i := (h₂ i).mp hi
  exact (h₁ i).mpr (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) hlt)

private lemma list_filter_sublist_of_imp {α : Type*} {p q : α → Bool}
    (hpq : ∀ a, q a = true → p a = true) : ∀ l : List α, List.Sublist (l.filter q) (l.filter p)
  | [] => .slnil
  | a :: l => by
    by_cases hq : q a = true
    · simp only [List.filter_cons, hq, hpq a hq]
      exact .cons_cons a (list_filter_sublist_of_imp hpq l)
    · by_cases hp : p a = true
      · simp only [List.filter_cons, hq, hp]
        exact .cons a (list_filter_sublist_of_imp hpq l)
      · simp only [List.filter_cons, hq, hp]
        exact list_filter_sublist_of_imp hpq l

variable {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)

/-- Bellman-value specialization of the strict threshold optimality criterion for epoch
`h : Fin K`. -/
theorem optimal_plan_of_r2r_threshold_bellman {K : ℕ} (h : Fin K) (hlt : h.1 + 1 < K)
    {C : EpochPlan ι}
    (hmem : ∀ i : ι, i ∈ C.1 ↔
      (P.failureCost + epochBellmanValue P K ⟨h.1 + 1, hlt⟩ : WithTop ℝ) < rewardToRiskRatio P i)
    (hsort : C.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)) :
    epochValue P (epochBellmanValue P K ⟨h.1 + 1, hlt⟩) C.1 = epochBellmanValue P K h := by
  have hopt := optimal_plan_of_r2r_threshold P (epochBellmanValue_nonneg P ⟨h.1 + 1, hlt⟩)
    hmem hsort
  rw [epochBellmanValue_castSucc P h hlt]
  simp_rw [← epochValue_def]
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup' (f := fun D : EpochPlan ι ↦
      epochValue P (epochBellmanValue P K ⟨h.1 + 1, hlt⟩) D.1) (Finset.mem_univ C)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ hopt D

/-- All packages sorted in non-increasing order of `rewardToRiskRatio`. -/
def sortedPackages : List ι :=
  @List.insertionSort ι (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)
    (Classical.decRel _) Finset.univ.toList

private lemma sortedPackages_perm : List.Perm (sortedPackages P) Finset.univ.toList :=
  @List.perm_insertionSort ι (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)
    (Classical.decRel _) Finset.univ.toList

/-- Duplicate-freeness of `sortedPackages P`. -/
lemma sortedPackages_nodup : (sortedPackages P).Nodup :=
  (sortedPackages_perm P).nodup_iff.mpr (Finset.nodup_toList _)

@[simp]
lemma mem_sortedPackages (i : ι) : i ∈ sortedPackages P := by
  rw [(sortedPackages_perm P).mem_iff]
  exact Finset.mem_toList.mpr (Finset.mem_univ i)

/-- `sortedPackages P` is ordered non-increasingly by `rewardToRiskRatio P`. -/
lemma sortedPackages_pairwise :
    (sortedPackages P).Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  have htot : Std.Total (fun a b : ι ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
    ⟨fun a b ↦ le_total (rewardToRiskRatio P b) (rewardToRiskRatio P a)⟩
  have htrans : IsTrans ι (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
    ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  exact @List.pairwise_insertionSort ι (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)
    (Classical.decRel _) htot htrans Finset.univ.toList

/-- Constructs the threshold-filtered ordered `EpochPlan` $\{i \in \iota \mid \gamma_i > \tau\}$
from `sortedPackages P`. -/
def thresholdEpochPlan (thresh : ℝ) : EpochPlan ι :=
  ⟨(sortedPackages P).filter fun i ↦
      @decide ((thresh : WithTop ℝ) < rewardToRiskRatio P i) (Classical.propDecidable _),
    (sortedPackages_nodup P).filter _⟩

@[simp]
lemma mem_thresholdEpochPlan (thresh : ℝ) (i : ι) :
    i ∈ (thresholdEpochPlan P thresh).1 ↔ (thresh : WithTop ℝ) < rewardToRiskRatio P i := by
  simp [thresholdEpochPlan]

/-- `thresholdEpochPlan P thresh` preserves non-increasing `rewardToRiskRatio` ordering. -/
lemma thresholdEpochPlan_pairwise (thresh : ℝ) :
    (thresholdEpochPlan P thresh).1.Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
  (sortedPackages_pairwise P).filter _

/-- Raising the threshold narrows `thresholdEpochPlan` to an ordered sublist. -/
lemma thresholdEpochPlan_sublist_of_le {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    List.Sublist (thresholdEpochPlan P t₂).1 (thresholdEpochPlan P t₁).1 := by
  refine list_filter_sublist_of_imp (fun i hi ↦ ?_) (sortedPackages P)
  simp only [decide_eq_true_eq] at hi ⊢
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) hi

/-- Backward scalar Bellman value recursion using threshold-filtered plans `thresholdEpochPlan`. -/
def algoBellmanValue : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    let C := thresholdEpochPlan P (P.failureCost + algoBellmanValue m)
    epochExpectedReward P C.1 + epochSurvProb P C.1 * algoBellmanValue m

@[simp]
lemma algoBellmanValue_zero : algoBellmanValue P 0 = 0 := by rfl

/-- Step unfolding of `algoBellmanValue` in terms of `epochValue`. -/
lemma algoBellmanValue_succ (m : ℕ) :
    algoBellmanValue P (m + 1) =
      epochValue P (algoBellmanValue P m)
        (thresholdEpochPlan P (P.failureCost + algoBellmanValue P m)).1 := by rfl

/-- Exact coincidence between the backward threshold-value recursion `algoBellmanValue P m` and
`remainingBellmanValue P m`. -/
theorem algoBellmanValue_eq_remainingBellmanValue (m : ℕ) :
    algoBellmanValue P m = remainingBellmanValue P m := by
  induction m with
  | zero => rw [algoBellmanValue_zero, remainingBellmanValue_zero]
  | succ m ih =>
    rw [algoBellmanValue_succ, ih, remainingBellmanValue_succ]
    have hopt := optimal_plan_of_r2r_threshold P (remainingBellmanValue_nonneg P m)
      (mem_thresholdEpochPlan P (P.failureCost + remainingBellmanValue P m))
      (thresholdEpochPlan_pairwise P (P.failureCost + remainingBellmanValue P m))
    refine le_antisymm ?_ ?_
    · exact Finset.le_sup' (f := fun C : EpochPlan ι ↦
        epochExpectedReward P C.1 + epochSurvProb P C.1 * remainingBellmanValue P m)
        (Finset.mem_univ _)
    · exact Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ hopt D

/-- Backward greedy solver constructing an optimal $K$-epoch delivery plan by filtering
`sortedPackages P` at each epoch threshold $\theta + V_{h+1}$. -/
def solveRSPD (K : ℕ) (h : Fin K) : EpochPlan ι :=
  thresholdEpochPlan P (P.failureCost + algoBellmanValue P (K - 1 - h.1))

/-- Characterization of `solveRSPD` membership in terms of `remainingBellmanValue` and
`rewardToRiskRatio`. -/
lemma mem_solveRSPD_iff {K : ℕ} (h : Fin K) (i : ι) :
    i ∈ (solveRSPD P K h).1 ↔
      (P.failureCost + remainingBellmanValue P (K - 1 - h.1) : WithTop ℝ) <
        rewardToRiskRatio P i := by
  rw [solveRSPD, mem_thresholdEpochPlan, algoBellmanValue_eq_remainingBellmanValue,
    WithTop.coe_add]

/-- Every epoch plan produced by `solveRSPD` is ordered non-increasingly by
`rewardToRiskRatio`. -/
theorem solveRSPD_pairwise (K : ℕ) (h : Fin K) :
    (solveRSPD P K h).1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
  thresholdEpochPlan_pairwise P _

/-- Backward greedy optimality: `solveRSPD P K` attains `remainingBellmanValue P K` and maximizes
`totalExpectedReward` among all `K`-epoch delivery plans. -/
theorem solveRSPD_optimal (K : ℕ) :
    totalExpectedReward P (solveRSPD P K) = remainingBellmanValue P K ∧
      ∀ C : Fin K → EpochPlan ι,
        totalExpectedReward P C ≤ totalExpectedReward P (solveRSPD P K) := by
  have heq : totalExpectedReward P (solveRSPD P K) = remainingBellmanValue P K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [totalExpectedReward_succ]
      have htail_plan : (fun h : Fin K ↦ solveRSPD P (K + 1) h.succ) = solveRSPD P K := by
        ext h x
        simp only [solveRSPD, Fin.val_succ]
        have hsub : K + 1 - 1 - (h.1 + 1) = K - 1 - h.1 := by omega
        rw [hsub]
      rw [htail_plan, ih, ← algoBellmanValue_eq_remainingBellmanValue P (K + 1)]
      have h0 : solveRSPD P (K + 1) 0 =
          thresholdEpochPlan P (P.failureCost + algoBellmanValue P K) := by
        simp [solveRSPD]
      rw [h0, algoBellmanValue_succ, epochValue_def]
      rw [algoBellmanValue_eq_remainingBellmanValue]
  exact ⟨heq, fun C ↦ (totalExpectedReward_le_remainingBellmanValue P K C).trans_eq heq.symm⟩

/-- Epoch-to-epoch ordered sublist monotonicity: for every epoch $h$,
`(solveRSPD P (K + 1) h.castSucc).1` is a sublist of `(solveRSPD P (K + 1) h.succ).1`. -/
theorem solveRSPD_sublist {K : ℕ} (h : Fin K) :
    List.Sublist (solveRSPD P (K + 1) h.castSucc).1 (solveRSPD P (K + 1) h.succ).1 := by
  simp only [solveRSPD, Fin.val_castSucc, Fin.val_succ]
  refine thresholdEpochPlan_sublist_of_le P ?_
  rw [algoBellmanValue_eq_remainingBellmanValue, algoBellmanValue_eq_remainingBellmanValue]
  refine add_le_add_right (remainingBellmanValue_mono P ?_) _
  omega

/-- Epoch-to-epoch subset monotonicity: for every epoch $h$,
`(solveRSPD P (K + 1) h.castSucc).1 ⊆ (solveRSPD P (K + 1) h.succ).1`. -/
theorem solveRSPD_subset {K : ℕ} (h : Fin K) :
    (solveRSPD P (K + 1) h.castSucc).1 ⊆ (solveRSPD P (K + 1) h.succ).1 :=
  (solveRSPD_sublist P h).subset

end GreedySolver

/-! ### Corollary 3: Heterogeneous-Epoch RSPD -/

section HeterogeneousEpochs

/-- Restriction of a `PackageDeliveryProblem ι` to a subset of available packages `S : Finset ι`. -/
def PackageDeliveryProblem.restrict {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι) :
    PackageDeliveryProblem { i : ι // i ∈ S } where
  reward x := P.reward x.1
  survProb x := P.survProb x.1
  failureCost := P.failureCost
  reward_pos x := P.reward_pos x.1
  survProb_nonneg x := P.survProb_nonneg x.1
  survProb_le_one x := P.survProb_le_one x.1
  failureCost_nonneg := P.failureCost_nonneg

lemma restrict_failureCost {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι) :
    (P.restrict S).failureCost = P.failureCost := by rfl

lemma epochSurvProb_map_val {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (C : List { i : ι // i ∈ S }) :
    epochSurvProb P (C.map Subtype.val) = epochSurvProb (P.restrict S) C := by
  induction C with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, epochSurvProb_cons P, ih, epochSurvProb_cons (P.restrict S)]
    rfl

lemma epochGrossReward_map_val {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (C : List { i : ι // i ∈ S }) :
    epochGrossReward P (C.map Subtype.val) = epochGrossReward (P.restrict S) C := by
  induction C with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, epochGrossReward_cons P, ih, epochGrossReward_cons (P.restrict S)]
    rfl

lemma epochExpectedReward_map_val {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (C : List { i : ι // i ∈ S }) :
    epochExpectedReward P (C.map Subtype.val) = epochExpectedReward (P.restrict S) C := by
  rw [epochExpectedReward_def P, epochExpectedReward_def (P.restrict S),
    epochGrossReward_map_val P, epochSurvProb_map_val P, restrict_failureCost P S]

lemma epochValue_map_val {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (v : ℝ) (C : List { i : ι // i ∈ S }) :
    epochValue P v (C.map Subtype.val) = epochValue (P.restrict S) v C := by
  rw [epochValue_def P, epochValue_def (P.restrict S), epochExpectedReward_map_val P,
    epochSurvProb_map_val P]

lemma rewardToRiskRatio_restrict {ι : Type*} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (x : { i : ι // i ∈ S }) :
    rewardToRiskRatio (P.restrict S) x = rewardToRiskRatio P x.1 := by
  simp [rewardToRiskRatio_def, rewardToRiskRatioReal_def, PackageDeliveryProblem.restrict]

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Backward Bellman value for heterogeneous-epoch RSPD where epoch `h : Fin K` has available
package set `avail h : Finset ι`. -/
def hetRemainingBellmanValue : (K : ℕ) → (Fin K → Finset ι) → ℝ
  | 0, _ => 0
  | K + 1, avail =>
    Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan { i : ι // i ∈ avail 0 } ↦
      epochValue (P.restrict (avail 0)) (hetRemainingBellmanValue K fun j ↦ avail j.succ) C.1

@[simp]
lemma hetRemainingBellmanValue_zero (avail : Fin 0 → Finset ι) :
    hetRemainingBellmanValue P 0 avail = 0 := by rfl

lemma hetRemainingBellmanValue_succ (K : ℕ) (avail : Fin (K + 1) → Finset ι) :
    hetRemainingBellmanValue P (K + 1) avail =
      Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan { i : ι // i ∈ avail 0 } ↦
        epochValue (P.restrict (avail 0))
          (hetRemainingBellmanValue P K fun j ↦ avail j.succ) C.1 := by rfl

/-- Nonnegativity of the heterogeneous-epoch Bellman value. -/
lemma hetRemainingBellmanValue_nonneg (K : ℕ) (avail : Fin K → Finset ι) :
    0 ≤ hetRemainingBellmanValue P K avail := by
  induction K with
  | zero => simp [hetRemainingBellmanValue]
  | succ K ih =>
    rw [hetRemainingBellmanValue]
    have hempty := Finset.le_sup' (f := fun C : EpochPlan { i : ι // i ∈ avail 0 } ↦
      epochValue (P.restrict (avail 0)) (hetRemainingBellmanValue P K fun j ↦ avail j.succ) C.1)
      (Finset.mem_univ (emptyEpochPlan { i : ι // i ∈ avail 0 }))
    simp only [emptyEpochPlan_val, epochValue_nil] at hempty
    exact (ih fun j ↦ avail j.succ).trans hempty

/-- Backward greedy value recursion for heterogeneous-epoch RSPD with epoch-dependent available
package sets $\mathcal{T}_h$. -/
def hetAlgoBellmanValue : (K : ℕ) → (Fin K → Finset ι) → ℝ
  | 0, _ => 0
  | K + 1, avail =>
    let vtail := hetAlgoBellmanValue K fun j ↦ avail j.succ
    let C := thresholdEpochPlan (P.restrict (avail 0)) (P.failureCost + vtail)
    epochValue (P.restrict (avail 0)) vtail C.1

/-- Exact coincidence between `hetAlgoBellmanValue` and `hetRemainingBellmanValue`. -/
theorem hetAlgoBellmanValue_eq_hetRemainingBellmanValue (K : ℕ) (avail : Fin K → Finset ι) :
    hetAlgoBellmanValue P K avail = hetRemainingBellmanValue P K avail := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [hetAlgoBellmanValue, hetRemainingBellmanValue, ih (fun j ↦ avail j.succ)]
    set vtail := hetRemainingBellmanValue P K fun j ↦ avail j.succ
    have hopt := optimal_plan_of_r2r_threshold (P.restrict (avail 0))
      (hetRemainingBellmanValue_nonneg P K fun j ↦ avail j.succ)
      (mem_thresholdEpochPlan (P.restrict (avail 0)) (P.failureCost + vtail))
      (thresholdEpochPlan_pairwise (P.restrict (avail 0)) (P.failureCost + vtail))
    refine le_antisymm ?_ ?_
    · exact Finset.le_sup' (f := fun D : EpochPlan { i : ι // i ∈ avail 0 } ↦
        epochValue (P.restrict (avail 0)) vtail D.1) (Finset.mem_univ _)
    · exact Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ hopt D

/-- Heterogeneous-epoch greedy solver returning an optimal `K`-epoch plan whose epoch-`h`
deliveries lie in `avail h` and are sorted non-increasingly by `rewardToRiskRatio`. -/
def solveHetRSPD : (K : ℕ) → (Fin K → Finset ι) → Fin K → EpochPlan ι
  | 0, _, h => Fin.elim0 h
  | K + 1, avail, h =>
    Fin.cases
      (let C₀ := thresholdEpochPlan (P.restrict (avail 0))
        (P.failureCost + hetAlgoBellmanValue P K fun j ↦ avail j.succ)
      ⟨C₀.1.map Subtype.val, C₀.2.map Subtype.coe_injective⟩)
      (fun j ↦ solveHetRSPD K (fun k ↦ avail k.succ) j)
      h

/-- Feasibility of `solveHetRSPD`: every delivery in epoch `h` belongs to `avail h`. -/
theorem solveHetRSPD_mem_avail (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) (i : ι)
    (hi : i ∈ (solveHetRSPD P K avail h).1) :
    i ∈ avail h := by
  induction K with
  | zero => exact Fin.elim0 h
  | succ K ih =>
    refine Fin.cases (fun hi0 ↦ ?_) (fun j hij ↦ ?_) h hi
    · simp only [solveHetRSPD, Fin.cases_zero, List.mem_map, Subtype.exists, exists_and_right,
        exists_eq_right] at hi0
      exact hi0.1
    · exact ih (fun k ↦ avail k.succ) j hij

/-- Ordering of `solveHetRSPD`: every epoch plan is ordered non-increasingly by
`rewardToRiskRatio`. -/
theorem solveHetRSPD_pairwise (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) :
    (solveHetRSPD P K avail h).1.Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  induction K with
  | zero => exact Fin.elim0 h
  | succ K ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) h
    · simp only [solveHetRSPD, Fin.cases_zero, List.pairwise_map]
      simpa [rewardToRiskRatio_restrict] using
        thresholdEpochPlan_pairwise (P.restrict (avail 0))
          (P.failureCost + hetAlgoBellmanValue P K fun j ↦ avail j.succ)
    · exact ih (fun k ↦ avail k.succ) j

/-- Heterogeneous-epoch optimality: `solveHetRSPD P K avail` attains
`hetRemainingBellmanValue P K avail` and maximizes `totalExpectedReward` over all `K`-epoch plans
constrained to `avail h` in each epoch `h`. -/
theorem solveHetRSPD_optimal (K : ℕ) (avail : Fin K → Finset ι) :
    totalExpectedReward P (solveHetRSPD P K avail) = hetRemainingBellmanValue P K avail ∧
      ∀ C : Fin K → EpochPlan ι, (∀ h i, i ∈ (C h).1 → i ∈ avail h) →
        totalExpectedReward P C ≤ totalExpectedReward P (solveHetRSPD P K avail) := by
  have heq :
      totalExpectedReward P (solveHetRSPD P K avail) = hetRemainingBellmanValue P K avail := by
    induction K with
    | zero => simp [hetRemainingBellmanValue]
    | succ K ih =>
      rw [totalExpectedReward_succ]
      have htail : (fun j : Fin K ↦ solveHetRSPD P (K + 1) avail j.succ) =
          solveHetRSPD P K fun k ↦ avail k.succ := by
        ext j x
        simp [solveHetRSPD]
      rw [htail, ih (fun k ↦ avail k.succ),
        ← hetAlgoBellmanValue_eq_hetRemainingBellmanValue P (K + 1) avail]
      simp only [solveHetRSPD, Fin.cases_zero]
      rw [epochExpectedReward_map_val, epochSurvProb_map_val,
        ← epochValue_def (P.restrict (avail 0)),
        ← hetAlgoBellmanValue_eq_hetRemainingBellmanValue P K (fun j ↦ avail j.succ)]
      rfl
  refine ⟨heq, fun C hC ↦ ?_⟩
  rw [heq]
  clear heq
  induction K with
  | zero => simp [hetRemainingBellmanValue]
  | succ K ih =>
    rw [totalExpectedReward_succ, hetRemainingBellmanValue]
    let C₀_sub : EpochPlan { i : ι // i ∈ avail 0 } :=
      ⟨(C 0).1.attachWith (· ∈ avail 0) (hC 0), by
        refine List.Nodup.of_map Subtype.val ?_
        simpa using (C 0).2⟩
    have hC₀_val : (C 0).1 = C₀_sub.1.map Subtype.val := by
      simp [C₀_sub]
    have htail_le := ih (fun k ↦ avail k.succ) (fun j ↦ C j.succ) (fun j i hi ↦ hC j.succ i hi)
    calc
      epochExpectedReward P (C 0).1 +
          epochSurvProb P (C 0).1 * totalExpectedReward P (fun h : Fin K ↦ C h.succ)
        ≤ epochExpectedReward P (C 0).1 +
            epochSurvProb P (C 0).1 * hetRemainingBellmanValue P K fun j ↦ avail j.succ :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left htail_le (epochSurvProb_nonneg P (C 0).1)) _
      _ = epochValue (P.restrict (avail 0))
            (hetRemainingBellmanValue P K fun j ↦ avail j.succ) C₀_sub.1 := by
          rw [hC₀_val, epochExpectedReward_map_val, epochSurvProb_map_val, epochValue_def]
      _ ≤ _ := Finset.le_sup' (f := fun D : EpochPlan { i : ι // i ∈ avail 0 } ↦
          epochValue (P.restrict (avail 0)) (hetRemainingBellmanValue P K fun j ↦ avail j.succ) D.1)
          (Finset.mem_univ C₀_sub)

end HeterogeneousEpochs

end Papers.arxiv_2110_09917

end
end
