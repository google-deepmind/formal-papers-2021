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

public import Papers.arxiv_2110_09917.FiniteHorizonOptimal
public import Papers.arxiv_2110_09917.InfiniteHorizonFormulation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Infinite-Horizon Optimal Package Delivery Plans and Threshold-Gated Singleton Solver

Formalizes the epoch risk ratio, evaluates stationary `IHRSPD` plans in closed form, proves
optimality of the highest reward-to-risk singleton among nonempty epoch plans, provides the
counterexample to the paper's unguarded singleton corollary when $\gamma_{\max} < \theta$,
establishes optimality of the threshold-gated solver `solveIHRSPD` over all (possibly
non-stationary) infinite-horizon plans, and validates both finite- and infinite-horizon optimality
on non-degenerate 3-package (`Fin 3`) problem instances.

## Main declarations

* `Papers.arxiv_2110_09917.epochRiskRatio`: epoch risk ratio
  $\epsilon(C) = E(C \mid \alpha = 1) / (1 - \bar{\rho}(C))$.
* `Papers.arxiv_2110_09917.ihrExpectedReward_const_summable`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_const_eq_epochRiskRatio`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_const_empty`: evaluates any stationary
  `IHRSPD` plan via `epochRiskRatio` (and `0` on the empty plan).
* `Papers.arxiv_2110_09917.maxR2RPackage`,
  `Papers.arxiv_2110_09917.epochRiskRatio_le_singleton_maxR2RPackage`: package maximizing
  `rewardToRiskRatio P` and proof that every nonempty plan has `epochRiskRatio` at most
  `epochRiskRatio P [maxR2RPackage P]`.
* `Papers.arxiv_2110_09917.not_optimal_singleton_of_maxR2R_lt_failureCost`,
  `Papers.arxiv_2110_09917.solveIHRSPD`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_solveIHRSPD`,
  `Papers.arxiv_2110_09917.solveIHRSPD_optimal`,
  `Papers.arxiv_2110_09917.exists_ihrOptimal_stationary_plan`: counterexample when
  $\gamma_{\max} < \theta$, the threshold-gated solver `solveIHRSPD` returning `[maxR2RPackage P]`
  if $\gamma_{\max} > \theta$ and `[]` otherwise, and global optimality attaining
  $\max(0, \gamma_{\max} - \theta)$ over all non-stationary plans.
* `Papers.arxiv_2110_09917.finThreeProblem`,
  `Papers.arxiv_2110_09917.finThree_strictly_nested_and_ihr_optimal`,
  `Papers.arxiv_2110_09917.finThree_idle_ihr_optimal`: concrete `Fin 3` intended-domain
  checks exhibiting strictly nested 3-epoch plans and both $\gamma_{\max} > \theta$ and
  $\gamma_{\max} < \theta$ infinite-horizon regimes.

## Source correspondence

Corresponds to the final part of Subsection III-B (`variants.tex` lines 240–289) of
`arXiv:2110.09917v1`:
* Definition 8 (`variants.tex` lines 243–248, Epoch Risk Ratio): `epochRiskRatio`,
  `epochRiskRatio_singleton`, `epochRiskRatio_eq_gross_div_sub`.
* Lemma 6 (`variants.tex` lines 253–266): `ihrExpectedReward_const_summable`,
  `ihrExpectedReward_const_eq_epochRiskRatio`, `ihrExpectedReward_const_empty`.
* Lemma 7 (`variants.tex` lines 269–282, Eq. (22)): `maxR2RPackage`,
  `epochRiskRatio_le_singleton_maxR2RPackage`.
* Corollary 5 (`variants.tex` lines 284–287 and $O(n)$ algorithm remark): counterexample
  `not_optimal_singleton_of_maxR2R_lt_failureCost`, repaired threshold-gated solver `solveIHRSPD`,
  `ihrExpectedReward_solveIHRSPD`, `solveIHRSPD_optimal`, `exists_ihrOptimal_stationary_plan`
  (linear-time `TimeM ℕ` solver and $O(n)$ `CostIsBigO` bound in `AlgorithmComplexity`).

## Formalization Notes

* Corollary 5 (`variants.tex` lines 284–287) asserts unconditionally that repeating the highest
  reward-to-risk package `{W_max}` every epoch solves `IHRSPD`. When $\gamma_{\max} < \theta$,
  `epochRiskRatio P [W_max] = γ_max - θ < 0`, so repeating `{W_max}` yields strictly negative
  expected reward while the empty plan yields `0`
  (`not_optimal_singleton_of_maxR2R_lt_failureCost`). Repaired by gating on $\gamma_{\max} >
  \theta$ (`solveIHRSPD`, `solveIHRSPD_optimal`).
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_09917

/-! ### Epoch Risk Ratio and Stationary Plan Evaluation -/

section EpochRiskRatioAndLemma6

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Epoch risk ratio $\epsilon(C) = E(C \mid \alpha = 1) / (1 - \bar{\rho}(C))$ of an epoch
plan `C : List ι` (taking `0` by division default on `C = []`, matching `ihrExpectedReward` on
the empty stationary plan). -/
def epochRiskRatio (C : List ι) : ℝ :=
  epochExpectedReward P C / (1 - epochSurvProb P C)

lemma epochRiskRatio_def (C : List ι) :
    epochRiskRatio P C = epochExpectedReward P C / (1 - epochSurvProb P C) := by rfl

@[simp]
lemma epochRiskRatio_nil : epochRiskRatio P [] = 0 := by
  simp [epochRiskRatio_def]

/-- Expression of `epochRiskRatio` in terms of `epochGrossReward` whenever $\bar{\rho}(C) < 1$. -/
lemma epochRiskRatio_eq_gross_div_sub {C : List ι} (hsurv : epochSurvProb P C < 1) :
    epochRiskRatio P C = epochGrossReward P C / (1 - epochSurvProb P C) - P.failureCost := by
  have hden : 1 - epochSurvProb P C ≠ 0 := sub_ne_zero.mpr hsurv.ne'
  rw [epochRiskRatio_def, epochExpectedReward_def, sub_div, mul_div_cancel_right₀ _ hden]

/-- For a single package `i` with $\rho_i < 1$, `epochRiskRatio P [i] = γ_i - θ`. -/
theorem epochRiskRatio_singleton {i : ι} (hi : P.survProb i < 1) :
    epochRiskRatio P [i] = rewardToRiskRatioReal P i - P.failureCost := by
  have hsurv : epochSurvProb P [i] < 1 := by
    rw [epochSurvProb_singleton]
    have h0 := P.survProb_nonneg i
    nlinarith
  rw [epochRiskRatio_eq_gross_div_sub P hsurv, epochGrossReward_singleton, epochSurvProb_singleton,
    rewardToRiskRatioReal_def]

/-- Repeating the empty plan `emptyEpochPlan ι` yields zero infinite-horizon expected reward. -/
@[simp]
lemma ihrExpectedReward_const_empty :
    ihrExpectedReward P (fun _ : ℕ ↦ emptyEpochPlan ι) = 0 := by
  simp [ihrExpectedReward_def]

/-- Stationary stage-reward summability: any stationary plan `fun _ ↦ C` with
$\bar{\rho}(C) < 1$ has a summable infinite-horizon stage-reward series. -/
theorem ihrExpectedReward_const_summable {C : EpochPlan ι} (hsurv : epochSurvProb P C.1 < 1) :
    Summable fun h : ℕ ↦ epochExpectedReward P C.1 * ihrReachProb P (fun _ ↦ C) h := by
  simp_rw [ihrReachProb_const]
  exact (summable_geometric_of_lt_one (epochSurvProb_nonneg P C.1) hsurv).mul_left _

/-- Closed-form stationary evaluation: under a stationary plan `fun _ ↦ C` with
$\bar{\rho}(C) < 1$, `ihrExpectedReward P (fun _ ↦ C) = epochRiskRatio P C.1`. -/
theorem ihrExpectedReward_const_eq_epochRiskRatio {C : EpochPlan ι}
    (hsurv : epochSurvProb P C.1 < 1) :
    ihrExpectedReward P (fun _ ↦ C) = epochRiskRatio P C.1 := by
  rw [ihrExpectedReward_def]
  simp_rw [ihrReachProb_const]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (epochSurvProb_nonneg P C.1) hsurv,
    epochRiskRatio_def]
  ring

end EpochRiskRatioAndLemma6

/-! ### Maximal Reward-to-Risk Package and Nonempty Epoch-Risk Bound -/

section Lemma7MaxEpochRiskRatio

/-- Package `i : ι` maximizing the extended reward-to-risk ratio `rewardToRiskRatio P : WithTop ℝ`
(avoiding the real-valued totalization `/ 0 = 0` when `survProb i = 1`). -/
def maxR2RPackage {ι : Type*} [Fintype ι] [Nonempty ι] (P : PackageDeliveryProblem ι) : ι :=
  (Finset.univ.exists_max_image (rewardToRiskRatio P) Finset.univ_nonempty).choose

/-- Every package has `WithTop` ratio bounded above by `rewardToRiskRatio P (maxR2RPackage P)`. -/
lemma rewardToRiskRatio_le_maxR2RPackage {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (i : ι) :
    rewardToRiskRatio P i ≤ rewardToRiskRatio P (maxR2RPackage P) :=
  (Finset.univ.exists_max_image (rewardToRiskRatio P) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

/-- Under `P.IsStrictlyRisky`, every package has `rewardToRiskRatioReal` bounded above by
`rewardToRiskRatioReal P (maxR2RPackage P)`. -/
lemma rewardToRiskRatioReal_le_maxR2RPackage {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) (i : ι) :
    rewardToRiskRatioReal P i ≤ rewardToRiskRatioReal P (maxR2RPackage P) := by
  have hle := rewardToRiskRatio_le_maxR2RPackage P i
  rw [rewardToRiskRatio_coe_of_lt_one P (hP i),
    rewardToRiskRatio_coe_of_lt_one P (hP (maxR2RPackage P)), WithTop.coe_le_coe] at hle
  exact hle

/-- Gross-reward upper bound: for every list `C : List ι`,
`epochGrossReward P C ≤ γ_max * (1 - epochSurvProb P C)`. -/
lemma epochGrossReward_le_mul_one_sub_survProb {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) (C : List ι) :
    epochGrossReward P C ≤
      rewardToRiskRatioReal P (maxR2RPackage P) * (1 - epochSurvProb P C) := by
  set γ_max := rewardToRiskRatioReal P (maxR2RPackage P)
  induction C with
  | nil => simp
  | cons i C ih =>
    have hρ₀ := P.survProb_nonneg i
    have hρ₁ := hP i
    have hden : 0 < 1 - P.survProb i ^ 2 := by nlinarith
    have hi : P.reward i * P.survProb i ≤ γ_max * (1 - P.survProb i ^ 2) := by
      have hle := rewardToRiskRatioReal_le_maxR2RPackage P hP i
      rw [rewardToRiskRatioReal_def, div_le_iff₀ hden] at hle
      exact hle
    rw [epochGrossReward_cons, epochSurvProb_cons]
    calc
      P.reward i * P.survProb i + P.survProb i ^ 2 * epochGrossReward P C
        ≤ γ_max * (1 - P.survProb i ^ 2) + P.survProb i ^ 2 * (γ_max * (1 - epochSurvProb P C)) :=
          add_le_add hi (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
      _ = γ_max * (1 - P.survProb i ^ 2 * epochSurvProb P C) := by ring

/-- Conditional expected-reward upper bound: for every list `C : List ι`,
`epochExpectedReward P C ≤ (γ_max - θ) * (1 - epochSurvProb P C)`. -/
lemma epochExpectedReward_le_mul_one_sub_survProb {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) (C : List ι) :
    epochExpectedReward P C ≤
      (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost) * (1 - epochSurvProb P C) := by
  rw [epochExpectedReward_def]
  have hgross := epochGrossReward_le_mul_one_sub_survProb P hP C
  linarith

/-- Singleton epoch risk ratio maximality among nonempty plans: under `P.IsStrictlyRisky`, every
nonempty epoch plan `C ≠ []` has `epochRiskRatio` bounded above by
`epochRiskRatio P [maxR2RPackage P]`. -/
theorem epochRiskRatio_le_singleton_maxR2RPackage {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) {C : List ι} (hC : C ≠ []) :
    epochRiskRatio P C ≤ epochRiskRatio P [maxR2RPackage P] := by
  have hsurv : epochSurvProb P C < 1 := epochSurvProb_lt_one_of_ne_nil P hP hC
  have hden : 0 < 1 - epochSurvProb P C := sub_pos.mpr hsurv
  rw [epochRiskRatio_def, div_le_iff₀ hden, epochRiskRatio_singleton P (hP (maxR2RPackage P))]
  exact epochExpectedReward_le_mul_one_sub_survProb P hP C

end Lemma7MaxEpochRiskRatio

/-! ### Idle-Regime Counterexample, Threshold-Gated Solver, and Global Optimality -/

section Corollary5AndAlgorithm

/-- Counterexample showing suboptimality of repeating the maximal-ratio singleton when
$\gamma_{\max} < \theta$: on a strictly risky `Fin 1` instance with $r_0 = 1$, $\rho_0 = 1/2$, and
$\theta = 2$, we have $\gamma_{\max} = 2/3 < 2$, so repeating the singleton yields expected reward
$-4/3 < 0$ and is strictly worse than the empty stationary plan. -/
theorem not_optimal_singleton_of_maxR2R_lt_failureCost :
    ∃ P : PackageDeliveryProblem (Fin 1),
      P.IsStrictlyRisky ∧
      ihrExpectedReward P (fun _ ↦ singletonEpochPlan (maxR2RPackage P)) <
        ihrExpectedReward P (fun _ ↦ emptyEpochPlan (Fin 1)) := by
  let P : PackageDeliveryProblem (Fin 1) :=
    { reward := fun _ ↦ 1
      survProb := fun _ ↦ 1 / 2
      failureCost := 2
      reward_pos := fun _ ↦ one_pos
      survProb_nonneg := fun _ ↦ by norm_num
      survProb_le_one := fun _ ↦ by norm_num
      failureCost_nonneg := by norm_num }
  have hP : P.IsStrictlyRisky := fun _ ↦ by dsimp [P]; norm_num
  have hmax : maxR2RPackage P = 0 := Subsingleton.elim _ _
  have hsurv : epochSurvProb P (singletonEpochPlan (maxR2RPackage P)).1 < 1 := by
    rw [singletonEpochPlan_val, epochSurvProb_singleton]
    dsimp [P]
    norm_num
  refine ⟨P, hP, ?_⟩
  rw [ihrExpectedReward_const_empty, ihrExpectedReward_const_eq_epochRiskRatio P hsurv,
    singletonEpochPlan_val, epochRiskRatio_singleton P (hP _), rewardToRiskRatioReal_def]
  dsimp [P]
  norm_num

/-- Optimal stationary single-epoch plan for `IHRSPD`: chooses the singleton `[maxR2RPackage P]`
when $\gamma_{\max} > \theta$ in `WithTop ℝ`, and the empty plan `[]` otherwise. -/
def solveIHRSPD {ι : Type*} [Fintype ι] [Nonempty ι] (P : PackageDeliveryProblem ι) :
    EpochPlan ι :=
  if (P.failureCost : WithTop ℝ) < rewardToRiskRatio P (maxR2RPackage P) then
    singletonEpochPlan (maxR2RPackage P)
  else
    emptyEpochPlan ι

/-- Dichotomy characterization when $\theta < \gamma_{\max}$ in `WithTop ℝ`. -/
lemma solveIHRSPD_eq_singleton_of_failureCost_lt_withTop {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι)
    (h : (P.failureCost : WithTop ℝ) < rewardToRiskRatio P (maxR2RPackage P)) :
    solveIHRSPD P = singletonEpochPlan (maxR2RPackage P) := by
  change (if (P.failureCost : WithTop ℝ) < rewardToRiskRatio P (maxR2RPackage P) then
    singletonEpochPlan (maxR2RPackage P) else emptyEpochPlan ι) =
    singletonEpochPlan (maxR2RPackage P)
  split_ifs
  rfl

/-- Dichotomy characterization when $\gamma_{\max} \le \theta$ in `WithTop ℝ`. -/
lemma solveIHRSPD_eq_empty_of_le_failureCost_withTop {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι)
    (h : rewardToRiskRatio P (maxR2RPackage P) ≤ (P.failureCost : WithTop ℝ)) :
    solveIHRSPD P = emptyEpochPlan ι := by
  change (if (P.failureCost : WithTop ℝ) < rewardToRiskRatio P (maxR2RPackage P) then
    singletonEpochPlan (maxR2RPackage P) else emptyEpochPlan ι) = emptyEpochPlan ι
  split_ifs with hlt
  · exact (not_lt.mpr h hlt).elim
  · rfl

/-- Dichotomy characterization when $\theta < \gamma_{\max}$ under strict riskiness. -/
lemma solveIHRSPD_eq_singleton_of_failureCost_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky)
    (h : P.failureCost < rewardToRiskRatioReal P (maxR2RPackage P)) :
    solveIHRSPD P = singletonEpochPlan (maxR2RPackage P) := by
  refine solveIHRSPD_eq_singleton_of_failureCost_lt_withTop P ?_
  rw [rewardToRiskRatio_coe_of_lt_one P (hP (maxR2RPackage P)), WithTop.coe_lt_coe]
  exact h

/-- Dichotomy characterization when $\gamma_{\max} \le \theta$ under strict riskiness. -/
lemma solveIHRSPD_eq_empty_of_le_failureCost {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky)
    (h : rewardToRiskRatioReal P (maxR2RPackage P) ≤ P.failureCost) :
    solveIHRSPD P = emptyEpochPlan ι := by
  refine solveIHRSPD_eq_empty_of_le_failureCost_withTop P ?_
  rw [rewardToRiskRatio_coe_of_lt_one P (hP (maxR2RPackage P)), WithTop.coe_le_coe]
  exact h

/-- Exact infinite-horizon expected reward achieved by `solveIHRSPD P` under strict riskiness:
$\max(0, \gamma_{\max} - \theta)$. -/
theorem ihrExpectedReward_solveIHRSPD {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ihrExpectedReward P (fun _ ↦ solveIHRSPD P) =
      max 0 (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost) := by
  by_cases hlt : P.failureCost < rewardToRiskRatioReal P (maxR2RPackage P)
  · rw [solveIHRSPD_eq_singleton_of_failureCost_lt P hP hlt]
    have hsurv : epochSurvProb P (singletonEpochPlan (maxR2RPackage P)).1 < 1 :=
      epochSurvProb_lt_one_of_ne_nil P hP (by simp)
    rw [ihrExpectedReward_const_eq_epochRiskRatio P hsurv, singletonEpochPlan_val,
      epochRiskRatio_singleton P (hP (maxR2RPackage P)), max_eq_right (by linarith)]
  · have hle : rewardToRiskRatioReal P (maxR2RPackage P) ≤ P.failureCost := not_lt.mp hlt
    rw [solveIHRSPD_eq_empty_of_le_failureCost P hP hle, ihrExpectedReward_const_empty,
      max_eq_left (by linarith)]

/-- Global infinite-horizon optimality: for any nonempty finite strictly risky `IHRSPD` instance,
repeating `solveIHRSPD P` every epoch maximizes `ihrExpectedReward P` simultaneously across all
(possibly non-stationary) infinite-horizon plans `C : ℕ → EpochPlan ι`. -/
theorem solveIHRSPD_optimal {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ∀ C : ℕ → EpochPlan ι,
      ihrExpectedReward P C ≤ ihrExpectedReward P (fun _ ↦ solveIHRSPD P) := by
  intro C
  rw [ihrExpectedReward_solveIHRSPD P hP]
  have hpart : ∀ N : ℕ,
      ihrPartialSum P C N ≤ max 0 (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost) := by
    intro N
    set v := max 0 (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost)
    have hv₀ : 0 ≤ v := le_max_left _ _
    have hv_ge : rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost ≤ v := le_max_right _ _
    have hterm : ∀ h : ℕ,
        epochExpectedReward P (C h).1 * ihrReachProb P C h ≤
          v * (ihrReachProb P C h - ihrReachProb P C (h + 1)) := fun h ↦ by
      have h1 := epochExpectedReward_le_mul_one_sub_survProb P hP (C h).1
      have h2 : (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost) *
          (1 - epochSurvProb P (C h).1) ≤ v * (1 - epochSurvProb P (C h).1) :=
        mul_le_mul_of_nonneg_right hv_ge (sub_nonneg.mpr (epochSurvProb_le_one P (C h).1))
      have hreach := ihrReachProb_nonneg P C h
      have hmul := mul_le_mul_of_nonneg_right (h1.trans h2) hreach
      rw [ihrReachProb_succ]
      linarith
    calc
      ihrPartialSum P C N
        = ∑ h ∈ Finset.range N, epochExpectedReward P (C h).1 * ihrReachProb P C h :=
          ihrPartialSum_def P C N
      _ ≤ ∑ h ∈ Finset.range N, v * (ihrReachProb P C h - ihrReachProb P C (h + 1)) :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = v * ∑ h ∈ Finset.range N, (ihrReachProb P C h - ihrReachProb P C (h + 1)) := by
          rw [← Finset.mul_sum]
      _ = v * (ihrReachProb P C 0 - ihrReachProb P C N) := by
          rw [Finset.sum_range_sub' (ihrReachProb P C) N]
      _ ≤ v * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hv₀
          rw [ihrReachProb_zero]
          linarith [ihrReachProb_nonneg P C N]
      _ = v := mul_one v
  exact le_of_tendsto (tendsto_ihrPartialSum_ihrExpectedReward P
    (ihrExpectedReward_summable P hP C)) (Filter.Eventually.of_forall hpart)

/-- Existence of a stationary optimal `IHRSPD` plan for an arbitrary `[Finite ι]` index type
(returning `emptyEpochPlan ι` when `ι` is empty and `solveIHRSPD P` otherwise). -/
theorem exists_ihrOptimal_stationary_plan {ι : Type*} [Finite ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ∃ Cstar : EpochPlan ι,
      (Cstar = emptyEpochPlan ι ∨ ∃ i : ι, Cstar = singletonEpochPlan i) ∧
        ∀ C : ℕ → EpochPlan ι, ihrExpectedReward P C ≤ ihrExpectedReward P (fun _ ↦ Cstar) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · refine ⟨solveIHRSPD P, ?_, solveIHRSPD_optimal P hP⟩
    by_cases hlt : P.failureCost < rewardToRiskRatioReal P (maxR2RPackage P)
    · exact Or.inr ⟨maxR2RPackage P, solveIHRSPD_eq_singleton_of_failureCost_lt P hP hlt⟩
    · exact Or.inl (solveIHRSPD_eq_empty_of_le_failureCost P hP (not_lt.mp hlt))
  · refine ⟨emptyEpochPlan ι, Or.inl rfl, fun C ↦ ?_⟩
    have hemp : ∀ h : ℕ, (C h).1 = [] := fun h ↦ by
      cases hC : (C h).1 with
      | nil => rfl
      | cons i _ => exact False.elim (hne ⟨i⟩)
    have h0 : ihrExpectedReward P C = 0 := by
      rw [ihrExpectedReward_def]
      have hterm : ∀ h : ℕ, epochExpectedReward P (C h).1 * ihrReachProb P C h = 0 := fun h ↦ by
        simp [hemp h]
      simp_rw [hterm, tsum_zero]
    rw [h0, ihrExpectedReward_const_empty]

end Corollary5AndAlgorithm

/-! ### Intended-Domain `Fin 3` Joint Non-Vacuity Checks -/

section FinThreeChecks

/-- Concrete 3-package (`Fin 3`) strictly risky problem instance with rewards `(3, 23, 24)`,
common survival probability `1 / 2`, and failure cost `θ ≥ 0`. -/
def finThreeProblem (θ : ℝ) (hθ : 0 ≤ θ) : PackageDeliveryProblem (Fin 3) where
  reward i := match i with | 0 => 3 | 1 => 23 | 2 => 24
  survProb _ := 1 / 2
  failureCost := θ
  reward_pos i := by fin_cases i <;> norm_num
  survProb_nonneg _ := by norm_num
  survProb_le_one _ := by norm_num
  failureCost_nonneg := hθ

private lemma finThreeProblem_strictlyRisky (θ : ℝ) (hθ : 0 ≤ θ) :
    (finThreeProblem θ hθ).IsStrictlyRisky := fun _ ↦ by
  dsimp [finThreeProblem]
  norm_num

private lemma finThreeProblem_r2r (θ : ℝ) (hθ : 0 ≤ θ) :
    rewardToRiskRatioReal (finThreeProblem θ hθ) 0 = 2 ∧
      rewardToRiskRatioReal (finThreeProblem θ hθ) 1 = 46 / 3 ∧
      rewardToRiskRatioReal (finThreeProblem θ hθ) 2 = 16 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [rewardToRiskRatioReal_def]
      dsimp [finThreeProblem]
      norm_num

/-- Non-degenerate 3-package (`Fin 3`) witness in the positive regime ($\theta = 1 < \gamma_{\max}
= 16$): verifies finite-horizon ($K = 3$) strict nestedness $C_0 = \{2\} \subsetneq C_1 =
\{1, 2\} \subsetneq C_2 = \{0, 1, 2\}$, exact Bellman optimality, and infinite-horizon
optimality of `solveIHRSPD` attaining value `15` while strictly outperforming all suboptimal
plans. -/
theorem finThree_strictly_nested_and_ihr_optimal :
    let P := finThreeProblem 1 zero_le_one
    P.IsStrictlyRisky ∧
    (∀ h : Fin 2, (solveRSPD P 3 h.castSucc).1 ⊆ (solveRSPD P 3 h.succ).1) ∧
    ((0 : Fin 3) ∈ (solveRSPD P 3 2).1 ∧ (0 : Fin 3) ∉ (solveRSPD P 3 1).1) ∧
    ((1 : Fin 3) ∈ (solveRSPD P 3 1).1 ∧ (1 : Fin 3) ∉ (solveRSPD P 3 0).1) ∧
    (2 : Fin 3) ∈ (solveRSPD P 3 0).1 ∧
    solveIHRSPD P = singletonEpochPlan 2 ∧
    ihrExpectedReward P (fun _ ↦ solveIHRSPD P) = 15 ∧
    ihrExpectedReward P (fun _ ↦ emptyEpochPlan (Fin 3)) <
      ihrExpectedReward P (fun _ ↦ solveIHRSPD P) ∧
    ihrExpectedReward P (fun _ ↦ singletonEpochPlan 1) <
      ihrExpectedReward P (fun _ ↦ solveIHRSPD P) := by
  dsimp only
  set P := finThreeProblem 1 zero_le_one
  have hP := finThreeProblem_strictlyRisky 1 zero_le_one
  obtain ⟨hr0, hr1, hr2⟩ := finThreeProblem_r2r 1 zero_le_one
  have hγ : ∀ i : Fin 3,
      rewardToRiskRatio P i = (rewardToRiskRatioReal P i : WithTop ℝ) := fun i ↦
    rewardToRiskRatio_coe_of_lt_one P (hP i)
  have hr_coe :
      rewardToRiskRatio P 0 = ((2 : ℝ) : WithTop ℝ) ∧
      rewardToRiskRatio P 1 = ((46 / 3 : ℝ) : WithTop ℝ) ∧
      rewardToRiskRatio P 2 = ((16 : ℝ) : WithTop ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hγ 0, hr0]
    · rw [hγ 1, hr1]
    · rw [hγ 2, hr2]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hC2_eq : remainingBellmanValue P 1 = 895 / 64 := by
    let C₂ : EpochPlan (Fin 3) := ⟨[2, 1, 0], by decide⟩
    have hfc : (P.failureCost + 0 : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) := by
      dsimp [P, finThreeProblem]
      norm_cast
    have hmem2 : ∀ i : Fin 3,
        i ∈ C₂.1 ↔ (P.failureCost + 0 : WithTop ℝ) < rewardToRiskRatio P i := by
      intro i
      rw [hfc]
      rcases hfin3 i with rfl | rfl | rfl
      · rw [hr_coe.1, WithTop.coe_lt_coe]; simp [C₂]
      · rw [hr_coe.2.1, WithTop.coe_lt_coe]; simp [C₂]; norm_num
      · rw [hr_coe.2.2, WithTop.coe_lt_coe]; simp [C₂]
    have hpw2 : C₂.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
      dsimp [C₂]
      refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_,
        List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, List.pairwise_singleton _ _⟩⟩
      · rcases List.mem_cons.mp hb with rfl | hb1
        · rw [hr_coe.2.1, hr_coe.2.2, WithTop.coe_le_coe]; norm_num
        · obtain rfl := List.mem_singleton.mp hb1
          rw [hr_coe.1, hr_coe.2.2, WithTop.coe_le_coe]; norm_num
      · obtain rfl := List.mem_singleton.mp hc
        rw [hr_coe.1, hr_coe.2.1, WithTop.coe_le_coe]; norm_num
    have hopt2 := optimal_plan_of_r2r_threshold P le_rfl hmem2 hpw2
    rw [remainingBellmanValue_succ, remainingBellmanValue_zero]
    have heq2 : (Finset.univ.sup' Finset.univ_nonempty fun D : EpochPlan (Fin 3) ↦
        epochExpectedReward P D.1 + epochSurvProb P D.1 * 0) = epochValue P 0 C₂.1 := by
      simp_rw [← epochValue_def]
      exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ hopt2 D)
        (Finset.le_sup' (f := fun D : EpochPlan (Fin 3) ↦ epochValue P 0 D.1) (Finset.mem_univ C₂))
    rw [heq2, epochValue_zero]
    simp only [C₂, epochExpectedReward_cons, epochExpectedReward_nil, mul_zero, add_zero]
    dsimp [P, finThreeProblem]
    norm_num
  have hC1_eq : remainingBellmanValue P 2 = 15167 / 1024 := by
    let C₁ : EpochPlan (Fin 3) := ⟨[2, 1], by decide⟩
    have hfc : (P.failureCost + remainingBellmanValue P 1 : WithTop ℝ) =
        ((1 + 895 / 64 : ℝ) : WithTop ℝ) := by
      rw [hC2_eq]
      dsimp [P, finThreeProblem]
    have hmem1 : ∀ i : Fin 3,
        i ∈ C₁.1 ↔ (P.failureCost + remainingBellmanValue P 1 : WithTop ℝ) <
          rewardToRiskRatio P i := by
      intro i
      rw [hfc]
      rcases hfin3 i with rfl | rfl | rfl
      · rw [hr_coe.1, WithTop.coe_lt_coe]; simp [C₁]; norm_num
      · rw [hr_coe.2.1, WithTop.coe_lt_coe]; simp [C₁]; norm_num
      · rw [hr_coe.2.2, WithTop.coe_lt_coe]; simp [C₁]; norm_num
    have hpw1 : C₁.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
      dsimp [C₁]
      refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hb
      rw [hr_coe.2.1, hr_coe.2.2, WithTop.coe_le_coe]
      norm_num
    have hopt1 := optimal_plan_of_r2r_threshold P (remainingBellmanValue_nonneg P 1) hmem1 hpw1
    rw [remainingBellmanValue_succ]
    have heq1 : (Finset.univ.sup' Finset.univ_nonempty fun D : EpochPlan (Fin 3) ↦
        epochExpectedReward P D.1 + epochSurvProb P D.1 * remainingBellmanValue P 1) =
        epochValue P (remainingBellmanValue P 1) C₁.1 := by
      simp_rw [← epochValue_def]
      exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ hopt1 D)
        (Finset.le_sup' (f := fun D : EpochPlan (Fin 3) ↦
          epochValue P (remainingBellmanValue P 1) D.1) (Finset.mem_univ C₁))
    rw [heq1, epochValue_def, hC2_eq]
    simp only [C₁, epochExpectedReward_cons, epochExpectedReward_nil, mul_zero, add_zero,
      epochSurvProb_cons, epochSurvProb_nil, mul_one]
    dsimp [P, finThreeProblem]
    norm_num
  have hmax : maxR2RPackage P = 2 := by
    by_contra hne
    have hle := rewardToRiskRatioReal_le_maxR2RPackage P hP 2
    rcases hfin3 (maxR2RPackage P) with h | h | h
    · rw [h, hr0, hr2] at hle; norm_num at hle
    · rw [h, hr1, hr2] at hle; norm_num at hle
    · exact hne h
  have hlt_fc : P.failureCost < rewardToRiskRatioReal P (maxR2RPackage P) := by
    rw [hmax, hr2]
    dsimp [P, finThreeProblem]
    norm_num
  have hsolve : solveIHRSPD P = singletonEpochPlan 2 := by
    rw [solveIHRSPD_eq_singleton_of_failureCost_lt P hP hlt_fc, hmax]
  have hval : ihrExpectedReward P (fun _ ↦ solveIHRSPD P) = 15 := by
    rw [ihrExpectedReward_solveIHRSPD P hP, hmax, hr2]
    dsimp [P, finThreeProblem]
    norm_num
  have hval1 : ihrExpectedReward P (fun _ ↦ singletonEpochPlan 1) = 43 / 3 := by
    have hs1 : epochSurvProb P (singletonEpochPlan (1 : Fin 3)).1 < 1 :=
      epochSurvProb_lt_one_of_ne_nil P hP (by simp)
    rw [ihrExpectedReward_const_eq_epochRiskRatio P hs1, singletonEpochPlan_val,
      epochRiskRatio_singleton P (hP 1), hr1]
    dsimp [P, finThreeProblem]
    norm_num
  refine ⟨hP, fun h ↦ solveRSPD_subset P h, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hsolve, hval, ?_, ?_⟩
  · rw [mem_solveRSPD_iff, show (3 - 1 - (2 : Fin 3).1) = 0 by decide,
      remainingBellmanValue_zero, hr_coe.1, ← WithTop.coe_add, WithTop.coe_lt_coe]
    dsimp [P, finThreeProblem]
    norm_num
  · rw [mem_solveRSPD_iff, show (3 - 1 - (1 : Fin 3).1) = 1 by decide,
      hC2_eq, hr_coe.1, ← WithTop.coe_add, WithTop.coe_lt_coe]
    dsimp [P, finThreeProblem]
    norm_num
  · rw [mem_solveRSPD_iff, show (3 - 1 - (1 : Fin 3).1) = 1 by decide,
      hC2_eq, hr_coe.2.1, ← WithTop.coe_add, WithTop.coe_lt_coe]
    dsimp [P, finThreeProblem]
    norm_num
  · rw [mem_solveRSPD_iff, show (3 - 1 - (0 : Fin 3).1) = 2 by decide,
      hC1_eq, hr_coe.2.1, ← WithTop.coe_add, WithTop.coe_lt_coe]
    dsimp [P, finThreeProblem]
    norm_num
  · rw [mem_solveRSPD_iff, show (3 - 1 - (0 : Fin 3).1) = 2 by decide,
      hC1_eq, hr_coe.2.2, ← WithTop.coe_add, WithTop.coe_lt_coe]
    dsimp [P, finThreeProblem]
    norm_num
  · rw [ihrExpectedReward_const_empty, hval]; norm_num
  · rw [hval1, hval]; norm_num

/-- Non-degenerate 3-package (`Fin 3`) witness in the idle regime ($\theta = 20 > \gamma_{\max}
= 16$): `solveIHRSPD P` chooses `emptyEpochPlan (Fin 3)` with value `0`, strictly beating
repeating the highest reward-to-risk singleton `[2]` (value `-4`). -/
theorem finThree_idle_ihr_optimal :
    let P := finThreeProblem 20 (by norm_num)
    P.IsStrictlyRisky ∧
    solveIHRSPD P = emptyEpochPlan (Fin 3) ∧
    ihrExpectedReward P (fun _ ↦ solveIHRSPD P) = 0 ∧
    ihrExpectedReward P (fun _ ↦ singletonEpochPlan (maxR2RPackage P)) <
      ihrExpectedReward P (fun _ ↦ solveIHRSPD P) := by
  dsimp only
  set P := finThreeProblem 20 (by norm_num)
  have hP := finThreeProblem_strictlyRisky 20 (by norm_num)
  obtain ⟨hr0, hr1, hr2⟩ := finThreeProblem_r2r 20 (by norm_num)
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hmax : maxR2RPackage P = 2 := by
    by_contra hne
    have hle := rewardToRiskRatioReal_le_maxR2RPackage P hP 2
    rcases hfin3 (maxR2RPackage P) with h | h | h
    · rw [h, hr0, hr2] at hle; norm_num at hle
    · rw [h, hr1, hr2] at hle; norm_num at hle
    · exact hne h
  have hle_fc : rewardToRiskRatioReal P (maxR2RPackage P) ≤ P.failureCost := by
    rw [hmax, hr2]
    dsimp [P, finThreeProblem]
    norm_num
  have hsolve : solveIHRSPD P = emptyEpochPlan (Fin 3) :=
    solveIHRSPD_eq_empty_of_le_failureCost P hP hle_fc
  have hval : ihrExpectedReward P (fun _ ↦ solveIHRSPD P) = 0 := by
    rw [hsolve, ihrExpectedReward_const_empty]
  have hsmax : epochSurvProb P (singletonEpochPlan (maxR2RPackage P)).1 < 1 :=
    epochSurvProb_lt_one_of_ne_nil P hP (by simp)
  have hneg : ihrExpectedReward P (fun _ ↦ singletonEpochPlan (maxR2RPackage P)) = -4 := by
    rw [ihrExpectedReward_const_eq_epochRiskRatio P hsmax, singletonEpochPlan_val,
      epochRiskRatio_singleton P (hP _), hmax, hr2]
    dsimp [P, finThreeProblem]
    norm_num
  refine ⟨hP, hsolve, hval, ?_⟩
  rw [hneg, hval]
  norm_num

end FinThreeChecks

end Papers.arxiv_2110_09917

end
end
