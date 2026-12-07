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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.List
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Risk-Aware Single-Agent Package Delivery (RSPD): Formulation and Bellman Equations

Formalizes the multi-epoch risk-aware single-agent package delivery problem (RSPD), its underlying
independent-leg Bernoulli execution probability distributions, exact closed-form conditional and
total expected reward formulas, inductive tail-reward recursion, and backward Bellman optimality
equations.

## Main declarations

* `Papers.arxiv_2110_09917.PackageDeliveryProblem`: problem parameters
  $(r_i, \rho_i, \theta)$ with $r_i > 0$, $\rho_i \in [0, 1]$, and $\theta \ge 0$, plus
  `IsStrictlyRisky` ($\rho_i < 1$).
* `Papers.arxiv_2110_09917.EpochPlan`: ordered subsets of packages without repetition.
* `Papers.arxiv_2110_09917.epochExecPMF`, `Papers.arxiv_2110_09917.planExecPMF`:
  genuine probability mass functions (`PMF`) modeling independent outbound/return leg failures
  across one epoch and across $K$ epochs.
* `Papers.arxiv_2110_09917.epochSurvProb`,
  `Papers.arxiv_2110_09917.deliveryProb`,
  `Papers.arxiv_2110_09917.epochExpectedReward`,
  `Papers.arxiv_2110_09917.epochReachProb`,
  `Papers.arxiv_2110_09917.totalExpectedReward`: survival, delivery, conditional epoch
  reward, epoch reachability, and total expected reward functionals, proved equal to the
  expectations under `epochExecPMF` and `planExecPMF`.
* `Papers.arxiv_2110_09917.inductiveExpectedReward`,
  `Papers.arxiv_2110_09917.remainingBellmanValue`,
  `Papers.arxiv_2110_09917.epochBellmanValue`: recursive expected reward and backward
  Bellman optimality recursion, with global optimality and monotonicity (`V_{h+1} ≤ V_h`).

## Source correspondence

Corresponds to Section II (`1_package_delivery_formulation.tex`) of `arXiv:2110.09917v1`:
* Problem 1 (`1_package_delivery_formulation.tex` lines 26–33, Eq. (2)), Eq. (3):
  `PackageDeliveryProblem`, `EpochPlan`, `totalExpectedReward`, `planExecPMF_expectedReward_eq`.
* Eqs. (4)–(5) (`1_package_delivery_formulation.tex` lines 40–49):
  `epochReachProb`, `epochExpectedReward`, `epochExecPMF_survProb_eq`,
  `epochExecPMF_expectedReward_eq`, `planExecPMF_reachProb_eq`.
* Eq. (6), Definition 1 (`1_package_delivery_formulation.tex` lines 51–61):
  `inductiveExpectedReward`, `totalExpectedReward_eq_inductiveExpectedReward`.
* Eqs. (7)–(8) (`1_package_delivery_formulation.tex` lines 65–72):
  `remainingBellmanValue`, `epochBellmanValue`, `epochBellmanValue_last`,
  `epochBellmanValue_castSucc`, `totalExpectedReward_le_remainingBellmanValue`,
  `exists_optimal_plan_eq_remainingBellmanValue`.

## Formalization Notes

None in Section II.
-/

public section
noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_09917

/-! ### Problem Instances and Epoch Delivery Plans -/

section ProblemDefs

/-- An instance of the Risk-Aware Single-Agent Package Delivery (RSPD) problem indexed by `ι`:
each package `i : ι` has positive reward `r_i > 0`, leg survival probability `ρ_i ∈ [0, 1]`,
and agent failure replacement cost `θ ≥ 0`. -/
@[ext]
structure PackageDeliveryProblem (ι : Type*) where
  /-- Delivery reward $r_i > 0$ for each package $i$. -/
  reward : ι → ℝ
  /-- Single-leg survival probability $\rho_i \in [0, 1]$ for each package $i$. -/
  survProb : ι → ℝ
  /-- Failure replacement cost $\theta \ge 0$. -/
  failureCost : ℝ
  /-- Positivity of every package reward ($r_i > 0$). -/
  reward_pos : ∀ i, 0 < reward i
  /-- Nonnegativity of every leg survival probability ($\rho_i \ge 0$). -/
  survProb_nonneg : ∀ i, 0 ≤ survProb i
  /-- Upper bound on every leg survival probability ($\rho_i \le 1$). -/
  survProb_le_one : ∀ i, survProb i ≤ 1
  /-- Nonnegativity of the failure replacement cost ($\theta \ge 0$). -/
  failureCost_nonneg : 0 ≤ failureCost

/-- A problem instance is strictly risky if every package has nontrivial failure risk
$\rho_i < 1$. -/
@[expose]
def PackageDeliveryProblem.IsStrictlyRisky {ι : Type*} (P : PackageDeliveryProblem ι) : Prop :=
  ∀ i, P.survProb i < 1

/-- Definitional unfolding of `PackageDeliveryProblem.IsStrictlyRisky`. -/
lemma isStrictlyRisky_def {ι : Type*} (P : PackageDeliveryProblem ι) :
    P.IsStrictlyRisky = ∀ i, P.survProb i < 1 := by rfl

/-- Characterization of `PackageDeliveryProblem.IsStrictlyRisky`. -/
@[simp, grind =]
lemma isStrictlyRisky_iff {ι : Type*} (P : PackageDeliveryProblem ι) :
    P.IsStrictlyRisky ↔ ∀ i, P.survProb i < 1 := by rfl

/-- An ordered subset of distinct packages from `ι` forming a single-epoch delivery plan. -/
abbrev EpochPlan (ι : Type*) : Type _ := { C : List ι // C.Nodup }

/-- The empty single-epoch package delivery plan. -/
def emptyEpochPlan (ι : Type*) : EpochPlan ι := ⟨[], List.nodup_nil⟩

/-- The single-package delivery plan attempting only package `i`. -/
def singletonEpochPlan {ι : Type*} (i : ι) : EpochPlan ι := ⟨[i], List.nodup_singleton i⟩

/-- Every `EpochPlan ι` type is inhabited by `emptyEpochPlan ι`. -/
scoped instance (ι : Type*) : Nonempty (EpochPlan ι) := ⟨emptyEpochPlan ι⟩

@[simp]
lemma emptyEpochPlan_val (ι : Type*) : (emptyEpochPlan ι).1 = [] := by rfl

@[simp]
lemma singletonEpochPlan_val {ι : Type*} (i : ι) : (singletonEpochPlan i).1 = [i] := by rfl

end ProblemDefs

/-! ### Survival Probabilities, Gross Rewards, and Conditional Epoch Expectations -/

section EpochFormulas

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Survival probability $\bar{\rho}(C) = \prod_{i \in C} \rho_i^2$ of completing every round-trip
cycle in list `C`. -/
def epochSurvProb : List ι → ℝ
  | [] => 1
  | i :: C => P.survProb i ^ 2 * epochSurvProb C

@[simp]
lemma epochSurvProb_nil : epochSurvProb P [] = 1 := by rfl

@[simp]
lemma epochSurvProb_cons (i : ι) (C : List ι) :
    epochSurvProb P (i :: C) = P.survProb i ^ 2 * epochSurvProb P C := by rfl

/-- Survival probability for a single-package epoch plan `[i]`. -/
lemma epochSurvProb_singleton (i : ι) :
    epochSurvProb P [i] = P.survProb i ^ 2 := by
  simp

/-- Multiplicativity of `epochSurvProb` under list concatenation. -/
@[simp]
lemma epochSurvProb_append (C₁ C₂ : List ι) :
    epochSurvProb P (C₁ ++ C₂) = epochSurvProb P C₁ * epochSurvProb P C₂ := by
  induction C₁ with
  | nil => simp
  | cons i C₁ ih => simp [ih, mul_assoc]

/-- `epochSurvProb` is invariant under permutations of the cycle list. -/
lemma epochSurvProb_perm {C₁ C₂ : List ι} (h : List.Perm C₁ C₂) :
    epochSurvProb P C₁ = epochSurvProb P C₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Nonnegativity of `epochSurvProb`. -/
lemma epochSurvProb_nonneg (C : List ι) : 0 ≤ epochSurvProb P C := by
  induction C with
  | nil => simp
  | cons i C ih => exact mul_nonneg (sq_nonneg _) ih

/-- Upper bound `epochSurvProb P C ≤ 1`. -/
lemma epochSurvProb_le_one (C : List ι) : epochSurvProb P C ≤ 1 := by
  induction C with
  | nil => simp
  | cons i C ih =>
    have hsq : P.survProb i ^ 2 ≤ 1 := by
      have h0 := P.survProb_nonneg i
      have h1 := P.survProb_le_one i
      nlinarith
    calc
      P.survProb i ^ 2 * epochSurvProb P C ≤ 1 * 1 :=
        mul_le_mul hsq ih (epochSurvProb_nonneg P C) (by positivity)
      _ = 1 := one_mul 1

/-- Under `P.IsStrictlyRisky`, every nonempty plan has survival probability strictly below `1`. -/
lemma epochSurvProb_lt_one_of_ne_nil (hP : P.IsStrictlyRisky) {C : List ι} (hC : C ≠ []) :
    epochSurvProb P C < 1 := by
  cases C with
  | nil => exact absurd rfl hC
  | cons i C =>
    have h0 := P.survProb_nonneg i
    have h1 := hP i
    have hsq : P.survProb i ^ 2 < 1 := by nlinarith
    have htail := epochSurvProb_le_one P C
    have htail0 := epochSurvProb_nonneg P C
    calc
      P.survProb i ^ 2 * epochSurvProb P C ≤ P.survProb i ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left htail (sq_nonneg _)
      _ = P.survProb i ^ 2 := mul_one _
      _ < 1 := hsq

/-- Probability $\bar{\rho}_{j-1}$ of completing all cycles strictly preceding index `j`. -/
def prefixSurvProb (C : List ι) (j : Fin C.length) : ℝ :=
  epochSurvProb P (C.take j.1)

/-- Probability $\psi_j = \bar{\rho}_{j-1} \rho_j$ of successfully delivering package `C[j]`
conditioned on surviving to the start of the epoch. -/
def deliveryProb (C : List ι) (j : Fin C.length) : ℝ :=
  prefixSurvProb P C j * P.survProb C[j]

lemma deliveryProb_def (C : List ι) (j : Fin C.length) :
    deliveryProb P C j = prefixSurvProb P C j * P.survProb C[j] := by rfl

/-- Expected gross delivery rewards $\sum_{j=1}^{q} r_j \psi_j$ within a single epoch. -/
def epochGrossReward : List ι → ℝ
  | [] => 0
  | i :: C => P.reward i * P.survProb i + P.survProb i ^ 2 * epochGrossReward C

@[simp]
lemma epochGrossReward_nil : epochGrossReward P [] = 0 := by rfl

@[simp]
lemma epochGrossReward_cons (i : ι) (C : List ι) :
    epochGrossReward P (i :: C) =
      P.reward i * P.survProb i + P.survProb i ^ 2 * epochGrossReward P C := by rfl

/-- Gross delivery reward for a single-package epoch plan `[i]`. -/
lemma epochGrossReward_singleton (i : ι) :
    epochGrossReward P [i] = P.reward i * P.survProb i := by
  simp

/-- Concatenation law for `epochGrossReward`. -/
@[simp]
lemma epochGrossReward_append (C₁ C₂ : List ι) :
    epochGrossReward P (C₁ ++ C₂) =
      epochGrossReward P C₁ + epochSurvProb P C₁ * epochGrossReward P C₂ := by
  induction C₁ with
  | nil => simp
  | cons i C₁ ih => simp [ih, mul_add, mul_assoc, add_assoc]

/-- Nonnegativity of `epochGrossReward`. -/
lemma epochGrossReward_nonneg (C : List ι) : 0 ≤ epochGrossReward P C := by
  induction C with
  | nil => simp
  | cons i C ih =>
    exact add_nonneg (mul_nonneg (P.reward_pos i).le (P.survProb_nonneg i))
      (mul_nonneg (sq_nonneg _) ih)

/-- Index-sum formula
`epochGrossReward P C = ∑ j : Fin C.length, P.reward C[j] * deliveryProb P C j`. -/
theorem epochGrossReward_eq_sum (C : List ι) :
    epochGrossReward P C = ∑ j : Fin C.length, P.reward C[j] * deliveryProb P C j := by
  induction C with
  | nil => simp
  | cons i C ih =>
    dsimp only [List.length_cons]
    rw [epochGrossReward_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.take_zero, epochSurvProb_nil, one_mul,
      List.getElem_cons_zero, deliveryProb_def, prefixSurvProb, Fin.val_succ, List.take_succ_cons,
      epochSurvProb_cons, List.getElem_cons_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Conditional expected reward $E(\mathcal{C}_h \mid \alpha_h = 1) =
\sum_{j=1}^{q_h} r_{h,j} \psi_{h,j} - \theta (1 - \bar{\rho}_{h, q_h})$ for a single epoch. -/
def epochExpectedReward (C : List ι) : ℝ :=
  epochGrossReward P C - P.failureCost * (1 - epochSurvProb P C)

lemma epochExpectedReward_def (C : List ι) :
    epochExpectedReward P C =
      epochGrossReward P C - P.failureCost * (1 - epochSurvProb P C) := by rfl

@[simp]
lemma epochExpectedReward_nil : epochExpectedReward P [] = 0 := by
  simp [epochExpectedReward_def]

@[simp]
lemma epochExpectedReward_cons (i : ι) (C : List ι) :
    epochExpectedReward P (i :: C) =
      (P.reward i * P.survProb i - P.failureCost * (1 - P.survProb i ^ 2)) +
        P.survProb i ^ 2 * epochExpectedReward P C := by
  simp only [epochExpectedReward_def, epochGrossReward_cons, epochSurvProb_cons]
  ring

/-- Conditional expected reward for a single-package epoch plan `[i]`. -/
lemma epochExpectedReward_singleton (i : ι) :
    epochExpectedReward P [i] =
      P.reward i * P.survProb i - P.failureCost * (1 - P.survProb i ^ 2) := by
  simp

/-- Concatenation identity for `epochExpectedReward`. -/
@[simp]
lemma epochExpectedReward_append (C₁ C₂ : List ι) :
    epochExpectedReward P (C₁ ++ C₂) =
      epochExpectedReward P C₁ + epochSurvProb P C₁ * epochExpectedReward P C₂ := by
  simp only [epochExpectedReward_def, epochGrossReward_append, epochSurvProb_append]
  ring

/-- Conditional epoch reward formula in terms of `deliveryProb`. -/
theorem epochExpectedReward_eq_sum (C : List ι) :
    epochExpectedReward P C =
      (∑ j : Fin C.length, P.reward C[j] * deliveryProb P C j) -
        P.failureCost * (1 - epochSurvProb P C) := by
  rw [epochExpectedReward_def, epochGrossReward_eq_sum]

end EpochFormulas

/-! ### Probabilistic Leg Execution Model (`PMF`) -/

section ProbabilisticModel

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Single-leg Bernoulli survival `PMF Bool` assigning `p` to `true` (survival) and `1 - p` to
`false` (failure). -/
def legPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one])

lemma legPMF_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    legPMF p hp₀ hp₁ b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by rfl

@[simp]
lemma legPMF_true_toReal (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (legPMF p hp₀ hp₁ true).toReal = p := by
  simp [legPMF_apply, hp₀]

@[simp]
lemma legPMF_false_toReal (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (legPMF p hp₀ hp₁ false).toReal = 1 - p := by
  simp [legPMF_apply, hp₁]

private lemma pmf_map_option_none {α β : Type*} (p : PMF (Option α)) (g : α → β) :
    (p.map (Option.map g)) none = p none := by
  rw [PMF.map_apply]
  refine (tsum_eq_single none fun a ha ↦ ?_).trans (by simp)
  cases a with
  | none => exact absurd rfl ha
  | some _ => simp

private lemma pmf_map_option_some_of_ne {α β : Type*} (p : PMF (Option α)) (g : α → β)
    {b : β} (hb : ∀ a, g a ≠ b) :
    (p.map (Option.map g)) (some b) = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro a
  cases a with
  | none => simp
  | some a =>
    split_ifs with heq
    · simp only [Option.map_some, Option.some.injEq] at heq
      exact absurd heq.symm (hb a)
    · rfl

private lemma pmf_map_option_some_inj {α β : Type*} (p : PMF (Option α)) (g : α → β)
    (hg : Function.Injective g) (a : α) :
    (p.map (Option.map g)) (some (g a)) = p (some a) := by
  rw [PMF.map_apply]
  refine (tsum_eq_single (some a) fun x hx ↦ ?_).trans (by simp)
  cases x with
  | none => simp
  | some x =>
    split_ifs with heq
    · simp only [Option.map_some, Option.some.injEq] at heq
      exact absurd (congrArg some (hg heq.symm)) hx
    · rfl

/-- Single-epoch stochastic execution outcome over `Option (Fin C.length × Bool)`:
`none` denotes surviving all cycles in `C`; `some (j, false)` denotes failing outbound to `C[j]`;
`some (j, true)` denotes delivering `C[j]` and failing on the return leg. -/
def epochExecPMF : (C : List ι) → PMF (Option (Fin C.length × Bool))
  | [] => PMF.pure none
  | i :: C =>
    (legPMF (P.survProb i) (P.survProb_nonneg i) (P.survProb_le_one i)).bind fun outOk ↦
      if !outOk then PMF.pure (some (0, false))
      else
        (legPMF (P.survProb i) (P.survProb_nonneg i) (P.survProb_le_one i)).bind fun retOk ↦
          if !retOk then PMF.pure (some (0, true))
          else (epochExecPMF C).map (Option.map fun p ↦ (p.1.succ, p.2))

/-- Realized reward for a single-epoch execution outcome `o : Option (Fin C.length × Bool)`. -/
def epochRealizedReward : (C : List ι) → Option (Fin C.length × Bool) → ℝ
  | C, none => ∑ j : Fin C.length, P.reward C[j]
  | C, some (j, false) =>
    (∑ k : Fin C.length, if k < j then P.reward C[k] else 0) - P.failureCost
  | C, some (j, true) =>
    (∑ k : Fin C.length, if k ≤ j then P.reward C[k] else 0) - P.failureCost

/-- Realized reward for surviving an entire epoch (`o = none`). -/
lemma epochRealizedReward_none (C : List ι) :
    epochRealizedReward P C none = ∑ j : Fin C.length, P.reward C[j] := by rfl

/-- Realized reward when failing on the outbound leg of cycle `j`. -/
lemma epochRealizedReward_some_false (C : List ι) (j : Fin C.length) :
    epochRealizedReward P C (some (j, false)) =
      (∑ k : Fin C.length, if k < j then P.reward C[k] else 0) - P.failureCost := by rfl

/-- Realized reward when failing on the return leg of cycle `j`. -/
lemma epochRealizedReward_some_true (C : List ι) (j : Fin C.length) :
    epochRealizedReward P C (some (j, true)) =
      (∑ k : Fin C.length, if k ≤ j then P.reward C[k] else 0) - P.failureCost := by rfl

private lemma sum_option_fin_succ {n : ℕ} (f : Option (Fin (n + 1) × Bool) → ℝ) :
    ∑ o : Option (Fin (n + 1) × Bool), f o =
      f none + f (some (0, false)) + f (some (0, true)) +
        ∑ o : Fin n × Bool, f (some (o.1.succ, o.2)) := by
  rw [Fintype.sum_option, add_comm (f none)]
  nth_rw 1 [Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ, Fintype.sum_bool]
  have hsum :
      ∑ i : Fin n, ∑ y : Bool, f (some (i.succ, y)) =
        ∑ o : Fin n × Bool, f (some (o.1.succ, o.2)) := by
    rw [Fintype.sum_prod_type]
  rw [hsum]
  ring

private lemma epochExecPMF_cons_apply (i : ι) (C : List ι)
    (o : Option (Fin (C.length + 1) × Bool)) :
    epochExecPMF P (i :: C) o =
      legPMF (P.survProb i) (P.survProb_nonneg i) (P.survProb_le_one i) false *
        PMF.pure (some (0, false) : Option (Fin (C.length + 1) × Bool)) o +
      legPMF (P.survProb i) (P.survProb_nonneg i) (P.survProb_le_one i) true *
        (legPMF (P.survProb i) (P.survProb_nonneg i) (P.survProb_le_one i) false *
          PMF.pure (some (0, true) : Option (Fin (C.length + 1) × Bool)) o +
        legPMF (P.survProb i) (P.survProb_nonneg i) (P.survProb_le_one i) true *
          ((epochExecPMF P C).map (Option.map fun p ↦ (p.1.succ, p.2))) o) := by
  rw [epochExecPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  ring

private lemma epochExecPMF_cons_none (i : ι) (C : List ι) :
    (epochExecPMF P (i :: C) none).toReal = P.survProb i ^ 2 * (epochExecPMF P C none).toReal := by
  rw [epochExecPMF_cons_apply, pmf_map_option_none]
  simp [PMF.pure_apply, ENNReal.toReal_mul, sq, mul_assoc]

/-- The survival probability `(epochExecPMF P C none).toReal` equals `epochSurvProb P C`. -/
theorem epochExecPMF_survProb_eq (C : List ι) :
    (epochExecPMF P C none).toReal = epochSurvProb P C := by
  induction C with
  | nil => simp [epochExecPMF, PMF.pure_apply]
  | cons i C ih => rw [epochExecPMF_cons_none, ih, epochSurvProb_cons]

private lemma epochExecPMF_cons_zero_false (i : ι) (C : List ι) :
    (epochExecPMF P (i :: C) (some (0, false))).toReal = 1 - P.survProb i := by
  have ha :
      ((epochExecPMF P C).map (Option.map fun p ↦ (p.1.succ, p.2))) (some (0, false)) = 0 :=
    pmf_map_option_some_of_ne _ _ fun p heq ↦ Fin.succ_ne_zero p.1 (congrArg Prod.fst heq)
  rw [epochExecPMF_cons_apply, ha]
  simp [PMF.pure_apply]

private lemma epochExecPMF_cons_zero_true (i : ι) (C : List ι) :
    (epochExecPMF P (i :: C) (some (0, true))).toReal = P.survProb i * (1 - P.survProb i) := by
  have ha :
      ((epochExecPMF P C).map (Option.map fun p ↦ (p.1.succ, p.2))) (some (0, true)) = 0 :=
    pmf_map_option_some_of_ne _ _ fun p heq ↦ Fin.succ_ne_zero p.1 (congrArg Prod.fst heq)
  rw [epochExecPMF_cons_apply, ha]
  simp [PMF.pure_apply, ENNReal.toReal_mul]

private lemma epochExecPMF_cons_succ (i : ι) (C : List ι) (j : Fin C.length) (b : Bool) :
    (epochExecPMF P (i :: C) (some (j.succ, b))).toReal =
      P.survProb i ^ 2 * (epochExecPMF P C (some (j, b))).toReal := by
  have hinj : Function.Injective (fun p : Fin C.length × Bool ↦ (p.1.succ, p.2)) :=
    fun _ _ h ↦ Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hmap :
      ((epochExecPMF P C).map (Option.map fun p ↦ (p.1.succ, p.2))) (some (j.succ, b)) =
        epochExecPMF P C (some (j, b)) :=
    pmf_map_option_some_inj (epochExecPMF P C) _ hinj (j, b)
  rw [epochExecPMF_cons_apply, hmap]
  simp [PMF.pure_apply, Fin.succ_ne_zero j, ENNReal.toReal_mul, sq, mul_assoc]

private lemma epochRealizedReward_cons_none (i : ι) (C : List ι) :
    epochRealizedReward P (i :: C) none = P.reward i + epochRealizedReward P C none := by
  simp [epochRealizedReward, Fin.sum_univ_succ]

private lemma epochRealizedReward_cons_succ (i : ι) (C : List ι) (j : Fin C.length) (b : Bool) :
    epochRealizedReward P (i :: C) (some (j.succ, b)) =
      P.reward i + epochRealizedReward P C (some (j, b)) := by
  cases b <;> simp [epochRealizedReward, Fin.sum_univ_succ] <;> ring

/-- Exact coincidence between the expected realized reward under `epochExecPMF P C` and the
conditional epoch expectation formula `epochExpectedReward P C`. -/
theorem epochExecPMF_expectedReward_eq (C : List ι) :
    ∑ o : Option (Fin C.length × Bool),
        (epochExecPMF P C o).toReal * epochRealizedReward P C o =
      epochExpectedReward P C := by
  induction C with
  | nil =>
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp [epochExecPMF, epochRealizedReward, PMF.pure_apply]
  | cons i C ih =>
    dsimp only [List.length_cons]
    rw [sum_option_fin_succ]
    rw [epochExecPMF_cons_none, epochExecPMF_cons_zero_false, epochExecPMF_cons_zero_true]
    rw [epochRealizedReward_cons_none]
    have h0f : epochRealizedReward P (i :: C) (some (0, false)) = -P.failureCost := by
      simp [epochRealizedReward]
    have h0t : epochRealizedReward P (i :: C) (some (0, true)) = P.reward i - P.failureCost := by
      simp [epochRealizedReward]
    rw [h0f, h0t]
    have htail :
        ∑ o : Fin C.length × Bool,
            (epochExecPMF P (i :: C) (some (o.1.succ, o.2))).toReal *
              epochRealizedReward P (i :: C) (some (o.1.succ, o.2)) =
          P.survProb i ^ 2 *
            ∑ o : Fin C.length × Bool,
              (epochExecPMF P C (some o)).toReal *
                (P.reward i + epochRealizedReward P C (some o)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [epochExecPMF_cons_succ, epochRealizedReward_cons_succ]
      ring
    rw [htail]
    have hsumC :
        (epochExecPMF P C none).toReal +
            ∑ o : Fin C.length × Bool, (epochExecPMF P C (some o)).toReal = 1 := by
      have htot := PMF.sum_toReal_eq_one (epochExecPMF P C)
      rwa [Fintype.sum_option] at htot
    have hih_split :
        (epochExecPMF P C none).toReal * epochRealizedReward P C none +
            ∑ o : Fin C.length × Bool,
              (epochExecPMF P C (some o)).toReal * epochRealizedReward P C (some o) =
          epochExpectedReward P C := by
      rwa [Fintype.sum_option] at ih
    have hexpand :
        ∑ o : Fin C.length × Bool,
            (epochExecPMF P C (some o)).toReal *
              (P.reward i + epochRealizedReward P C (some o)) =
          P.reward i * ∑ o : Fin C.length × Bool, (epochExecPMF P C (some o)).toReal +
            ∑ o : Fin C.length × Bool,
              (epochExecPMF P C (some o)).toReal * epochRealizedReward P C (some o) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ (P.reward i)]
    rw [hexpand, epochExpectedReward_cons]
    set q := P.survProb i
    set pn := (epochExecPMF P C none).toReal
    set ps := ∑ o : Fin C.length × Bool, (epochExecPMF P C (some o)).toReal
    set rn := epochRealizedReward P C none
    set rs :=
      ∑ o : Fin C.length × Bool,
        (epochExecPMF P C (some o)).toReal * epochRealizedReward P C (some o)
    calc
      q ^ 2 * pn * (P.reward i + rn) + (1 - q) * -P.failureCost +
          q * (1 - q) * (P.reward i - P.failureCost) + q ^ 2 * (P.reward i * ps + rs)
        = P.reward i * q * (1 - q + q * (pn + ps)) - P.failureCost * (1 - q ^ 2) +
            q ^ 2 * (pn * rn + rs) := by ring
      _ = P.reward i * q - P.failureCost * (1 - q ^ 2) + q ^ 2 * epochExpectedReward P C := by
        rw [hsumC, hih_split]
        ring

end ProbabilisticModel

/-! ### Multi-Epoch RSPD Expected Reward and Bellman Equations -/

section MultiEpochBellman

variable {ι : Type*} (P : PackageDeliveryProblem ι)

/-- Probability $P(\alpha_h = 1) = \prod_{l < h} \bar{\rho}(\mathcal{C}_l)$ of surviving to the
start of epoch `h : Fin K`. -/
def epochReachProb {K : ℕ} (C : Fin K → EpochPlan ι) (h : Fin K) : ℝ :=
  ∏ l ∈ Finset.univ.filter (· < h), epochSurvProb P (C l).1

lemma epochReachProb_def {K : ℕ} (C : Fin K → EpochPlan ι) (h : Fin K) :
    epochReachProb P C h = ∏ l ∈ Finset.univ.filter (· < h), epochSurvProb P (C l).1 := by rfl

@[simp]
lemma epochReachProb_zero {K : ℕ} (C : Fin (K + 1) → EpochPlan ι) :
    epochReachProb P C 0 = 1 := by
  simp [epochReachProb_def]

/-- Recursive step `epochReachProb P C h.succ = epochReachProb P C h.castSucc * ρ̄(C h.castSucc)`.
-/
lemma epochReachProb_succ {K : ℕ} (C : Fin (K + 1) → EpochPlan ι) (h : Fin K) :
    epochReachProb P C h.succ =
      epochReachProb P C h.castSucc * epochSurvProb P (C h.castSucc).1 := by
  rw [epochReachProb_def, epochReachProb_def]
  have hpart :
      Finset.univ.filter (fun l : Fin (K + 1) ↦ l < h.succ) =
        insert h.castSucc (Finset.univ.filter (fun l : Fin (K + 1) ↦ l < h.castSucc)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    omega
  have hnot : h.castSucc ∉ Finset.univ.filter (fun l : Fin (K + 1) ↦ l < h.castSucc) := by
    simp
  rw [hpart, Finset.prod_insert hnot, mul_comm]

/-- Nonnegativity of `epochReachProb`. -/
lemma epochReachProb_nonneg {K : ℕ} (C : Fin K → EpochPlan ι) (h : Fin K) :
    0 ≤ epochReachProb P C h :=
  Finset.prod_nonneg fun l _ ↦ epochSurvProb_nonneg P (C l).1

/-- Upper bound `epochReachProb P C h ≤ 1`. -/
lemma epochReachProb_le_one {K : ℕ} (C : Fin K → EpochPlan ι) (h : Fin K) :
    epochReachProb P C h ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ ↦ epochSurvProb_nonneg P (C l).1)
    fun l _ ↦ epochSurvProb_le_one P (C l).1

/-- Total expected reward across $K$ epochs:
$E(\mathcal{C}) = \sum_{h = 1}^K E(\mathcal{C}_h \mid \alpha_h = 1)\,P(\alpha_h = 1)$. -/
def totalExpectedReward {K : ℕ} (C : Fin K → EpochPlan ι) : ℝ :=
  ∑ h : Fin K, epochExpectedReward P (C h).1 * epochReachProb P C h

lemma totalExpectedReward_def {K : ℕ} (C : Fin K → EpochPlan ι) :
    totalExpectedReward P C =
      ∑ h : Fin K, epochExpectedReward P (C h).1 * epochReachProb P C h := by rfl

@[simp]
lemma totalExpectedReward_zero (C : Fin 0 → EpochPlan ι) :
    totalExpectedReward P C = 0 := by
  simp [totalExpectedReward_def]

@[simp]
lemma totalExpectedReward_one (C : Fin 1 → EpochPlan ι) :
    totalExpectedReward P C = epochExpectedReward P (C 0).1 := by
  simp [totalExpectedReward_def]

/-- Head-tail decomposition of `totalExpectedReward` on `K + 1` epochs. -/
theorem totalExpectedReward_succ {K : ℕ} (C : Fin (K + 1) → EpochPlan ι) :
    totalExpectedReward P C =
      epochExpectedReward P (C 0).1 +
        epochSurvProb P (C 0).1 * totalExpectedReward P (fun h : Fin K ↦ C h.succ) := by
  rw [totalExpectedReward_def, Fin.sum_univ_succ, epochReachProb_zero, mul_one]
  congr 1
  rw [totalExpectedReward_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hreach : epochReachProb P C h.succ =
      epochSurvProb P (C 0).1 * epochReachProb P (fun j : Fin K ↦ C j.succ) h := by
    rw [epochReachProb_def, epochReachProb_def]
    have hsplit : Finset.univ.filter (fun l : Fin (K + 1) ↦ l < h.succ) =
        insert 0 ((Finset.univ.filter (fun j : Fin K ↦ j < h)).map
          ⟨Fin.succ, Fin.succ_injective K⟩) := by
      ext l
      refine Fin.cases ?_ (fun j ↦ ?_) l
      · simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.succ_ne_zero, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
          exists_eq_right, false_or, Fin.lt_def, Fin.val_succ, add_lt_add_iff_right]
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map]
    rfl
  rw [hreach]
  ring

/-- Multi-epoch stochastic execution outcome over `Option (Σ h : Fin K, Fin (C h).1.length × Bool)`:
`none` denotes surviving all $K$ epochs; `some ⟨h, j, b⟩` denotes surviving all epochs `< h` and
failing in epoch `h` at cycle `j` (outbound if `b = false`, return if `b = true`). -/
def planExecPMF :
    (K : ℕ) → (C : Fin K → EpochPlan ι) → PMF (Option (Σ h : Fin K, Fin (C h).1.length × Bool))
  | 0, _ => PMF.pure none
  | K + 1, C =>
    (epochExecPMF P (C 0).1).bind fun o ↦
      match o with
      | none => (planExecPMF K (fun h ↦ C h.succ)).map (Option.map fun x ↦ ⟨x.1.succ, x.2⟩)
      | some p => PMF.pure (some ⟨0, p⟩)

/-- Realized cumulative reward across $K$ epochs for execution outcome `o`. -/
def planRealizedReward {K : ℕ} (C : Fin K → EpochPlan ι) :
    Option (Σ h : Fin K, Fin (C h).1.length × Bool) → ℝ
  | none => ∑ h : Fin K, ∑ j : Fin (C h).1.length, P.reward (C h).1[j]
  | some ⟨h, p⟩ =>
    (∑ l : Fin K, if l < h then ∑ j : Fin (C l).1.length, P.reward (C l).1[j] else 0) +
      epochRealizedReward P (C h).1 (some p)

private lemma planExecPMF_succ_none {K : ℕ} (C : Fin (K + 1) → EpochPlan ι) :
    (planExecPMF P (K + 1) C none).toReal =
      epochSurvProb P (C 0).1 * (planExecPMF P K (fun h ↦ C h.succ) none).toReal := by
  rw [planExecPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  have hnone :
      ((planExecPMF P K (fun h ↦ C h.succ)).map
        (Option.map fun x : Σ h : Fin K, Fin (C h.succ).1.length × Bool ↦
          (⟨x.1.succ, x.2⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool))) none =
        planExecPMF P K (fun h ↦ C h.succ) none :=
    pmf_map_option_none _ _
  have hsome :
      ∑ q : Fin (C 0).1.length × Bool,
          epochExecPMF P (C 0).1 (some q) *
            PMF.pure (some (⟨0, q⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool)) none = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [PMF.pure_apply]
  dsimp only
  rw [hnone, hsome, add_zero, ENNReal.toReal_mul, epochExecPMF_survProb_eq]

private lemma planExecPMF_succ_some_zero {K : ℕ} (C : Fin (K + 1) → EpochPlan ι)
    (p : Fin (C 0).1.length × Bool) :
    (planExecPMF P (K + 1) C (some ⟨0, p⟩)).toReal =
      (epochExecPMF P (C 0).1 (some p)).toReal := by
  rw [planExecPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  have hnone :
      ((planExecPMF P K (fun h ↦ C h.succ)).map
        (Option.map fun x : Σ h : Fin K, Fin (C h.succ).1.length × Bool ↦
          (⟨x.1.succ, x.2⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool)))
        (some ⟨0, p⟩) = 0 :=
    pmf_map_option_some_of_ne _ _ fun x heq ↦
      Fin.succ_ne_zero x.1 (Sigma.ext_iff.mp heq).1
  have hsome :
      ∑ q : Fin (C 0).1.length × Bool,
          epochExecPMF P (C 0).1 (some q) *
            PMF.pure (some (⟨0, q⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool))
              (some ⟨0, p⟩) =
        epochExecPMF P (C 0).1 (some p) := by
    refine (Finset.sum_eq_single p (fun q _ hqp ↦ ?_)
      (fun hp ↦ absurd (Finset.mem_univ p) hp)).trans (by simp [PMF.pure_apply])
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.pure_apply]
    split_ifs with heq
    · have hq : q = p := by
        simpa only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using heq.symm
      exact absurd hq hqp
    · rfl
  dsimp only
  rw [hnone, mul_zero, zero_add, hsome]

private lemma planExecPMF_succ_some_succ {K : ℕ} (C : Fin (K + 1) → EpochPlan ι)
    (h : Fin K) (p : Fin (C h.succ).1.length × Bool) :
    (planExecPMF P (K + 1) C (some ⟨h.succ, p⟩)).toReal =
      epochSurvProb P (C 0).1 *
        (planExecPMF P K (fun j ↦ C j.succ) (some ⟨h, p⟩)).toReal := by
  rw [planExecPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  have hsome :
      ∑ q : Fin (C 0).1.length × Bool,
          epochExecPMF P (C 0).1 (some q) *
            PMF.pure (some (⟨0, q⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool))
              (some ⟨h.succ, p⟩) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.pure_apply]
    split_ifs with heq
    · exact absurd (Sigma.ext_iff.mp (Option.some.inj heq)).1 (Fin.succ_ne_zero h)
    · rfl
  have hinj :
      Function.Injective (fun x : Σ j : Fin K, Fin (C j.succ).1.length × Bool ↦
        (⟨x.1.succ, x.2⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool)) := by
    intro ⟨i, a⟩ ⟨j, b⟩ heq
    obtain ⟨hij, hab⟩ := Sigma.ext_iff.mp heq
    obtain rfl := Fin.succ_injective K hij
    simp only [heq_eq_eq] at hab
    rw [hab]
  have hnone :
      ((planExecPMF P K (fun j ↦ C j.succ)).map
        (Option.map fun x : Σ j : Fin K, Fin (C j.succ).1.length × Bool ↦
          (⟨x.1.succ, x.2⟩ : Σ l : Fin (K + 1), Fin (C l).1.length × Bool)))
        (some ⟨h.succ, p⟩) =
      planExecPMF P K (fun j ↦ C j.succ) (some ⟨h, p⟩) :=
    pmf_map_option_some_inj (planExecPMF P K (fun j ↦ C j.succ)) _ hinj ⟨h, p⟩
  dsimp only
  rw [hsome, add_zero, hnone, ENNReal.toReal_mul, epochExecPMF_survProb_eq]

private lemma sum_sigma_fin_succ {K : ℕ} {α : Fin (K + 1) → Type*} [∀ h, Fintype (α h)]
    (f : (Σ h : Fin (K + 1), α h) → ℝ) :
    ∑ x : (Σ h : Fin (K + 1), α h), f x =
      (∑ a : α 0, f ⟨0, a⟩) + ∑ x : (Σ h : Fin K, α h.succ), f ⟨x.1.succ, x.2⟩ := by
  simp only [Fintype.sum_sigma, Fin.sum_univ_succ]

/-- Probability that the agent reaches the start of epoch `h` under `planExecPMF P K C`. -/
theorem planExecPMF_reachProb_eq {K : ℕ} (C : Fin K → EpochPlan ι) (h : Fin K) :
    (planExecPMF P K C none).toReal +
        ∑ x : (Σ l : Fin K, Fin (C l).1.length × Bool),
          (if h ≤ x.1 then (planExecPMF P K C (some x)).toReal else 0) =
      epochReachProb P C h := by
  induction K with
  | zero => exact Fin.elim0 h
  | succ K ih =>
    refine Fin.cases ?_ (fun h' ↦ ?_) h
    · have htot := PMF.sum_toReal_eq_one (planExecPMF P (K + 1) C)
      rw [Fintype.sum_option] at htot
      simpa [epochReachProb_zero] using htot
    · rw [planExecPMF_succ_none, sum_sigma_fin_succ]
      have hz : ∑ a : Fin (C 0).1.length × Bool,
          (if h'.succ ≤ 0 then (planExecPMF P (K + 1) C (some ⟨0, a⟩)).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp
      have hsucc :
          ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
            (if h'.succ ≤ x.1.succ
              then (planExecPMF P (K + 1) C (some ⟨x.1.succ, x.2⟩)).toReal else 0) =
          epochSurvProb P (C 0).1 *
            ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
              (if h' ≤ x.1
                then (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Fin.succ_le_succ_iff]
        split_ifs
        · exact planExecPMF_succ_some_succ P C x.1 x.2
        · ring
      rw [hz, zero_add, hsucc, ← mul_add, ih (fun j ↦ C j.succ) h']
      rw [epochReachProb_def, epochReachProb_def]
      have hsplit : Finset.univ.filter (fun l : Fin (K + 1) ↦ l < h'.succ) =
          insert 0 ((Finset.univ.filter (fun j : Fin K ↦ j < h')).map
            ⟨Fin.succ, Fin.succ_injective K⟩) := by
        ext l
        refine Fin.cases ?_ (fun j ↦ ?_) l
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.succ_ne_zero, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
            exists_eq_right, false_or, Fin.lt_def, Fin.val_succ, add_lt_add_iff_right]
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map]
      rfl

/-- Exact coincidence between expected total realized reward under `planExecPMF P K C` and
`totalExpectedReward P C`. -/
theorem planExecPMF_expectedReward_eq (K : ℕ) (C : Fin K → EpochPlan ι) :
    ∑ o : Option (Σ h : Fin K, Fin (C h).1.length × Bool),
        (planExecPMF P K C o).toReal * planRealizedReward P C o =
      totalExpectedReward P C := by
  induction K with
  | zero =>
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp [planExecPMF, planRealizedReward, PMF.pure_apply]
  | succ K ih =>
    rw [Fintype.sum_option, sum_sigma_fin_succ, planExecPMF_succ_none]
    have hnone_rew : planRealizedReward P C none =
        epochRealizedReward P (C 0).1 none +
          planRealizedReward P (fun j : Fin K ↦ C j.succ) none := by
      simp [planRealizedReward, epochRealizedReward, Fin.sum_univ_succ]
    have htail_rew : ∀ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
        planRealizedReward P C (some ⟨x.1.succ, x.2⟩) =
          epochRealizedReward P (C 0).1 none +
            planRealizedReward P (fun j : Fin K ↦ C j.succ) (some x) := fun ⟨l, p⟩ ↦ by
      simp only [planRealizedReward, epochRealizedReward, Fin.sum_univ_succ]
      have h0 : (0 : Fin (K + 1)) < l.succ := Fin.succ_pos l
      simp only [h0, ↓reduceIte, Fin.succ_lt_succ_iff]
      ring
    have hz_rew : ∀ p : Fin (C 0).1.length × Bool,
        planRealizedReward P C (some ⟨0, p⟩) = epochRealizedReward P (C 0).1 (some p) := fun p ↦ by
      simp [planRealizedReward]
    have hz_sum :
        ∑ p : Fin (C 0).1.length × Bool,
            (planExecPMF P (K + 1) C (some ⟨0, p⟩)).toReal * planRealizedReward P C (some ⟨0, p⟩) =
          ∑ p : Fin (C 0).1.length × Bool,
            (epochExecPMF P (C 0).1 (some p)).toReal *
              epochRealizedReward P (C 0).1 (some p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [planExecPMF_succ_some_zero, hz_rew]
    have hsucc_sum :
        ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
            (planExecPMF P (K + 1) C (some ⟨x.1.succ, x.2⟩)).toReal *
              planRealizedReward P C (some ⟨x.1.succ, x.2⟩) =
          epochSurvProb P (C 0).1 *
            ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
              (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal *
                (epochRealizedReward P (C 0).1 none +
                  planRealizedReward P (fun j : Fin K ↦ C j.succ) (some x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [planExecPMF_succ_some_succ, htail_rew]
      ring
    have htotK :
        (planExecPMF P K (fun j ↦ C j.succ) none).toReal +
          ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
            (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal = 1 := by
      have htot := PMF.sum_toReal_eq_one (planExecPMF P K (fun j ↦ C j.succ))
      rwa [Fintype.sum_option] at htot
    have h0_eq :
        epochSurvProb P (C 0).1 * epochRealizedReward P (C 0).1 none +
          ∑ p : Fin (C 0).1.length × Bool,
            (epochExecPMF P (C 0).1 (some p)).toReal *
              epochRealizedReward P (C 0).1 (some p) =
          epochExpectedReward P (C 0).1 := by
      have h0 := epochExecPMF_expectedReward_eq P (C 0).1
      rw [Fintype.sum_option, epochExecPMF_survProb_eq] at h0
      exact h0
    have ihK :
        (planExecPMF P K (fun j ↦ C j.succ) none).toReal *
            planRealizedReward P (fun j : Fin K ↦ C j.succ) none +
          ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
            (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal *
              planRealizedReward P (fun j : Fin K ↦ C j.succ) (some x) =
          totalExpectedReward P (fun j : Fin K ↦ C j.succ) := by
      simpa only [Fintype.sum_option] using ih (fun j ↦ C j.succ)
    have hdistrib :
        ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
            (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal *
              (epochRealizedReward P (C 0).1 none +
                planRealizedReward P (fun j : Fin K ↦ C j.succ) (some x)) =
          epochRealizedReward P (C 0).1 none *
            ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
              (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal +
            ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
              (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal *
                planRealizedReward P (fun j : Fin K ↦ C j.succ) (some x) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        mul_comm _ (epochRealizedReward P (C 0).1 none)]
    rw [hz_sum, hsucc_sum, hnone_rew, hdistrib, totalExpectedReward_succ]
    set s0 := epochSurvProb P (C 0).1
    set r0 := epochRealizedReward P (C 0).1 none
    set pn := (planExecPMF P K (fun j ↦ C j.succ) none).toReal
    set rn := planRealizedReward P (fun j : Fin K ↦ C j.succ) none
    set ps := ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
      (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal
    set rs := ∑ x : (Σ l : Fin K, Fin (C l.succ).1.length × Bool),
      (planExecPMF P K (fun j ↦ C j.succ) (some x)).toReal *
        planRealizedReward P (fun j ↦ C j.succ) (some x)
    set f0 := ∑ p : Fin (C 0).1.length × Bool,
      (epochExecPMF P (C 0).1 (some p)).toReal * epochRealizedReward P (C 0).1 (some p)
    calc
      s0 * pn * (r0 + rn) + (f0 + s0 * (r0 * ps + rs))
        = (s0 * r0 * (pn + ps) + f0) + s0 * (pn * rn + rs) := by ring
      _ = (s0 * r0 * 1 + f0) + s0 * totalExpectedReward P (fun j ↦ C j.succ) := by
        rw [htotK, ihK]
      _ = epochExpectedReward P (C 0).1 +
          s0 * totalExpectedReward P (fun j ↦ C j.succ) := by
        rw [mul_one, h0_eq]

/-- Recursive tail expected reward $v_h$ for RSPD. -/
def inductiveExpectedReward : {K : ℕ} → (Fin K → EpochPlan ι) → Fin K → ℝ
  | 0, _, h => Fin.elim0 h
  | 1, C, _ => epochExpectedReward P (C 0).1
  | K + 2, C, h =>
    Fin.cases
      (epochExpectedReward P (C 0).1 +
        epochSurvProb P (C 0).1 * inductiveExpectedReward (fun j : Fin (K + 1) ↦ C j.succ) 0)
      (fun j ↦ inductiveExpectedReward (fun j : Fin (K + 1) ↦ C j.succ) j)
      h

/-- Base case `v_K = E(C_K | α_K = 1)` of `inductiveExpectedReward`. -/
theorem inductiveExpectedReward_last {K : ℕ} (C : Fin (K + 1) → EpochPlan ι) :
    inductiveExpectedReward P C (Fin.last K) = epochExpectedReward P (C (Fin.last K)).1 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [inductiveExpectedReward]
    have hlast : Fin.last (K + 1) = (Fin.last K).succ := by rfl
    rw [hlast, Fin.cases_succ]
    exact ih (fun j ↦ C j.succ)

/-- Recursive step `v_h = E(C_h | α_h = 1) + ρ̄(C_h) v_{h+1}` of `inductiveExpectedReward`. -/
theorem inductiveExpectedReward_castSucc {K : ℕ} (C : Fin (K + 1) → EpochPlan ι) (h : Fin K) :
    inductiveExpectedReward P C h.castSucc =
      epochExpectedReward P (C h.castSucc).1 +
        epochSurvProb P (C h.castSucc).1 * inductiveExpectedReward P C h.succ := by
  induction K with
  | zero => exact Fin.elim0 h
  | succ K ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) h
    · rfl
    · have hcast : j.succ.castSucc = j.castSucc.succ := by rfl
      rw [inductiveExpectedReward, hcast, Fin.cases_succ, inductiveExpectedReward, Fin.cases_succ]
      exact ih (fun i ↦ C i.succ) j

private theorem totalExpectedReward_eq_inductiveExpectedReward_succ :
    ∀ (K : ℕ) (C : Fin (K + 1) → EpochPlan ι),
      totalExpectedReward P C = inductiveExpectedReward P C 0
  | 0, C => by simp [inductiveExpectedReward]
  | K + 1, C => by
    rw [totalExpectedReward_succ, inductiveExpectedReward, Fin.cases_zero]
    exact congrArg (epochExpectedReward P (C 0).1 + epochSurvProb P (C 0).1 * ·)
      (totalExpectedReward_eq_inductiveExpectedReward_succ K (fun j ↦ C j.succ))

/-- Telescopic equivalence between `totalExpectedReward` and `inductiveExpectedReward`. -/
theorem totalExpectedReward_eq_inductiveExpectedReward {K : ℕ} (hK : 0 < K)
    (C : Fin K → EpochPlan ι) :
    totalExpectedReward P C = inductiveExpectedReward P C ⟨0, hK⟩ := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  exact totalExpectedReward_eq_inductiveExpectedReward_succ P K' C

/-- Remaining-epochs Bellman optimal value $V_{K - m}$ defined recursively backwards. -/
def remainingBellmanValue [Fintype ι] : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan ι ↦
      epochExpectedReward P C.1 + epochSurvProb P C.1 * remainingBellmanValue m

/-- Epoch-indexed Bellman value $V_h$ for epoch `h : Fin K`. -/
def epochBellmanValue [Fintype ι] (K : ℕ) (h : Fin K) : ℝ :=
  remainingBellmanValue P (K - h.1)

section BellmanTheorems

variable [Fintype ι]

@[simp]
lemma remainingBellmanValue_zero : remainingBellmanValue P 0 = 0 := by rfl

/-- Recursive unfolding of `remainingBellmanValue` on `m + 1` remaining epochs. -/
lemma remainingBellmanValue_succ (m : ℕ) :
    remainingBellmanValue P (m + 1) =
      Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan ι ↦
        epochExpectedReward P C.1 + epochSurvProb P C.1 * remainingBellmanValue P m := by rfl

@[simp]
lemma epochBellmanValue_zero {K : ℕ} (hK : 0 < K) :
    epochBellmanValue P K ⟨0, hK⟩ = remainingBellmanValue P K := by
  simp [epochBellmanValue]

/-- Base Bellman equation $V_K = \max_{\mathcal{C}_K} E(\mathcal{C}_K \mid \alpha_K = 1)$. -/
theorem epochBellmanValue_last {K : ℕ} (hK : 0 < K) :
    epochBellmanValue P K ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ =
      Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan ι ↦ epochExpectedReward P C.1 := by
  rw [epochBellmanValue]
  have hsub : K - (K - 1) = 1 := by omega
  rw [hsub, remainingBellmanValue_succ, remainingBellmanValue_zero]
  simp

/-- Base Bellman equation specialized to `Fin.last K : Fin (K + 1)`. -/
theorem epochBellmanValue_fin_last (K : ℕ) :
    epochBellmanValue P (K + 1) (Fin.last K) =
      Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan ι ↦ epochExpectedReward P C.1 := by
  simpa [Fin.last] using epochBellmanValue_last P (Nat.succ_pos K)

/-- Recursive Bellman equation $V_h = \max_{\mathcal{C}_h} [E(\mathcal{C}_h \mid \alpha_h = 1) +
\bar{\rho}(\mathcal{C}_h) V_{h+1}]$. -/
theorem epochBellmanValue_castSucc {K : ℕ} (h : Fin K) (hlt : h.1 + 1 < K) :
    epochBellmanValue P K h =
      Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan ι ↦
        epochExpectedReward P C.1 +
          epochSurvProb P C.1 * epochBellmanValue P K ⟨h.1 + 1, hlt⟩ := by
  rw [epochBellmanValue, epochBellmanValue]
  have hsub : K - h.1 = (K - (h.1 + 1)) + 1 := by omega
  rw [hsub, remainingBellmanValue_succ]

/-- Recursive Bellman equation on `K + 1` epochs relating `h.castSucc` to `h.succ`. -/
theorem epochBellmanValue_fin_castSucc {K : ℕ} (h : Fin K) :
    epochBellmanValue P (K + 1) h.castSucc =
      Finset.univ.sup' Finset.univ_nonempty fun C : EpochPlan ι ↦
        epochExpectedReward P C.1 +
          epochSurvProb P C.1 * epochBellmanValue P (K + 1) h.succ := by
  simpa [Fin.castSucc, Fin.succ] using
    epochBellmanValue_castSucc P h.castSucc (Nat.succ_lt_succ h.isLt)

/-- Monotonicity of `remainingBellmanValue`: more remaining epochs never decrease optimal value. -/
theorem remainingBellmanValue_mono {m n : ℕ} (hmn : m ≤ n) :
    remainingBellmanValue P m ≤ remainingBellmanValue P n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n hmn ih =>
    refine ih.trans ?_
    have hempty := Finset.le_sup' (f := fun C : EpochPlan ι ↦
      epochExpectedReward P C.1 + epochSurvProb P C.1 * remainingBellmanValue P n)
      (Finset.mem_univ (emptyEpochPlan ι))
    simp only [emptyEpochPlan_val, epochExpectedReward_nil, epochSurvProb_nil, one_mul,
      zero_add] at hempty
    exact hempty.trans_eq (remainingBellmanValue_succ P n).symm

/-- Nonnegativity of the Bellman value `0 ≤ remainingBellmanValue P m`. -/
lemma remainingBellmanValue_nonneg (m : ℕ) : 0 ≤ remainingBellmanValue P m := by
  simpa only [remainingBellmanValue_zero] using remainingBellmanValue_mono P (Nat.zero_le m)

/-- Nonnegativity of `epochBellmanValue P K h`. -/
lemma epochBellmanValue_nonneg {K : ℕ} (h : Fin K) : 0 ≤ epochBellmanValue P K h :=
  remainingBellmanValue_nonneg P (K - h.1)

/-- Reverse monotonicity of `epochBellmanValue`: $V_{h+1} \le V_h$. -/
theorem epochBellmanValue_antitone {K : ℕ} {h₁ h₂ : Fin K} (hle : h₁ ≤ h₂) :
    epochBellmanValue P K h₂ ≤ epochBellmanValue P K h₁ :=
  remainingBellmanValue_mono P (Nat.sub_le_sub_left (Fin.le_def.mp hle) K)

/-- Upper bound: every $K$-epoch plan achieves total expected reward at most
`remainingBellmanValue P K`. -/
theorem totalExpectedReward_le_remainingBellmanValue (K : ℕ) (C : Fin K → EpochPlan ι) :
    totalExpectedReward P C ≤ remainingBellmanValue P K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [totalExpectedReward_succ, remainingBellmanValue_succ]
    calc
      epochExpectedReward P (C 0).1 +
          epochSurvProb P (C 0).1 * totalExpectedReward P (fun h : Fin K ↦ C h.succ)
        ≤ epochExpectedReward P (C 0).1 +
            epochSurvProb P (C 0).1 * remainingBellmanValue P K :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left (ih (fun h ↦ C h.succ)) (epochSurvProb_nonneg P (C 0).1)) _
      _ ≤ _ := Finset.le_sup' (f := fun D : EpochPlan ι ↦
          epochExpectedReward P D.1 + epochSurvProb P D.1 * remainingBellmanValue P K)
          (Finset.mem_univ (C 0))

/-- Existence of an optimal $K$-epoch delivery plan attaining `remainingBellmanValue P K`. -/
theorem exists_optimal_plan_eq_remainingBellmanValue (K : ℕ) :
    ∃ C : Fin K → EpochPlan ι, totalExpectedReward P C = remainingBellmanValue P K := by
  induction K with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ K ih =>
    obtain ⟨Ctail, htail⟩ := ih
    obtain ⟨C0, -, hC0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun D : EpochPlan ι ↦
        epochExpectedReward P D.1 + epochSurvProb P D.1 * remainingBellmanValue P K)
    refine ⟨Fin.cons C0 Ctail, ?_⟩
    rw [totalExpectedReward_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [htail, ← hC0, remainingBellmanValue_succ]

end BellmanTheorems

end MultiEpochBellman

end Papers.arxiv_2110_09917

end
end
