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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# History-Dependent MDP Policies, Trajectory Expectations, and Blackwell Total-Reward Optimality

Extends `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic` with history-dependent
randomized policies, finite-horizon trajectory distributions (`PMF`), discounted and undiscounted
expected trajectory returns, and Blackwell's stationary deterministic optimality theorem for
finite-state total-reward Markov decision processes:

1. **History-dependent policies and trajectory laws**: represents general randomized
   history-dependent policies $\pi_t : S^{t+1} \to \Delta(A)$, defines the $(t + 1)$-step state
   trajectory distribution `historyPMF P π x t : PMF (Fin (t + 1) → S)` via `PMF.bind`, and
   establishes the exact one-step Markov shift decomposition (`historyPMF_succ_eq_cons`,
   `stageExpectedReward_succ`).
2. **Discounted trajectory evaluation and general policy optimality**: defines finite-horizon and
   infinite-horizon discounted expected trajectory rewards `finiteHorizonVal` and
   `discountedTotalReward`, proves that `discountedTotalReward` coincides with `policyValue` and
   `randPolicyValue` on stationary policies, and proves that `optValue` upper-bounds every
   history-dependent randomized policy (`discountedTotalReward_le_optValue`).
3. **Blackwell total-reward stationary optimality ($\gamma \uparrow 1^-$)**: defines undiscounted
   expected total reward `totalReward` and proves via `tendsto_tsum_of_dominated_convergence` and
   pigeonhole over the finite set of deterministic stationary policies that, whenever stage expected
   rewards are summable for every history-dependent policy, there exists a deterministic
   stationary policy maximizing `totalReward` simultaneously over all initial states and all
   history-dependent policies (`exists_detStationary_optimal_totalReward`).

## Main declarations

* `Papers.arxiv_2110_09917.stationaryHistoryPolicy`,
  `Papers.arxiv_2110_09917.detStationaryHistoryPolicy`,
  `Papers.arxiv_2110_09917.shiftHistoryPolicy`: stationary embeddings and one-step tail
  shifts.
* `Papers.arxiv_2110_09917.historyPMF`,
  `Papers.arxiv_2110_09917.stageExpectedReward`,
  `Papers.arxiv_2110_09917.finiteHorizonVal`,
  `Papers.arxiv_2110_09917.discountedTotalReward`,
  `Papers.arxiv_2110_09917.totalReward`: trajectory history distributions and
  stage/discounted/total expected returns.
* `Papers.arxiv_2110_09917.discountedTotalReward_detStationary`,
  `Papers.arxiv_2110_09917.discountedTotalReward_stationary`,
  `Papers.arxiv_2110_09917.discountedTotalReward_le_optValue`: coincidence with Banach
  fixed-point values (`policyValue`, `randPolicyValue`, `optValue`) and global optimality over all
  history-dependent randomized policies.
* `Papers.arxiv_2110_09917.tendsto_discountedTotalReward_one`,
  `Papers.arxiv_2110_09917.exists_detStationary_optimal_totalReward`: radial
  $\gamma \uparrow 1^-$ convergence and Blackwell's stationary deterministic optimality for
  finite-state total-reward MDPs.
* `Papers.arxiv_2110_09917.exists_detStationary_optimal_totalReward_fin_two`,
  `Papers.arxiv_2110_09917.exists_not_summable_totalReward_fin_one`: `Fin 2` positive
  witness and `Fin 1` non-summability sharpness witness.

## Source correspondence

Supports Subsection III-B (`variants.tex` lines 143–157 and 211–222) of `arXiv:2110.09917v1`:
* Trajectory law and total-reward expectations (specializing Definition 4,
  `variants.tex` lines 149–155, Eq. (20), indexed from `t = 0` over uniform action spaces `A`):
  `historyPMF`, `stageExpectedReward`, `finiteHorizonVal`, `discountedTotalReward`, `totalReward`.
* Finite-state, finite-action Blackwell deterministic stationary optimality substitute for Theorem 1
  (`variants.tex` lines 213–222): `tendsto_discountedTotalReward_one`,
  `exists_detStationary_optimal_totalReward`,
  `exists_detStationary_optimal_totalReward_fin_two`,
  `exists_not_summable_totalReward_fin_one`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 1 (`variants.tex` lines 213–222), which
requires finite state space and stage-reward summability (see `CompactActionMdp.lean` for the
compact-metric state-dependent action-space version).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open ProbabilityTheory

namespace Papers.arxiv_2110_09917

/-! ### History-Dependent Policies, Trajectory Distributions, and Stage Rewards -/

section HistoryPolicies

variable {S A : Type*}

/-- Embeds a randomized stationary policy $\pi_s : S \to \Delta(A)$ as a history-dependent
randomized policy depending only on the current state $h(\mathrm{last}(t))$. -/
def stationaryHistoryPolicy (π : S → PMF A) :
    (t : ℕ) → (Fin (t + 1) → S) → PMF A :=
  fun t h ↦ π (h (Fin.last t))

/-- Definitional unfolding of `stationaryHistoryPolicy`. -/
lemma stationaryHistoryPolicy_def (π : S → PMF A) :
    stationaryHistoryPolicy π = fun t h ↦ π (h (Fin.last t)) := by rfl

/-- Evaluation of `stationaryHistoryPolicy` on a trajectory prefix. -/
@[simp, grind =]
lemma stationaryHistoryPolicy_apply (π : S → PMF A) (t : ℕ) (h : Fin (t + 1) → S) :
    stationaryHistoryPolicy π t h = π (h (Fin.last t)) := by rfl

/-- Embeds a deterministic stationary policy $d : S \to A$ as a history-dependent randomized
policy via point masses. -/
def detStationaryHistoryPolicy (d : S → A) :
    (t : ℕ) → (Fin (t + 1) → S) → PMF A :=
  fun t h ↦ PMF.pure (d (h (Fin.last t)))

/-- Definitional unfolding of `detStationaryHistoryPolicy`. -/
lemma detStationaryHistoryPolicy_def (d : S → A) :
    detStationaryHistoryPolicy d = fun t h ↦ PMF.pure (d (h (Fin.last t))) := by rfl

/-- Evaluation of `detStationaryHistoryPolicy` on a trajectory prefix. -/
@[simp, grind =]
lemma detStationaryHistoryPolicy_apply (d : S → A) (t : ℕ) (h : Fin (t + 1) → S) :
    detStationaryHistoryPolicy d t h = PMF.pure (d (h (Fin.last t))) := by rfl

/-- Relationship between `detStationaryHistoryPolicy` and `stationaryHistoryPolicy`. -/
lemma detStationaryHistoryPolicy_eq_stationary (d : S → A) :
    detStationaryHistoryPolicy d = stationaryHistoryPolicy (fun s ↦ PMF.pure (d s)) := by rfl

/-- One-step tail shift of a history-dependent policy after starting from initial state `x₀`:
prepends `x₀` to future trajectory prefixes. -/
def shiftHistoryPolicy (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x₀ : S) :
    (t : ℕ) → (Fin (t + 1) → S) → PMF A :=
  fun t h ↦ π (t + 1) (Fin.cons x₀ h)

/-- Definitional unfolding of `shiftHistoryPolicy`. -/
lemma shiftHistoryPolicy_def (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x₀ : S) :
    shiftHistoryPolicy π x₀ = fun t h ↦ π (t + 1) (Fin.cons x₀ h) := by rfl

/-- Evaluation of `shiftHistoryPolicy` on a trajectory prefix. -/
@[simp, grind =]
lemma shiftHistoryPolicy_apply (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x₀ : S) (t : ℕ)
    (h : Fin (t + 1) → S) :
    shiftHistoryPolicy π x₀ t h = π (t + 1) (Fin.cons x₀ h) := by rfl

/-- Shifting a stationary randomized policy preserves it identically. -/
@[simp]
lemma shiftHistoryPolicy_stationary (π : S → PMF A) (x₀ : S) :
    shiftHistoryPolicy (stationaryHistoryPolicy π) x₀ = stationaryHistoryPolicy π := by
  ext t h a
  simp only [shiftHistoryPolicy_apply, stationaryHistoryPolicy_apply, Fin.cons_last]

/-- Shifting a deterministic stationary policy preserves it identically. -/
@[simp]
lemma shiftHistoryPolicy_detStationary (d : S → A) (x₀ : S) :
    shiftHistoryPolicy (detStationaryHistoryPolicy d) x₀ = detStationaryHistoryPolicy d := by
  ext t h a
  simp only [shiftHistoryPolicy_apply, detStationaryHistoryPolicy_apply, Fin.cons_last]

end HistoryPolicies

section TrajectoryLaws

variable {S A : Type*} (P : S → A → PMF S)

/-- Distribution of the $(t + 1)$-step state trajectory prefix $(X_0, X_1, \ldots, X_t)$ starting
at $X_0 = x$ under transition kernel `P` and history-dependent policy `π`. -/
def historyPMF (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    (t : ℕ) → PMF (Fin (t + 1) → S)
  | 0 => PMF.pure (fun _ ↦ x)
  | t + 1 =>
    (historyPMF π x t).bind fun h ↦
      (π t h).bind fun a ↦
        (P (h (Fin.last t)) a).bind fun y ↦
          PMF.pure (Fin.snoc (α := fun _ ↦ S) h y)

/-- Base case `t = 0` for `historyPMF`. -/
@[simp]
lemma historyPMF_zero (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    historyPMF P π x 0 = PMF.pure (fun _ ↦ x) := by rfl

/-- Recursive step for `historyPMF`. -/
lemma historyPMF_succ (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) :
    historyPMF P π x (t + 1) =
      (historyPMF P π x t).bind fun h ↦
        (π t h).bind fun a ↦
          (P (h (Fin.last t)) a).bind fun y ↦
            PMF.pure (Fin.snoc (α := fun _ ↦ S) h y) := by rfl

private lemma snoc_const_eq_cons_const (x y : S) :
    Fin.snoc (α := fun _ ↦ S) (fun _ : Fin 1 ↦ x) y =
      Fin.cons (α := fun _ ↦ S) x (fun _ : Fin 1 ↦ y) := by
  ext i
  fin_cases i <;> rfl

private lemma snoc_cons_eq_cons_snoc {t : ℕ} (x : S) (h : Fin (t + 1) → S) (y : S) :
    Fin.snoc (α := fun _ ↦ S) (Fin.cons (α := fun _ ↦ S) x h) y =
      Fin.cons (α := fun _ ↦ S) x (Fin.snoc (α := fun _ ↦ S) h y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rfl
    · simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

private lemma cons_last_succ {t : ℕ} (x : S) (h : Fin (t + 1) → S) :
    Fin.cons (α := fun _ ↦ S) x h (Fin.last (t + 1)) = h (Fin.last t) := by
  rw [← Fin.succ_last]
  exact Fin.cons_succ (α := fun _ ↦ S) x h (Fin.last t)

/-- One-step forward Markov decomposition of `historyPMF`: sampling a $(t + 2)$-step prefix
from $x$ equals sampling the first action $a_0$ and next state $x_1$, sampling a $(t + 1)$-step
prefix from $x_1$ under `shiftHistoryPolicy π x`, and prepending $x$. -/
theorem historyPMF_succ_eq_cons (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) :
    historyPMF P π x (t + 1) =
      (π 0 (fun _ ↦ x)).bind fun a₀ ↦
        (P x a₀).bind fun x₁ ↦
          (historyPMF P (shiftHistoryPolicy π x) x₁ t).bind fun h ↦
            PMF.pure (Fin.cons (α := fun _ ↦ S) x h) := by
  induction t with
  | zero =>
    rw [historyPMF_succ, historyPMF_zero, PMF.pure_bind]
    simp_rw [historyPMF_zero, PMF.pure_bind, snoc_const_eq_cons_const]
  | succ t ih =>
    rw [historyPMF_succ, ih]
    simp_rw [PMF.bind_bind, PMF.pure_bind, cons_last_succ, snoc_cons_eq_cons_snoc]
    refine congr_arg (PMF.bind (π 0 (fun _ ↦ x))) (funext fun a₀ ↦ ?_)
    refine congr_arg (PMF.bind (P x a₀)) (funext fun x₁ ↦ ?_)
    rw [historyPMF_succ, PMF.bind_bind]
    simp_rw [PMF.bind_bind, PMF.pure_bind]
    rfl

end TrajectoryLaws

section ExpectedRewards

variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

private lemma sum_pmf_bind_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  have hterm : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pmf_pure_toReal_mul {α : Type*} [Fintype α] (x : α) (g : α → ℝ) :
    ∑ y : α, ((PMF.pure x) y).toReal * g y = g x := by
  classical
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Expected stage reward $\mathbb{E}_x^\pi[r(X_t, A_t)]$ at step $t \in \mathbb{N}$ starting
from $X_0 = x$ under policy $\pi$. -/
def stageExpectedReward (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) : ℝ :=
  ∑ h : Fin (t + 1) → S, (historyPMF P π x t h).toReal *
    ∑ a : A, (π t h a).toReal * r (h (Fin.last t)) a

/-- Definitional unfolding of `stageExpectedReward`. -/
lemma stageExpectedReward_def (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) :
    stageExpectedReward P r π x t =
      ∑ h : Fin (t + 1) → S, (historyPMF P π x t h).toReal *
        ∑ a : A, (π t h a).toReal * r (h (Fin.last t)) a := by rfl

/-- Step-$0$ expected stage reward starting from state $x$. -/
@[simp]
theorem stageExpectedReward_zero (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    stageExpectedReward P r π x 0 = ∑ a : A, (π 0 (fun _ ↦ x) a).toReal * r x a := by
  rw [stageExpectedReward_def, historyPMF_zero, sum_pmf_pure_toReal_mul]

/-- One-step Markov recursion for `stageExpectedReward` at step $t + 1$. -/
theorem stageExpectedReward_succ (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) :
    stageExpectedReward P r π x (t + 1) =
      ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
        ∑ x₁ : S, (P x a₀ x₁).toReal *
          stageExpectedReward P r (shiftHistoryPolicy π x) x₁ t := by
  rw [stageExpectedReward_def, historyPMF_succ_eq_cons]
  rw [sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun a₀ _ ↦ congr_arg _ ?_
  rw [sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ congr_arg _ ?_
  rw [sum_pmf_bind_toReal_mul, stageExpectedReward_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sum_pmf_pure_toReal_mul]
  simp only [shiftHistoryPolicy_apply, Fin.cons_last]

/-- Uniform bound on `|stageExpectedReward P r π x t|` over all policies, initial states, and
time steps. -/
lemma abs_stageExpectedReward_le (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ) :
    |stageExpectedReward P r π x t| ≤ ∑ s : S, ∑ a : A, |r s a| := by
  set B : ℝ := ∑ s : S, ∑ a : A, |r s a|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hinner : ∀ h : Fin (t + 1) → S,
      |∑ a : A, (π t h a).toReal * r (h (Fin.last t)) a| ≤ B := fun h ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : A, |(π t h a).toReal * r (h (Fin.last t)) a|
        = ∑ a : A, (π t h a).toReal * |r (h (Fin.last t)) a| :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ a : A, (π t h a).toReal * B :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun a' ↦ |r (h (Fin.last t)) a'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a) |>.trans
              (Finset.single_le_sum (f := fun s' ↦ ∑ a', |r s' a'|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ (h (Fin.last t)))))
            ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [stageExpectedReward_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ h : Fin (t + 1) → S,
        |(historyPMF P π x t h).toReal * ∑ a : A, (π t h a).toReal * r (h (Fin.last t)) a|
      = ∑ h : Fin (t + 1) → S,
          (historyPMF P π x t h).toReal * |∑ a : A, (π t h a).toReal * r (h (Fin.last t)) a| :=
        Finset.sum_congr rfl fun h _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ h : Fin (t + 1) → S, (historyPMF P π x t h).toReal * B :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hinner h) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Finite-horizon $\gamma$-discounted expected reward
$\sum_{t = 0}^{N - 1} \gamma^t\,\mathbb{E}_x^\pi[r(X_t, A_t)]$. -/
def finiteHorizonVal (γ : ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (N : ℕ) (x : S) : ℝ :=
  ∑ t ∈ Finset.range N, γ ^ t * stageExpectedReward P r π x t

/-- Definitional unfolding of `finiteHorizonVal`. -/
lemma finiteHorizonVal_def (γ : ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (N : ℕ) (x : S) :
    finiteHorizonVal P r γ π N x =
      ∑ t ∈ Finset.range N, γ ^ t * stageExpectedReward P r π x t := by rfl

/-- Zero-horizon value vanishes identically. -/
@[simp]
lemma finiteHorizonVal_zero (γ : ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    finiteHorizonVal P r γ π 0 x = 0 := by
  simp [finiteHorizonVal_def]

/-- One-step Bellman recursion for `finiteHorizonVal` at horizon $N + 1$. -/
theorem finiteHorizonVal_succ (γ : ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (N : ℕ)
    (x : S) :
    finiteHorizonVal P r γ π (N + 1) x =
      ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
        (r x a₀ + γ * ∑ x₁ : S, (P x a₀ x₁).toReal *
          finiteHorizonVal P r γ (shiftHistoryPolicy π x) N x₁) := by
  rw [finiteHorizonVal_def, Finset.sum_range_succ', pow_zero, one_mul, stageExpectedReward_zero]
  have hshift :
      ∑ t ∈ Finset.range N, γ ^ (t + 1) * stageExpectedReward P r π x (t + 1) =
        ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
          (γ * ∑ x₁ : S, (P x a₀ x₁).toReal *
            finiteHorizonVal P r γ (shiftHistoryPolicy π x) N x₁) := by
    simp_rw [stageExpectedReward_succ, pow_succ', mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [finiteHorizonVal_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hshift, add_comm]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Infinite-horizon $\gamma$-discounted expected trajectory reward
$\sum_{t = 0}^\infty \gamma^t\,\mathbb{E}_x^\pi[r(X_t, A_t)]$. -/
def discountedTotalReward (γ : ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * stageExpectedReward P r π x t

/-- Definitional unfolding of `discountedTotalReward`. -/
lemma discountedTotalReward_def (γ : ℝ) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    discountedTotalReward P r γ π x = ∑' t : ℕ, γ ^ t * stageExpectedReward P r π x t := by rfl

/-- Undiscounted expected total trajectory reward
$\sum_{t = 0}^\infty \mathbb{E}_x^\pi[r(X_t, A_t)]$. -/
def totalReward (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) : ℝ :=
  ∑' t : ℕ, stageExpectedReward P r π x t

/-- Definitional unfolding of `totalReward`. -/
lemma totalReward_def (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    totalReward P r π x = ∑' t : ℕ, stageExpectedReward P r π x t := by rfl

/-- Evaluating `discountedTotalReward` at discount $\gamma = 1$ recovers `totalReward`. -/
@[simp]
lemma discountedTotalReward_one (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    discountedTotalReward P r 1 π x = totalReward P r π x := by
  simp [discountedTotalReward_def, totalReward_def]

end ExpectedRewards

/-! ### Discounted Trajectory Values and History-Dependent Optimality -/

section DiscountedHistoryOptimality

variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- For $\gamma \in [0, 1)$, the discounted stage-reward series is summable for every
history-dependent policy and initial state. -/
theorem summable_discountedStageReward {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    Summable fun t : ℕ ↦ γ ^ t * stageExpectedReward P r π x t := by
  set B : ℝ := ∑ s : S, ∑ a : A, |r s a|
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ B * γ ^ t)
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left B) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ₀, mul_comm B]
  exact mul_le_mul_of_nonneg_left (abs_stageExpectedReward_le P r π x t) (pow_nonneg hγ₀ t)

/-- Finite-horizon discounted partial sums converge to `discountedTotalReward` as $N \to \infty$
whenever $\gamma \in [0, 1)$. -/
lemma tendsto_finiteHorizonVal_discountedTotalReward {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    Filter.Tendsto (fun N ↦ finiteHorizonVal P r γ π N x) Filter.atTop
      (𝓝 (discountedTotalReward P r γ π x)) :=
  (summable_discountedStageReward P r hγ₀ hγ₁ π x).hasSum.tendsto_sum_nat

/-- One-step Bellman decomposition of `discountedTotalReward` for $\gamma \in [0, 1)$. -/
theorem discountedTotalReward_eq_one_step {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    discountedTotalReward P r γ π x =
      ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
        (r x a₀ + γ * ∑ x₁ : S, (P x a₀ x₁).toReal *
          discountedTotalReward P r γ (shiftHistoryPolicy π x) x₁) := by
  have hL := tendsto_finiteHorizonVal_discountedTotalReward P r hγ₀ hγ₁ π x
  have hL' : Filter.Tendsto (fun N ↦ finiteHorizonVal P r γ π (N + 1) x) Filter.atTop
      (𝓝 (discountedTotalReward P r γ π x)) :=
    hL.comp (Filter.tendsto_add_atTop_nat 1)
  have hR : Filter.Tendsto (fun N ↦
      ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
        (r x a₀ + γ * ∑ x₁ : S, (P x a₀ x₁).toReal *
          finiteHorizonVal P r γ (shiftHistoryPolicy π x) N x₁)) Filter.atTop
      (𝓝 (∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
        (r x a₀ + γ * ∑ x₁ : S, (P x a₀ x₁).toReal *
          discountedTotalReward P r γ (shiftHistoryPolicy π x) x₁))) := by
    refine tendsto_finsetSum _ fun a₀ _ ↦ tendsto_const_nhds.mul ?_
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    refine tendsto_finsetSum _ fun x₁ _ ↦ tendsto_const_nhds.mul ?_
    exact tendsto_finiteHorizonVal_discountedTotalReward P r hγ₀ hγ₁ (shiftHistoryPolicy π x) x₁
  simp_rw [finiteHorizonVal_succ] at hL'
  exact tendsto_nhds_unique hL' hR

/-- On a stationary randomized policy $\pi_s : S \to \Delta(A)$, `discountedTotalReward` equals the
Banach fixed point `randPolicyValue`. -/
theorem discountedTotalReward_stationary {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    discountedTotalReward P r γ (stationaryHistoryPolicy π) = randPolicyValue P r hγ₀ hγ₁ π := by
  refine randPolicyValue_unique P r hγ₀ hγ₁ π ?_
  ext x
  rw [randPolicyBellmanOp_apply, discountedTotalReward_eq_one_step P r hγ₀ hγ₁]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  simp only [stationaryHistoryPolicy_apply, shiftHistoryPolicy_stationary, bellmanActionVal_def]

/-- On a deterministic stationary policy $d : S \to A$, `discountedTotalReward` equals the Banach
fixed point `policyValue`. -/
theorem discountedTotalReward_detStationary {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    discountedTotalReward P r γ (detStationaryHistoryPolicy d) = policyValue P r hγ₀ hγ₁ d := by
  rw [detStationaryHistoryPolicy_eq_stationary, discountedTotalReward_stationary,
    randPolicyValue_pure]

/-- Finite-horizon discounted return of any history-dependent randomized policy is bounded above by
the $N$-step value iteration `(optBellmanOp P r γ)^[N] 0 x`. -/
theorem finiteHorizonVal_le_iterate_optBellmanOp [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (N : ℕ) (x : S) :
    finiteHorizonVal P r γ π N x ≤ (optBellmanOp P r γ)^[N] 0 x := by
  induction N generalizing π x with
  | zero => simp [finiteHorizonVal_zero]
  | succ N ih =>
    rw [finiteHorizonVal_succ, Function.iterate_succ_apply']
    calc
      ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
          (r x a₀ + γ * ∑ x₁ : S, (P x a₀ x₁).toReal *
            finiteHorizonVal P r γ (shiftHistoryPolicy π x) N x₁)
        ≤ ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
            (r x a₀ + γ * ∑ x₁ : S, (P x a₀ x₁).toReal * (optBellmanOp P r γ)^[N] 0 x₁) := by
          refine Finset.sum_le_sum fun a₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ₀) _
          exact Finset.sum_le_sum fun x₁ _ ↦
            mul_le_mul_of_nonneg_left (ih (shiftHistoryPolicy π x) x₁) ENNReal.toReal_nonneg
      _ = ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
            bellmanActionVal P r γ ((optBellmanOp P r γ)^[N] 0) x a₀ := by
          simp_rw [bellmanActionVal_def]
      _ ≤ ∑ a₀ : A, (π 0 (fun _ ↦ x) a₀).toReal *
            optBellmanOp P r γ ((optBellmanOp P r γ)^[N] 0) x :=
          Finset.sum_le_sum fun a₀ _ ↦ mul_le_mul_of_nonneg_left
            (bellmanActionVal_le_optBellmanOp P r γ _ x a₀) ENNReal.toReal_nonneg
      _ = optBellmanOp P r γ ((optBellmanOp P r γ)^[N] 0) x := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Every history-dependent randomized policy has discounted trajectory value bounded above by
`optValue`. -/
theorem discountedTotalReward_le_optValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) :
    discountedTotalReward P r γ π x ≤ optValue P r hγ₀ hγ₁ x := by
  have hlimL := tendsto_finiteHorizonVal_discountedTotalReward P r hγ₀ hγ₁ π x
  have hlimR : Filter.Tendsto (fun N ↦ (optBellmanOp P r γ)^[N] 0 x) Filter.atTop
      (𝓝 (optValue P r hγ₀ hγ₁ x)) := by
    rw [optValue_def]
    exact (continuous_apply x).tendsto _ |>.comp
      ((contractingWith_optBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint 0)
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.Eventually.of_forall fun N ↦ finiteHorizonVal_le_iterate_optBellmanOp P r hγ₀ π N x)

end DiscountedHistoryOptimality

/-! ### Blackwell's Stationary Deterministic Optimality for Finite Total-Reward MDPs -/

section BlackwellTotalReward

variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Radial $\gamma \uparrow 1^-$ convergence of `discountedTotalReward` to `totalReward` whenever
stage expected rewards are summable. -/
theorem tendsto_discountedTotalReward_one {π : (t : ℕ) → (Fin (t + 1) → S) → PMF A} {x : S}
    (hsumm : Summable fun t : ℕ ↦ stageExpectedReward P r π x t) :
    Filter.Tendsto (fun γ : ℝ ↦ discountedTotalReward P r γ π x) (𝓝[Set.Icc 0 1] 1)
      (𝓝 (totalReward P r π x)) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun t : ℕ ↦ ‖stageExpectedReward P r π x t‖) hsumm.norm ?_ ?_
  · intro t
    have hcont : Continuous (fun γ : ℝ ↦ γ ^ t * stageExpectedReward P r π x t) :=
      (continuous_pow t).mul continuous_const
    simpa only [one_pow, one_mul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun γ hγ t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ.1]
    have hpow : γ ^ t ≤ 1 := pow_le_one₀ hγ.1 hγ.2
    simpa only [one_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hpow (abs_nonneg (stageExpectedReward P r π x t))

/-- **Blackwell Stationary Deterministic Optimality for Finite-State Total-Reward MDPs**:
if $S$ and $A$ are finite ($A$ nonempty) and every history-dependent randomized policy has summable
stage expected rewards from every initial state, then there exists a deterministic stationary policy
$d^* : S \to A$ simultaneously maximizing `totalReward` over all initial states $x \in S$ and all
history-dependent randomized policies $\pi$. -/
theorem exists_detStationary_optimal_totalReward [Nonempty A]
    (hsumm : ∀ (x : S) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A),
      Summable fun t : ℕ ↦ stageExpectedReward P r π x t) :
    ∃ d : S → A, ∀ (x : S) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A),
      totalReward P r π x ≤ totalReward P r (detStationaryHistoryPolicy d) x := by
  let γ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hγ₀ : ∀ k : ℕ, 0 ≤ γ k := fun k ↦ by
    dsimp [γ]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hk (by positivity)
    linarith
  have hγ₁ : ∀ k : ℕ, γ k < 1 := fun k ↦ by
    dsimp [γ]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  let dSeq : ℕ → (S → A) := fun k ↦
    (exists_policyValue_eq_optValue P r (hγ₀ k) (hγ₁ k)).choose
  have hdSeq : ∀ k : ℕ, policyValue P r (hγ₀ k) (hγ₁ k) (dSeq k) =
      optValue P r (hγ₀ k) (hγ₁ k) := fun k ↦
    (exists_policyValue_eq_optValue P r (hγ₀ k) (hγ₁ k)).choose_spec
  obtain ⟨d, hd_inf⟩ := Finite.exists_infinite_fiber dSeq
  refine ⟨d, fun x π ↦ ?_⟩
  have hfreq : ∃ᶠ k in Filter.atTop, dSeq k = d :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hd_inf)
  have hγ_tend : Filter.Tendsto γ Filter.atTop (𝓝[Set.Icc 0 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ⟨hγ₀ k, (hγ₁ k).le⟩⟩
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hlimL : Filter.Tendsto (fun k : ℕ ↦ discountedTotalReward P r (γ k) π x)
      Filter.atTop (𝓝 (totalReward P r π x)) :=
    (tendsto_discountedTotalReward_one P r (hsumm x π)).comp hγ_tend
  have hlimR : Filter.Tendsto
      (fun k : ℕ ↦ discountedTotalReward P r (γ k) (detStationaryHistoryPolicy d) x)
      Filter.atTop (𝓝 (totalReward P r (detStationaryHistoryPolicy d) x)) :=
    (tendsto_discountedTotalReward_one P r
      (hsumm x (detStationaryHistoryPolicy d))).comp hγ_tend
  have hineq : ∃ᶠ k in Filter.atTop,
      discountedTotalReward P r (γ k) π x ≤
        discountedTotalReward P r (γ k) (detStationaryHistoryPolicy d) x := by
    refine hfreq.mono fun k hk ↦ ?_
    have hle := discountedTotalReward_le_optValue P r (hγ₀ k) (hγ₁ k) π x
    have heq : optValue P r (hγ₀ k) (hγ₁ k) x =
        discountedTotalReward P r (γ k) (detStationaryHistoryPolicy d) x := by
      rw [← hk, ← hdSeq k, ← discountedTotalReward_detStationary]
    exact hle.trans_eq heq
  by_contra hlt
  push Not at hlt
  set mid : ℝ := (totalReward P r (detStationaryHistoryPolicy d) x + totalReward P r π x) / 2
  have hmid₁ : totalReward P r (detStationaryHistoryPolicy d) x < mid := by dsimp [mid]; linarith
  have hmid₂ : mid < totalReward P r π x := by dsimp [mid]; linarith
  have hev₁ := hlimR.eventually (gt_mem_nhds hmid₁)
  have hev₂ := hlimL.eventually (lt_mem_nhds hmid₂)
  obtain ⟨k, hle, hlt₁, hlt₂⟩ := (hineq.and_eventually (hev₁.and hev₂)).exists
  linarith

/-- Positive witness on `Fin 2`: a two-state, two-action absorbing MDP satisfying uniform stage
summability and admitting a deterministic stationary optimal policy maximizing `totalReward`
strictly over an alternating non-optimal policy. -/
theorem exists_detStationary_optimal_totalReward_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ),
      (∀ (x : Fin 2) (π : (t : ℕ) → (Fin (t + 1) → Fin 2) → PMF (Fin 2)),
        Summable fun t : ℕ ↦ stageExpectedReward P r π x t) ∧
      ∃ d : Fin 2 → Fin 2, ∀ (x : Fin 2) (π : (t : ℕ) → (Fin (t + 1) → Fin 2) → PMF (Fin 2)),
        totalReward P r π x ≤ totalReward P r (detStationaryHistoryPolicy d) x ∧
        totalReward P r (detStationaryHistoryPolicy (fun _ ↦ 0)) 0 <
          totalReward P r (detStationaryHistoryPolicy d) 0 := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 1
  let r : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 ∧ a = 1 then 1 else 0
  have hzero : ∀ (x : Fin 2) (π : (t : ℕ) → (Fin (t + 1) → Fin 2) → PMF (Fin 2)) (t : ℕ),
      stageExpectedReward P r π x (t + 1) = 0 := by
    intro x π t
    rw [stageExpectedReward_succ]
    refine Finset.sum_eq_zero fun a₀ _ ↦ mul_eq_zero_of_right _ ?_
    have h1 : ∀ y : Fin 2, y ≠ 1 → (P x a₀ y).toReal = 0 := fun y hy ↦ by
      simp [P, PMF.pure_apply, hy]
    rw [Finset.sum_eq_single 1 (fun y _ hy ↦ mul_eq_zero_of_left (h1 y hy) _)
      (fun hy ↦ absurd (Finset.mem_univ 1) hy)]
    suffices ∀ (π' : (k : ℕ) → (Fin (k + 1) → Fin 2) → PMF (Fin 2)) (k : ℕ),
        stageExpectedReward P r π' 1 k = 0 by
      rw [this, mul_zero]
    intro π' k
    induction k generalizing π' with
    | zero =>
      rw [stageExpectedReward_zero]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [r]
    | succ k ih =>
      rw [stageExpectedReward_succ]
      refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z = 1
      · subst hz; rw [ih, mul_zero]
      · simp [P, PMF.pure_apply, hz]
  have hsumm : ∀ (x : Fin 2) (π : (t : ℕ) → (Fin (t + 1) → Fin 2) → PMF (Fin 2)),
      Summable fun t : ℕ ↦ stageExpectedReward P r π x t := fun x π ↦
    summable_of_ne_finset_zero (s := {0}) fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.mp ht)
      exact hzero x π k
  obtain ⟨d, hd⟩ := exists_detStationary_optimal_totalReward P r hsumm
  have hval : ∀ (x : Fin 2) (π : (t : ℕ) → (Fin (t + 1) → Fin 2) → PMF (Fin 2)),
      totalReward P r π x = stageExpectedReward P r π x 0 := fun x π ↦ by
    rw [totalReward_def, tsum_eq_single 0]
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hzero x π k
  have hd1 : totalReward P r (detStationaryHistoryPolicy (fun _ ↦ 1)) 0 = 1 := by
    rw [hval, stageExpectedReward_zero]
    simp [r, PMF.pure_apply]
  have hd0 : totalReward P r (detStationaryHistoryPolicy (fun _ ↦ 0)) 0 = 0 := by
    rw [hval, stageExpectedReward_zero]
    simp [r]
  refine ⟨P, r, hsumm, d, fun x π ↦ ⟨hd x π, ?_⟩⟩
  calc
    totalReward P r (detStationaryHistoryPolicy (fun _ ↦ 0)) 0 = 0 := hd0
    _ < 1 := by norm_num
    _ = totalReward P r (detStationaryHistoryPolicy (fun _ ↦ 1)) 0 := hd1.symm
    _ ≤ totalReward P r (detStationaryHistoryPolicy d) 0 :=
      hd 0 (detStationaryHistoryPolicy (fun _ ↦ 1))

/-- Sharpness witness on `Fin 1`: dropping the stage-reward summability hypothesis allows the
total-reward series to diverge even on a one-state, one-action MDP. -/
theorem exists_not_summable_totalReward_fin_one :
    ∃ (P : Fin 1 → Fin 1 → PMF (Fin 1)) (r : Fin 1 → Fin 1 → ℝ)
      (π : (t : ℕ) → (Fin (t + 1) → Fin 1) → PMF (Fin 1)),
      ¬ Summable fun t : ℕ ↦ stageExpectedReward P r π 0 t := by
  refine ⟨fun _ _ ↦ PMF.pure 0, fun _ _ ↦ 1, detStationaryHistoryPolicy (fun _ ↦ 0), ?_⟩
  have hconst : ∀ t : ℕ, stageExpectedReward (fun _ _ : Fin 1 ↦ PMF.pure (0 : Fin 1))
      (fun _ _ : Fin 1 ↦ (1 : ℝ)) (detStationaryHistoryPolicy (fun _ ↦ (0 : Fin 1))) 0 t = 1 := by
    intro t
    induction t with
    | zero => simp [PMF.pure_apply]
    | succ t ih =>
      rw [stageExpectedReward_succ, shiftHistoryPolicy_detStationary]
      simp [PMF.pure_apply, ih]
  simp_rw [hconst]
  intro h
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h.tendsto_atTop_zero)

end BlackwellTotalReward

end Papers.arxiv_2110_09917

end
end
