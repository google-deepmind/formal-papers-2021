module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Fu, Lei Xing, Stephen Boyd, "Operator
   Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics", arXiv:2105.01286
   (v1), https://arxiv.org/abs/2105.01286. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01286.ProblemFormulation
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Model Predictive Control for Adaptive Radiation Therapy

This module formalizes Section 5 (``) of Fu, Xing, and Boyd (arXiv:2105.01286v2)
under standard Lean axioms, covering the soft health-bound violation penalty, the receding-horizon
model predictive control (MPC) lookahead subproblem and its exact reduction to the optimal control
problem on the remaining treatment horizon, unconditional feasibility under adverse health changes,
convexity and lossless relaxation, closed-loop MPC execution, and stochastic health observations.

## Main declarations

* `Papers.arxiv_2105_01286.violationPenalty` and
  `Papers.arxiv_2105_01286.mpcAugmentedHealthPenalty`: soft health violation penalty $c_\tau$
  and augmented session health penalty $\psi_\tau + \eta c_\tau$.
* `Papers.arxiv_2105_01286.mpcSuffixIdx`, `Papers.arxiv_2105_01286.mpcObjective`,
  `Papers.arxiv_2105_01286.IsMpcFeasible`, and `Papers.arxiv_2105_01286.IsMpcSolution`:
  receding-horizon MPC lookahead subproblem from session $t_0$ through session $T$.
* `Papers.arxiv_2105_01286.unconstrainedHealthBounds`,
  `Papers.arxiv_2105_01286.isMpcFeasible_iff_isOptimalControlFeasible`,
  `Papers.arxiv_2105_01286.mpcObjective_eq_totalObjective`, and
  `Papers.arxiv_2105_01286.isMpcSolution_iff_isOptimalControlSolution`: exact reduction to the
  optimal control formulation on the remaining horizon.
* `Papers.arxiv_2105_01286.zero_isMpcFeasible`,
  `Papers.arxiv_2105_01286.exists_hardConstrained_infeasible_mpc_feasible`,
  `Papers.arxiv_2105_01286.convex_epigraph_mpcObjective`,
  `Papers.arxiv_2105_01286.convex_setOf_isMpcFeasible_zero_beta`, and
  `Papers.arxiv_2105_01286.isMpcSolution_iff_isRelaxedSolution`: unconditional feasibility,
  convexity, and lossless relaxation of the MPC subproblem.
* `Papers.arxiv_2105_01286.IsClosedLoopMpcExecution`,
  `Papers.arxiv_2105_01286.mpcPerturbedHealthStep`,
  `Papers.arxiv_2105_01286.IsPerturbedHealthTrajectory`, and
  `Papers.arxiv_2105_01286.exists_nondegenerate_closedLoopMpcExecution`: closed-loop receding
  horizon execution, clamped stochastic health observations, and an adaptive closed-loop witness.

## Source correspondence

* Section 5.1 (``), soft penalty $c_\tau$ and Problem (11)
  (``): `violationPenalty`, `mpcObjective`, `IsMpcFeasible`,
  `IsMpcSolution`, `zero_isMpcFeasible`, `exists_hardConstrained_infeasible_mpc_feasible`,
  `convex_epigraph_mpcObjective`, `convex_setOf_isMpcFeasible_zero_beta`,
  `isMpcSolution_iff_isRelaxedSolution`, `IsClosedLoopMpcExecution`.
* Section 5.2 (``) and Section 6 (``):
  `unconstrainedHealthBounds`, `isMpcSolution_iff_isOptimalControlSolution`, `mpcWarmStartDose`,
  `mpcPerturbedHealthStep`, `IsPerturbedHealthTrajectory`,
  `exists_nondegenerate_closedLoopMpcExecution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_01286

open Finset

/-! ### Section 5.1: Soft Health Violation Penalty Function -/

section ViolationPenalty

variable {T K : ℕ}

/-- Soft health-bound violation penalty
$c_\tau(h_\tau) = \sum_{i \in \mathcal{T}} (h_{\tau,i} - H_{\tau,i})_+ +
\sum_{i \notin \mathcal{T}} (H_{\tau,i} - h_{\tau,i})_+$. -/
def violationPenalty (targets : Set (Fin K)) (H h : Fin K → ℝ) : ℝ := by
  classical
  exact ∑ i : Fin K, if i ∈ targets then posPart (h i - H i) else posPart (H i - h i)

/-- Definitional unfolding of `violationPenalty`. -/
theorem violationPenalty_def (targets : Set (Fin K)) (H h : Fin K → ℝ) :
    violationPenalty targets H h = by
      classical
      exact ∑ i : Fin K, if i ∈ targets then posPart (h i - H i) else posPart (H i - h i) := by
  rfl

@[simp, grind =]
theorem violationPenalty_apply (targets : Set (Fin K)) (H h : Fin K → ℝ) :
    violationPenalty targets H h = by
      classical
      exact ∑ i : Fin K, if i ∈ targets then posPart (h i - H i) else posPart (H i - h i) := by
  rfl

/-- Target-and-OAR split-sum formula
$c_\tau(h_\tau) = \sum_{i \in \mathcal{T}} (h_{\tau,i} - H_{\tau,i})_+ +
\sum_{i \notin \mathcal{T}} (H_{\tau,i} - h_{\tau,i})_+$. -/
theorem violationPenalty_eq_filter_sum (targets : Set (Fin K)) (H h : Fin K → ℝ) :
    violationPenalty targets H h =
      by
        classical
        exact (∑ i ∈ univ.filter (· ∈ targets), posPart (h i - H i)) +
          ∑ i ∈ univ.filter (· ∉ targets), posPart (H i - h i) := by
  classical
  rw [violationPenalty_apply, sum_ite]

/-- Representation of `violationPenalty` as a special case of `hingeHealthPenalty` with unit
indicator weights and goal vector $H$. -/
theorem violationPenalty_eq_hingeHealthPenalty (targets : Set (Fin K)) (H h : Fin K → ℝ) :
    violationPenalty targets H h =
      by
        classical
        exact hingeHealthPenalty (fun i ↦ if i ∈ targets then 1 else 0)
          (fun i ↦ if i ∈ targets then 0 else 1) H h := by
  classical
  rw [violationPenalty_apply, hingeHealthPenalty_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · simp
  · simp only [zero_mul, one_mul, zero_add, posPart_apply, negPart_eq_max_neg, neg_sub]

/-- Nonnegativity of the soft health-bound violation penalty $c_\tau(h_\tau) \ge 0$. -/
theorem violationPenalty_nonneg (targets : Set (Fin K)) (H h : Fin K → ℝ) :
    0 ≤ violationPenalty targets H h := by
  classical
  rw [violationPenalty_eq_hingeHealthPenalty]
  exact hingeHealthPenalty_nonneg (fun i ↦ by split_ifs <;> norm_num)
    (fun i ↦ by split_ifs <;> norm_num) H h

/-- Evaluating `violationPenalty` at the threshold vector $H$ yields zero. -/
@[grind =]
theorem violationPenalty_self (targets : Set (Fin K)) (H : Fin K → ℝ) :
    violationPenalty targets H H = 0 := by
  classical
  rw [violationPenalty_eq_hingeHealthPenalty, hingeHealthPenalty_self]

/-- The soft health-bound violation penalty vanishes at $h$ if and only if $h_i \le H_i$ for all
targets $i \in \mathcal{T}$ and $H_i \le h_i$ for all organs-at-risk $i \notin \mathcal{T}$. -/
theorem violationPenalty_eq_zero_iff (targets : Set (Fin K)) (H h : Fin K → ℝ) :
    violationPenalty targets H h = 0 ↔
      (∀ i ∈ targets, h i ≤ H i) ∧ (∀ i ∉ targets, H i ≤ h i) := by
  classical
  rw [violationPenalty_apply]
  have hnn : ∀ i ∈ (univ : Finset (Fin K)),
      0 ≤ (if i ∈ targets then posPart (h i - H i) else posPart (H i - h i)) := by
    intro i _; split_ifs <;> exact posPart_nonneg _
  rw [sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun hz ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hT, hO⟩ i _ ↦ ?_⟩
  · have h0 := hz i (mem_univ i)
    simpa [hi, posPart_apply, max_eq_right_iff, sub_nonpos] using h0
  · have h0 := hz i (mem_univ i)
    simpa [hi, posPart_apply, max_eq_right_iff, sub_nonpos] using h0
  · split_ifs with hi
    · exact posPart_of_nonpos (sub_nonpos.mpr (hT i hi))
    · exact posPart_of_nonpos (sub_nonpos.mpr (hO i hi))

/-- Across a horizon of $T$ sessions, every session's soft violation penalty vanishes if and only
if the trajectory $h$ satisfies `IsHealthBounded`. -/
theorem violationPenalty_horizon_eq_zero_iff (targets : Set (Fin K)) (H h : Fin T → Fin K → ℝ) :
    (∀ t : Fin T, violationPenalty targets (H t) (h t) = 0) ↔
      IsHealthBounded targets (fun t i ↦ (H t i : EReal)) h := by
  rw [isHealthBounded_coe_iff]; simp only [violationPenalty_eq_zero_iff, forall_and]

/-- Convexity of the soft health-bound violation penalty $c_\tau : \mathbb{R}^K \to \mathbb{R}$. -/
theorem convexOn_violationPenalty (targets : Set (Fin K)) (H : Fin K → ℝ) :
    ConvexOn ℝ Set.univ (violationPenalty targets H) := by
  classical
  have hEq : violationPenalty targets H = hingeHealthPenalty (fun i ↦ if i ∈ targets then 1 else 0)
      (fun i ↦ if i ∈ targets then 0 else 1) H :=
    funext (violationPenalty_eq_hingeHealthPenalty targets H)
  rw [hEq]
  exact convexOn_hingeHealthPenalty (fun i ↦ by split_ifs <;> norm_num)
    (fun i ↦ by split_ifs <;> norm_num) H

/-- Weak coordinatewise health monotonicity of `violationPenalty`. -/
theorem isCoordHealthMonotone_violationPenalty (targets : Set (Fin K)) (H : Fin K → ℝ) :
    IsCoordHealthMonotone targets (fun h ↦ (violationPenalty targets H h : EReal)) := by
  classical
  have hEq : (fun h ↦ (violationPenalty targets H h : EReal)) =
      fun h ↦ (hingeHealthPenalty (fun i ↦ if i ∈ targets then 1 else 0)
        (fun i ↦ if i ∈ targets then 0 else 1) H h : EReal) := by
    ext h; rw [violationPenalty_eq_hingeHealthPenalty]
  rw [hEq]
  exact isCoordHealthMonotone_hingeHealthPenalty H (fun i ↦ by split_ifs <;> norm_num)
    (fun i ↦ by split_ifs <;> norm_num) (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])

/-- For $K > 0$, `violationPenalty` vanishes on the feasible orthant and is therefore never
strictly coordinatewise health monotone. -/
theorem not_isStrictCoordHealthMonotone_violationPenalty [NeZero K]
    (targets : Set (Fin K)) (H : Fin K → ℝ) :
    ¬ IsStrictCoordHealthMonotone targets (fun h ↦ (violationPenalty targets H h : EReal)) := by
  classical
  have hEq : (fun h ↦ (violationPenalty targets H h : EReal)) =
      fun h ↦ (hingeHealthPenalty (fun i ↦ if i ∈ targets then 1 else 0)
        (fun i ↦ if i ∈ targets then 0 else 1) H h : EReal) := by
    ext h; rw [violationPenalty_eq_hingeHealthPenalty]
  rw [hEq]
  exact not_isStrictCoordHealthMonotone_hingeHealthPenalty H
    (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])

/-- Augmented session health penalty $\tilde{\psi}_\tau(h_\tau) = \psi_\tau(h_\tau) +
\eta c_\tau(h_\tau)$ combining the base health penalty with the weighted soft violation penalty. -/
def mpcAugmentedHealthPenalty (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) (η : ℝ)
    (H h : Fin K → ℝ) : EReal :=
  ψ h + ((η * violationPenalty targets H h : ℝ) : EReal)

/-- Definitional unfolding of `mpcAugmentedHealthPenalty`. -/
theorem mpcAugmentedHealthPenalty_def (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) (η : ℝ)
    (H h : Fin K → ℝ) : mpcAugmentedHealthPenalty targets ψ η H h =
      ψ h + ((η * violationPenalty targets H h : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem mpcAugmentedHealthPenalty_apply (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) (η : ℝ)
    (H h : Fin K → ℝ) : mpcAugmentedHealthPenalty targets ψ η H h =
      ψ h + ((η * violationPenalty targets H h : ℝ) : EReal) := by rfl

/-- If $\psi$ never takes $-\infty$, then `mpcAugmentedHealthPenalty` never takes $-\infty$. -/
theorem mpcAugmentedHealthPenalty_ne_bot {targets : Set (Fin K)} {ψ : (Fin K → ℝ) → EReal}
    (hbot : ∀ x, ψ x ≠ ⊥) (η : ℝ) (H h : Fin K → ℝ) :
    mpcAugmentedHealthPenalty targets ψ η H h ≠ ⊥ := by
  rw [mpcAugmentedHealthPenalty_apply]
  exact EReal.add_ne_bot_iff.mpr ⟨hbot h, EReal.coe_ne_bot _⟩

/-- Finiteness characterization of `mpcAugmentedHealthPenalty`. -/
theorem mpcAugmentedHealthPenalty_ne_top_iff (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal)
    (η : ℝ) (H h : Fin K → ℝ) :
    mpcAugmentedHealthPenalty targets ψ η H h ≠ ⊤ ↔ ψ h ≠ ⊤ := by
  rw [mpcAugmentedHealthPenalty_apply]
  refine ⟨fun hne htop ↦ hne (by rw [htop, EReal.top_add_coe]), fun hne htop ↦ ?_⟩
  induction hEq : ψ h using EReal.rec with
  | bot => simp [hEq] at htop
  | coe r => rw [hEq, ← EReal.coe_add] at htop; exact EReal.coe_ne_top _ htop
  | top => exact hne hEq

/-- For $\eta \ge 0$, adding $\eta c_\tau$ preserves weak coordinatewise health monotonicity. -/
theorem isCoordHealthMonotone_mpcAugmentedHealthPenalty {targets : Set (Fin K)}
    {ψ : (Fin K → ℝ) → EReal} {η : ℝ} (hη : 0 ≤ η) (H : Fin K → ℝ)
    (hψ : IsCoordHealthMonotone targets ψ) :
    IsCoordHealthMonotone targets (mpcAugmentedHealthPenalty targets ψ η H) :=
  hψ.add (isCoordHealthMonotone_smul_coe hη (isCoordHealthMonotone_violationPenalty targets H))

/-- For $\eta \ge 0$, adding $\eta c_\tau$ preserves strict coordinatewise health monotonicity. -/
theorem isStrictCoordHealthMonotone_mpcAugmentedHealthPenalty {targets : Set (Fin K)}
    {ψ : (Fin K → ℝ) → EReal} {η : ℝ} (hη : 0 ≤ η) (H : Fin K → ℝ)
    (hψ : IsStrictCoordHealthMonotone targets ψ) :
    IsStrictCoordHealthMonotone targets (mpcAugmentedHealthPenalty targets ψ η H) :=
  hψ.add_coe_isCoordHealthMonotone
    (isCoordHealthMonotone_smul_coe hη (isCoordHealthMonotone_violationPenalty targets H))

/-- For $\eta \ge 0$, if $\psi$ never takes $-\infty$ and has convex epigraph, then
`mpcAugmentedHealthPenalty` has convex epigraph. -/
theorem convex_epigraph_mpcAugmentedHealthPenalty {targets : Set (Fin K)}
    {ψ : (Fin K → ℝ) → EReal} {η : ℝ} (hη : 0 ≤ η) (H : Fin K → ℝ) (hbot : ∀ x, ψ x ≠ ⊥)
    (hψ : Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ
      {p : (Fin K → ℝ) × ℝ | mpcAugmentedHealthPenalty targets ψ η H p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mpcAugmentedHealthPenalty_apply] at hp₁ hp₂ ⊢
  have htop₁ : ψ p₁.1 ≠ ⊤ := (mpcAugmentedHealthPenalty_ne_top_iff targets ψ η H p₁.1).mp
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁)
  have htop₂ : ψ p₂.1 ≠ ⊤ := (mpcAugmentedHealthPenalty_ne_top_iff targets ψ η H p₂.1).mp
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂)
  have hψ_c := TauCeti.le_coe_of_convex_epigraph hψ htop₁ htop₂ ha hb hab
  have hc_c := (convexOn_violationPenalty targets H).2 trivial trivial ha hb hab
    (x := p₁.1) (y := p₂.1)
  simp only [smul_eq_mul] at hc_c
  have hsum : ψ (a • p₁.1 + b • p₂.1) +
      ((η * violationPenalty targets H (a • p₁.1 + b • p₂.1) : ℝ) : EReal) ≤
      (((a * (ψ p₁.1).toReal + b * (ψ p₂.1).toReal) +
        η * (a * violationPenalty targets H p₁.1 +
          b * violationPenalty targets H p₂.1) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hψ_c (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hc_c hη))
  have h1 : (ψ p₁.1).toReal + η * violationPenalty targets H p₁.1 ≤ p₁.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal htop₁ (hbot _)]; exact hp₁
  have h2 : (ψ p₂.1).toReal + η * violationPenalty targets H p₂.1 ≤ p₂.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal htop₂ (hbot _)]; exact hp₂
  exact hsum.trans (EReal.coe_le_coe_iff.mpr (by
    have := mul_le_mul_of_nonneg_left h1 ha; have := mul_le_mul_of_nonneg_left h2 hb; linarith))

end ViolationPenalty

/-! ### Section 5.1: Lookahead MPC Subproblem (11), Reduction, Convexity, and Relaxation -/

section MpcSubproblem

variable {T S K n : ℕ}

/-- Lookahead session-index embedding mapping step $k \in \{0, \ldots, T - t_0 - 1\}$ at current
session $t_0$ to the global session $t_0 + k \in \{t_0, \ldots, T - 1\}$. -/
def mpcSuffixIdx (t₀ : Fin T) (k : Fin (T - t₀.val)) : Fin T := ⟨t₀.val + k.val, by omega⟩

/-- Definitional unfolding of `mpcSuffixIdx`. -/
theorem mpcSuffixIdx_def (t₀ : Fin T) (k : Fin (T - t₀.val)) :
    mpcSuffixIdx t₀ k = ⟨t₀.val + k.val, by omega⟩ := by rfl

@[simp, grind =]
theorem mpcSuffixIdx_val (t₀ : Fin T) (k : Fin (T - t₀.val)) :
    (mpcSuffixIdx t₀ k).val = t₀.val + k.val := by rfl

/-- The initial lookahead step $k = 0$ corresponds to the current session $t_0$. -/
@[simp, grind =]
theorem mpcSuffixIdx_zero_step (t₀ : Fin T) :
    mpcSuffixIdx t₀ ⟨0, Nat.sub_pos_of_lt t₀.isLt⟩ = t₀ := by ext; simp

/-- Injectivity of the lookahead session-index embedding `mpcSuffixIdx t₀`. -/
theorem mpcSuffixIdx_injective (t₀ : Fin T) : Function.Injective (mpcSuffixIdx t₀) := by
  intro k₁ k₂ hEq; have hval := congrArg Fin.val hEq; simp only [mpcSuffixIdx_val] at hval
  ext; omega

/-- Soft-constrained lookahead MPC objective
$\sum_{\tau = t_0}^T \phi_\tau(d_\tau) + \sum_{\tau = t_0}^T \psi_\tau(h_\tau) +
\eta \sum_{\tau = t_0}^T c_\tau(h_\tau)$ over the remaining sessions. -/
def mpcObjective (targets : Set (Fin K)) (t₀ : Fin T) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (η : ℝ) (H : Fin T → Fin K → ℝ) (d h : Fin (T - t₀.val) → Fin K → ℝ) : EReal :=
  (∑ k : Fin (T - t₀.val), φ (mpcSuffixIdx t₀ k) (d k)) +
    (∑ k : Fin (T - t₀.val), ψ (mpcSuffixIdx t₀ k) (h k)) +
    ((η * ∑ k : Fin (T - t₀.val), violationPenalty targets (H (mpcSuffixIdx t₀ k)) (h k) : ℝ) :
      EReal)

/-- Definitional unfolding of `mpcObjective`. -/
theorem mpcObjective_def (targets : Set (Fin K)) (t₀ : Fin T) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (η : ℝ) (H : Fin T → Fin K → ℝ) (d h : Fin (T - t₀.val) → Fin K → ℝ) :
    mpcObjective targets t₀ φ ψ η H d h =
      (∑ k : Fin (T - t₀.val), φ (mpcSuffixIdx t₀ k) (d k)) +
        (∑ k : Fin (T - t₀.val), ψ (mpcSuffixIdx t₀ k) (h k)) +
        ((η * ∑ k : Fin (T - t₀.val),
          violationPenalty targets (H (mpcSuffixIdx t₀ k)) (h k) : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem mpcObjective_apply (targets : Set (Fin K)) (t₀ : Fin T)
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (η : ℝ) (H : Fin T → Fin K → ℝ)
    (d h : Fin (T - t₀.val) → Fin K → ℝ) :
    mpcObjective targets t₀ φ ψ η H d h =
      (∑ k : Fin (T - t₀.val), φ (mpcSuffixIdx t₀ k) (d k)) +
        (∑ k : Fin (T - t₀.val), ψ (mpcSuffixIdx t₀ k) (h k)) +
        ((η * ∑ k : Fin (T - t₀.val),
          violationPenalty targets (H (mpcSuffixIdx t₀ k)) (h k) : ℝ) : EReal) := by rfl

/-- Real-valued specialization of `mpcObjective`. -/
theorem mpcObjective_coe (targets : Set (Fin K)) (t₀ : Fin T) (φ ψ : Fin T → (Fin K → ℝ) → ℝ)
    (η : ℝ) (H : Fin T → Fin K → ℝ) (d h : Fin (T - t₀.val) → Fin K → ℝ) :
    mpcObjective targets t₀ (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal)) η H d h =
      (((∑ k : Fin (T - t₀.val), φ (mpcSuffixIdx t₀ k) (d k)) +
        (∑ k : Fin (T - t₀.val), ψ (mpcSuffixIdx t₀ k) (h k)) +
        η * ∑ k : Fin (T - t₀.val),
          violationPenalty targets (H (mpcSuffixIdx t₀ k)) (h k) : ℝ) : EReal) := by
  rw [mpcObjective_apply, EReal.coe_add, EReal.coe_add, EReal.coe_finsetSum, EReal.coe_finsetSum]

/-- Exact equality between `mpcObjective` and `totalObjective` on the remaining horizon with
augmented session health penalty $\tilde{\psi}_\tau = \psi_\tau + \eta c_\tau$. -/
theorem mpcObjective_eq_totalObjective (targets : Set (Fin K)) (t₀ : Fin T)
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (η : ℝ) (H : Fin T → Fin K → ℝ)
    (d h : Fin (T - t₀.val) → Fin K → ℝ) :
    mpcObjective targets t₀ φ ψ η H d h =
      totalObjective (fun k ↦ φ (mpcSuffixIdx t₀ k))
        (fun k ↦ mpcAugmentedHealthPenalty targets (ψ (mpcSuffixIdx t₀ k)) η
          (H (mpcSuffixIdx t₀ k))) d h := by
  rw [mpcObjective_apply, totalObjective_apply, totalDosePenalty_apply, totalHealthPenalty_apply]
  simp only [mpcAugmentedHealthPenalty_apply]
  rw [sum_add_distrib, ← EReal.coe_finsetSum, ← mul_sum, add_assoc]

/-- Feasibility predicate for the soft-constrained lookahead MPC subproblem at session $t_0$:
$h_\tau = f_{t_0}(h_{\tau-1}, d_\tau)$ starting from observed health $h_{t_0-1}$, linear dose map
$d_\tau = A_{t_0} b_\tau$, dose bounds $0 \le d_\tau \le D_\tau$, and beam bounds
$0 \le b_\tau \le B_\tau$ for $\tau = t_0, \ldots, T$. -/
def IsMpcFeasible (t₀ : Fin T) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) (b : Fin (T - t₀.val) → Fin n → ℝ)
    (d h : Fin (T - t₀.val) → Fin K → ℝ) : Prop :=
  IsHealthTrajectory hCurr (fun _ ↦ fObs) d h ∧
    (∀ k : Fin (T - t₀.val), d k = doseMap AObs (b k)) ∧
    IsDoseBounded (fun k ↦ D (mpcSuffixIdx t₀ k)) d ∧
    IsBeamBounded (fun k ↦ B (mpcSuffixIdx t₀ k)) b

/-- Definitional unfolding of `IsMpcFeasible`. -/
theorem isMpcFeasible_def (t₀ : Fin T) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) (b : Fin (T - t₀.val) → Fin n → ℝ)
    (d h : Fin (T - t₀.val) → Fin K → ℝ) : IsMpcFeasible t₀ hCurr fObs AObs B D b d h =
      (IsHealthTrajectory hCurr (fun _ ↦ fObs) d h ∧
        (∀ k : Fin (T - t₀.val), d k = doseMap AObs (b k)) ∧
        IsDoseBounded (fun k ↦ D (mpcSuffixIdx t₀ k)) d ∧
        IsBeamBounded (fun k ↦ B (mpcSuffixIdx t₀ k)) b) := by rfl

@[simp, grind =]
theorem isMpcFeasible_iff (t₀ : Fin T) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) (b : Fin (T - t₀.val) → Fin n → ℝ)
    (d h : Fin (T - t₀.val) → Fin K → ℝ) : IsMpcFeasible t₀ hCurr fObs AObs B D b d h ↔
      IsHealthTrajectory hCurr (fun _ ↦ fObs) d h ∧
        (∀ k : Fin (T - t₀.val), d k = doseMap AObs (b k)) ∧
        IsDoseBounded (fun k ↦ D (mpcSuffixIdx t₀ k)) d ∧
        IsBeamBounded (fun k ↦ B (mpcSuffixIdx t₀ k)) b := Iff.rfl

/-- Global optimality predicate for the soft-constrained lookahead MPC subproblem at session
$t_0$. -/
def IsMpcSolution (targets : Set (Fin K)) (t₀ : Fin T) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (η : ℝ) (H : Fin T → Fin K → ℝ) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal)
    (bStar : Fin (T - t₀.val) → Fin n → ℝ) (dStar hStar : Fin (T - t₀.val) → Fin K → ℝ) : Prop :=
  IsMpcFeasible t₀ hCurr fObs AObs B D bStar dStar hStar ∧
  ∀ b d h, IsMpcFeasible t₀ hCurr fObs AObs B D b d h →
    mpcObjective targets t₀ φ ψ η H dStar hStar ≤ mpcObjective targets t₀ φ ψ η H d h

/-- Definitional unfolding of `IsMpcSolution`. -/
theorem isMpcSolution_def (targets : Set (Fin K)) (t₀ : Fin T)
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (η : ℝ) (H : Fin T → Fin K → ℝ) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal)
    (bStar : Fin (T - t₀.val) → Fin n → ℝ) (dStar hStar : Fin (T - t₀.val) → Fin K → ℝ) :
    IsMpcSolution targets t₀ φ ψ η H hCurr fObs AObs B D bStar dStar hStar =
      (IsMpcFeasible t₀ hCurr fObs AObs B D bStar dStar hStar ∧
      ∀ b d h, IsMpcFeasible t₀ hCurr fObs AObs B D b d h →
        mpcObjective targets t₀ φ ψ η H dStar hStar ≤ mpcObjective targets t₀ φ ψ η H d h) := by
  rfl

@[simp, grind =]
theorem isMpcSolution_iff (targets : Set (Fin K)) (t₀ : Fin T)
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (η : ℝ) (H : Fin T → Fin K → ℝ) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal)
    (bStar : Fin (T - t₀.val) → Fin n → ℝ) (dStar hStar : Fin (T - t₀.val) → Fin K → ℝ) :
    IsMpcSolution targets t₀ φ ψ η H hCurr fObs AObs B D bStar dStar hStar ↔
      IsMpcFeasible t₀ hCurr fObs AObs B D bStar dStar hStar ∧
      ∀ b d h, IsMpcFeasible t₀ hCurr fObs AObs B D b d h →
        mpcObjective targets t₀ φ ψ η H dStar hStar ≤ mpcObjective targets t₀ φ ψ η H d h :=
  Iff.rfl

/-- Extended-real vacuous health bounds assigning $+\infty$ to every target $i \in \mathcal{T}$
and $-\infty$ to every organ-at-risk $i \notin \mathcal{T}$. -/
def unconstrainedHealthBounds (targets : Set (Fin K)) : Fin S → Fin K → EReal := by
  classical exact fun _ i ↦ if i ∈ targets then ⊤ else ⊥

/-- Definitional unfolding of `unconstrainedHealthBounds`. -/
theorem unconstrainedHealthBounds_def (targets : Set (Fin K)) :
    (unconstrainedHealthBounds targets : Fin S → Fin K → EReal) = by
      classical exact fun _ i ↦ if i ∈ targets then ⊤ else ⊥ := by
  classical rfl

@[simp, grind =]
theorem unconstrainedHealthBounds_apply (targets : Set (Fin K)) (k : Fin S) (i : Fin K) :
    unconstrainedHealthBounds targets k i = by classical exact if i ∈ targets then ⊤ else ⊥ := by
  classical rfl

/-- Evaluation of `unconstrainedHealthBounds` on a target structure $i \in \mathcal{T}$. -/
theorem unconstrainedHealthBounds_of_mem {targets : Set (Fin K)} (k : Fin S) {i : Fin K}
    (hi : i ∈ targets) : unconstrainedHealthBounds targets k i = ⊤ := by
  classical simp [hi]

/-- Evaluation of `unconstrainedHealthBounds` on an organ-at-risk $i \notin \mathcal{T}$. -/
theorem unconstrainedHealthBounds_of_notMem {targets : Set (Fin K)} (k : Fin S) {i : Fin K}
    (hi : i ∉ targets) : unconstrainedHealthBounds targets k i = ⊥ := by
  classical simp [hi]

/-- Every real health trajectory satisfies `IsHealthBounded` under `unconstrainedHealthBounds`. -/
theorem isHealthBounded_unconstrainedHealthBounds (targets : Set (Fin K))
    (h : Fin S → Fin K → ℝ) : IsHealthBounded targets (unconstrainedHealthBounds targets) h := by
  classical
  rw [isHealthBounded_iff]; exact ⟨fun _ _ hi ↦ by simp [hi], fun _ _ hi ↦ by simp [hi]⟩

/-- **Exact feasibility reduction**: `IsMpcFeasible` at session $t_0$ is equivalent to
`IsOptimalControlFeasible` on the remaining horizon with stationary observed $(f_{t_0}, A_{t_0})$
and vacuous health bounds `unconstrainedHealthBounds`. -/
theorem isMpcFeasible_iff_isOptimalControlFeasible (targets : Set (Fin K)) (t₀ : Fin T)
    (hCurr : Fin K → ℝ) (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (AObs : Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal)
    (b : Fin (T - t₀.val) → Fin n → ℝ) (d h : Fin (T - t₀.val) → Fin K → ℝ) :
    IsMpcFeasible t₀ hCurr fObs AObs B D b d h ↔
      IsOptimalControlFeasible targets hCurr (fun _ ↦ fObs) (fun _ ↦ AObs)
        (fun k ↦ B (mpcSuffixIdx t₀ k)) (fun k ↦ D (mpcSuffixIdx t₀ k))
        (unconstrainedHealthBounds targets) b d h := by
  rw [isMpcFeasible_iff, isOptimalControlFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨h1, isHealthBounded_unconstrainedHealthBounds targets h, h2, h3, h4⟩,
    fun ⟨h1, _, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Exact optimality reduction**: `IsMpcSolution` at session $t_0$ is equivalent to
`IsOptimalControlSolution` on the remaining horizon with augmented session health penalty
$\tilde{\psi}_\tau = \psi_\tau + \eta c_\tau$ and `unconstrainedHealthBounds`. -/
theorem isMpcSolution_iff_isOptimalControlSolution (targets : Set (Fin K)) (t₀ : Fin T)
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (η : ℝ) (H : Fin T → Fin K → ℝ) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal)
    (bStar : Fin (T - t₀.val) → Fin n → ℝ) (dStar hStar : Fin (T - t₀.val) → Fin K → ℝ) :
    IsMpcSolution targets t₀ φ ψ η H hCurr fObs AObs B D bStar dStar hStar ↔
      IsOptimalControlSolution targets (fun k ↦ φ (mpcSuffixIdx t₀ k))
        (fun k ↦ mpcAugmentedHealthPenalty targets (ψ (mpcSuffixIdx t₀ k)) η
          (H (mpcSuffixIdx t₀ k)))
        hCurr (fun _ ↦ fObs) (fun _ ↦ AObs) (fun k ↦ B (mpcSuffixIdx t₀ k))
        (fun k ↦ D (mpcSuffixIdx t₀ k)) (unconstrainedHealthBounds targets)
        bStar dStar hStar := by
  rw [isMpcSolution_iff, isOptimalControlSolution_iff,
    isMpcFeasible_iff_isOptimalControlFeasible (targets := targets)]
  refine and_congr_right fun _ ↦ forall₃_congr fun b d h ↦ ?_
  rw [isMpcFeasible_iff_isOptimalControlFeasible (targets := targets),
    mpcObjective_eq_totalObjective, mpcObjective_eq_totalObjective]

/-- **Unconditional MPC feasibility**: whenever remaining dose and beam upper bounds are
nonnegative, the zero-beam plan is always `IsMpcFeasible` regardless of the observed health
state $h_{t_0-1}$ or soft health thresholds $H_\tau$. -/
theorem zero_isMpcFeasible (t₀ : Fin T) (hCurr : Fin K → ℝ)
    (fObs : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (AObs : Matrix (Fin K) (Fin n) ℝ)
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal}
    (hB : ∀ k : Fin (T - t₀.val), ∀ j : Fin n, 0 ≤ B (mpcSuffixIdx t₀ k) j)
    (hD : ∀ k : Fin (T - t₀.val), ∀ i : Fin K, 0 ≤ D (mpcSuffixIdx t₀ k) i) :
    IsMpcFeasible t₀ hCurr fObs AObs B D 0 0 (rolloutHealth hCurr (fun _ ↦ fObs) 0) := by
  rw [isMpcFeasible_iff, isDoseBounded_iff, isBeamBounded_iff]
  exact ⟨rolloutHealth_spec hCurr (fun _ ↦ fObs) 0, fun _ ↦ (doseMap_zero AObs).symm,
    fun k i ↦ ⟨le_rfl, by simpa using hD k i⟩, fun k j ↦ ⟨le_rfl, by simpa using hB k j⟩⟩

private theorem sum_fin10 {M : Type*} [AddCommMonoid M] (g : Fin (1 - (0 : Fin 1).val) → M) :
    ∑ k, g k = g ⟨0, by decide⟩ := Fin.sum_univ_one g

/-- **Soft-constraint accommodation of adverse health changes**: for $K = 2$ structures (target $0$
and OAR $1$) coupled by $A = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ and elevated target health
$h_0 = (3, 0)$ with target bound $H_{1,0} = 1$ and OAR damage limit $H_{1,1} = -1$, both the
hard-constrained optimal control problem and its relaxation are infeasible, whereas the
soft-constrained MPC subproblem admits an explicit strictly positive global solution. -/
theorem exists_hardConstrained_infeasible_mpc_feasible :
    let targets : Set (Fin 2) := {0}
    let h₀ : Fin 2 → ℝ := ![3, 0]
    let AObs : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let B : Fin 1 → Fin 1 → EReal := fun _ _ ↦ (4 : ℝ)
    let D : Fin 1 → Fin 2 → EReal := fun _ _ ↦ (4 : ℝ)
    let H : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, -1]
    let φ : Fin 1 → (Fin 2 → ℝ) → EReal := fun _ d ↦ (quadDosePenalty 0 ![1, 1] d : EReal)
    let ψ : Fin 1 → (Fin 2 → ℝ) → EReal := fun _ h ↦ ((h 0 - h 1 : ℝ) : EReal)
    let bStar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let dStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let hStar : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, -1]
    (¬ ∃ b d h, IsOptimalControlFeasible targets h₀ (fun _ ↦ lqHealthStep ![1, 1] 0 0)
        (fun _ ↦ AObs) B D (fun t i ↦ (H t i : EReal)) b d h) ∧
    (¬ ∃ b d h, IsRelaxedFeasible targets h₀ (fun _ ↦ lqHealthStep ![1, 1] 0 0)
        (fun _ ↦ AObs) B D (fun t i ↦ (H t i : EReal)) b d h) ∧
    (∀ t j, 0 < bStar t j) ∧
    IsMpcSolution targets (0 : Fin 1) φ ψ 6 H h₀ (lqHealthStep ![1, 1] 0 0) AObs B D
      bStar dStar hStar := by
  intro targets h₀ AObs B D H φ ψ bStar dStar hStar
  have hRel : ¬ ∃ b d h, IsRelaxedFeasible targets h₀ (fun _ ↦ lqHealthStep ![1, 1] 0 0)
      (fun _ ↦ AObs) B D (fun t i ↦ (H t i : EReal)) b d h := by
    rintro ⟨b, d, h, hfeas⟩
    rw [isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff, isHealthBounded_coe_iff] at hfeas
    rcases hfeas with ⟨⟨hTD, hOD⟩, ⟨hTH, hOH⟩, hdA, _, _⟩
    have hd0 := congrFun (hdA 0) 0; have hd1 := congrFun (hdA 0) 1
    simp only [doseMap_apply, AObs, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at hd0 hd1
    have hT0 := hTD 0 0 (Set.mem_singleton 0); have hO1 := hOD 0 1 (by simp [targets])
    have hH0 := hTH 0 0 (Set.mem_singleton 0); have hH1 := hOH 0 1 (by simp [targets])
    rw [prevHealth_zero] at hT0 hO1
    simp only [lqHealthStep_apply, h₀, H, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, one_mul, zero_mul, sub_zero, add_zero, hd0, hd1] at hT0 hO1 hH0 hH1
    linarith
  refine ⟨fun ⟨b, d, h, hf⟩ ↦ hRel ⟨b, d, h, hf.toIsRelaxedFeasible⟩, hRel,
    fun _ _ ↦ by norm_num [bStar], ?_⟩
  rw [isMpcSolution_iff]; refine ⟨?_, ?_⟩
  · rw [isMpcFeasible_iff, isDoseBounded_iff, isBeamBounded_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isHealthTrajectory_iff]; intro k; ext i; fin_cases k; fin_cases i <;>
        simp [hStar, dStar, prevHealth_def, h₀]; norm_num
    · intro k; ext i; fin_cases k; fin_cases i <;> simp [dStar, bStar, AObs]
    · intro k i; fin_cases k; fin_cases i <;>
        exact ⟨by norm_num [dStar], EReal.coe_le_coe_iff.mpr (by norm_num [dStar])⟩
    · intro k j; fin_cases k; fin_cases j
      exact ⟨by norm_num [bStar], EReal.coe_le_coe_iff.mpr (by norm_num [bStar])⟩
  · intro b d h hfeas
    rw [isMpcFeasible_iff, isBeamBounded_iff] at hfeas
    rcases hfeas with ⟨htraj, hdA, _, hB⟩
    let z : Fin (1 - (0 : Fin 1).val) := ⟨0, by decide⟩
    have hh0 := congrFun ((isHealthTrajectory_iff _ _ _ _).mp htraj z) 0
    have hh1 := congrFun ((isHealthTrajectory_iff _ _ _ _).mp htraj z) 1
    rw [prevHealth_of_val_eq_zero h₀ h rfl] at hh0 hh1
    have hd0 := congrFun (hdA z) 0; have hd1 := congrFun (hdA z) 1
    simp only [doseMap_apply, AObs, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at hd0 hd1
    simp only [lqHealthStep_apply, h₀, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      one_mul, zero_mul, sub_zero, add_zero, hd0, hd1] at hh0 hh1
    have hb0 : 0 ≤ b z 0 := (hB z 0).1
    change mpcObjective targets (0 : Fin 1) (fun _ x ↦ (quadDosePenalty 0 ![1, 1] x : EReal))
        (fun _ x ↦ ((x 0 - x 1 : ℝ) : EReal)) 6 H dStar hStar ≤
      mpcObjective targets (0 : Fin 1) (fun _ x ↦ (quadDosePenalty 0 ![1, 1] x : EReal))
        (fun _ x ↦ ((x 0 - x 1 : ℝ) : EReal)) 6 H d h
    rw [mpcObjective_coe, mpcObjective_coe, EReal.coe_le_coe_iff]
    simp only [sum_fin10]
    change quadDosePenalty 0 ![1, 1] (dStar z) + (hStar z 0 - hStar z 1) +
        6 * violationPenalty targets (H (mpcSuffixIdx 0 z)) (hStar z) ≤
      quadDosePenalty 0 ![1, 1] (d z) + (h z 0 - h z 1) +
        6 * violationPenalty targets (H (mpcSuffixIdx 0 z)) (h z)
    have hidx : mpcSuffixIdx (0 : Fin 1) z = 0 := rfl
    have hdS : dStar z = ![1, 1] := by ext i; fin_cases i <;> rfl
    have hhS : hStar z = ![2, -1] := rfl
    rw [hidx, hdS, hhS]
    simp only [quadDosePenalty_apply, Fin.sum_univ_two, violationPenalty_apply, targets,
      Set.mem_singleton_iff, posPart_apply, Pi.zero_apply, zero_mul, zero_add, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, H, hd0, hd1, hh0, hh1]
    norm_num
    have hm1 : 2 - b z 0 ≤ max (3 - b z 0 - 1) 0 :=
      (by ring_nf : 2 - b z 0 = 3 - b z 0 - 1) ▸ le_max_left _ 0
    have hm2 : b z 0 - 1 ≤ max (-1 + b z 0) 0 :=
      (by ring_nf : b z 0 - 1 = -1 + b z 0) ▸ le_max_left _ 0
    have hm2_nn : 0 ≤ max (-1 + b z 0) 0 := le_max_right _ 0
    rcases le_or_gt 1 (b z 0) with hb1 | hb1
    · nlinarith [sq_nonneg (b z 0 - 1)]
    · nlinarith [mul_pos (by linarith : 0 < 1 - b z 0) (by linarith : 0 < 2 - b z 0)]

/-- When $\eta \ge 0$ and the remaining dose and health penalties $\phi_\tau, \psi_\tau$ never
take $-\infty$ and have convex epigraphs, `mpcObjective` has jointly convex epigraph. -/
theorem convex_epigraph_mpcObjective {targets : Set (Fin K)} {t₀ : Fin T}
    {φ ψ : Fin T → (Fin K → ℝ) → EReal} {η : ℝ} (hη : 0 ≤ η) (H : Fin T → Fin K → ℝ)
    (hφ_bot : ∀ k : Fin (T - t₀.val), ∀ x, φ (mpcSuffixIdx t₀ k) x ≠ ⊥)
    (hψ_bot : ∀ k : Fin (T - t₀.val), ∀ x, ψ (mpcSuffixIdx t₀ k) x ≠ ⊥)
    (hφ : ∀ k : Fin (T - t₀.val),
      Convex ℝ {p : (Fin K → ℝ) × ℝ | φ (mpcSuffixIdx t₀ k) p.1 ≤ (p.2 : EReal)})
    (hψ : ∀ k : Fin (T - t₀.val),
      Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ (mpcSuffixIdx t₀ k) p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ
      {p : ((Fin (T - t₀.val) → Fin K → ℝ) × (Fin (T - t₀.val) → Fin K → ℝ)) × ℝ |
        mpcObjective targets t₀ φ ψ η H p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  have hConv := convex_epigraph_totalObjective hφ_bot
    (fun k x ↦ mpcAugmentedHealthPenalty_ne_bot (targets := targets) (hψ_bot k) η
      (H (mpcSuffixIdx t₀ k)) x)
    hφ (fun k ↦ convex_epigraph_mpcAugmentedHealthPenalty (targets := targets) hη
      (H (mpcSuffixIdx t₀ k)) (hψ_bot k) (hψ k))
  convert hConv using 3 with p; rw [mpcObjective_eq_totalObjective]

/-- When the observed LQ quadratic parameter vanishes ($\beta_{t_0} = 0$), the feasible set of the
MPC lookahead subproblem is convex. -/
theorem convex_setOf_isMpcFeasible_zero_beta (t₀ : Fin T) (hCurr αObs γObs : Fin K → ℝ)
    (AObs : Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) :
    Convex ℝ
      {p : (Fin (T - t₀.val) → Fin n → ℝ) ×
          (Fin (T - t₀.val) → Fin K → ℝ) × (Fin (T - t₀.val) → Fin K → ℝ) |
        IsMpcFeasible t₀ hCurr (lqHealthStep αObs 0 γObs) AObs B D p.1 p.2.1 p.2.2} := by
  have hConv := convex_setOf_isOptimalControlFeasible_zero_beta (∅ : Set (Fin K)) hCurr
    (fun _ : Fin (T - t₀.val) ↦ αObs) (fun _ ↦ γObs) (fun _ ↦ AObs)
    (fun k ↦ B (mpcSuffixIdx t₀ k)) (fun k ↦ D (mpcSuffixIdx t₀ k)) (unconstrainedHealthBounds ∅)
  convert hConv using 3 with p
  exact isMpcFeasible_iff_isOptimalControlFeasible ∅ t₀ hCurr (lqHealthStep αObs 0 γObs)
    AObs B D p.1 p.2.1 p.2.2

/-- When $\beta_{t_0, i} \ge 0$ for all organs-at-risk $i \notin \mathcal{T}$, the relaxed OAR
health-dynamics constraint set of the MPC lookahead subproblem is convex. -/
theorem convex_setOf_mpcOarRelaxedConstraint (targets : Set (Fin K)) (t₀ : Fin T)
    (hCurr αObs βObs γObs : Fin K → ℝ) (hβ : ∀ i ∉ targets, 0 ≤ βObs i) :
    Convex ℝ
      {p : (Fin (T - t₀.val) → Fin K → ℝ) × (Fin (T - t₀.val) → Fin K → ℝ) |
        ∀ k : Fin (T - t₀.val), ∀ i ∉ targets,
          p.2 k i ≤ lqHealthStep αObs βObs γObs (prevHealth hCurr p.2 k) (p.1 k) i} :=
  convex_setOf_oarRelaxedConstraint targets hCurr (fun _ ↦ αObs) (fun _ ↦ βObs) (fun _ ↦ γObs)
    (fun _ i hi ↦ hβ i hi)

/-- **Lossless relaxation of the MPC lookahead subproblem**: under observed LQ health dynamics,
$\eta \ge 0$, and strictly coordinatewise monotone session health penalties $\psi_\tau$, a
finite-objective triple $(b^\star, d^\star, h^\star)$ solves the soft-constrained MPC subproblem
if and only if it solves the relaxed problem on the remaining horizon with augmented health
penalty $\psi_\tau + \eta c_\tau$ and `unconstrainedHealthBounds`. -/
theorem isMpcSolution_iff_isRelaxedSolution
    {targets : Set (Fin K)} {t₀ : Fin T} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {η : ℝ} (hη : 0 ≤ η)
    {H : Fin T → Fin K → ℝ} {hCurr αObs βObs γObs : Fin K → ℝ} {AObs : Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal}
    {bStar : Fin (T - t₀.val) → Fin n → ℝ} {dStar hStar : Fin (T - t₀.val) → Fin K → ℝ}
    (hmono : ∀ k : Fin (T - t₀.val), IsStrictCoordHealthMonotone targets (ψ (mpcSuffixIdx t₀ k)))
    (hφ_bot : ∀ k : Fin (T - t₀.val), ∀ x, φ (mpcSuffixIdx t₀ k) x ≠ ⊥)
    (hψ_bot : ∀ k : Fin (T - t₀.val), ∀ x, ψ (mpcSuffixIdx t₀ k) x ≠ ⊥)
    (hFin : mpcObjective targets t₀ φ ψ η H dStar hStar ≠ ⊤) :
    IsMpcSolution targets t₀ φ ψ η H hCurr (lqHealthStep αObs βObs γObs) AObs B D
        bStar dStar hStar ↔
      IsRelaxedSolution targets (fun k ↦ φ (mpcSuffixIdx t₀ k))
        (fun k ↦ mpcAugmentedHealthPenalty targets (ψ (mpcSuffixIdx t₀ k)) η
          (H (mpcSuffixIdx t₀ k)))
        hCurr (fun _ ↦ lqHealthStep αObs βObs γObs) (fun _ ↦ AObs)
        (fun k ↦ B (mpcSuffixIdx t₀ k)) (fun k ↦ D (mpcSuffixIdx t₀ k))
        (unconstrainedHealthBounds targets) bStar dStar hStar := by
  rw [isMpcSolution_iff_isOptimalControlSolution]
  rw [mpcObjective_eq_totalObjective] at hFin
  exact (isRelaxedSolution_iff_isOptimalControlSolution
    (fun k ↦ isStrictCoordHealthMonotone_mpcAugmentedHealthPenalty hη
      (H (mpcSuffixIdx t₀ k)) (hmono k))
    hφ_bot (fun k x ↦ mpcAugmentedHealthPenalty_ne_bot (hψ_bot k) η (H (mpcSuffixIdx t₀ k)) x)
    hFin).symm

/-- Real-valued specialization of `isMpcSolution_iff_isRelaxedSolution`. -/
theorem isMpcSolution_iff_isRelaxedSolution_real
    {targets : Set (Fin K)} {t₀ : Fin T} {φ ψ : Fin T → (Fin K → ℝ) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {H : Fin T → Fin K → ℝ} {hCurr αObs βObs γObs : Fin K → ℝ} {AObs : Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal}
    {bStar : Fin (T - t₀.val) → Fin n → ℝ} {dStar hStar : Fin (T - t₀.val) → Fin K → ℝ}
    (hmono : ∀ k : Fin (T - t₀.val),
      IsStrictCoordHealthMonotone targets (fun x ↦ (ψ (mpcSuffixIdx t₀ k) x : EReal))) :
    IsMpcSolution targets t₀ (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal)) η H hCurr
        (lqHealthStep αObs βObs γObs) AObs B D bStar dStar hStar ↔
      IsRelaxedSolution targets (fun k x ↦ (φ (mpcSuffixIdx t₀ k) x : EReal))
        (fun k ↦ mpcAugmentedHealthPenalty targets (fun x ↦ (ψ (mpcSuffixIdx t₀ k) x : EReal)) η
          (H (mpcSuffixIdx t₀ k)))
        hCurr (fun _ ↦ lqHealthStep αObs βObs γObs) (fun _ ↦ AObs)
        (fun k ↦ B (mpcSuffixIdx t₀ k)) (fun k ↦ D (mpcSuffixIdx t₀ k))
        (unconstrainedHealthBounds targets) bStar dStar hStar :=
  isMpcSolution_iff_isRelaxedSolution hη hmono (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun _ _ ↦ EReal.coe_ne_bot _) (by rw [mpcObjective_coe]; exact EReal.coe_ne_top _)

/-- **Weak-monotone rollout optimality for MPC**: even when $\psi_\tau$ is only weakly
coordinatewise monotone, rolling out the exact LQ health trajectory from any optimal solution of
the relaxed MPC subproblem yields an optimal solution of the exact MPC subproblem. -/
theorem rolloutHealth_isMpcSolution_of_isRelaxedSolution_of_mono
    {targets : Set (Fin K)} {t₀ : Fin T} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {η : ℝ} (hη : 0 ≤ η)
    {H : Fin T → Fin K → ℝ} {hCurr αObs βObs γObs : Fin K → ℝ} {AObs : Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal}
    {bStar : Fin (T - t₀.val) → Fin n → ℝ} {dStar hStar : Fin (T - t₀.val) → Fin K → ℝ}
    (hsol : IsRelaxedSolution targets (fun k ↦ φ (mpcSuffixIdx t₀ k))
      (fun k ↦ mpcAugmentedHealthPenalty targets (ψ (mpcSuffixIdx t₀ k)) η
        (H (mpcSuffixIdx t₀ k)))
      hCurr (fun _ ↦ lqHealthStep αObs βObs γObs) (fun _ ↦ AObs)
      (fun k ↦ B (mpcSuffixIdx t₀ k)) (fun k ↦ D (mpcSuffixIdx t₀ k))
      (unconstrainedHealthBounds targets) bStar dStar hStar)
    (hmono : ∀ k : Fin (T - t₀.val), IsCoordHealthMonotone targets (ψ (mpcSuffixIdx t₀ k))) :
    IsMpcSolution targets t₀ φ ψ η H hCurr (lqHealthStep αObs βObs γObs) AObs B D bStar dStar
      (rolloutHealth hCurr (fun _ ↦ lqHealthStep αObs βObs γObs) dStar) := by
  rw [isMpcSolution_iff_isOptimalControlSolution]
  exact (rolloutHealth_optimal_of_isRelaxedSolution_of_mono hsol
    (fun k ↦ isCoordHealthMonotone_mpcAugmentedHealthPenalty hη
      (H (mpcSuffixIdx t₀ k)) (hmono k))).1

/-- Warm-start suffix truncation dropping the executed initial step from a lookahead dose sequence
at session $t_0$ to initialize the solver at session $t_0 + 1$. -/
def mpcWarmStartDose {t₀ : Fin T} (ht : t₀.val + 1 < T)
    (dPrev : Fin (T - t₀.val) → Fin K → ℝ) : Fin (T - (t₀.val + 1)) → Fin K → ℝ :=
  fun k ↦ dPrev ⟨k.val + 1, by omega⟩

/-- Definitional unfolding of `mpcWarmStartDose`. -/
theorem mpcWarmStartDose_def {t₀ : Fin T} (ht : t₀.val + 1 < T)
    (dPrev : Fin (T - t₀.val) → Fin K → ℝ) :
    mpcWarmStartDose ht dPrev = fun k ↦ dPrev ⟨k.val + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem mpcWarmStartDose_apply {t₀ : Fin T} (ht : t₀.val + 1 < T)
    (dPrev : Fin (T - t₀.val) → Fin K → ℝ) (k : Fin (T - (t₀.val + 1))) :
    mpcWarmStartDose ht dPrev k = dPrev ⟨k.val + 1, by omega⟩ := by rfl

/-- If a lookahead dose trajectory satisfies the session dose bounds at session $t_0$, its
warm-start suffix truncation satisfies the session dose bounds at session $t_0 + 1$. -/
theorem mpcWarmStartDose_isDoseBounded {t₀ : Fin T} (ht : t₀.val + 1 < T)
    {D : Fin T → Fin K → EReal} {dPrev : Fin (T - t₀.val) → Fin K → ℝ}
    (hd : IsDoseBounded (fun k ↦ D (mpcSuffixIdx t₀ k)) dPrev) :
    IsDoseBounded (fun k ↦ D (mpcSuffixIdx ⟨t₀.val + 1, ht⟩ k)) (mpcWarmStartDose ht dPrev) := by
  rw [isDoseBounded_iff] at hd ⊢; intro k i; rw [mpcWarmStartDose_apply]
  have hk : k.val + 1 < T - t₀.val := by have hlt := k.isLt; dsimp only at hlt; omega
  have hIdx : mpcSuffixIdx ⟨t₀.val + 1, ht⟩ k = mpcSuffixIdx t₀ ⟨k.val + 1, hk⟩ := by
    apply Fin.ext; simp only [mpcSuffixIdx_val, Fin.val_mk]; omega
  rw [hIdx]; exact hd ⟨k.val + 1, hk⟩ i

end MpcSubproblem

/-! ### Section 5.1–5.2: Closed-Loop Receding-Horizon Execution and Stochastic Perturbations -/

section ClosedLoopAndStochastic

variable {T K n : ℕ}

/-- Closed-loop receding-horizon MPC execution predicate: at each session $t_0$, given observed
health `prevHealth h₀ hTrue t₀`, dynamics `fModel t₀`, and dose matrix `ATrue t₀`, there exists an
optimal lookahead plan `(bPlan, dPlan, hPlan)` whose first step equals `bExec t₀`. -/
def IsClosedLoopMpcExecution (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal) (η : ℝ)
    (H : Fin T → Fin K → ℝ) (h₀ : Fin K → ℝ) (hTrue : Fin T → Fin K → ℝ)
    (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (ATrue : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (bExec : Fin T → Fin n → ℝ) : Prop :=
  ∀ t₀ : Fin T, ∃ (bPlan : Fin (T - t₀.val) → Fin n → ℝ)
      (dPlan hPlan : Fin (T - t₀.val) → Fin K → ℝ),
    IsMpcSolution targets t₀ φ ψ η H (prevHealth h₀ hTrue t₀) (fModel t₀) (ATrue t₀) B D
      bPlan dPlan hPlan ∧ bExec t₀ = bPlan ⟨0, Nat.sub_pos_of_lt t₀.isLt⟩

/-- Definitional unfolding of `IsClosedLoopMpcExecution`. -/
theorem isClosedLoopMpcExecution_def (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (η : ℝ) (H : Fin T → Fin K → ℝ) (h₀ : Fin K → ℝ) (hTrue : Fin T → Fin K → ℝ)
    (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (ATrue : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (bExec : Fin T → Fin n → ℝ) :
    IsClosedLoopMpcExecution targets φ ψ η H h₀ hTrue fModel ATrue B D bExec =
      ∀ t₀ : Fin T, ∃ (bPlan : Fin (T - t₀.val) → Fin n → ℝ)
          (dPlan hPlan : Fin (T - t₀.val) → Fin K → ℝ),
        IsMpcSolution targets t₀ φ ψ η H (prevHealth h₀ hTrue t₀) (fModel t₀) (ATrue t₀) B D
          bPlan dPlan hPlan ∧ bExec t₀ = bPlan ⟨0, Nat.sub_pos_of_lt t₀.isLt⟩ := by rfl

@[simp, grind =]
theorem isClosedLoopMpcExecution_iff (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (η : ℝ) (H : Fin T → Fin K → ℝ) (h₀ : Fin K → ℝ) (hTrue : Fin T → Fin K → ℝ)
    (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (ATrue : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (bExec : Fin T → Fin n → ℝ) :
    IsClosedLoopMpcExecution targets φ ψ η H h₀ hTrue fModel ATrue B D bExec ↔
      ∀ t₀ : Fin T, ∃ (bPlan : Fin (T - t₀.val) → Fin n → ℝ)
          (dPlan hPlan : Fin (T - t₀.val) → Fin K → ℝ),
        IsMpcSolution targets t₀ φ ψ η H (prevHealth h₀ hTrue t₀) (fModel t₀) (ATrue t₀) B D
          bPlan dPlan hPlan ∧ bExec t₀ = bPlan ⟨0, Nat.sub_pos_of_lt t₀.isLt⟩ := Iff.rfl

/-- Every treatment plan generated by closed-loop MPC satisfies the beam intensity bounds across
all $T$ sessions. -/
theorem IsClosedLoopMpcExecution.isBeamBounded
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {η : ℝ} {H : Fin T → Fin K → ℝ}
    {h₀ : Fin K → ℝ} {hTrue : Fin T → Fin K → ℝ}
    {fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {ATrue : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D : Fin T → Fin K → EReal} {bExec : Fin T → Fin n → ℝ}
    (hexec : IsClosedLoopMpcExecution targets φ ψ η H h₀ hTrue fModel ATrue B D bExec) :
    IsBeamBounded B bExec := by
  rw [isBeamBounded_iff]; intro t₀ j
  obtain ⟨bPlan, _, _, hsol, hbEq⟩ :=
    (isClosedLoopMpcExecution_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hexec t₀
  rw [isMpcSolution_iff, isMpcFeasible_iff, isBeamBounded_iff] at hsol
  have hb := hsol.1.2.2.2 ⟨0, Nat.sub_pos_of_lt t₀.isLt⟩ j
  rw [mpcSuffixIdx_zero_step, ← hbEq] at hb; exact hb

/-- Under closed-loop MPC execution, the realized delivered doses $d_{t_0} = A_{t_0} b_{t_0}$
satisfy the session dose bounds across all $T$ sessions. -/
theorem IsClosedLoopMpcExecution.realizedDose_isDoseBounded
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {η : ℝ} {H : Fin T → Fin K → ℝ}
    {h₀ : Fin K → ℝ} {hTrue : Fin T → Fin K → ℝ}
    {fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {ATrue : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D : Fin T → Fin K → EReal} {bExec : Fin T → Fin n → ℝ}
    (hexec : IsClosedLoopMpcExecution targets φ ψ η H h₀ hTrue fModel ATrue B D bExec) :
    IsDoseBounded D (fun t ↦ doseMap (ATrue t) (bExec t)) := by
  rw [isDoseBounded_iff]; intro t₀ i
  obtain ⟨bPlan, _, _, hsol, hbEq⟩ :=
    (isClosedLoopMpcExecution_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hexec t₀
  rw [isMpcSolution_iff, isMpcFeasible_iff, isDoseBounded_iff] at hsol
  rcases hsol.1 with ⟨_, hdA, hD, _⟩
  let z0 : Fin (T - t₀.val) := ⟨0, Nat.sub_pos_of_lt t₀.isLt⟩
  have hd0 := hD z0 i
  rw [mpcSuffixIdx_zero_step, hdA z0, ← hbEq] at hd0; exact hd0

/-- Clamped post-session health observation map with additive perturbation $\omega_t \in
\mathbb{R}^K$: $(h_t)_i = \max(\hat{h}_{t,i} + \omega_{t,i}, 0)$ for targets $i \in \mathcal{T}$
and $(h_t)_i = \min(\hat{h}_{t,i} + \omega_{t,i}, 0)$ for organs-at-risk $i \notin \mathcal{T}$. -/
def mpcPerturbedHealthStep (targets : Set (Fin K)) (hPred ω : Fin K → ℝ) : Fin K → ℝ := by
  classical
  exact fun i ↦ if i ∈ targets then max (hPred i + ω i) 0 else min (hPred i + ω i) 0

/-- Definitional unfolding of `mpcPerturbedHealthStep`. -/
theorem mpcPerturbedHealthStep_def (targets : Set (Fin K)) (hPred ω : Fin K → ℝ) :
    mpcPerturbedHealthStep targets hPred ω = by
      classical
      exact fun i ↦ if i ∈ targets then max (hPred i + ω i) 0 else min (hPred i + ω i) 0 := by
  rfl

@[simp, grind =]
theorem mpcPerturbedHealthStep_apply (targets : Set (Fin K)) (hPred ω : Fin K → ℝ) (i : Fin K) :
    mpcPerturbedHealthStep targets hPred ω i =
      by classical exact if i ∈ targets then max (hPred i + ω i) 0 else min (hPred i + ω i) 0 := by
  rfl

/-- Evaluation of `mpcPerturbedHealthStep` on a target structure $i \in \mathcal{T}$. -/
theorem mpcPerturbedHealthStep_of_mem {targets : Set (Fin K)} (hPred ω : Fin K → ℝ) {i : Fin K}
    (hi : i ∈ targets) : mpcPerturbedHealthStep targets hPred ω i = max (hPred i + ω i) 0 := by
  classical simp [hi]

/-- Evaluation of `mpcPerturbedHealthStep` on an organ-at-risk $i \notin \mathcal{T}$. -/
theorem mpcPerturbedHealthStep_of_notMem {targets : Set (Fin K)} (hPred ω : Fin K → ℝ) {i : Fin K}
    (hi : i ∉ targets) : mpcPerturbedHealthStep targets hPred ω i = min (hPred i + ω i) 0 := by
  classical simp [hi]

/-- Post-session observed target health is always nonnegative. -/
theorem mpcPerturbedHealthStep_target_nonneg {targets : Set (Fin K)} (hPred ω : Fin K → ℝ)
    {i : Fin K} (hi : i ∈ targets) : 0 ≤ mpcPerturbedHealthStep targets hPred ω i := by
  rw [mpcPerturbedHealthStep_of_mem hPred ω hi]; exact le_max_right _ 0

/-- Post-session observed organ-at-risk health is always nonpositive. -/
theorem mpcPerturbedHealthStep_oar_nonpos {targets : Set (Fin K)} (hPred ω : Fin K → ℝ)
    {i : Fin K} (hi : i ∉ targets) : mpcPerturbedHealthStep targets hPred ω i ≤ 0 := by
  rw [mpcPerturbedHealthStep_of_notMem hPred ω hi]; exact min_le_right _ 0

/-- Under zero noise $\omega_t = 0$, any predicted health vector with nonnegative target entries
and nonpositive OAR entries is fixed by `mpcPerturbedHealthStep`. -/
theorem mpcPerturbedHealthStep_zero_noise {targets : Set (Fin K)} {hPred : Fin K → ℝ}
    (hT : ∀ i ∈ targets, 0 ≤ hPred i) (hO : ∀ i ∉ targets, hPred i ≤ 0) :
    mpcPerturbedHealthStep targets hPred 0 = hPred := by
  classical
  ext i; by_cases hi : i ∈ targets
  · simp [hi, max_eq_left (hT i hi)]
  · simp [hi, min_eq_left (hO i hi)]

/-- Monotonicity of `mpcPerturbedHealthStep` in the predicted health coordinate $\hat{h}_{t,i}$. -/
theorem mpcPerturbedHealthStep_mono_pred (targets : Set (Fin K)) {hPred₁ hPred₂ : Fin K → ℝ}
    (ω : Fin K → ℝ) {i : Fin K} (hh : hPred₁ i ≤ hPred₂ i) :
    mpcPerturbedHealthStep targets hPred₁ ω i ≤ mpcPerturbedHealthStep targets hPred₂ ω i := by
  classical
  simp only [mpcPerturbedHealthStep_apply]; split_ifs
  · exact max_le_max_right 0 (add_le_add_left hh _)
  · exact min_le_min_right 0 (add_le_add_left hh _)

/-- Monotonicity of `mpcPerturbedHealthStep` in the noise coordinate $\omega_{t,i}$. -/
theorem mpcPerturbedHealthStep_mono_noise (targets : Set (Fin K)) (hPred : Fin K → ℝ)
    {ω₁ ω₂ : Fin K → ℝ} {i : Fin K} (hω : ω₁ i ≤ ω₂ i) :
    mpcPerturbedHealthStep targets hPred ω₁ i ≤ mpcPerturbedHealthStep targets hPred ω₂ i := by
  classical
  simp only [mpcPerturbedHealthStep_apply]; split_ifs
  · exact max_le_max_right 0 (add_le_add_right hω _)
  · exact min_le_min_right 0 (add_le_add_right hω _)

/-- Coordinatewise $1$-Lipschitz nonexpansiveness of the clamped post-session health observation
with respect to the noise vector $\omega_t$. -/
theorem abs_mpcPerturbedHealthStep_sub_le (targets : Set (Fin K)) (hPred ω₁ ω₂ : Fin K → ℝ)
    (i : Fin K) :
    |mpcPerturbedHealthStep targets hPred ω₁ i - mpcPerturbedHealthStep targets hPred ω₂ i| ≤
      |ω₁ i - ω₂ i| := by
  classical
  simp only [mpcPerturbedHealthStep_apply]; rw [abs_le]
  have h1 := neg_abs_le (ω₁ i - ω₂ i); have h2 := le_abs_self (ω₁ i - ω₂ i)
  have h3 := abs_nonneg (ω₁ i - ω₂ i)
  split_ifs
  · rcases le_total 0 (hPred i + ω₁ i) with ha | ha <;>
      rcases le_total 0 (hPred i + ω₂ i) with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;> exact ⟨by linarith, by linarith⟩
  · rcases le_total (hPred i + ω₁ i) 0 with ha | ha <;>
      rcases le_total (hPred i + ω₂ i) 0 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> exact ⟨by linarith, by linarith⟩

/-- Multi-session perturbed health trajectory predicate: at every session $t$, the realized true
health $h_t$ equals `mpcPerturbedHealthStep` applied to $\hat{h}_t = f_t(h_{t-1}, d_t)$ and
disturbance $\omega_t$. -/
def IsPerturbedHealthTrajectory (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (ω d h : Fin T → Fin K → ℝ) : Prop :=
  ∀ t : Fin T, h t = mpcPerturbedHealthStep targets (fModel t (prevHealth h₀ h t) (d t)) (ω t)

/-- Definitional unfolding of `IsPerturbedHealthTrajectory`. -/
theorem isPerturbedHealthTrajectory_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (ω d h : Fin T → Fin K → ℝ) :
    IsPerturbedHealthTrajectory targets h₀ fModel ω d h = ∀ t : Fin T,
      h t = mpcPerturbedHealthStep targets (fModel t (prevHealth h₀ h t) (d t)) (ω t) := by rfl

@[simp, grind =]
theorem isPerturbedHealthTrajectory_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (ω d h : Fin T → Fin K → ℝ) :
    IsPerturbedHealthTrajectory targets h₀ fModel ω d h ↔ ∀ t : Fin T,
      h t = mpcPerturbedHealthStep targets (fModel t (prevHealth h₀ h t) (d t)) (ω t) := Iff.rfl

/-- Bridge expressing `IsPerturbedHealthTrajectory` as `IsHealthTrajectory` under the composed
perturbed transition map. -/
theorem isPerturbedHealthTrajectory_iff_isHealthTrajectory (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (fModel : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (ω d h : Fin T → Fin K → ℝ) :
    IsPerturbedHealthTrajectory targets h₀ fModel ω d h ↔ IsHealthTrajectory h₀
      (fun t hPrev u ↦ mpcPerturbedHealthStep targets (fModel t hPrev u) (ω t)) d h := by
  rw [isPerturbedHealthTrajectory_iff, isHealthTrajectory_iff]

private theorem sum_fin20 {M : Type*} [AddCommMonoid M] (g : Fin (2 - (0 : Fin 2).val) → M) :
    ∑ k, g k = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := Fin.sum_univ_two g

private theorem sum_fin21 {M : Type*} [AddCommMonoid M] (g : Fin (2 - (1 : Fin 2).val) → M) :
    ∑ k, g k = g ⟨0, by decide⟩ := Fin.sum_univ_one g

/-- **Non-vacuity witness for adaptive closed-loop MPC under stochastic perturbation**: for
$T = 2$ sessions, $K = 2$ structures (target $0 \in \mathcal{T}$ and OAR $1 \notin \mathcal{T}$),
$n = 2$ coupled beams, nonlinear LQ health dynamics ($\alpha = \beta = (1, 1) > 0$), soft-penalty
weight $\eta = 10^4$, and nonzero disturbance $\omega_0 = (9/16, -1/16)$ after session $0$, there
exist strictly positive executed beams `bExec` and doses `dExec` forming a global
`IsClosedLoopMpcExecution` that adapts `bExec 1` upward to keep all realized health trajectories
within `H`, whereas the unadapted initial plan violates `H` at session $1$. -/
theorem exists_nondegenerate_closedLoopMpcExecution :
    let targets : Set (Fin 2) := {0}
    let h₀ : Fin 2 → ℝ := ![2, 0]
    let ATrue : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1], ![0, 1]]
    let B : Fin 2 → Fin 2 → EReal := fun _ j ↦ if j = 0 then ((1 / 4 : ℝ) : EReal) else (1 : ℝ)
    let D : Fin 2 → Fin 2 → EReal := fun _ _ ↦ (2 : ℝ)
    let H : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![2, -2] else ![1 / 2, -2]
    let ξ : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![36, 2] else ![18, 1]
    let φ : Fin 2 → (Fin 2 → ℝ) → EReal := fun t d ↦ (quadDosePenalty 0 (ξ t) d : EReal)
    let ψ : Fin 2 → (Fin 2 → ℝ) → EReal := fun _ h ↦ ((10 * h 0 - h 1 : ℝ) : EReal)
    let ω : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![9 / 16, -1 / 16] else 0
    let bNaive : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let dNaive : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 / 2 else 1 / 4
    let hPlan₀ : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![5 / 4, -5 / 16] else ![1 / 2, -5 / 8]
    let bExec : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1 / 4, 1 / 4] else ![1 / 4, 1 / 2]
    let dExec : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1 / 2, 1 / 4] else ![3 / 4, 1 / 2]
    let hTrue : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![29 / 16, -3 / 8] else ![1 / 2, -9 / 8]
    (∀ t j, 0 < bExec t j) ∧ (∀ t i, 0 < dExec t i) ∧ ω 0 ≠ 0 ∧
    IsMpcSolution targets 0 φ ψ 10000 H h₀ (lqHealthStep ![1, 1] ![1, 1] 0) (ATrue 0) B D
      bNaive dNaive hPlan₀ ∧
    IsPerturbedHealthTrajectory targets h₀ (fun _ ↦ lqHealthStep ![1, 1] ![1, 1] 0) ω dExec hTrue ∧
    IsClosedLoopMpcExecution targets φ ψ 10000 H h₀ hTrue
      (fun _ ↦ lqHealthStep ![1, 1] ![1, 1] 0) ATrue B D bExec ∧
    IsHealthBounded targets (fun t i ↦ (H t i : EReal)) hTrue ∧
    0 < violationPenalty targets (H 1)
      (mpcPerturbedHealthStep targets (lqHealthStep ![1, 1] ![1, 1] 0 (hTrue 0) (dNaive 1))
        (ω 1)) := by
  intro targets h₀ ATrue B D H ξ φ ψ ω bNaive dNaive hPlan₀ bExec dExec hTrue
  have hSol0 : IsMpcSolution targets 0 φ ψ 10000 H h₀ (lqHealthStep ![1, 1] ![1, 1] 0) (ATrue 0)
      B D bNaive dNaive hPlan₀ := by
    rw [isMpcSolution_iff]; refine ⟨?_, ?_⟩
    · rw [isMpcFeasible_iff, isDoseBounded_iff, isBeamBounded_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isHealthTrajectory_iff]; intro k; ext i; fin_cases k <;> fin_cases i <;>
          simp [hPlan₀, dNaive, prevHealth_def, h₀] <;> norm_num
      · intro k; ext i; fin_cases k <;> fin_cases i <;> simp [dNaive, bNaive, ATrue] <;> norm_num
      · intro k i; fin_cases k <;> fin_cases i <;>
          exact ⟨by norm_num [dNaive], EReal.coe_le_coe_iff.mpr (by norm_num [dNaive])⟩
      · intro k j; fin_cases k <;> fin_cases j <;>
          exact ⟨by norm_num [bNaive], EReal.coe_le_coe_iff.mpr (by norm_num [bNaive, B])⟩
    · intro b d h hfeas
      rw [isMpcFeasible_iff, isBeamBounded_iff] at hfeas; rcases hfeas with ⟨htraj, hdA, _, hB⟩
      let k0 : Fin (2 - (0 : Fin 2).val) := ⟨0, by decide⟩
      let k1 : Fin (2 - (0 : Fin 2).val) := ⟨1, by decide⟩
      have hh := (isHealthTrajectory_iff _ _ _ _).mp htraj
      have hh00 := congrFun (hh k0) 0; have hh01 := congrFun (hh k0) 1
      have hh10 := congrFun (hh k1) 0; have hh11 := congrFun (hh k1) 1
      rw [prevHealth_of_val_eq_zero h₀ h rfl] at hh00 hh01
      rw [prevHealth_of_val_pos h₀ h (by decide)] at hh10 hh11
      have hk10 : (⟨k1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k1.val 1) k1.isLt⟩ :
          Fin (2 - (0 : Fin 2).val)) = k0 := rfl
      rw [hk10] at hh10 hh11
      simp only [lqHealthStep_apply, h₀, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        one_mul, add_zero] at hh00 hh01 hh10 hh11
      have hd00 := congrFun (hdA k0) 0; have hd01 := congrFun (hdA k0) 1
      have hd10 := congrFun (hdA k1) 0; have hd11 := congrFun (hdA k1) 1
      simp only [doseMap_apply, ATrue, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, zero_add] at hd00 hd01 hd10 hd11
      have hb00 : b k0 0 ≤ 1 / 4 := by simpa [B] using EReal.coe_le_coe_iff.mp (hB k0 0).2
      have hb10 : b k1 0 ≤ 1 / 4 := by simpa [B] using EReal.coe_le_coe_iff.mp (hB k1 0).2
      have hidx0 : mpcSuffixIdx (0 : Fin 2) k0 = 0 := rfl
      have hidx1 : mpcSuffixIdx (0 : Fin 2) k1 = 1 := rfl
      have hv_nn0 := violationPenalty_nonneg targets (H 0) (h k0)
      have hv_nn1 := violationPenalty_nonneg targets (H 1) (h k1)
      rw [violationPenalty_apply, Fin.sum_univ_two] at hv_nn0 hv_nn1
      simp only [posPart_apply] at hv_nn0 hv_nn1
      have hv0 : violationPenalty targets (H 0) (hPlan₀ k0) = 0 := by
        simp only [violationPenalty_apply, Fin.sum_univ_two, targets, Set.mem_singleton_iff,
          posPart_apply, H, ↓reduceIte]; change max (5 / 4 - 2) 0 +
          (if (1 : Fin 2) = 0 then _ else max (-2 - (-5 / 16)) 0) = 0; norm_num
      have hv1 : violationPenalty targets (H 1) (hPlan₀ k1) = 0 := by
        simp only [violationPenalty_apply, Fin.sum_univ_two, targets, Set.mem_singleton_iff,
          posPart_apply, H]; change max (1 / 2 - (if (1 : Fin 2) = 0 then 2 else 1 / 2)) 0 +
          (if (1 : Fin 2) = 0 then _ else max (-2 - (-5 / 8)) 0) = 0; norm_num
      change mpcObjective targets 0 (fun t x ↦ (quadDosePenalty 0 (ξ t) x : EReal))
          (fun _ x ↦ ((10 * x 0 - x 1 : ℝ) : EReal)) 10000 H dNaive hPlan₀ ≤
        mpcObjective targets 0 (fun t x ↦ (quadDosePenalty 0 (ξ t) x : EReal))
          (fun _ x ↦ ((10 * x 0 - x 1 : ℝ) : EReal)) 10000 H d h
      rw [mpcObjective_coe, mpcObjective_coe, EReal.coe_le_coe_iff]
      simp only [sum_fin20]
      change quadDosePenalty 0 (ξ (mpcSuffixIdx 0 k0)) (dNaive k0) +
          quadDosePenalty 0 (ξ (mpcSuffixIdx 0 k1)) (dNaive k1) +
        (10 * hPlan₀ k0 0 - hPlan₀ k0 1 + (10 * hPlan₀ k1 0 - hPlan₀ k1 1)) +
        10000 * (violationPenalty targets (H (mpcSuffixIdx 0 k0)) (hPlan₀ k0) +
          violationPenalty targets (H (mpcSuffixIdx 0 k1)) (hPlan₀ k1)) ≤
        quadDosePenalty 0 (ξ (mpcSuffixIdx 0 k0)) (d k0) +
          quadDosePenalty 0 (ξ (mpcSuffixIdx 0 k1)) (d k1) +
        (10 * h k0 0 - h k0 1 + (10 * h k1 0 - h k1 1)) +
        10000 * (violationPenalty targets (H (mpcSuffixIdx 0 k0)) (h k0) +
          violationPenalty targets (H (mpcSuffixIdx 0 k1)) (h k1))
      have huv0 : d k0 0 - 1 / 4 ≤ d k0 1 := by linarith
      have huv1 : d k1 0 - 1 / 4 ≤ d k1 1 := by linarith
      have hdN0 : dNaive k0 = ![1 / 2, 1 / 4] := by ext i; fin_cases i <;> rfl
      have hhP0 : hPlan₀ k0 = ![5 / 4, -5 / 16] := rfl
      have hhP1 : hPlan₀ k1 = ![1 / 2, -5 / 8] := rfl
      rw [hidx0, hidx1, hv0, hv1, hdN0, hhP0, hhP1]
      simp only [quadDosePenalty_apply, Fin.sum_univ_two, Pi.zero_apply, zero_mul, zero_add, ξ,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, hh00, hh01, hh10, hh11]
      norm_num
      nlinarith [sq_nonneg (d k0 0 - 1 / 2), sq_nonneg (d k0 1 - 1 / 4),
        sq_nonneg (d k1 0 - 1 / 2), sq_nonneg (d k1 1 - 1 / 4)]
  have hSol1 : IsMpcSolution targets 1 φ ψ 10000 H (hTrue 0) (lqHealthStep ![1, 1] ![1, 1] 0)
      (ATrue 1) B D (fun _ ↦ ![1 / 4, 1 / 2]) (fun _ ↦ ![3 / 4, 1 / 2])
      (fun _ ↦ ![1 / 2, -9 / 8]) := by
    rw [isMpcSolution_iff]; refine ⟨?_, ?_⟩
    · rw [isMpcFeasible_iff, isDoseBounded_iff, isBeamBounded_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isHealthTrajectory_iff]; intro k; ext i; fin_cases k; fin_cases i <;>
          simp [prevHealth_def, hTrue] <;> norm_num
      · intro k; ext i; fin_cases k; fin_cases i <;> simp [ATrue]; norm_num
      · intro k i; fin_cases k; fin_cases i <;>
          exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
      · intro k j; fin_cases k; fin_cases j <;>
          exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num [B])⟩
    · intro b d h hfeas
      rw [isMpcFeasible_iff, isDoseBounded_iff, isBeamBounded_iff] at hfeas
      rcases hfeas with ⟨htraj, hdA, hD, hB⟩
      let w0 : Fin (2 - (1 : Fin 2).val) := ⟨0, by decide⟩
      have hh0 := congrFun ((isHealthTrajectory_iff _ _ _ _).mp htraj w0) 0
      have hh1 := congrFun ((isHealthTrajectory_iff _ _ _ _).mp htraj w0) 1
      rw [prevHealth_of_val_eq_zero (hTrue 0) h rfl] at hh0 hh1
      simp only [lqHealthStep_apply, hTrue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, one_mul, add_zero] at hh0 hh1
      have hd0 := congrFun (hdA w0) 0; have hd1 := congrFun (hdA w0) 1
      simp only [doseMap_apply, ATrue, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, zero_add] at hd0 hd1
      have hu_nn : 0 ≤ d w0 0 := (hD w0 0).1; have hv_nn : 0 ≤ d w0 1 := (hD w0 1).1
      have hb0 : b w0 0 ≤ 1 / 4 := by simpa [B] using EReal.coe_le_coe_iff.mp (hB w0 0).2
      have huv : d w0 0 - 1 / 4 ≤ d w0 1 := by linarith
      change mpcObjective targets (1 : Fin 2) (fun t x ↦ (quadDosePenalty 0 (ξ t) x : EReal))
          (fun _ x ↦ ((10 * x 0 - x 1 : ℝ) : EReal)) 10000 H
          (fun _ ↦ ![3 / 4, 1 / 2]) (fun _ ↦ ![1 / 2, -9 / 8]) ≤
        mpcObjective targets (1 : Fin 2) (fun t x ↦ (quadDosePenalty 0 (ξ t) x : EReal))
          (fun _ x ↦ ((10 * x 0 - x 1 : ℝ) : EReal)) 10000 H d h
      rw [mpcObjective_coe, mpcObjective_coe, EReal.coe_le_coe_iff]
      simp only [sum_fin21]
      change quadDosePenalty 0 (ξ (mpcSuffixIdx 1 w0)) ![3 / 4, 1 / 2] +
          (10 * (![1 / 2, -9 / 8] : Fin 2 → ℝ) 0 - (![1 / 2, -9 / 8] : Fin 2 → ℝ) 1) +
          10000 * violationPenalty targets (H (mpcSuffixIdx 1 w0)) ![1 / 2, -9 / 8] ≤
        quadDosePenalty 0 (ξ (mpcSuffixIdx 1 w0)) (d w0) +
          (10 * h w0 0 - h w0 1) +
          10000 * violationPenalty targets (H (mpcSuffixIdx 1 w0)) (h w0)
      have hidx : mpcSuffixIdx (1 : Fin 2) w0 = 1 := rfl
      rw [hidx]
      simp only [quadDosePenalty_apply, Fin.sum_univ_two, violationPenalty_apply,
        targets, Set.mem_singleton_iff, posPart_apply, Pi.zero_apply, zero_mul, zero_add, ξ, H,
        Matrix.cons_val_zero, Matrix.cons_val_one, hh0, hh1]
      norm_num
      have hm0_nn : 0 ≤ max (29 / 16 - d w0 0 - d w0 0 ^ 2 - 1 / 2) 0 := le_max_right _ 0
      have hm0_le : 21 / 16 - d w0 0 - d w0 0 ^ 2 ≤
          max (29 / 16 - d w0 0 - d w0 0 ^ 2 - 1 / 2) 0 :=
        (by ring_nf : 21 / 16 - d w0 0 - d w0 0 ^ 2 =
          29 / 16 - d w0 0 - d w0 0 ^ 2 - 1 / 2) ▸ le_max_left _ 0
      have hm1_nn : 0 ≤ max (-2 - (-3 / 8 - d w0 1 - d w0 1 ^ 2)) 0 := le_max_right _ 0
      rcases le_or_gt (3 / 4 : ℝ) (d w0 0) with hu34 | hu34
      · nlinarith [sq_nonneg (d w0 0 - 3 / 4), sq_nonneg (d w0 1 - 1 / 2)]
      · rcases le_or_gt (1 / 4 : ℝ) (d w0 0) with hu14 | hu14
        · have hsq_v : (d w0 0 - 1 / 4) ^ 2 ≤ d w0 1 ^ 2 := by nlinarith
          nlinarith [mul_pos (by linarith : 0 < 3 / 4 - d w0 0)
            (by linarith : (0 : ℝ) < 35005 / 2 + 9990 * d w0 0)]
        · nlinarith [sq_nonneg (d w0 0), sq_nonneg (d w0 1)]
  refine ⟨fun t j ↦ by fin_cases t <;> fin_cases j <;> norm_num [bExec],
    fun t i ↦ by fin_cases t <;> fin_cases i <;> norm_num [dExec],
    fun h0 ↦ by have := congrFun h0 0; norm_num [ω] at this, hSol0, ?_, ?_, ?_, ?_⟩
  · rw [isPerturbedHealthTrajectory_iff]; intro t; ext i; fin_cases t <;> fin_cases i <;>
      simp [hTrue, dExec, ω, targets, prevHealth_def, h₀] <;> norm_num
  · rw [isClosedLoopMpcExecution_iff]; intro t₀; fin_cases t₀
    · exact ⟨bNaive, dNaive, hPlan₀, by simpa [prevHealth_def] using hSol0,
        by ext j; fin_cases j <;> simp [bExec, bNaive]⟩
    · exact ⟨fun _ ↦ ![1 / 4, 1 / 2], fun _ ↦ ![3 / 4, 1 / 2], fun _ ↦ ![1 / 2, -9 / 8],
        by simpa [prevHealth_def] using hSol1, by ext j; fin_cases j <;> simp [bExec]⟩
  · rw [isHealthBounded_coe_iff]
    refine ⟨fun t i hi ↦ ?_, fun t i hi ↦ ?_⟩ <;> fin_cases t <;> fin_cases i <;>
      simp [targets, hTrue, H] at hi ⊢ <;> norm_num
  · simp [violationPenalty_apply, Fin.sum_univ_two, targets, H, hTrue, dNaive, ω, posPart_apply]
    norm_num

end ClosedLoopAndStochastic

end Papers.arxiv_2105_01286
