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
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Sequential Convex Optimization via the Convex-Concave Procedure

This module formalizes Section 4 (``) of Fu, Xing, and Boyd
(arXiv:2105.01286v2), covering the nonconvexity of the relaxed target health dynamics constraint,
first-order majorization of the linear-quadratic (LQ) health transition, the slack-penalized
convex-concave procedure (CCP) subproblem, monotonic objective descent along sequential convex
optimization trajectories, finite-step stopping termination, and the 5-structure, 20-session,
1000-beam illustrative example.

## Main declarations

* `Papers.arxiv_2105_01286.not_convex_setOf_targetRelaxedConstraint_of_beta_pos` and
  `Papers.arxiv_2105_01286.exists_targetRelaxedConstraint_not_convex`: nonconvexity of the
  relaxed target dynamics constraint (6) (``) when $\beta_{t,i} > 0$.
* `Papers.arxiv_2105_01286.linTargetStep`: linearized target health transition $\hat f_t$ from
  Equation (7) (``), together with exact quadratic gap, majorization,
  tangency, zero-$\beta$ collapse, and affinity lemmas.
* `Papers.arxiv_2105_01286.totalSlackPenalty`, `Papers.arxiv_2105_01286.ccpSlackObjective`,
  `Papers.arxiv_2105_01286.IsCcpSlackFeasible`, and
  `Papers.arxiv_2105_01286.IsCcpSlackSolution`: slack-penalized convex subproblem (9)
  (``), constraint-set and epigraph convexity, and zero-slack recovery.
* `Papers.arxiv_2105_01286.IsCcpTrajectory`, `Papers.arxiv_2105_01286.exists_ccp_descent_step`,
  `Papers.arxiv_2105_01286.ccpTrajectory_obj_antitone`,
  `Papers.arxiv_2105_01286.IsCcpStopping`, and
  `Papers.arxiv_2105_01286.exists_ccpStopping_of_bddBelow`: Algorithm 4.1
  (``), majorization-minimization monotonic descent, and stopping criterion
  (10) (``).
* `Papers.arxiv_2105_01286.example1Targets`, `Papers.arxiv_2105_01286.example1InitHealth`,
  `Papers.arxiv_2105_01286.example1Alpha`, `Papers.arxiv_2105_01286.example1Beta`,
  `Papers.arxiv_2105_01286.example1Gamma`, `Papers.arxiv_2105_01286.example1HealthPenalty`,
  `Papers.arxiv_2105_01286.example1HealthBounds`, `Papers.arxiv_2105_01286.example1DosePenalty`,
  `Papers.arxiv_2105_01286.example1DoseBounds`, and
  `Papers.arxiv_2105_01286.example1BeamBounds`: illustrative example parameters and structural
  properties from Section 4.2 (``).

## Source correspondence

* Section 4.1 (``), Constraint (6) (``), Equation (7)
  (``), Equation (8) (``), Problem (9)
  (``), Algorithm 4.1 (``), and Stopping Criterion (10)
  (``).
* Section 4.2 (``), Figures 2 and 3 (``,
  ``).

## Formalization Notes

* None in Section 4 (in Constraint (6), nonconvexity specifically requires $\beta_{t,i} > 0$ on
  at least one target structure $i \in \mathcal{T}$, formalized in
  `not_convex_setOf_targetRelaxedConstraint_of_beta_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_01286

open Finset

/-! ### Section 4.1: Target Constraint Nonconvexity (6) and Linearized Dynamics (7) -/

section LinearizedDynamics

variable {T K : ℕ}

/-- Whenever $\beta_{t_0, i_0} > 0$ for some session $t_0$ and target structure
$i_0 \in \mathcal{T}$, the relaxed target health dynamics constraint set
$\{(d, h) \mid \forall t, \forall i \in \mathcal{T}, f_{t,i}(h_{t-1}, d_t) \le h_{t,i}\}$ is not
convex. -/
theorem not_convex_setOf_targetRelaxedConstraint_of_beta_pos
    (targets : Set (Fin K)) (h₀ : Fin K → ℝ) (α β γ : Fin T → Fin K → ℝ)
    (t₀ : Fin T) {i₀ : Fin K} (hi₀ : i₀ ∈ targets) (hβ : 0 < β t₀ i₀) :
    ¬ Convex ℝ {p : (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) |
      ∀ t : Fin T, ∀ i ∈ targets,
        lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ p.2 t) (p.1 t) i ≤ p.2 t i} := by
  classical
  intro hconv
  let fStep := fun t ↦ lqHealthStep (α t) (β t) (γ t)
  let d₁ : Fin T → Fin K → ℝ := 0
  let d₂ : Fin T → Fin K → ℝ := Function.update 0 t₀ (Function.update 0 i₀ 2)
  let h₁ := rolloutHealth h₀ fStep d₁
  let h₂ := rolloutHealth h₀ fStep d₂
  have hSpec₁ := (isHealthTrajectory_iff h₀ fStep d₁ h₁).mp (rolloutHealth_spec h₀ fStep d₁)
  have hSpec₂ := (isHealthTrajectory_iff h₀ fStep d₂ h₂).mp (rolloutHealth_spec h₀ fStep d₂)
  have hp₁ : (d₁, h₁) ∈ {p : (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) |
      ∀ t : Fin T, ∀ i ∈ targets,
        lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ p.2 t) (p.1 t) i ≤ p.2 t i} :=
    fun t i _ ↦ (congrFun (hSpec₁ t) i).symm.le
  have hp₂ : (d₂, h₂) ∈ {p : (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) |
      ∀ t : Fin T, ∀ i ∈ targets,
        lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ p.2 t) (p.1 t) i ≤ p.2 t i} :=
    fun t i _ ↦ (congrFun (hSpec₂ t) i).symm.le
  have hPreEq : ∀ m : ℕ, (hm : m < t₀.val) →
      h₁ ⟨m, Nat.lt_trans hm t₀.isLt⟩ = h₂ ⟨m, Nat.lt_trans hm t₀.isLt⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hne : (⟨0, Nat.lt_trans hm t₀.isLt⟩ : Fin T) ≠ t₀ :=
        Fin.ne_of_val_ne (Nat.ne_of_lt hm)
      rw [hSpec₁, hSpec₂, prevHealth_of_val_eq_zero h₀ h₁ rfl, prevHealth_of_val_eq_zero h₀ h₂ rfl]
      simp [d₁, d₂, Function.update_of_ne hne]
    | succ r ihr =>
      intro hm
      have hne : (⟨r + 1, Nat.lt_trans hm t₀.isLt⟩ : Fin T) ≠ t₀ :=
        Fin.ne_of_val_ne (Nat.ne_of_lt hm)
      rw [hSpec₁, hSpec₂, prevHealth_of_val_pos h₀ h₁ (Nat.succ_pos r),
        prevHealth_of_val_pos h₀ h₂ (Nat.succ_pos r)]
      simp only [Nat.add_sub_cancel, ihr (Nat.lt_of_succ_lt hm), d₁, d₂, Function.update_of_ne hne,
        Pi.zero_apply]
  have hPrevEq : prevHealth h₀ h₂ t₀ = prevHealth h₀ h₁ t₀ := by
    by_cases ht₀ : t₀.val = 0
    · rw [prevHealth_of_val_eq_zero h₀ h₂ ht₀, prevHealth_of_val_eq_zero h₀ h₁ ht₀]
    · have hpos : 0 < t₀.val := Nat.pos_of_ne_zero ht₀
      rw [prevHealth_of_val_pos h₀ h₂ hpos, prevHealth_of_val_pos h₀ h₁ hpos]
      exact (hPreEq (t₀.val - 1) (Nat.sub_lt hpos Nat.one_pos)).symm
  have hmid := hconv hp₁ hp₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) t₀ i₀ hi₀
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hmid
  rw [prevHealth_combo h₀ h₁ h₂ (by norm_num) t₀, hPrevEq] at hmid
  have hd₁0 : d₁ t₀ i₀ = 0 := rfl
  have hd₂0 : d₂ t₀ i₀ = 2 := by simp [d₂]
  have hh₁0 : h₁ t₀ i₀ = prevHealth h₀ h₁ t₀ i₀ + γ t₀ i₀ := by
    have := congrFun (hSpec₁ t₀) i₀; simp only [fStep, lqHealthStep_apply, hd₁0] at this; linarith
  have hh₂0 : h₂ t₀ i₀ = prevHealth h₀ h₁ t₀ i₀ - 2 * α t₀ i₀ - 4 * β t₀ i₀ + γ t₀ i₀ := by
    have := congrFun (hSpec₂ t₀) i₀
    simp only [fStep, lqHealthStep_apply, hPrevEq, hd₂0] at this; linarith
  simp only [lqHealthStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd₁0, hd₂0, hh₁0,
    hh₂0] at hmid
  linarith

/-- Single-session, single-target witness demonstrating that the relaxed target health dynamics
constraint set is nonconvex when $\beta > 0$. -/
theorem exists_targetRelaxedConstraint_not_convex :
    ∃ (targets : Set (Fin 1)) (h₀ : Fin 1 → ℝ) (α β γ : Fin 1 → Fin 1 → ℝ),
      (∀ t i, 0 ≤ β t i) ∧ ¬ Convex ℝ {p : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) |
        ∀ t : Fin 1, ∀ i ∈ targets,
          lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ p.2 t) (p.1 t) i ≤ p.2 t i} :=
  ⟨{0}, 0, 0, fun _ _ ↦ 1, 0, fun _ _ ↦ by norm_num,
    not_convex_setOf_targetRelaxedConstraint_of_beta_pos {0} 0 0 (fun _ _ ↦ 1) 0 0
      (Set.mem_singleton 0) (by norm_num)⟩

/-- First-order Taylor linearization
$\hat f_{t,i}(h_{t-1}, d_t; d_t^{\mathrm{ref}}) = h_{t-1,i} - \alpha_{t,i} d_{t,i} -
\beta_{t,i} d_{t,i}^{\mathrm{ref}} (2 d_{t,i} - d_{t,i}^{\mathrm{ref}}) + \gamma_{t,i}$ of the
linear-quadratic health transition map around reference dose $d_t^{\mathrm{ref}} \in \mathbb{R}^K$.
-/
def linTargetStep (α β γ hPrev d dRef : Fin K → ℝ) : Fin K → ℝ :=
  fun i ↦ hPrev i - α i * d i - β i * dRef i * (2 * d i - dRef i) + γ i

/-- Definitional unfolding of `linTargetStep`. -/
theorem linTargetStep_def (α β γ hPrev d dRef : Fin K → ℝ) :
    linTargetStep α β γ hPrev d dRef =
      fun i ↦ hPrev i - α i * d i - β i * dRef i * (2 * d i - dRef i) + γ i := by rfl

@[simp, grind =]
theorem linTargetStep_apply (α β γ hPrev d dRef : Fin K → ℝ) (i : Fin K) :
    linTargetStep α β γ hPrev d dRef i =
      hPrev i - α i * d i - β i * dRef i * (2 * d i - dRef i) + γ i := by rfl

/-- Exact quadratic gap identity:
$\hat f_{t,i}(h_{t-1}, d_t; d_t^{\mathrm{ref}}) - f_{t,i}(h_{t-1}, d_t) =
\beta_{t,i} (d_{t,i} - d_{t,i}^{\mathrm{ref}})^2$. -/
theorem linTargetStep_sub_lqHealthStep (α β γ hPrev d dRef : Fin K → ℝ) (i : Fin K) :
    linTargetStep α β γ hPrev d dRef i - lqHealthStep α β γ hPrev d i =
      β i * (d i - dRef i) ^ 2 := by
  simp only [linTargetStep_apply, lqHealthStep_apply]; ring

/-- When $\beta_{t,i} \ge 0$, the linearized dynamics function $\hat f_{t,i}$ majorizes the exact
linear-quadratic transition function $f_{t,i}$. -/
theorem lqHealthStep_le_linTargetStep (α β γ hPrev d dRef : Fin K → ℝ) {i : Fin K}
    (hβ : 0 ≤ β i) :
    lqHealthStep α β γ hPrev d i ≤ linTargetStep α β γ hPrev d dRef i := by
  have hgap := linTargetStep_sub_lqHealthStep α β γ hPrev d dRef i
  have hnonneg : 0 ≤ β i * (d i - dRef i) ^ 2 := by positivity
  linarith

/-- Tangency at the linearization point: `linTargetStep` at $d = d^{\mathrm{ref}}$ equals
`lqHealthStep`. -/
theorem linTargetStep_self (α β γ hPrev dRef : Fin K → ℝ) :
    linTargetStep α β γ hPrev dRef dRef = lqHealthStep α β γ hPrev dRef := by
  ext i; simp only [linTargetStep_apply, lqHealthStep_apply]; ring

/-- Zero-$\beta$ collapse: when $\beta = 0$, `linTargetStep` coincides with `lqHealthStep`. -/
theorem linTargetStep_zero_beta (α γ hPrev d dRef : Fin K → ℝ) :
    linTargetStep α 0 γ hPrev d dRef = lqHealthStep α 0 γ hPrev d := by
  ext i; simp [linTargetStep_apply, lqHealthStep_apply]

/-- Joint affinity of `linTargetStep` in $(h_{\mathrm{prev}}, d)$ whenever $a + b = 1$. -/
theorem linTargetStep_combo (α β γ h₁ h₂ d₁ d₂ dRef : Fin K → ℝ) {a b : ℝ} (hab : a + b = 1) :
    linTargetStep α β γ (a • h₁ + b • h₂) (a • d₁ + b • d₂) dRef =
      a • linTargetStep α β γ h₁ d₁ dRef + b • linTargetStep α β γ h₂ d₂ dRef := by
  ext i
  simp only [linTargetStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]; ring

/-- Monotonicity of `linTargetStep` in the previous-session health status $h_{t-1,i}$. -/
theorem linTargetStep_mono_prev (α β γ : Fin K → ℝ) {hPrev₁ hPrev₂ : Fin K → ℝ}
    (d dRef : Fin K → ℝ) {i : Fin K} (hh : hPrev₁ i ≤ hPrev₂ i) :
    linTargetStep α β γ hPrev₁ d dRef i ≤ linTargetStep α β γ hPrev₂ d dRef i := by
  simp only [linTargetStep_apply]; linarith

end LinearizedDynamics

/-! ### Section 4.1: Slack-Penalized Convex-Concave Subproblem (9) -/

section CcpSlackSubproblem

variable {T K n : ℕ}

/-- Cumulative $\ell_1$ slack penalty $\sum_{t=1}^T \mathbf{1}^T \delta_t =
\sum_{t=1}^T \sum_{i=1}^K \delta_{t,i}$ across all sessions and structures. -/
def totalSlackPenalty (δ : Fin T → Fin K → ℝ) : ℝ := ∑ t : Fin T, ∑ i : Fin K, δ t i

/-- Definitional unfolding of `totalSlackPenalty`. -/
theorem totalSlackPenalty_def (δ : Fin T → Fin K → ℝ) :
    totalSlackPenalty δ = ∑ t : Fin T, ∑ i : Fin K, δ t i := by rfl

@[simp, grind =]
theorem totalSlackPenalty_apply (δ : Fin T → Fin K → ℝ) :
    totalSlackPenalty δ = ∑ t : Fin T, ∑ i : Fin K, δ t i := by rfl

@[grind =]
theorem totalSlackPenalty_zero : totalSlackPenalty (0 : Fin T → Fin K → ℝ) = 0 := by
  simp [totalSlackPenalty_apply]

/-- Additivity of `totalSlackPenalty`. -/
theorem totalSlackPenalty_add (δ₁ δ₂ : Fin T → Fin K → ℝ) :
    totalSlackPenalty (δ₁ + δ₂) = totalSlackPenalty δ₁ + totalSlackPenalty δ₂ := by
  simp only [totalSlackPenalty_apply, Pi.add_apply, sum_add_distrib]

/-- Scalar homogeneity of `totalSlackPenalty`. -/
theorem totalSlackPenalty_smul (c : ℝ) (δ : Fin T → Fin K → ℝ) :
    totalSlackPenalty (c • δ) = c * totalSlackPenalty δ := by
  simp only [totalSlackPenalty_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]

/-- Nonnegativity of `totalSlackPenalty` for componentwise nonnegative slack $\delta \ge 0$. -/
theorem totalSlackPenalty_nonneg {δ : Fin T → Fin K → ℝ} (hδ : ∀ t i, 0 ≤ δ t i) :
    0 ≤ totalSlackPenalty δ := by
  rw [totalSlackPenalty_apply]; exact sum_nonneg fun t _ ↦ sum_nonneg fun i _ ↦ hδ t i

/-- For componentwise nonnegative slack $\delta \ge 0$, `totalSlackPenalty δ = 0` iff $\delta = 0$.
-/
theorem totalSlackPenalty_eq_zero_iff {δ : Fin T → Fin K → ℝ} (hδ : ∀ t i, 0 ≤ δ t i) :
    totalSlackPenalty δ = 0 ↔ δ = 0 := by
  rw [totalSlackPenalty_apply, sum_eq_zero_iff_of_nonneg (fun t _ ↦ sum_nonneg fun i _ ↦ hδ t i)]
  refine ⟨fun h ↦ funext fun t ↦ funext fun i ↦
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ hδ t j).mp (h t (mem_univ t)) i (mem_univ i), ?_⟩
  rintro rfl; simp

/-- Convexity of the linear cumulative slack functional `totalSlackPenalty` on $(\mathbb{R}^K)^T$.
-/
theorem convexOn_totalSlackPenalty :
    ConvexOn ℝ Set.univ (totalSlackPenalty : (Fin T → Fin K → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  rw [totalSlackPenalty_add, totalSlackPenalty_smul, totalSlackPenalty_smul]
  simp only [smul_eq_mul, le_refl]

/-- Slack-penalized convex-concave subproblem objective
$\sum_{t=1}^T \phi_t(d_t) + \sum_{t=1}^T \psi_t(h_t) + \lambda \sum_{t=1}^T \mathbf{1}^T \delta_t$
in $\overline{\mathbb{R}}$. -/
def ccpSlackObjective (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (d h δ : Fin T → Fin K → ℝ) : EReal :=
  totalObjective φ ψ d h + ((lam * totalSlackPenalty δ : ℝ) : EReal)

/-- Definitional unfolding of `ccpSlackObjective`. -/
theorem ccpSlackObjective_def (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (d h δ : Fin T → Fin K → ℝ) : ccpSlackObjective φ ψ lam d h δ =
      totalObjective φ ψ d h + ((lam * totalSlackPenalty δ : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem ccpSlackObjective_apply (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (d h δ : Fin T → Fin K → ℝ) : ccpSlackObjective φ ψ lam d h δ =
      totalObjective φ ψ d h + ((lam * totalSlackPenalty δ : ℝ) : EReal) := by rfl

/-- Real-valued specialization of `ccpSlackObjective`. -/
theorem ccpSlackObjective_coe (φ ψ : Fin T → (Fin K → ℝ) → ℝ) (lam : ℝ)
    (d h δ : Fin T → Fin K → ℝ) :
    ccpSlackObjective (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal)) lam d h δ =
      (((∑ t : Fin T, φ t (d t)) + (∑ t : Fin T, ψ t (h t)) +
        lam * totalSlackPenalty δ : ℝ) : EReal) := by
  rw [ccpSlackObjective_apply, totalObjective_coe, ← EReal.coe_add]

/-- At zero slack $\delta = 0$, `ccpSlackObjective` reduces to `totalObjective`. -/
@[grind =]
theorem ccpSlackObjective_zero_slack (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (d h : Fin T → Fin K → ℝ) : ccpSlackObjective φ ψ lam d h 0 = totalObjective φ ψ d h := by
  rw [ccpSlackObjective_apply, totalSlackPenalty_zero, mul_zero, EReal.coe_zero, add_zero]

/-- Feasibility predicate for the linearized slack-penalized convex subproblem around reference
dose trajectory $d^{\mathrm{ref}}$. -/
def IsCcpSlackFeasible (targets : Set (Fin K)) (h₀ : Fin K → ℝ) (α β γ dRef : Fin T → Fin K → ℝ)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ) (d h δ : Fin T → Fin K → ℝ) : Prop :=
  (∀ t : Fin T, ∀ i ∈ targets,
    h t i = linTargetStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) (dRef t) i - δ t i) ∧
  (∀ t : Fin T, ∀ i : Fin K, 0 ≤ δ t i) ∧
  (∀ t : Fin T, ∀ i ∉ targets,
    h t i ≤ lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) i) ∧
  IsHealthBounded targets H h ∧ (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧
  IsDoseBounded D d ∧ IsBeamBounded B b

/-- Definitional unfolding of `IsCcpSlackFeasible`. -/
theorem isCcpSlackFeasible_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (α β γ dRef : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (b : Fin T → Fin n → ℝ) (d h δ : Fin T → Fin K → ℝ) :
    IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h δ =
      ((∀ t : Fin T, ∀ i ∈ targets,
        h t i = linTargetStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) (dRef t) i - δ t i) ∧
      (∀ t : Fin T, ∀ i : Fin K, 0 ≤ δ t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets,
        h t i ≤ lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) i) ∧
      IsHealthBounded targets H h ∧ (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧
      IsDoseBounded D d ∧ IsBeamBounded B b) := by rfl

@[simp, grind =]
theorem isCcpSlackFeasible_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (α β γ dRef : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (b : Fin T → Fin n → ℝ) (d h δ : Fin T → Fin K → ℝ) :
    IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h δ ↔
      (∀ t : Fin T, ∀ i ∈ targets,
        h t i = linTargetStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) (dRef t) i - δ t i) ∧
      (∀ t : Fin T, ∀ i : Fin K, 0 ≤ δ t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets,
        h t i ≤ lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) i) ∧
      IsHealthBounded targets H h ∧ (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧
      IsDoseBounded D d ∧ IsBeamBounded B b := Iff.rfl

/-- When $\beta_{t,i} \ge 0$ for all organs-at-risk $i \notin \mathcal{T}$, the feasible set of
the linearized slack-penalized subproblem is convex. -/
theorem convex_setOf_isCcpSlackFeasible (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (α β γ dRef : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (hβ : ∀ t : Fin T, ∀ i ∉ targets, 0 ≤ β t i) :
    Convex ℝ {p : (Fin T → Fin n → ℝ) × (Fin T → Fin K → ℝ) ×
        (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) |
      IsCcpSlackFeasible targets h₀ α β γ dRef A B D H p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isCcpSlackFeasible_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hT₁, hδ₁, hO₁, hH₁, hdA₁, hD₁, hB₁⟩
  rcases hp₂ with ⟨hT₂, hδ₂, hO₂, hH₂, hdA₂, hD₂, hB₂⟩
  refine ⟨?_, fun t i ↦ add_nonneg (mul_nonneg ha (hδ₁ t i)) (mul_nonneg hb (hδ₂ t i)),
    convex_setOf_oarRelaxedConstraint targets h₀ α β γ hβ
      (x := (p₁.2.1, p₁.2.2.1)) hO₁ (y := (p₂.2.1, p₂.2.2.1)) hO₂ ha hb hab,
    convex_setOf_isHealthBounded targets H hH₁ hH₂ ha hb hab, ?_,
    convex_setOf_isDoseBounded D hD₁ hD₂ ha hb hab,
    convex_setOf_isBeamBounded B hB₁ hB₂ ha hb hab⟩
  · intro t i hi
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    rw [prevHealth_combo h₀ p₁.2.2.1 p₂.2.2.1 hab t]
    have hlin_i := congrFun (linTargetStep_combo (α t) (β t) (γ t)
      (prevHealth h₀ p₁.2.2.1 t) (prevHealth h₀ p₂.2.2.1 t) (p₁.2.1 t) (p₂.2.1 t) (dRef t) hab) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlin_i ⊢
    rw [hlin_i, hT₁ t i hi, hT₂ t i hi]; ring
  · intro t
    change a • p₁.2.1 t + b • p₂.2.1 t = doseMap (A t) (a • p₁.1 t + b • p₂.1 t)
    rw [doseMap_add, doseMap_smul, doseMap_smul, ← hdA₁ t, ← hdA₂ t]

private theorem ereal_le_sub_of_add_coe_le {x : EReal} {c r : ℝ}
    (h : x + (c : EReal) ≤ (r : EReal)) : x ≤ ((r - c : ℝ) : EReal) := by
  cases x using EReal.rec with
  | bot => exact bot_le
  | coe y => rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h; rw [EReal.coe_le_coe_iff]; linarith
  | top => rw [EReal.top_add_coe, top_le_iff] at h; exact absurd h (EReal.coe_ne_top _)

/-- When all session dose penalties $\phi_t$ and health penalties $\psi_t$ have convex epigraphs
and never take $-\infty$, `ccpSlackObjective φ ψ lam` has jointly convex epigraph. -/
theorem convex_epigraph_ccpSlackObjective {φ ψ : Fin T → (Fin K → ℝ) → EReal} (lam : ℝ)
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hφ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)})
    (hψ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : ((Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ)) × ℝ |
      ccpSlackObjective φ ψ lam p.1.1 p.1.2.1 p.1.2.2 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ccpSlackObjective_apply] at hp₁ hp₂ ⊢
  have hconv := convex_epigraph_totalObjective hφ_bot hψ_bot hφ hψ
    (x := ((p₁.1.1, p₁.1.2.1), p₁.2 - lam * totalSlackPenalty p₁.1.2.2))
    (ereal_le_sub_of_add_coe_le hp₁)
    (y := ((p₂.1.1, p₂.1.2.1), p₂.2 - lam * totalSlackPenalty p₂.1.2.2))
    (ereal_le_sub_of_add_coe_le hp₂) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hconv
  have hslack : lam * totalSlackPenalty (a • p₁.1.2.2 + b • p₂.1.2.2) =
      a * (lam * totalSlackPenalty p₁.1.2.2) + b * (lam * totalSlackPenalty p₂.1.2.2) := by
    rw [totalSlackPenalty_add, totalSlackPenalty_smul, totalSlackPenalty_smul]; ring
  refine (add_le_add hconv (le_refl
    ((lam * totalSlackPenalty (a • p₁.1.2.2 + b • p₂.1.2.2) : ℝ) : EReal))).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hslack]; linarith

/-- Global optimality predicate for the linearized slack-penalized convex subproblem around
reference dose trajectory $d^{\mathrm{ref}}$. -/
def IsCcpSlackSolution (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (h₀ : Fin K → ℝ) (α β γ dRef : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar δStar : Fin T → Fin K → ℝ) : Prop :=
  IsCcpSlackFeasible targets h₀ α β γ dRef A B D H bStar dStar hStar δStar ∧
  ∀ b d h δ, IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h δ →
    ccpSlackObjective φ ψ lam dStar hStar δStar ≤ ccpSlackObjective φ ψ lam d h δ

/-- Definitional unfolding of `IsCcpSlackSolution`. -/
theorem isCcpSlackSolution_def (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (lam : ℝ) (h₀ : Fin K → ℝ) (α β γ dRef : Fin T → Fin K → ℝ)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar δStar : Fin T → Fin K → ℝ) :
    IsCcpSlackSolution targets φ ψ lam h₀ α β γ dRef A B D H bStar dStar hStar δStar =
      (IsCcpSlackFeasible targets h₀ α β γ dRef A B D H bStar dStar hStar δStar ∧
      ∀ b d h δ, IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h δ →
        ccpSlackObjective φ ψ lam dStar hStar δStar ≤ ccpSlackObjective φ ψ lam d h δ) := by rfl

@[simp, grind =]
theorem isCcpSlackSolution_iff (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (lam : ℝ) (h₀ : Fin K → ℝ) (α β γ dRef : Fin T → Fin K → ℝ)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar δStar : Fin T → Fin K → ℝ) :
    IsCcpSlackSolution targets φ ψ lam h₀ α β γ dRef A B D H bStar dStar hStar δStar ↔
      IsCcpSlackFeasible targets h₀ α β γ dRef A B D H bStar dStar hStar δStar ∧
      ∀ b d h δ, IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h δ →
        ccpSlackObjective φ ψ lam dStar hStar δStar ≤ ccpSlackObjective φ ψ lam d h δ := Iff.rfl

/-- **Zero-slack recovery**: when $\beta_{t,i} \ge 0$ on targets $i \in \mathcal{T}$, any feasible
point of the linearized subproblem with zero slack ($\delta = 0$) satisfies `IsRelaxedFeasible`. -/
theorem IsCcpSlackFeasible.toIsRelaxedFeasible_of_zero_slack {targets : Set (Fin K)}
    {h₀ : Fin K → ℝ} {α β γ dRef : Fin T → Fin K → ℝ} {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D H : Fin T → Fin K → EReal} {b : Fin T → Fin n → ℝ}
    {d h : Fin T → Fin K → ℝ} (hfeas : IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h 0)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i) :
    IsRelaxedFeasible targets h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H b d h := by
  rw [isCcpSlackFeasible_iff] at hfeas
  rcases hfeas with ⟨hT, _, hO, hH, hdA, hD, hB⟩
  rw [isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff]
  refine ⟨⟨fun t i hi ↦ ?_, hO⟩, hH, hdA, hD, hB⟩
  have hTi := hT t i hi; simp only [Pi.zero_apply, sub_zero] at hTi
  exact hTi ▸ lqHealthStep_le_linTargetStep (α t) (β t) (γ t) (prevHealth h₀ h t) (d t) (dRef t)
    (hβ t i hi)

/-- Any feasible point of the linearized subproblem with `totalSlackPenalty δ = 0` satisfies
`IsRelaxedFeasible` when $\beta_{t,i} \ge 0$ on targets. -/
theorem IsCcpSlackFeasible.toIsRelaxedFeasible_of_totalSlackPenalty_eq_zero
    {targets : Set (Fin K)} {h₀ : Fin K → ℝ} {α β γ dRef : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {b : Fin T → Fin n → ℝ} {d h δ : Fin T → Fin K → ℝ}
    (hfeas : IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h δ)
    (hzero : totalSlackPenalty δ = 0) (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i) :
    IsRelaxedFeasible targets h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H b d h := by
  have hδ0 : δ = 0 := (totalSlackPenalty_eq_zero_iff
    ((isCcpSlackFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hfeas).2.1).mp hzero
  subst hδ0; exact hfeas.toIsRelaxedFeasible_of_zero_slack hβ

/-- Rolling out the exact LQ dynamics from a zero-slack feasible point yields an exact
optimal-control feasible trajectory whose objective is at most the subproblem objective. -/
theorem rolloutHealth_feasible_and_le_of_zero_slack
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {lam : ℝ}
    {h₀ : Fin K → ℝ} {α β γ dRef : Fin T → Fin K → ℝ} {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D H : Fin T → Fin K → EReal} {b : Fin T → Fin n → ℝ}
    {d h : Fin T → Fin K → ℝ} (hfeas : IsCcpSlackFeasible targets h₀ α β γ dRef A B D H b d h 0)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) :
    let hExact := rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) d
    IsOptimalControlFeasible targets h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H
      b d hExact ∧ totalObjective φ ψ d hExact ≤ ccpSlackObjective φ ψ lam d h 0 := by
  intro hExact
  obtain ⟨hExactFeas, hHealthLe⟩ := rolloutHealth_feasible_and_le_of_relaxedFeasible
    (hfeas.toIsRelaxedFeasible_of_zero_slack hβ) hmono
  refine ⟨hExactFeas, ?_⟩
  rw [ccpSlackObjective_zero_slack, totalObjective_apply, totalObjective_apply]
  exact add_le_add le_rfl hHealthLe

/-- Every feasible point $(b, d, h)$ of the exact LQ optimal control problem is feasible for the
linearized subproblem around its own dose trajectory $d^{\mathrm{ref}} = d$ with zero slack. -/
theorem IsOptimalControlFeasible.toIsCcpSlackFeasible_self
    {targets : Set (Fin K)} {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {b : Fin T → Fin n → ℝ} {d h : Fin T → Fin K → ℝ}
    (hfeas : IsOptimalControlFeasible targets h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H b d h) :
    IsCcpSlackFeasible targets h₀ α β γ d A B D H b d h 0 := by
  rw [isOptimalControlFeasible_iff, isHealthTrajectory_iff] at hfeas
  rcases hfeas with ⟨htraj, hH, hdA, hD, hB⟩
  rw [isCcpSlackFeasible_iff]
  refine ⟨fun t i _ ↦ ?_, fun _ _ ↦ le_rfl, fun t i _ ↦ (congrFun (htraj t) i).le, hH, hdA, hD, hB⟩
  rw [congrFun (linTargetStep_self (α t) (β t) (γ t) (prevHealth h₀ h t) (d t)) i,
    congrFun (htraj t) i]
  simp only [Pi.zero_apply, sub_zero]

end CcpSlackSubproblem

/-! ### Section 4.1: Sequential Convex Optimization Algorithm and Monotonic Descent -/

section SequentialConvexAlgorithm

variable {T K n : ℕ}

/-- Trajectory predicate for sequential convex optimization: starting from initial reference dose
$d^0 = d_{\mathrm{seq}}(0)$, each iterate $(b^{s+1}, d^{s+1}, h^{s+1}, \delta^{s+1})$ globally
solves the slack-penalized convex subproblem linearized around $d^s$. -/
def IsCcpTrajectory (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (h₀ : Fin K → ℝ) (α β γ : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (bSeq : ℕ → Fin T → Fin n → ℝ) (dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ) : Prop :=
  ∀ s : ℕ, IsCcpSlackSolution targets φ ψ lam h₀ α β γ (dSeq s) A B D H
    (bSeq (s + 1)) (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1))

/-- Definitional unfolding of `IsCcpTrajectory`. -/
theorem isCcpTrajectory_def (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (h₀ : Fin K → ℝ) (α β γ : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (bSeq : ℕ → Fin T → Fin n → ℝ) (dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ) :
    IsCcpTrajectory targets φ ψ lam h₀ α β γ A B D H bSeq dSeq hSeq δSeq =
      ∀ s : ℕ, IsCcpSlackSolution targets φ ψ lam h₀ α β γ (dSeq s) A B D H
        (bSeq (s + 1)) (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1)) := by rfl

@[simp, grind =]
theorem isCcpTrajectory_iff (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal) (lam : ℝ)
    (h₀ : Fin K → ℝ) (α β γ : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (bSeq : ℕ → Fin T → Fin n → ℝ) (dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ) :
    IsCcpTrajectory targets φ ψ lam h₀ α β γ A B D H bSeq dSeq hSeq δSeq ↔
      ∀ s : ℕ, IsCcpSlackSolution targets φ ψ lam h₀ α β γ (dSeq s) A B D H
        (bSeq (s + 1)) (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1)) := Iff.rfl

private def ccpRecHealth (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (α β γ dS hS : Fin T → Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0 => h₀
  | k + 1 =>
    if hk : k < T then
      let prev := ccpRecHealth targets h₀ α β γ dS hS k
      let t : Fin T := ⟨k, hk⟩
      (by
        classical
        exact fun i ↦
          if i ∈ targets then
            min (hS t i) (linTargetStep (α t) (β t) (γ t) prev (dS t) (dS t) i)
          else hS t i)
    else h₀

private theorem min_eq_sub_posPart (a L : ℝ) : min a L = L - posPart (L - a) := by
  rw [posPart_apply]
  rcases le_total a L with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
  · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]; ring

/-- **Majorization-minimization descent step**: if $(b^s, d^s, h^s, \delta^s)$ is feasible for the
convex subproblem linearized around $d^{\mathrm{prev}}$, $\beta_{t,i} \ge 0$ on targets
$i \in \mathcal{T}$, every health penalty $\psi_t$ is weakly coordinatewise monotone, and
$\lambda \ge 0$, then there exist $(\tilde h, \tilde \delta)$ such that
$(b^s, d^s, \tilde h, \tilde \delta)$ is feasible for the subproblem linearized around $d^s$ with
$\tilde \delta \le \delta^s$ componentwise and nonincreasing slack-penalized objective. -/
theorem exists_ccp_descent_step {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {lam : ℝ} {h₀ : Fin K → ℝ} {α β γ dRefPrev : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bS : Fin T → Fin n → ℝ} {dS hS δS : Fin T → Fin K → ℝ}
    (hfeas : IsCcpSlackFeasible targets h₀ α β γ dRefPrev A B D H bS dS hS δS)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) (hlam : 0 ≤ lam) :
    ∃ hTilde δTilde : Fin T → Fin K → ℝ,
      IsCcpSlackFeasible targets h₀ α β γ dS A B D H bS dS hTilde δTilde ∧
      (∀ t i, δTilde t i ≤ δS t i) ∧
      ccpSlackObjective φ ψ lam dS hTilde δTilde ≤ ccpSlackObjective φ ψ lam dS hS δS := by
  classical
  rw [isCcpSlackFeasible_iff, isHealthBounded_iff] at hfeas
  rcases hfeas with ⟨hTargetEq, hδNonneg, hOarLe, ⟨hTargetH, hOarH⟩, hdA, hD, hB⟩
  let hTilde : Fin T → Fin K → ℝ := fun t ↦ ccpRecHealth targets h₀ α β γ dS hS (t.val + 1)
  have hPrevTilde : ∀ t : Fin T,
      prevHealth h₀ hTilde t = ccpRecHealth targets h₀ α β γ dS hS t.val := fun t ↦ by
    by_cases ht : t.val = 0
    · rw [prevHealth_of_val_eq_zero h₀ hTilde ht, ht]; rfl
    · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
      rw [prevHealth_of_val_pos h₀ hTilde hpos]; simp [hTilde, Nat.sub_add_cancel hpos]
  have hTildeApply : ∀ t : Fin T, ∀ i : Fin K, hTilde t i =
      if i ∈ targets then
        min (hS t i) (linTargetStep (α t) (β t) (γ t) (prevHealth h₀ hTilde t) (dS t) (dS t) i)
      else hS t i := fun t i ↦ by
    rw [hPrevTilde t]
    change (if hk : t.val < T then _ else h₀) i = _
    simp only [t.isLt, ↓reduceDIte]
  have hTildeTargetLe : ∀ t : Fin T, ∀ i ∈ targets, hTilde t i ≤ hS t i := fun t i hi ↦ by
    rw [hTildeApply t i, ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]; exact min_le_left _ _
  have hTildeOarEq : ∀ t : Fin T, ∀ i ∉ targets, hTilde t i = hS t i := fun t i hi ↦ by
    rw [hTildeApply t i, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi]
  have hPrevTargetLe : ∀ t : Fin T, ∀ i ∈ targets,
      prevHealth h₀ hTilde t i ≤ prevHealth h₀ hS t i := fun t i hi ↦ by
    by_cases ht : t.val = 0
    · rw [prevHealth_of_val_eq_zero h₀ hTilde ht, prevHealth_of_val_eq_zero h₀ hS ht]
    · have hpos := Nat.pos_of_ne_zero ht
      rw [prevHealth_of_val_pos h₀ hTilde hpos, prevHealth_of_val_pos h₀ hS hpos]
      exact hTildeTargetLe _ i hi
  have hPrevOarEq : ∀ t : Fin T, ∀ i ∉ targets,
      prevHealth h₀ hTilde t i = prevHealth h₀ hS t i := fun t i hi ↦ by
    by_cases ht : t.val = 0
    · rw [prevHealth_of_val_eq_zero h₀ hTilde ht, prevHealth_of_val_eq_zero h₀ hS ht]
    · have hpos := Nat.pos_of_ne_zero ht
      rw [prevHealth_of_val_pos h₀ hTilde hpos, prevHealth_of_val_pos h₀ hS hpos]
      exact hTildeOarEq _ i hi
  let δTilde : Fin T → Fin K → ℝ := fun t i ↦
    if i ∈ targets then
      posPart (linTargetStep (α t) (β t) (γ t) (prevHealth h₀ hTilde t) (dS t) (dS t) i - hS t i)
    else 0
  have hδLe : ∀ t : Fin T, ∀ i : Fin K, δTilde t i ≤ δS t i := fun t i ↦ by
    by_cases hi : i ∈ targets
    · simp only [δTilde, hi, ↓reduceIte]
      have hStepLe :
          linTargetStep (α t) (β t) (γ t) (prevHealth h₀ hTilde t) (dS t) (dS t) i ≤
            hS t i + δS t i := by
        calc
          linTargetStep (α t) (β t) (γ t) (prevHealth h₀ hTilde t) (dS t) (dS t) i
            = lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ hTilde t) (dS t) i := by
              rw [linTargetStep_self]
          _ ≤ lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ hS t) (dS t) i :=
              lqHealthStep_mono_prev (α t) (β t) (γ t) (dS t) (hPrevTargetLe t i hi)
          _ ≤ linTargetStep (α t) (β t) (γ t) (prevHealth h₀ hS t) (dS t) (dRefPrev t) i :=
              lqHealthStep_le_linTargetStep (α t) (β t) (γ t) (prevHealth h₀ hS t) (dS t)
                (dRefPrev t) (hβ t i hi)
          _ = hS t i + δS t i := by have := hTargetEq t i hi; linarith
      exact (monotone_posPart (by linarith)).trans (posPart_of_nonneg (hδNonneg t i)).le
    · simp only [δTilde, hi, ↓reduceIte]; exact hδNonneg t i
  refine ⟨hTilde, δTilde, ?_, hδLe, ?_⟩
  · rw [isCcpSlackFeasible_iff, isHealthBounded_iff]
    refine ⟨fun t i hi ↦ ?_, fun t i ↦ ?_, fun t i hi ↦ ?_, ⟨fun t i hi ↦ ?_, fun t i hi ↦ ?_⟩,
      hdA, hD, hB⟩
    · rw [hTildeApply t i]; simp only [δTilde, hi, ↓reduceIte]; exact min_eq_sub_posPart _ _
    · by_cases hi : i ∈ targets
      · simp only [δTilde, hi, ↓reduceIte]; exact posPart_nonneg _
      · simp [δTilde, hi]
    · rw [hTildeOarEq t i hi, lqHealthStep_congr_coord (α t) (β t) (γ t) (hPrevOarEq t i hi) rfl]
      exact hOarLe t i hi
    · exact (EReal.coe_le_coe_iff.mpr (hTildeTargetLe t i hi)).trans (hTargetH t i hi)
    · rw [hTildeOarEq t i hi]; exact hOarH t i hi
  · have hHealthLe : totalHealthPenalty ψ hTilde ≤ totalHealthPenalty ψ hS := by
      rw [totalHealthPenalty_apply, totalHealthPenalty_apply]
      exact sum_le_sum fun t _ ↦ apply_le_apply_of_isCoordHealthMonotone (hmono t)
        (hTildeTargetLe t) (fun i hi ↦ (hTildeOarEq t i hi).symm.le)
    have hSlackLe : totalSlackPenalty δTilde ≤ totalSlackPenalty δS := by
      rw [totalSlackPenalty_apply, totalSlackPenalty_apply]
      exact sum_le_sum fun t _ ↦ sum_le_sum fun i _ ↦ hδLe t i
    rw [ccpSlackObjective_apply, ccpSlackObjective_apply, totalObjective_apply,
      totalObjective_apply]
    exact add_le_add (add_le_add le_rfl hHealthLe)
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hSlackLe hlam))

/-- Single-step monotonic descent of optimal subproblem values along any `IsCcpTrajectory`:
$p_{\mathrm{opt}}^{s+1} \le p_{\mathrm{opt}}^s$. -/
theorem ccpTrajectory_obj_step_le {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {lam : ℝ} {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bSeq : ℕ → Fin T → Fin n → ℝ}
    {dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ}
    (htraj : IsCcpTrajectory targets φ ψ lam h₀ α β γ A B D H bSeq dSeq hSeq δSeq)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) (hlam : 0 ≤ lam) (s : ℕ) :
    ccpSlackObjective φ ψ lam (dSeq (s + 2)) (hSeq (s + 2)) (δSeq (s + 2)) ≤
      ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1)) := by
  rw [isCcpTrajectory_iff] at htraj
  have hSolPrev := (isCcpSlackSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (htraj s)
  have hSolNext := (isCcpSlackSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (htraj (s + 1))
  obtain ⟨hTilde, δTilde, hFeasTilde, _, hObjLe⟩ :=
    exists_ccp_descent_step hSolPrev.1 hβ hmono hlam (φ := φ)
  exact (hSolNext.2 (bSeq (s + 1)) (dSeq (s + 1)) hTilde δTilde hFeasTilde).trans hObjLe

/-- **Monotonic descent of sequential convex optimization**: along any `IsCcpTrajectory`, the
sequence of optimal subproblem objectives $s \mapsto p_{\mathrm{opt}}^s$ is `Antitone`. -/
theorem ccpTrajectory_obj_antitone {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {lam : ℝ} {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bSeq : ℕ → Fin T → Fin n → ℝ}
    {dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ}
    (htraj : IsCcpTrajectory targets φ ψ lam h₀ α β γ A B D H bSeq dSeq hSeq δSeq)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) (hlam : 0 ≤ lam) :
    Antitone (fun s : ℕ ↦
      ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1))) :=
  antitone_nat_of_succ_le (ccpTrajectory_obj_step_le htraj hβ hmono hlam)

/-- Stopping criterion $p_{\mathrm{prev}} - p_{\mathrm{next}} < \varepsilon$ terminating sequential
convex optimization when consecutive optimal objective values change by less than $\varepsilon$. -/
def IsCcpStopping (ε pPrev pNext : ℝ) : Prop := pPrev - pNext < ε

/-- Definitional unfolding of `IsCcpStopping`. -/
theorem isCcpStopping_def (ε pPrev pNext : ℝ) : IsCcpStopping ε pPrev pNext = (pPrev - pNext < ε) :=
  by rfl

@[simp, grind =]
theorem isCcpStopping_iff (ε pPrev pNext : ℝ) : IsCcpStopping ε pPrev pNext ↔ pPrev - pNext < ε :=
  Iff.rfl

/-- Nonnegativity of the consecutive objective decrease
$p_{\mathrm{opt}}^s - p_{\mathrm{opt}}^{s+1}$ along any `IsCcpTrajectory` with finite initial
objective and finite lower bound. -/
theorem ccpTrajectory_stopping_gap_nonneg
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {lam low : ℝ}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ} {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D H : Fin T → Fin K → EReal} {bSeq : ℕ → Fin T → Fin n → ℝ}
    {dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ}
    (htraj : IsCcpTrajectory targets φ ψ lam h₀ α β γ A B D H bSeq dSeq hSeq δSeq)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) (hlam : 0 ≤ lam)
    (hFin₀ : ccpSlackObjective φ ψ lam (dSeq 1) (hSeq 1) (δSeq 1) ≠ ⊤)
    (hLow : ∀ s : ℕ,
      (low : EReal) ≤ ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1)))
    (s : ℕ) :
    0 ≤ (ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1))).toReal -
      (ccpSlackObjective φ ψ lam (dSeq (s + 2)) (hSeq (s + 2)) (δSeq (s + 2))).toReal := by
  have hant := ccpTrajectory_obj_antitone htraj hβ hmono hlam
  have hTopS := ne_top_of_le_ne_top hFin₀ (hant (Nat.zero_le s))
  have hBotNext : ccpSlackObjective φ ψ lam (dSeq (s + 2)) (hSeq (s + 2)) (δSeq (s + 2)) ≠ ⊥ :=
    fun hb ↦ EReal.coe_ne_bot low (le_bot_iff.mp (hb ▸ hLow (s + 1)))
  have hle := EReal.toReal_le_toReal (hant (Nat.le_succ s)) hBotNext hTopS
  linarith

/-- **Finite-iteration termination of sequential convex optimization**: if the first subproblem
optimal value is finite and the optimal values are bounded below by `low : ℝ`, then for every
threshold $\varepsilon > 0$ there exists an iteration $s \in \mathbb{N}$ satisfying
`IsCcpStopping ε`. -/
theorem exists_ccpStopping_of_bddBelow
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal} {lam low ε : ℝ}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ} {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D H : Fin T → Fin K → EReal} {bSeq : ℕ → Fin T → Fin n → ℝ}
    {dSeq hSeq δSeq : ℕ → Fin T → Fin K → ℝ}
    (htraj : IsCcpTrajectory targets φ ψ lam h₀ α β γ A B D H bSeq dSeq hSeq δSeq)
    (hβ : ∀ t : Fin T, ∀ i ∈ targets, 0 ≤ β t i)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) (hlam : 0 ≤ lam)
    (hFin₀ : ccpSlackObjective φ ψ lam (dSeq 1) (hSeq 1) (δSeq 1) ≠ ⊤)
    (hLow : ∀ s : ℕ,
      (low : EReal) ≤ ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1)))
    (hε : 0 < ε) :
    ∃ s : ℕ, IsCcpStopping ε
      (ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1))).toReal
      (ccpSlackObjective φ ψ lam (dSeq (s + 2)) (hSeq (s + 2)) (δSeq (s + 2))).toReal := by
  by_contra hnone
  push Not at hnone
  let p : ℕ → ℝ := fun s ↦
    (ccpSlackObjective φ ψ lam (dSeq (s + 1)) (hSeq (s + 1)) (δSeq (s + 1))).toReal
  have htelescope : ∀ N : ℕ, p N ≤ p 0 - (N : ℝ) * ε := fun N ↦ by
    induction N with
    | zero => simp
    | succ m ihm =>
      have hns := hnone m; rw [isCcpStopping_iff] at hns; push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((p 0 - low) / ε)
  have hmul : p 0 - low < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have hant := ccpTrajectory_obj_antitone htraj hβ hmono hlam
  have hTopN := ne_top_of_le_ne_top hFin₀ (hant (Nat.zero_le N))
  have hLowReal : low ≤ p N := EReal.toReal_le_toReal (hLow N) (EReal.coe_ne_bot low) hTopN
  have hTelN := htelescope N
  linarith

/-- **Non-vacuity witness for `IsCcpSlackSolution`**: on a coupled $2$-structure ($1$ target,
$1$ OAR), $2$-beam instance with $\beta_{t,i} = 1 > 0$, $\lambda = 13 > 0$, and initial reference
dose $d^0 = 0$, the linearized slack-penalized subproblem admits a strictly positive global
minimizer $b^\star > 0$ and $d^\star > 0$ with zero slack $\delta^\star = 0$. -/
theorem exists_nondegenerate_ccpSlackSolution :
    let targets : Set (Fin 2) := {0}
    let h₀ : Fin 2 → ℝ := ![1, 0]
    let α : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let β : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let γ : Fin 1 → Fin 2 → ℝ := 0
    let dRef : Fin 1 → Fin 2 → ℝ := 0
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1], ![0, 1]]
    let B : Fin 1 → Fin 2 → EReal :=
      fun _ j ↦ if j = 0 then ((1 / 4 : ℝ) : EReal) else ((1 : ℝ) : EReal)
    let D : Fin 1 → Fin 2 → EReal := fun _ _ ↦ ((2 : ℝ) : EReal)
    let H : Fin 1 → Fin 2 → EReal :=
      fun _ i ↦ if i = 0 then ((1 : ℝ) : EReal) else ((-1 : ℝ) : EReal)
    let φ : Fin 1 → (Fin 2 → ℝ) → EReal := fun _ d ↦ (quadDosePenalty 0 ![10, 1] d : EReal)
    let ψ : Fin 1 → (Fin 2 → ℝ) → EReal := fun _ h ↦ ((12 * h 0 - h 1 : ℝ) : EReal)
    let bStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let dStar : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 4]
    let hStar : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, -5 / 16]
    let δStar : Fin 1 → Fin 2 → ℝ := 0
    (∀ t j, 0 < bStar t j) ∧ (∀ t i, 0 < dStar t i) ∧
    IsCcpSlackSolution targets φ ψ 13 h₀ α β γ dRef A B D H bStar dStar hStar δStar := by
  intro targets h₀ α β γ dRef A B D H φ ψ bStar dStar hStar δStar
  refine ⟨fun _ _ ↦ by norm_num [bStar], fun _ i ↦ by fin_cases i <;> norm_num [dStar], ?_⟩
  rw [isCcpSlackSolution_iff]
  refine ⟨?_, ?_⟩
  · rw [isCcpSlackFeasible_iff, isHealthBounded_iff, isDoseBounded_iff, isBeamBounded_iff]
    refine ⟨?_, fun _ _ ↦ le_rfl, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t i hi; fin_cases t; rw [Set.mem_singleton_iff] at hi; subst hi
      simp [linTargetStep_apply, prevHealth_of_val_eq_zero, h₀, α, β, γ, dRef, dStar, hStar, δStar]
      norm_num
    · intro t i hi; fin_cases t; fin_cases i
      · exact (hi (Set.mem_singleton 0)).elim
      · simp [lqHealthStep_apply, prevHealth_of_val_eq_zero, h₀, α, β, γ, dStar, hStar]; norm_num
    · intro t i hi; fin_cases t; rw [Set.mem_singleton_iff] at hi; subst hi
      dsimp only [hStar, H]; simp only [↓reduceIte, EReal.coe_le_coe_iff]; norm_num
    · intro t i hi; fin_cases t; fin_cases i
      · exact (hi (Set.mem_singleton 0)).elim
      · dsimp only [hStar, H]; split_ifs with h10
        · exact absurd h10 (by decide)
        · rw [EReal.coe_le_coe_iff]; norm_num
    · intro t; ext i; fin_cases t; fin_cases i
      · simp [doseMap_apply, Fin.sum_univ_two, dStar, A, bStar]; norm_num
      · simp [doseMap_apply, Fin.sum_univ_two, dStar, A, bStar]
    · intro t i; fin_cases t; fin_cases i <;>
        (dsimp only [dStar, D]; exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩)
    · intro t j; fin_cases t; fin_cases j <;>
        (dsimp only [bStar, B]; split_ifs <;>
          exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩)
  · intro b d h δ hfeas
    rw [isCcpSlackFeasible_iff, isBeamBounded_iff] at hfeas
    rcases hfeas with ⟨hT, hδ, hO, _, hdA, _, hB⟩
    have hd0 : d 0 0 = b 0 0 + b 0 1 := by
      simpa [doseMap_apply, Fin.sum_univ_two, A] using congrFun (hdA 0) 0
    have hd1 : d 0 1 = b 0 1 := by
      simpa [doseMap_apply, Fin.sum_univ_two, A] using congrFun (hdA 0) 1
    have hb0_le : b 0 0 ≤ 1 / 4 := by
      have := (hB 0 0).2; dsimp only [B] at this
      simpa only [↓reduceIte, EReal.coe_le_coe_iff] using this
    have hh0 : h 0 0 = 1 - d 0 0 - δ 0 0 := by
      simpa [linTargetStep_apply, prevHealth_of_val_eq_zero, h₀, α, β, γ, dRef] using
        hT 0 0 (Set.mem_singleton 0)
    have hh1 : h 0 1 ≤ -d 0 1 - (d 0 1) ^ 2 := by
      simpa [lqHealthStep_apply, prevHealth_of_val_eq_zero, h₀, α, β, γ] using
        hO 0 1 (by simp [targets])
    have hδ0 : 0 ≤ δ 0 0 := hδ 0 0
    have hδ1 : 0 ≤ δ 0 1 := hδ 0 1
    change ccpSlackObjective (fun _ x ↦ (quadDosePenalty 0 ![10, 1] x : EReal))
      (fun _ x ↦ ((12 * x 0 - x 1 : ℝ) : EReal)) 13 dStar hStar δStar ≤
      ccpSlackObjective (fun _ x ↦ (quadDosePenalty 0 ![10, 1] x : EReal))
        (fun _ x ↦ ((12 * x 0 - x 1 : ℝ) : EReal)) 13 d h δ
    rw [ccpSlackObjective_coe, ccpSlackObjective_coe, EReal.coe_le_coe_iff]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, quadDosePenalty_apply, totalSlackPenalty_apply,
      dStar, hStar, δStar, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hident :
        (10 * (b 0 0 + b 0 1) ^ 2 + b 0 1 ^ 2 + (12 * (1 - (b 0 0 + b 0 1) - δ 0 0) -
          (-b 0 1 - b 0 1 ^ 2)) + 13 * (δ 0 0 + δ 0 1)) -
          (10 * (1 / 2 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 + (12 * (1 / 2 : ℝ) - (-5 / 16 : ℝ))) =
        10 * (b 0 0 + b 0 1 - 1 / 2) ^ 2 + 2 * (b 0 1 - 1 / 4) ^ 2 +
          2 * (1 / 4 - b 0 0) + δ 0 0 + 13 * δ 0 1 := by ring
    have hsq1 : 0 ≤ 10 * (b 0 0 + b 0 1 - 1 / 2) ^ 2 := by positivity
    have hsq2 : 0 ≤ 2 * (b 0 1 - 1 / 4) ^ 2 := by positivity
    rw [hd0, hd1, hh0]; rw [hd1] at hh1; linarith

end SequentialConvexAlgorithm

/-! ### Section 4.2: Five-Structure, Twenty-Session Illustrative Example -/

section IllustrativeExample

/-- Target set $\mathcal{T} = \{0\}$ among the $K = 5$ anatomical structures. -/
def example1Targets : Set (Fin 5) := {0}

/-- Definitional unfolding of `example1Targets`. -/
theorem example1Targets_def : example1Targets = ({0} : Set (Fin 5)) := by rfl

@[simp, grind =]
theorem mem_example1Targets_iff (i : Fin 5) : i ∈ example1Targets ↔ i = 0 := Iff.rfl

/-- Initial patient health status $h_0 = (1, 0, 0, 0, 0)$. -/
def example1InitHealth : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

/-- Definitional unfolding of `example1InitHealth`. -/
theorem example1InitHealth_def : example1InitHealth = (![1, 0, 0, 0, 0] : Fin 5 → ℝ) := by rfl

/-- Linear radiosensitivity vector $\alpha_t = (0.01, 0.50, 0.25, 0.15, 0.005)$. -/
def example1Alpha : Fin 5 → ℝ := ![0.01, 0.50, 0.25, 0.15, 0.005]

/-- Definitional unfolding of `example1Alpha`. -/
theorem example1Alpha_def : example1Alpha = (![0.01, 0.50, 0.25, 0.15, 0.005] : Fin 5 → ℝ) := by
  rfl

/-- Quadratic radiosensitivity vector $\beta_t = (0.001, 0.05, 0.025, 0.015, 0.0005)$. -/
def example1Beta : Fin 5 → ℝ := ![0.001, 0.05, 0.025, 0.015, 0.0005]

/-- Definitional unfolding of `example1Beta`. -/
theorem example1Beta_def : example1Beta = (![0.001, 0.05, 0.025, 0.015, 0.0005] : Fin 5 → ℝ) := by
  rfl

/-- Tumor repopulation / recovery vector $\gamma_t = (0.05, 0, 0, 0, 0)$. -/
def example1Gamma : Fin 5 → ℝ := ![0.05, 0, 0, 0, 0]

/-- Definitional unfolding of `example1Gamma`. -/
theorem example1Gamma_def : example1Gamma = (![0.05, 0, 0, 0, 0] : Fin 5 → ℝ) := by rfl

/-- Piecewise-linear session health penalty
$\psi_t(h_t) = (h_{t,0})_+ + \sum_{i \neq 0} (h_{t,i})_-$. -/
def example1HealthPenalty (h : Fin 5 → ℝ) : ℝ :=
  posPart (h 0) + ∑ i ∈ univ.erase (0 : Fin 5), negPart (h i)

/-- Definitional unfolding of `example1HealthPenalty`. -/
theorem example1HealthPenalty_def (h : Fin 5 → ℝ) :
    example1HealthPenalty h = posPart (h 0) + ∑ i ∈ univ.erase (0 : Fin 5), negPart (h i) := by rfl

@[simp, grind =]
theorem example1HealthPenalty_apply (h : Fin 5 → ℝ) :
    example1HealthPenalty h = posPart (h 0) + ∑ i ∈ univ.erase (0 : Fin 5), negPart (h i) := by rfl

/-- Sessionwise health status bounds $H_t \in \overline{\mathbb{R}}^5$ over $T = 20$ sessions:
$(2.0, -1.0, -2.0, -2.0, -3.0)$ for $t < 15$ and $(0.05, -1.0, -2.0, -2.0, -3.0)$ for $15 \le t$.
-/
def example1HealthBounds (t : Fin 20) (i : Fin 5) : EReal :=
  ((if t.val < 15 then (![2.0, -1.0, -2.0, -2.0, -3.0] : Fin 5 → ℝ) i
    else (![0.05, -1.0, -2.0, -2.0, -3.0] : Fin 5 → ℝ) i) : EReal)

/-- Definitional unfolding of `example1HealthBounds`. -/
theorem example1HealthBounds_def (t : Fin 20) (i : Fin 5) : example1HealthBounds t i =
    ((if t.val < 15 then (![2.0, -1.0, -2.0, -2.0, -3.0] : Fin 5 → ℝ) i
      else (![0.05, -1.0, -2.0, -2.0, -3.0] : Fin 5 → ℝ) i) : EReal) := by rfl

@[simp, grind =]
theorem example1HealthBounds_apply (t : Fin 20) (i : Fin 5) : example1HealthBounds t i =
    ((if t.val < 15 then (![2.0, -1.0, -2.0, -2.0, -3.0] : Fin 5 → ℝ) i
      else (![0.05, -1.0, -2.0, -2.0, -3.0] : Fin 5 → ℝ) i) : EReal) := by rfl

/-- Weighted quadratic session dose penalty $\phi_t(d_t) = \sum_{i=0}^3 d_{t,i}^2 + 0.25 d_{t,4}^2$.
-/
def example1DosePenalty (d : Fin 5 → ℝ) : ℝ :=
  (∑ i ∈ univ.erase (4 : Fin 5), (d i) ^ 2) + 0.25 * (d 4) ^ 2

/-- Definitional unfolding of `example1DosePenalty`. -/
theorem example1DosePenalty_def (d : Fin 5 → ℝ) :
    example1DosePenalty d = (∑ i ∈ univ.erase (4 : Fin 5), (d i) ^ 2) + 0.25 * (d 4) ^ 2 := by rfl

@[simp, grind =]
theorem example1DosePenalty_apply (d : Fin 5 → ℝ) :
    example1DosePenalty d = (∑ i ∈ univ.erase (4 : Fin 5), (d i) ^ 2) + 0.25 * (d 4) ^ 2 := by rfl

/-- Uniform sessionwise dose upper bound $D_{t,i} = 20$. -/
def example1DoseBounds : Fin 20 → Fin 5 → EReal := fun _ _ ↦ ((20 : ℝ) : EReal)

/-- Definitional unfolding of `example1DoseBounds`. -/
theorem example1DoseBounds_def :
    example1DoseBounds = fun (_ : Fin 20) (_ : Fin 5) ↦ ((20 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem example1DoseBounds_apply (t : Fin 20) (i : Fin 5) :
    example1DoseBounds t i = ((20 : ℝ) : EReal) := by rfl

/-- Uniform sessionwise beam intensity upper bound $B_{t,j} = 1$ across $n = 1000$ beams. -/
def example1BeamBounds : Fin 20 → Fin 1000 → EReal := fun _ _ ↦ ((1 : ℝ) : EReal)

/-- Definitional unfolding of `example1BeamBounds`. -/
theorem example1BeamBounds_def :
    example1BeamBounds = fun (_ : Fin 20) (_ : Fin 1000) ↦ ((1 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem example1BeamBounds_apply (t : Fin 20) (j : Fin 1000) :
    example1BeamBounds t j = ((1 : ℝ) : EReal) := by rfl

/-- Every structure has strictly positive quadratic radiosensitivity $\beta_i > 0$. -/
theorem example1_beta_pos (i : Fin 5) : 0 < example1Beta i := by
  rw [example1Beta_def]; fin_cases i <;> norm_num

/-- Identification of `example1HealthPenalty` with `hingeHealthPenalty`. -/
theorem example1HealthPenalty_eq_hingeHealthPenalty (h : Fin 5 → ℝ) :
    example1HealthPenalty h = hingeHealthPenalty ![1, 0, 0, 0, 0] ![0, 1, 1, 1, 1] 0 h := by
  rw [example1HealthPenalty_apply, hingeHealthPenalty_apply, ← add_sum_erase _ _ (mem_univ 0)]
  simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
  congr 1; refine sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ 0 := ne_of_mem_erase hi
  fin_cases i <;> first | exact absurd rfl hne | simp

/-- Nonnegativity of `example1HealthPenalty`. -/
theorem example1_healthPenalty_nonneg (h : Fin 5 → ℝ) : 0 ≤ example1HealthPenalty h := by
  rw [example1HealthPenalty_eq_hingeHealthPenalty]
  exact hingeHealthPenalty_nonneg (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) 0 h

/-- Weak coordinatewise health monotonicity and convexity of `example1HealthPenalty`. -/
theorem example1_healthPenalty_monotone :
    IsCoordHealthMonotone example1Targets (fun h ↦ (example1HealthPenalty h : EReal)) ∧
    ConvexOn ℝ Set.univ example1HealthPenalty := by
  rw [funext example1HealthPenalty_eq_hingeHealthPenalty]
  refine ⟨isCoordHealthMonotone_hingeHealthPenalty 0
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i hi ↦ by rw [mem_example1Targets_iff] at hi; subst hi; rfl)
    (fun i hi ↦ by
      rw [mem_example1Targets_iff] at hi
      fin_cases i <;> first | exact absurd rfl hi | rfl),
    convexOn_hingeHealthPenalty (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) 0⟩

/-- Identification of `example1DosePenalty` with `quadDosePenalty` for $\xi = (1, 1, 1, 1, 0.25)$.
-/
theorem example1DosePenalty_eq_quadDosePenalty (d : Fin 5 → ℝ) :
    example1DosePenalty d = quadDosePenalty 0 ![1, 1, 1, 1, 0.25] d := by
  rw [example1DosePenalty_apply, quadDosePenalty_apply, ← sum_erase_add _ _ (mem_univ (4 : Fin 5))]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ 4 := ne_of_mem_erase hi
    fin_cases i <;> first | exact absurd rfl hne | simp
  · simp

/-- Convexity and nonnegativity of `example1DosePenalty`. -/
theorem example1_dosePenalty_convex :
    ConvexOn ℝ Set.univ example1DosePenalty ∧ ∀ d, 0 ≤ example1DosePenalty d := by
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [funext example1DosePenalty_eq_quadDosePenalty]
    exact convexOn_quadDosePenalty fun i ↦ by fin_cases i <;> norm_num
  · rw [example1DosePenalty_apply]
    exact add_nonneg (sum_nonneg fun i _ ↦ sq_nonneg (d i)) (by positivity)

/-- Closed-form untreated health trajectory under zero radiation dose ($d = 0$): the target tumor
grows linearly as $1 + \frac{1}{20}(t + 1)$, while all four OARs remain at $0$. -/
theorem example1_untreated_rollout (t : Fin 20) :
    let hZero := rolloutHealth example1InitHealth
      (fun _ ↦ lqHealthStep example1Alpha example1Beta example1Gamma) 0
    hZero t 0 = 1 + (1 / 20 : ℝ) * ((t.val : ℝ) + 1) ∧
    ∀ i : Fin 5, i ≠ 0 → hZero t i = 0 := by
  intro hZero
  have hSpec := (isHealthTrajectory_iff example1InitHealth
    (fun _ ↦ lqHealthStep example1Alpha example1Beta example1Gamma) 0 hZero).mp
    (rolloutHealth_spec example1InitHealth
      (fun _ ↦ lqHealthStep example1Alpha example1Beta example1Gamma) 0)
  suffices hInd : ∀ (k : ℕ) (hk : k < 20),
      hZero ⟨k, hk⟩ 0 = 1 + (1 / 20 : ℝ) * ((k : ℝ) + 1) ∧
      ∀ i : Fin 5, i ≠ 0 → hZero ⟨k, hk⟩ i = 0 from hInd t.val t.isLt
  intro k; induction k with
  | zero =>
    intro hk; have h0 := hSpec ⟨0, hk⟩
    rw [prevHealth_of_val_eq_zero example1InitHealth hZero rfl] at h0
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [congrFun h0 0, Pi.zero_apply, lqHealthStep_zero_dose, example1InitHealth_def,
        example1Gamma_def]
      norm_num
    · rw [congrFun h0 i, Pi.zero_apply, lqHealthStep_zero_dose, example1InitHealth_def,
        example1Gamma_def]
      fin_cases i <;> first | exact absurd rfl hi | norm_num
  | succ m ihm =>
    intro hk; have hm := hSpec ⟨m + 1, hk⟩
    rw [prevHealth_of_val_pos example1InitHealth hZero (Nat.succ_pos m)] at hm
    simp only [Nat.add_sub_cancel] at hm
    obtain ⟨ih0, ihOar⟩ := ihm (Nat.lt_of_succ_lt hk)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [congrFun hm 0, Pi.zero_apply, lqHealthStep_zero_dose, ih0, example1Gamma_def]
      push_cast; norm_num; ring
    · rw [congrFun hm i, Pi.zero_apply, lqHealthStep_zero_dose, ihOar i hi, example1Gamma_def]
      fin_cases i <;> first | exact absurd rfl hi | norm_num

/-- Delivering zero radiation dose violates the late-session target health bound $H_{t,0} = 0.05$
for $t \ge 15$, showing that active radiation is strictly required in the exact control problem. -/
theorem example1_untreated_not_healthBounded :
    ¬ IsHealthBounded example1Targets example1HealthBounds
      (rolloutHealth example1InitHealth
        (fun _ ↦ lqHealthStep example1Alpha example1Beta example1Gamma) 0) := by
  intro hBound
  rw [isHealthBounded_iff] at hBound
  let t15 : Fin 20 := ⟨15, by omega⟩
  have hle := hBound.1 t15 0 (mem_example1Targets_iff 0 |>.mpr rfl)
  rw [example1HealthBounds_apply, (example1_untreated_rollout t15).1] at hle
  simp only [t15, Nat.not_lt.mpr (by omega : 15 ≤ 15), ↓reduceIte, Matrix.cons_val_zero,
    EReal.coe_le_coe_iff] at hle
  norm_num at hle

/-- Zero beam intensity ($b = 0, d = 0$) is feasible for the initial slack-penalized convex
subproblem around $d^0 = 0$ via nonnegative target slack $\delta \ge 0$. -/
theorem example1_zero_dose_ccpSlackFeasible (A : Fin 20 → Matrix (Fin 5) (Fin 1000) ℝ) :
    ∃ h δ : Fin 20 → Fin 5 → ℝ,
      IsCcpSlackFeasible example1Targets example1InitHealth
        (fun _ ↦ example1Alpha) (fun _ ↦ example1Beta) (fun _ ↦ example1Gamma) 0
        A example1BeamBounds example1DoseBounds example1HealthBounds 0 0 h δ := by
  let h : Fin 20 → Fin 5 → ℝ := fun _ i ↦ if i = 0 then 0.05 else 0
  let δ : Fin 20 → Fin 5 → ℝ := fun t i ↦
    if i = 0 then (if t = 0 then 1.0 else 0.05) else 0
  refine ⟨h, δ, ?_⟩
  rw [isCcpSlackFeasible_iff, isHealthBounded_iff, isDoseBounded_iff, isBeamBounded_iff]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, fun t ↦ (doseMap_zero (A t)).symm, ?_, ?_⟩
  · intro t i hi; rw [mem_example1Targets_iff] at hi; subst hi
    by_cases ht : t = 0
    · subst ht
      simp only [linTargetStep_apply, prevHealth_zero, h, δ, ↓reduceIte,
        Pi.zero_apply, example1InitHealth_def, example1Gamma_def, Matrix.cons_val_zero]
      norm_num
    · have hpos : 0 < t.val := Fin.pos_iff_ne_zero.mpr ht
      simp only [linTargetStep_apply, prevHealth_of_val_pos _ _ hpos, h, δ, ht, ↓reduceIte,
        Pi.zero_apply, example1Gamma_def, Matrix.cons_val_zero]
      norm_num
  · intro t i; dsimp only [δ]; split_ifs <;> norm_num
  · intro t i hi; rw [mem_example1Targets_iff] at hi
    by_cases ht : t.val = 0
    · rw [prevHealth_of_val_eq_zero _ _ ht, Pi.zero_apply, lqHealthStep_zero_dose,
        example1InitHealth_def, example1Gamma_def]
      dsimp only [h]; simp only [hi, ↓reduceIte]
      fin_cases i <;> first | exact absurd rfl hi | norm_num
    · rw [prevHealth_of_val_pos _ _ (Nat.pos_of_ne_zero ht), Pi.zero_apply,
        lqHealthStep_zero_dose, example1Gamma_def]
      dsimp only [h]; simp only [hi, ↓reduceIte]
      fin_cases i <;> first | exact absurd rfl hi | norm_num
  · intro t i hi; rw [mem_example1Targets_iff] at hi; subst hi
    rw [example1HealthBounds_apply]; dsimp only [h]; split_ifs <;>
      (rw [EReal.coe_le_coe_iff]; norm_num)
  · intro t i hi; rw [mem_example1Targets_iff] at hi
    rw [example1HealthBounds_apply]; dsimp only [h]; simp only [hi, ↓reduceIte]
    split_ifs <;>
      (rw [EReal.coe_le_coe_iff]; fin_cases i <;> first | exact absurd rfl hi | norm_num)
  · intro _ _; rw [example1DoseBounds_apply]; simp only [Pi.zero_apply]
    exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
  · intro _ _; rw [example1BeamBounds_apply]; simp only [Pi.zero_apply]
    exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩

end IllustrativeExample

end Papers.arxiv_2105_01286
