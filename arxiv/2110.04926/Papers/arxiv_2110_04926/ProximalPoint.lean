module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Andre Milzarek, Junwen Qiu,
   "Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality",
   arXiv:2110.04926 (v1), https://arxiv.org/abs/2110.04926. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04926.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Shuffled Proximal Point Method and Approximate Descent

This module formalizes the Shuffled Proximal Point Method, its incremental special case,
existence and first-order optimality of proximal subproblem minimizers, and the approximate descent
recursion and step-length bound from Xiao Li, Andre Milzarek, and Junwen Qiu, *Convergence of
Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality* (`arXiv:2110.04926v4`).

## Main declarations

* `Papers.arxiv_2110_04926.ppmObj`: proximal subproblem objective
  `fComp x i + (1 / (2 * α)) * ‖x - xPrev‖ ^ 2`, together with global minimizer existence
  (`exists_isMinOn_ppmObj`) and the implicit gradient optimality identity
  (`eq_sub_smul_gradient_of_isMinOn_ppmObj`).
* `Papers.arxiv_2110_04926.IsShuffledPPMEpoch`,
  `Papers.arxiv_2110_04926.IsShuffledPPMTrajectory`,
  `Papers.arxiv_2110_04926.IsShuffledPPMTrajectory.shift`: set-valued relational
  specification of shuffled proximal point epochs and trajectories.
* `Papers.arxiv_2110_04926.proxMinChoice`,
  `Papers.arxiv_2110_04926.shuffledPPMEpochInner`,
  `Papers.arxiv_2110_04926.shuffledPPMEpoch`,
  `Papers.arxiv_2110_04926.shuffledPPMIter`,
  `Papers.arxiv_2110_04926.shuffledPPMInner`,
  `Papers.arxiv_2110_04926.incPPMIter`: canonical trajectory generator and incremental proximal
  point specialization, with `isShuffledPPMTrajectory_shuffledPPMIter` and
  `isShuffledPPMTrajectory_incPPMIter`.
* `Papers.arxiv_2110_04926.ppmConstG`,
  `Papers.arxiv_2110_04926.ppm_descent_recursion`,
  `Papers.arxiv_2110_04926.ppm_approx_descent`,
  `Papers.arxiv_2110_04926.ppm_norm_iter_sub_le`: one-step quadratic descent recursion, uniform
  upper bound and approximate descent property valid for all `N ≥ 1`, and linear-in-`α_t`
  epoch step-length bound.

## Source correspondence

From `shuffling_kl_v10.tex`, Section 4.2:

* `\label{algo:proxpoint-shuff}`, `\label{eq:prox point update}`: `ppmObj`,
  `IsShuffledPPMEpoch`, `IsShuffledPPMTrajectory`, `shuffledPPMEpochInner`, `shuffledPPMEpoch`,
  `shuffledPPMIter`, `incPPMIter`, `exists_isMinOn_ppmObj`,
  `isShuffledPPMTrajectory_shuffledPPMIter`.
* `\label{eq:interpret PPM update}`: `eq_sub_smul_gradient_of_isMinOn_ppmObj`.
* `\label{lemma:approx descent PPM}`, `\label{eq:approx descent PPM}`: `ppmConstG`,
  `ppm_descent_recursion`, `ppm_approx_descent`, `ppm_norm_iter_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_04926

/-! ### Proximal Subproblem Objective, Minimizer Existence, and Optimality -/

section ProximalStep

/-- Objective function of a single proximal point subproblem:
`fComp x i + (1 / (2 * α)) * ‖x - xPrev‖ ^ 2`. -/
noncomputable def ppmObj {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (i : Fin N) (α : ℝ) (xPrev x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fComp x i + (1 / (2 * α)) * ‖x - xPrev‖ ^ 2

/-- Defining formula for `ppmObj`. -/
theorem ppmObj_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (i : Fin N) (α : ℝ) (xPrev x : EuclideanSpace ℝ (Fin n)) :
    ppmObj fComp i α xPrev x = fComp x i + (1 / (2 * α)) * ‖x - xPrev‖ ^ 2 := rfl

/-- Evaluation rule for `ppmObj`. -/
@[simp, grind =]
theorem ppmObj_apply {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (i : Fin N) (α : ℝ) (xPrev x : EuclideanSpace ℝ (Fin n)) :
    ppmObj fComp i α xPrev x = fComp x i + (1 / (2 * α)) * ‖x - xPrev‖ ^ 2 := rfl

/-- Evaluation of `ppmObj` at the anchor point `xPrev` equals `fComp xPrev i`. -/
theorem ppmObj_self {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (i : Fin N) (α : ℝ) (xPrev : EuclideanSpace ℝ (Fin n)) :
    ppmObj fComp i α xPrev xPrev = fComp xPrev i := by simp [ppmObj_apply]

/-- Any global minimizer `y` of `ppmObj fComp i α xPrev` satisfies
`fComp y i + (1 / (2 * α)) * ‖y - xPrev‖ ^ 2 ≤ fComp xPrev i`. -/
theorem ppmObj_le_comp_self_of_isMinOn {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {i : Fin N} {α : ℝ} {xPrev y : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (ppmObj fComp i α xPrev) Set.univ y) :
    fComp y i + (1 / (2 * α)) * ‖y - xPrev‖ ^ 2 ≤ fComp xPrev i := by
  have h : ppmObj fComp i α xPrev y ≤ ppmObj fComp i α xPrev xPrev := hmin (Set.mem_univ xPrev)
  rw [ppmObj_self, ppmObj_apply] at h; exact h

/-- For `0 < α`, any global minimizer `y` of `ppmObj fComp i α xPrev` satisfies
`fComp y i ≤ fComp xPrev i`. -/
theorem comp_le_of_isMinOn_ppmObj {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {i : Fin N} {α : ℝ} (hα : 0 < α) {xPrev y : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (ppmObj fComp i α xPrev) Set.univ y) :
    fComp y i ≤ fComp xPrev i := by
  have hle := ppmObj_le_comp_self_of_isMinOn hmin
  have hnonneg : 0 ≤ (1 / (2 * α)) * ‖y - xPrev‖ ^ 2 := by positivity
  linarith

/-- Under componentwise smoothness and lower-boundedness, every proximal subproblem with `0 < α`
admits a global minimizer on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_isMinOn_ppmObj {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hA1 : SatisfiesAssumptionA1 fComp L) (i : Fin N) {α : ℝ} (hα : 0 < α)
    (xPrev : EuclideanSpace ℝ (Fin n)) :
    ∃ y : EuclideanSpace ℝ (Fin n), IsMinOn (ppmObj fComp i α xPrev) Set.univ y := by
  obtain ⟨c, hc⟩ := hA1.bddBelow_comp i
  have hlow : ∀ x, c ≤ fComp x i := fun x ↦ hc (Set.mem_range_self x)
  have hcont : Continuous (ppmObj fComp i α xPrev) := (hA1.differentiable_comp i).continuous.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let R : ℝ := Real.sqrt (2 * α * (fComp xPrev i - c + 1))
  have hR_arg_pos : 0 < 2 * α * (fComp xPrev i - c + 1) := by have := hlow xPrev; positivity
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * α * (fComp xPrev i - c + 1) := Real.sq_sqrt hR_arg_pos.le
  obtain ⟨y, _, hymin⟩ := (isCompact_closedBall xPrev R).exists_isMinOn
    ⟨xPrev, Metric.mem_closedBall_self hR_nonneg⟩ hcont.continuousOn
  refine ⟨y, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall xPrev R
  · exact hymin hx
  · have hdist : R < ‖x - xPrev‖ := by
      simpa only [dist_eq_norm] using lt_of_not_ge (fun h ↦ hx (Metric.mem_closedBall.2 h))
    have hsq : R ^ 2 < ‖x - xPrev‖ ^ 2 := by nlinarith
    have hquad : fComp xPrev i - c + 1 < (1 / (2 * α)) * ‖x - xPrev‖ ^ 2 := by
      have hdiv := div_lt_div_of_pos_right hsq (by positivity : 0 < 2 * α)
      rw [hR_sq] at hdiv
      have hα0 : (2 * α) ≠ 0 := by positivity
      calc fComp xPrev i - c + 1 = 2 * α * (fComp xPrev i - c + 1) / (2 * α) := by
            field_simp [hα0]
        _ < ‖x - xPrev‖ ^ 2 / (2 * α) := hdiv
        _ = (1 / (2 * α)) * ‖x - xPrev‖ ^ 2 := by ring
    have hy_le : ppmObj fComp i α xPrev y ≤ fComp xPrev i := by
      have h : ppmObj fComp i α xPrev y ≤ ppmObj fComp i α xPrev xPrev :=
        hymin (Metric.mem_closedBall_self hR_nonneg)
      simpa only [ppmObj_self] using h
    have hcx := hlow x
    change ppmObj fComp i α xPrev y ≤ fComp x i + (1 / (2 * α)) * ‖x - xPrev‖ ^ 2
    linarith

/-- First-order optimality condition for any global minimizer of `ppmObj fComp i α xPrev` with
`0 < α`: `y = xPrev - α • gradient (fun z ↦ fComp z i) y`. -/
theorem eq_sub_smul_gradient_of_isMinOn_ppmObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ} (hA1 : SatisfiesAssumptionA1 fComp L)
    (i : Fin N) {α : ℝ} (hα : 0 < α) {xPrev y : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (ppmObj fComp i α xPrev) Set.univ y) :
    y = xPrev - α • gradient (fun z ↦ fComp z i) y := by
  have hf1 := ((hA1.differentiable_comp i y).hasGradientAt).hasFDerivAt
  have hquad := (((hasFDerivAt_id y).sub_const xPrev).norm_sq).const_mul (1 / (2 * α))
  have hzero := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (hf1.add hquad)
  let v : EuclideanSpace ℝ (Fin n) := y - xPrev + α • gradient (fun z ↦ fComp z i) y
  have heval := congrArg (fun L' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L' v) hzero
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, zero_apply, id_eq] at heval
  have hinner : ⟪v, v⟫ = 0 := by
    have hlin : ⟪y - xPrev, v⟫ + α * ⟪gradient (fun z ↦ fComp z i) y, v⟫ = 0 := by
      have hα0 : α ≠ 0 := hα.ne'
      have hmul := congrArg (· * α) heval
      field_simp [hα0] at hmul; linarith
    have hsplit : ⟪v, v⟫ = ⟪y - xPrev, v⟫ + α * ⟪gradient (fun z ↦ fComp z i) y, v⟫ := by
      dsimp only [v]; rw [inner_add_left, real_inner_smul_left]
    linarith
  have hv0 : v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
    rw [← real_inner_self_eq_norm_sq]; exact hinner))
  dsimp only [v] at hv0
  rw [sub_add_eq_add_sub, sub_eq_zero] at hv0
  exact eq_sub_of_add_eq hv0

end ProximalStep

/-! ### Shuffled Proximal Point Method Specification and Canonical Generator -/

section ShuffledPPMDefs

/-- Relational specification of one full epoch of the Shuffled Proximal Point Method
from `xPrev` to `xNext` with step size `α` and permutation `σ`. -/
def IsShuffledPPMEpoch {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ xTilde : ℕ → EuclideanSpace ℝ (Fin n),
    xTilde 0 = xPrev ∧ xTilde N = xNext ∧
      ∀ i : Fin N, IsMinOn (ppmObj fComp (σ i) α (xTilde i.val)) Set.univ (xTilde (i.val + 1))

/-- Defining formula for `IsShuffledPPMEpoch`. -/
theorem isShuffledPPMEpoch_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev xNext : EuclideanSpace ℝ (Fin n)) :
    IsShuffledPPMEpoch fComp α σ xPrev xNext =
      (∃ xTilde : ℕ → EuclideanSpace ℝ (Fin n), xTilde 0 = xPrev ∧ xTilde N = xNext ∧
        ∀ i : Fin N,
          IsMinOn (ppmObj fComp (σ i) α (xTilde i.val)) Set.univ (xTilde (i.val + 1))) := rfl

/-- Characterization of `IsShuffledPPMEpoch`. -/
@[simp, grind =]
theorem isShuffledPPMEpoch_iff {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {α : ℝ} {σ : Equiv.Perm (Fin N)} {xPrev xNext : EuclideanSpace ℝ (Fin n)} :
    IsShuffledPPMEpoch fComp α σ xPrev xNext ↔
      ∃ xTilde : ℕ → EuclideanSpace ℝ (Fin n), xTilde 0 = xPrev ∧ xTilde N = xNext ∧
        ∀ i : Fin N,
          IsMinOn (ppmObj fComp (σ i) α (xTilde i.val)) Set.univ (xTilde (i.val + 1)) := Iff.rfl

/-- Relational specification of a full iterate trajectory `{x^t}` generated by the Shuffled
Proximal Point Method starting at `x₀` with step sizes `α` and permutations `σ`. -/
def IsShuffledPPMTrajectory {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ ∀ t ≥ 1, IsShuffledPPMEpoch fComp (α t) (σ t) (x (t - 1)) (x t)

/-- Defining formula for `IsShuffledPPMTrajectory`. -/
theorem isShuffledPPMTrajectory_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsShuffledPPMTrajectory fComp x₀ α σ x =
      (x 0 = x₀ ∧ ∀ t ≥ 1, IsShuffledPPMEpoch fComp (α t) (σ t) (x (t - 1)) (x t)) := rfl

/-- Characterization of `IsShuffledPPMTrajectory`. -/
@[simp, grind =]
theorem isShuffledPPMTrajectory_iff {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsShuffledPPMTrajectory fComp x₀ α σ x ↔
      x 0 = x₀ ∧ ∀ t ≥ 1, IsShuffledPPMEpoch fComp (α t) (σ t) (x (t - 1)) (x t) := Iff.rfl

/-- Initial condition extracted from `IsShuffledPPMTrajectory`. -/
theorem IsShuffledPPMTrajectory.zero {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : IsShuffledPPMTrajectory fComp x₀ α σ x) :
    x 0 = x₀ := h.1

/-- Epoch condition extracted from `IsShuffledPPMTrajectory`. -/
theorem IsShuffledPPMTrajectory.step {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : IsShuffledPPMTrajectory fComp x₀ α σ x)
    {t : ℕ} (ht : 1 ≤ t) :
    IsShuffledPPMEpoch fComp (α t) (σ t) (x (t - 1)) (x t) := h.2 t ht

/-- Time-shift invariance of `IsShuffledPPMTrajectory`: shifting by `t₁` yields a valid
shuffled proximal point trajectory starting at `x t₁`. -/
theorem IsShuffledPPMTrajectory.shift {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : IsShuffledPPMTrajectory fComp x₀ α σ x) (t₁ : ℕ) :
    IsShuffledPPMTrajectory fComp (x t₁) (fun k ↦ α (t₁ + k)) (fun k ↦ σ (t₁ + k))
      (fun k ↦ x (t₁ + k)) := by
  refine ⟨rfl, fun k hk ↦ ?_⟩
  have hk' : 1 ≤ t₁ + k := by omega
  have hsub : t₁ + k - 1 = t₁ + (k - 1) := by omega
  simpa only [hsub] using h.2 (t₁ + k) hk'

/-- Canonical selector for a global minimizer of the proximal subproblem `ppmObj fComp i α xPrev`,
returning `xPrev` if no global minimizer exists. -/
noncomputable def proxMinChoice {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (i : Fin N) (α : ℝ) (xPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ y, IsMinOn (ppmObj fComp i α xPrev) Set.univ y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ xPrev)

/-- Defining formula for `proxMinChoice`. -/
theorem proxMinChoice_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (i : Fin N) (α : ℝ) (xPrev : EuclideanSpace ℝ (Fin n)) :
    proxMinChoice fComp i α xPrev =
      @dite _ (∃ y, IsMinOn (ppmObj fComp i α xPrev) Set.univ y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ xPrev) := rfl

/-- Under componentwise smoothness and lower-boundedness and `0 < α`, `proxMinChoice` returns a
global minimizer of `ppmObj fComp i α xPrev`. -/
theorem isMinOn_proxMinChoice {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hA1 : SatisfiesAssumptionA1 fComp L) (i : Fin N) {α : ℝ} (hα : 0 < α)
    (xPrev : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (ppmObj fComp i α xPrev) Set.univ (proxMinChoice fComp i α xPrev) := by
  have hex := exists_isMinOn_ppmObj hA1 i hα xPrev
  rw [proxMinChoice_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Canonical inner loop of one epoch of the Shuffled Proximal Point Method starting at `xPrev`
with step size `α` and permutation `σ`. -/
noncomputable def shuffledPPMEpochInner {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => xPrev
  | i + 1 =>
    if h : i < N then proxMinChoice fComp (σ ⟨i, h⟩) α (shuffledPPMEpochInner fComp α σ xPrev i)
    else shuffledPPMEpochInner fComp α σ xPrev i

/-- Initial step of `shuffledPPMEpochInner` returns `xPrev`. -/
@[simp, grind =]
theorem shuffledPPMEpochInner_zero {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    shuffledPPMEpochInner fComp α σ xPrev 0 = xPrev := rfl

/-- Inner proximal step recurrence for `shuffledPPMEpochInner` when `i < N`. -/
@[simp, grind =]
theorem shuffledPPMEpochInner_succ_of_lt {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) {i : ℕ} (h : i < N) :
    shuffledPPMEpochInner fComp α σ xPrev (i + 1) =
      proxMinChoice fComp (σ ⟨i, h⟩) α (shuffledPPMEpochInner fComp α σ xPrev i) := by
  rw [shuffledPPMEpochInner]; split_ifs; rfl

/-- Output of one full canonical Shuffled Proximal Point epoch after `N` inner proximal steps. -/
noncomputable def shuffledPPMEpoch {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  shuffledPPMEpochInner fComp α σ xPrev N

/-- Defining formula for `shuffledPPMEpoch`. -/
theorem shuffledPPMEpoch_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    shuffledPPMEpoch fComp α σ xPrev = shuffledPPMEpochInner fComp α σ xPrev N := rfl

/-- Every canonical epoch output satisfies `IsShuffledPPMEpoch`. -/
theorem isShuffledPPMEpoch_shuffledPPMEpoch {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {L : ℝ} (hA1 : SatisfiesAssumptionA1 fComp L) {α : ℝ} (hα : 0 < α)
    (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    IsShuffledPPMEpoch fComp α σ xPrev (shuffledPPMEpoch fComp α σ xPrev) := by
  refine ⟨shuffledPPMEpochInner fComp α σ xPrev, rfl, rfl, fun i ↦ ?_⟩
  rw [shuffledPPMEpochInner_succ_of_lt fComp α σ xPrev i.isLt]
  exact isMinOn_proxMinChoice hA1 (σ i) hα _

/-- Canonical outer iterate sequence generated by the Shuffled Proximal Point Method starting at
`x₀` with step sizes `α` and permutations `σ`. -/
noncomputable def shuffledPPMIter {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => shuffledPPMEpoch fComp (α (t + 1)) (σ (t + 1)) (shuffledPPMIter fComp x₀ α σ t)

/-- Initial iterate of `shuffledPPMIter` is `x₀`. -/
@[simp, grind =]
theorem shuffledPPMIter_zero {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) :
    shuffledPPMIter fComp x₀ α σ 0 = x₀ := rfl

/-- Outer epoch recurrence for `shuffledPPMIter`. -/
@[simp, grind =]
theorem shuffledPPMIter_succ {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    shuffledPPMIter fComp x₀ α σ (t + 1) =
      shuffledPPMEpoch fComp (α (t + 1)) (σ (t + 1)) (shuffledPPMIter fComp x₀ α σ t) := rfl

/-- Time-shift identity for `shuffledPPMIter`. -/
theorem shuffledPPMIter_add {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) (t₁ : ℕ) :
    ∀ s : ℕ, shuffledPPMIter fComp x₀ α σ (t₁ + s) = shuffledPPMIter fComp
      (shuffledPPMIter fComp x₀ α σ t₁) (fun k ↦ α (t₁ + k)) (fun k ↦ σ (t₁ + k)) s
  | 0 => by simp
  | s + 1 => by
      rw [← add_assoc, shuffledPPMIter_succ, shuffledPPMIter_succ,
        shuffledPPMIter_add fComp x₀ α σ t₁ s, ← add_assoc]

/-- Canonical inner iterate during epoch `t` of the Shuffled Proximal Point Method (`t ≥ 1`). -/
noncomputable def shuffledPPMInner {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) (t i : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  shuffledPPMEpochInner fComp (α t) (σ t) (shuffledPPMIter fComp x₀ α σ (t - 1)) i

/-- Defining formula for `shuffledPPMInner`. -/
theorem shuffledPPMInner_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) (t i : ℕ) :
    shuffledPPMInner fComp x₀ α σ t i =
      shuffledPPMEpochInner fComp (α t) (σ t) (shuffledPPMIter fComp x₀ α σ (t - 1)) i := rfl

/-- Start of inner proximal loop returns the previous outer iterate. -/
@[simp, grind =]
theorem shuffledPPMInner_zero {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    shuffledPPMInner fComp x₀ α σ t 0 = shuffledPPMIter fComp x₀ α σ (t - 1) := rfl

/-- Inner proximal step recurrence for `shuffledPPMInner` when `i < N`. -/
@[simp, grind =]
theorem shuffledPPMInner_succ_of_lt {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N)) (t : ℕ)
    {i : ℕ} (h : i < N) :
    shuffledPPMInner fComp x₀ α σ t (i + 1) =
      proxMinChoice fComp (σ t ⟨i, h⟩) (α t) (shuffledPPMInner fComp x₀ α σ t i) :=
  shuffledPPMEpochInner_succ_of_lt fComp (α t) (σ t) (shuffledPPMIter fComp x₀ α σ (t - 1)) h

/-- End of inner proximal loop (`1 ≤ t`) matches the outer iterate `shuffledPPMIter`. -/
@[simp, grind =]
theorem shuffledPPMInner_N {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    {t : ℕ} (ht : 1 ≤ t) :
    shuffledPPMInner fComp x₀ α σ t N = shuffledPPMIter fComp x₀ α σ t := by
  cases t with
  | zero => omega
  | succ k => simp [shuffledPPMInner_def, shuffledPPMEpoch_def]

/-- Outer iterate sequence generated by the Incremental Proximal Point Method, obtained as the
shuffled proximal point method with the identity permutation in every epoch. -/
noncomputable def incPPMIter {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) :=
  shuffledPPMIter fComp x₀ α (fun _ ↦ Equiv.refl (Fin N))

/-- Defining formula for `incPPMIter`. -/
theorem incPPMIter_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    incPPMIter fComp x₀ α = shuffledPPMIter fComp x₀ α (fun _ ↦ Equiv.refl (Fin N)) := rfl

/-- Evaluation rule for `incPPMIter`. -/
@[simp, grind =]
theorem incPPMIter_apply {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (t : ℕ) :
    incPPMIter fComp x₀ α t = shuffledPPMIter fComp x₀ α (fun _ ↦ Equiv.refl (Fin N)) t := rfl

/-- Under componentwise smoothness and lower-boundedness and positive step sizes,
`shuffledPPMIter` satisfies `IsShuffledPPMTrajectory`. -/
theorem isShuffledPPMTrajectory_shuffledPPMIter {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ} (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) {α : ℕ → ℝ} (hα : ∀ t ≥ 1, 0 < α t)
    (σ : ℕ → Equiv.Perm (Fin N)) :
    IsShuffledPPMTrajectory fComp x₀ α σ (shuffledPPMIter fComp x₀ α σ) := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  cases t with
  | zero => omega
  | succ k =>
      simpa only [Nat.add_sub_cancel, shuffledPPMIter_succ] using
        isShuffledPPMEpoch_shuffledPPMEpoch hA1 (hα (k + 1) ht) (σ (k + 1))
          (shuffledPPMIter fComp x₀ α σ k)

/-- Under componentwise smoothness and lower-boundedness and positive step sizes,
`incPPMIter` satisfies `IsShuffledPPMTrajectory` for the identity permutation schedule. -/
theorem isShuffledPPMTrajectory_incPPMIter {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ} (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) {α : ℕ → ℝ} (hα : ∀ t ≥ 1, 0 < α t) :
    IsShuffledPPMTrajectory fComp x₀ α (fun _ ↦ Equiv.refl (Fin N)) (incPPMIter fComp x₀ α) :=
  isShuffledPPMTrajectory_shuffledPPMIter hA1 x₀ hα (fun _ ↦ Equiv.refl (Fin N))

end ShuffledPPMDefs

/-! ### Approximate Descent Recursion and Step-Length Bound -/

section ApproxDescentPPM

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

private lemma finiteSumObj_sub_nonneg {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {fMin : ℝ}
    (hN : 0 < N) (hfMin : ∀ x i, fMin ≤ fComp x i) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ finiteSumObj fComp x - fMin := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsum_ge : (N : ℝ) * fMin ≤ ∑ i : Fin N, fComp x i := by
    calc (N : ℝ) * fMin = ∑ _i : Fin N, fMin := by simp
      _ ≤ ∑ i : Fin N, fComp x i := Finset.sum_le_sum fun i _ ↦ hfMin x i
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ (1 / (N : ℝ)))
  rw [← mul_assoc, one_div_mul_cancel hN_pos.ne', one_mul, ← finiteSumObj_apply] at hmul
  linarith

private lemma mul_le_inv_sqrt_two {L α : ℝ} {N : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hα : α ≤ 1 / (Real.sqrt 2 * L * (N : ℝ))) :
    L * (N : ℝ) * α ≤ 1 / Real.sqrt 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hmul := mul_le_mul_of_nonneg_right hα (mul_nonneg hL.le hN_pos.le)
  have hrhs : 1 / (Real.sqrt 2 * L * (N : ℝ)) * (L * (N : ℝ)) = 1 / Real.sqrt 2 := by
    field_simp [hL.ne', hN_pos.ne']
  linarith

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, ((k : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sq_sub_mul_sum_succ_mul_pow (q : ℝ) (m : ℕ) :
    (q - 1) ^ 2 * ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * q ^ k =
      ((m : ℝ) * (q - 1) - 1) * q ^ m + 1 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma exp_fifteen_div_eight_le : Real.exp (15 / 8 : ℝ) ≤ 34 / 5 := by
  have h1 : (123 / 128 : ℝ) ≤ Real.exp (-(5 / 128 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(5 / 128 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (5 / 128 : ℝ) := Real.exp_pos _
  have hbase : Real.exp (5 / 128 : ℝ) ≤ 128 / 123 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hpow := pow_le_pow_left₀ hexp_pos.le hbase 48
  have h48 : (Real.exp (5 / 128 : ℝ)) ^ 48 = Real.exp (15 / 8 : ℝ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hnum : (128 / 123 : ℝ) ^ 48 ≤ 34 / 5 := by norm_num
  linarith

private lemma sum_succ_mul_inv_sub_sq_le {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx_pos : 0 < x) (hx_le : x ≤ 1 / Real.sqrt 2) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((1 - x / (N : ℝ))⁻¹ ^ 2) ^ k ≤ 2 * (N : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN2
  · norm_num
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hx_lt : x < 5 / 7 := by
    calc x ≤ 1 / Real.sqrt 2 := hx_le
      _ < 1 / (7 / 5 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt
      _ = 5 / 7 := by norm_num
  have hxN_pos : 0 < x / (N : ℝ) := div_pos hx_pos hN_pos
  have hxN_lt : x / (N : ℝ) < 5 / 14 := by
    calc x / (N : ℝ) < (5 / 7) / (N : ℝ) := div_lt_div_of_pos_right hx_lt hN_pos
      _ ≤ (5 / 7) / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge2
      _ = 5 / 14 := by norm_num
  set r : ℝ := (1 - x / (N : ℝ))⁻¹
  set q : ℝ := r ^ 2
  have h1sub_pos : 0 < 1 - x / (N : ℝ) := by linarith
  have hr_gt : 1 < r := (one_lt_inv₀ h1sub_pos).2 (by linarith)
  have hq_gt : 1 < q := one_lt_pow₀ hr_gt two_ne_zero
  set u : ℝ := (N : ℝ) * (q - 1)
  have hu_pos : 0 < u := mul_pos hN_pos (sub_pos.2 hq_gt)
  by_cases hu_half : u ≤ 1 / 2
  · have hq_eq : q = 1 + u / (N : ℝ) := by dsimp only [u]; field_simp [hN_pos.ne']; ring
    have hq_exp : q ^ (N - 1) ≤ 2 := by
      have h1 : q ^ (N - 1) ≤ q ^ N := pow_le_pow_right₀ hq_gt.le (Nat.sub_le N 1)
      have h2 : q ^ N ≤ Real.exp u := by
        rw [hq_eq, add_comm 1]
        have hstep := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (u / (N : ℝ))) N
        rw [← Real.exp_nat_mul] at hstep
        simpa [mul_div_cancel₀ _ hN_pos.ne'] using hstep
      have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at hneg
        have hp := Real.exp_pos (1 / 2 : ℝ)
        have hmul := mul_le_mul_of_nonneg_right hneg hp.le
        rw [inv_mul_cancel₀ hp.ne'] at hmul
        linarith
      exact h1.trans (h2.trans ((Real.exp_le_exp.2 hu_half).trans h4))
    calc ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * q ^ k
        ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * 2 := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            ((pow_le_pow_right₀ hq_gt.le (Nat.le_pred_of_lt (Finset.mem_range.1 hk))).trans
              hq_exp) (by positivity)
      _ = 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) := by rw [← Finset.sum_mul, mul_comm]
      _ = (N : ℝ) * ((N : ℝ) + 1) := two_mul_sum_range_succ N
      _ ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  · have hu_gt_half : 1 / 2 < u := lt_of_not_ge hu_half
    have hq_sub_pos : 0 < q - 1 := sub_pos.2 hq_gt
    have hid := sq_sub_mul_sum_succ_mul_pow q N
    have htarget : (u - 1) * q ^ N + 1 ≤ 2 * u ^ 2 := by
      by_cases hu_one : u ≤ 1
      · have hqN_ge : 1 ≤ q ^ N := one_le_pow₀ hq_gt.le
        have hle : (u - 1) * q ^ N + 1 ≤ (u - 1) * 1 + 1 := by nlinarith
        nlinarith
      · have hu_gt_one : 1 < u := lt_of_not_ge hu_one
        have hqN_le : q ^ N ≤ 34 / 5 := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN2) with rfl | hN3
          · have hr_le : r ≤ 14 / 9 := by
              dsimp only [r]
              calc (1 - x / ((2 : ℕ) : ℝ))⁻¹ ≤ (9 / 14 : ℝ)⁻¹ :=
                    inv_anti₀ (by norm_num) (by norm_num at hxN_lt ⊢; linarith)
                _ = 14 / 9 := by norm_num
            have hq2 : q ^ 2 = r ^ 4 := by dsimp only [q]; ring
            rw [hq2]
            have hr4 := pow_le_pow_left₀ (by positivity) hr_le 4
            norm_num at hr4 ⊢; linarith
          · have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            have hxN_le3 : x / (N : ℝ) ≤ 5 / 21 := by
              calc x / (N : ℝ) ≤ (5 / 7) / (N : ℝ) := div_le_div_of_nonneg_right hx_lt.le hN_pos.le
                _ ≤ (5 / 7) / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge3
                _ = 5 / 21 := by norm_num
            let y : ℝ := (x / (N : ℝ)) / (1 - x / (N : ℝ))
            have hr_eq : r = 1 + y := by
              dsimp only [r, y]
              calc (1 - x / (N : ℝ))⁻¹
                  = ((1 - x / (N : ℝ)) + x / (N : ℝ)) / (1 - x / (N : ℝ)) := by
                    rw [sub_add_cancel, one_div]
                _ = 1 + (x / (N : ℝ)) / (1 - x / (N : ℝ)) := by
                    rw [add_div, div_self h1sub_pos.ne']
            have hy_le : y ≤ (21 / 16) * (x / (N : ℝ)) := by
              calc y ≤ (x / (N : ℝ)) / (16 / 21) :=
                    div_le_div_of_nonneg_left hxN_pos.le (by norm_num) (by linarith)
                _ = (21 / 16) * (x / (N : ℝ)) := by ring
            have h2Ny : 2 * (N : ℝ) * y ≤ 15 / 8 := by
              calc 2 * (N : ℝ) * y
                  ≤ 2 * (N : ℝ) * ((21 / 16) * (x / (N : ℝ))) :=
                    mul_le_mul_of_nonneg_left hy_le (by positivity)
                _ = (21 / 8) * x := by field_simp [hN_pos.ne']; ring
                _ ≤ (21 / 8) * (5 / 7) := by linarith
                _ = 15 / 8 := by norm_num
            have hqN_exp : q ^ N ≤ Real.exp (15 / 8 : ℝ) := by
              have hqN_r : q ^ N = r ^ (2 * N) := by dsimp only [q]; ring
              rw [hqN_r, hr_eq, add_comm 1]
              have hstep := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp y) (2 * N)
              rw [← Real.exp_nat_mul] at hstep
              refine hstep.trans (Real.exp_le_exp.2 ?_)
              push_cast; simpa [mul_assoc] using h2Ny
            exact hqN_exp.trans exp_fifteen_div_eight_le
        have h1 : (u - 1) * q ^ N + 1 ≤ (u - 1) * (34 / 5) + 1 := by nlinarith
        have h2 : (u - 1) * (34 / 5) + 1 ≤ 2 * u ^ 2 := by nlinarith [sq_nonneg (u - 17 / 10)]
        linarith
    have hmul : (q - 1) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * q ^ k ≤
        (q - 1) ^ 2 * (2 * (N : ℝ) ^ 2) := by
      rw [hid]
      have hrhs : (q - 1) ^ 2 * (2 * (N : ℝ) ^ 2) = 2 * u ^ 2 := by dsimp only [u]; ring
      have hlhs : ((N : ℝ) * (q - 1) - 1) * q ^ N + 1 = (u - 1) * q ^ N + 1 := rfl
      rw [hrhs, hlhs]; exact htarget
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hq_sub_pos)

private lemma ppm_epoch_telescope_and_disp_sq {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin α : ℝ}
    {σ : Equiv.Perm (Fin N)} {xPrev xNext : EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (hα_pos : 0 < α) (hα_le : L * (N : ℝ) * α ≤ 1 / Real.sqrt 2)
    (hEpoch : IsShuffledPPMEpoch fComp α σ xPrev xNext) :
    ∃ xTilde : ℕ → EuclideanSpace ℝ (Fin n),
      xTilde 0 = xPrev ∧ xTilde N = xNext ∧
        (xNext - xPrev = -α • ∑ j : Fin N,
          gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1))) ∧
        (∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2 ≤
          4 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin)) := by
  rcases hEpoch with ⟨xTilde, h0, hN_eq, hmin⟩
  have hgrad_step : ∀ j : Fin N,
      xTilde (j.val + 1) - xTilde j.val =
        -α • gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1)) := fun j ↦ by
    have hopt := eq_sub_smul_gradient_of_isMinOn_ppmObj hA1 (σ j) hα_pos (hmin j)
    calc xTilde (j.val + 1) - xTilde j.val
        = (xTilde j.val - α • gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1))) -
            xTilde j.val := congrArg (· - xTilde j.val) hopt
      _ = -α • gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1)) := by
          rw [sub_sub_cancel_left, neg_smul]
  have htele : xNext - xPrev =
      -α • ∑ j : Fin N, gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1)) := by
    calc xNext - xPrev
        = ∑ k ∈ Finset.range N, (xTilde (k + 1) - xTilde k) := by
          rw [Finset.sum_range_sub (fun k ↦ xTilde k) N, hN_eq, h0]
      _ = ∑ j : Fin N, (xTilde (j.val + 1) - xTilde j.val) := (Fin.sum_univ_eq_sum_range _ N).symm
      _ = ∑ j : Fin N, (-α) • gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ hgrad_step j
      _ = -α • ∑ j : Fin N, gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1)) := by
          rw [← Finset.smul_sum]
  let d : ℕ → ℝ := fun k ↦ ‖xTilde k - xPrev‖
  let a : Fin N → ℝ := fun j ↦ Real.sqrt (2 * L * (fComp xPrev (σ j) - fMin))
  have ha_nonneg : ∀ j : Fin N, 0 ≤ a j := fun j ↦ Real.sqrt_nonneg _
  have hL_pos : 0 < L := hA1.L_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  have hLα_pos : 0 < L * α := mul_pos hL_pos hα_pos
  have hLα_lt : L * α < 1 := by
    have h1 : L * α ≤ L * (N : ℝ) * α := by nlinarith
    have h2 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.2 (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have h1sub_pos : 0 < 1 - L * α := sub_pos.2 hLα_lt
  let r : ℝ := (1 - L * α)⁻¹
  have hr_ge : 1 ≤ r := (one_le_inv₀ h1sub_pos).2 (by nlinarith)
  have hnorm_grad_le : ∀ j : Fin N, ‖gradient (fun z ↦ fComp z (σ j)) xPrev‖ ≤ a j := fun j ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hA1.norm_gradient_comp_sq_le hfMin (σ j) xPrev)
  have hd_one : d 1 ≤ α * r ^ 0 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < 1), a j := by
    let j0 : Fin N := ⟨0, hN⟩
    have hm0 : IsMinOn (ppmObj fComp (σ j0) α xPrev) Set.univ (xTilde 1) := by
      have hm := hmin j0
      change IsMinOn (ppmObj fComp (σ j0) α (xTilde 0)) Set.univ (xTilde 1) at hm
      rwa [h0] at hm
    have hcomp_le := comp_le_of_isMinOn_ppmObj hα_pos hm0
    have hsq1 : ‖gradient (fun z ↦ fComp z (σ j0)) (xTilde 1)‖ ^ 2 ≤
        2 * L * (fComp xPrev (σ j0) - fMin) := by
      have hsq := hA1.norm_gradient_comp_sq_le hfMin (σ j0) (xTilde 1)
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hcomp_le fMin)
        (by positivity : 0 ≤ 2 * L)]
    have hnorm1 : ‖gradient (fun z ↦ fComp z (σ j0)) (xTilde 1)‖ ≤ a j0 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq1
    have hd1_eq : d 1 = α * ‖gradient (fun z ↦ fComp z (σ j0)) (xTilde 1)‖ := by
      have hopt := hgrad_step j0
      change xTilde 1 - xTilde 0 = -α • gradient (fun z ↦ fComp z (σ j0)) (xTilde 1) at hopt
      dsimp only [d]; rw [h0] at hopt; rw [hopt, norm_smul, norm_neg, Real.norm_of_nonneg hα_pos.le]
    have hfilt1 : Finset.univ.filter (fun j : Fin N ↦ j.val < 1) = {j0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; change j.val < 1 ↔ j.val = 0; omega
    rw [hfilt1, Finset.sum_singleton, pow_zero, mul_one]
    exact hd1_eq.le.trans (mul_le_mul_of_nonneg_left hnorm1 hα_pos.le)
  have hd_bound : ∀ k : ℕ, k < N →
      d (k + 1) ≤ α * r ^ k *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1), a j := by
    intro k
    induction k with
    | zero => intro _; exact hd_one
    | succ m ih =>
      intro hm_lt
      have him := ih (Nat.lt_of_succ_lt hm_lt)
      let jm : Fin N := ⟨m + 1, hm_lt⟩
      have hstep := hgrad_step jm
      have hvec : xTilde (m + 2) - xPrev =
          (xTilde (m + 1) - xPrev) - α • gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2)) := by
        change xTilde (m + 1 + 1) - xTilde (m + 1) =
          -α • gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 1 + 1)) at hstep
        rw [← sub_add_sub_cancel (xTilde (m + 1 + 1)) (xTilde (m + 1)) xPrev, hstep, neg_smul,
          add_comm, ← sub_eq_add_neg]
      have htri : d (m + 2) ≤
          d (m + 1) + α * ‖gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2))‖ := by
        dsimp only [d]; rw [hvec]
        calc ‖(xTilde (m + 1) - xPrev) - α • gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2))‖
            ≤ ‖xTilde (m + 1) - xPrev‖ +
                ‖α • gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2))‖ := norm_sub_le _ _
          _ = d (m + 1) + α * ‖gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2))‖ := by
              rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      have hgrad_tri : ‖gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2))‖ ≤
          L * d (m + 2) + a jm := by
        calc ‖gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2))‖
            ≤ ‖gradient (fun z ↦ fComp z (σ jm)) (xTilde (m + 2)) -
                  gradient (fun z ↦ fComp z (σ jm)) xPrev‖ +
                ‖gradient (fun z ↦ fComp z (σ jm)) xPrev‖ := norm_le_norm_sub_add _ _
          _ ≤ L * d (m + 2) + a jm :=
              add_le_add (hA1.lipschitz_comp (σ jm) (xTilde (m + 2)) xPrev) (hnorm_grad_le jm)
      have h1sub_mul : (1 - L * α) * d (m + 2) ≤ d (m + 1) + α * a jm := by nlinarith
      have hmul_r : d (m + 2) ≤ r * d (m + 1) + α * r * a jm := by
        have hmul := mul_le_mul_of_nonneg_left h1sub_mul (inv_pos.2 h1sub_pos).le
        have hleft : r * ((1 - L * α) * d (m + 2)) = d (m + 2) := by
          dsimp only [r]; field_simp [h1sub_pos.ne']
        rw [hleft, mul_add] at hmul; linarith
      have hr_pow : r ≤ r ^ (m + 1) := by simpa using pow_le_pow_right₀ hr_ge (Nat.succ_pos m)
      have hfilt_eq : Finset.univ.filter (fun j : Fin N ↦ j.val < m + 2) =
          insert jm (Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jm]; omega
      have hnot_mem : jm ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1) := by simp [jm]
      rw [hfilt_eq, Finset.sum_insert hnot_mem, mul_add]
      have hsum1 : r * d (m + 1) ≤ α * r ^ (m + 1) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1), a j := by
        calc r * d (m + 1)
            ≤ r * (α * r ^ m * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1), a j) :=
              mul_le_mul_of_nonneg_left him (zero_le_one.trans hr_ge)
          _ = α * r ^ (m + 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1), a j := by
              rw [pow_succ']; ring
      have hsum2 : α * r * a jm ≤ α * r ^ (m + 1) * a jm := by
        linarith [mul_le_mul_of_nonneg_left hr_pow (mul_nonneg hα_pos.le (ha_nonneg jm))]
      linarith
  have ha_sq_sum : ∑ j : Fin N, a j ^ 2 = 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin) := by
    have hterm : ∀ j : Fin N, a j ^ 2 = 2 * L * (fComp xPrev (σ j) - fMin) := fun j ↦
      Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.2 (hfMin xPrev (σ j))))
    calc ∑ j : Fin N, a j ^ 2
        = 2 * L * ∑ j : Fin N, (fComp xPrev (σ j) - fMin) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = 2 * L * ∑ j : Fin N, (fComp xPrev j - fMin) := by
          rw [sum_perm_comp σ (fun j ↦ fComp xPrev j - fMin)]
      _ = 2 * L * ((∑ j : Fin N, fComp xPrev j) - (N : ℝ) * fMin) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin) := by
          rw [finiteSumObj_apply]; field_simp [hN_pos.ne']
  have hd_sq_bound : ∀ k : ℕ, k < N →
      d (k + 1) ^ 2 ≤ α ^ 2 * (r ^ 2) ^ k * ((k : ℝ) + 1) *
        (2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by
    intro k hk
    let s : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1)
    have hs_card : s.card = k + 1 := by
      have hs_eq : s = Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
        ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
      rw [hs_eq, Finset.card_map, Finset.card_fin]
    have hcs : (∑ j ∈ s, a j) ^ 2 ≤ ((k : ℝ) + 1) * ∑ j ∈ s, a j ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq s a
      rw [hs_card, Nat.cast_add, Nat.cast_one] at h; exact h
    have hsum_sub : ∑ j ∈ s, a j ^ 2 ≤ ∑ j : Fin N, a j ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (a j)
    have hsq1 : d (k + 1) ^ 2 ≤ (α * r ^ k * ∑ j ∈ s, a j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hd_bound k hk) 2
    calc d (k + 1) ^ 2
        ≤ α ^ 2 * (r ^ 2) ^ k * (∑ j ∈ s, a j) ^ 2 := by
          calc d (k + 1) ^ 2 ≤ (α * r ^ k * ∑ j ∈ s, a j) ^ 2 := hsq1
            _ = α ^ 2 * (r ^ 2) ^ k * (∑ j ∈ s, a j) ^ 2 := by ring
      _ ≤ α ^ 2 * (r ^ 2) ^ k * (((k : ℝ) + 1) * ∑ j ∈ s, a j ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ α ^ 2 * (r ^ 2) ^ k * (((k : ℝ) + 1) * ∑ j : Fin N, a j ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sub (by positivity))
            (by positivity)
      _ = α ^ 2 * (r ^ 2) ^ k * ((k : ℝ) + 1) *
            (2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by rw [ha_sq_sum]; ring
  have hsum_k : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (r ^ 2) ^ k ≤ 2 * (N : ℝ) ^ 2 := by
    have hr_eq : r = (1 - (L * (N : ℝ) * α) / (N : ℝ))⁻¹ := by
      dsimp only [r]; field_simp [hN_pos.ne']
    rw [hr_eq]; exact sum_succ_mul_inv_sub_sq_le hN (by positivity) hα_le
  have hf_gap_nonneg := finiteSumObj_sub_nonneg hN hfMin xPrev
  have hW : ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2 ≤
      4 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin) := by
    calc ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2
        = ∑ k ∈ Finset.range N, d (k + 1) ^ 2 := Fin.sum_univ_eq_sum_range (fun k ↦ d (k + 1) ^ 2) N
      _ ≤ ∑ k ∈ Finset.range N, α ^ 2 * (r ^ 2) ^ k * ((k : ℝ) + 1) *
            (2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) :=
          Finset.sum_le_sum fun k hk ↦ hd_sq_bound k (Finset.mem_range.1 hk)
      _ = α ^ 2 * (2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) *
            ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (r ^ 2) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ α ^ 2 * (2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) * (2 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = 4 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin) := by ring
  exact ⟨xTilde, h0, hN_eq, htele, hW⟩

/-- Constant `G = (f(x₀) - fMin) * exp (∑' j, 6 * L^3 * N^3 * α (j + 1)^3)` appearing in the
approximate descent bound of the Shuffled Proximal Point Method. -/
noncomputable def ppmConstG {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fMin L : ℝ) (α : ℕ → ℝ) : ℝ :=
  (finiteSumObj fComp x₀ - fMin) *
    Real.exp (∑' j : ℕ, 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3)

/-- Defining formula for `ppmConstG`. -/
theorem ppmConstG_def {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fMin L : ℝ) (α : ℕ → ℝ) :
    ppmConstG fComp x₀ fMin L α = (finiteSumObj fComp x₀ - fMin) *
      Real.exp (∑' j : ℕ, 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := rfl

/-- Evaluation rule for `ppmConstG`. -/
@[simp, grind =]
theorem ppmConstG_apply {n N : ℕ} (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fMin L : ℝ) (α : ℕ → ℝ) :
    ppmConstG fComp x₀ fMin L α = (finiteSumObj fComp x₀ - fMin) *
      Real.exp (∑' j : ℕ, 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := rfl

/-- Nonnegativity of `ppmConstG` when `0 < N` and `fMin` is a common componentwise lower bound. -/
theorem ppmConstG_nonneg {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {fMin L : ℝ} (hN : 0 < N)
    (hfMin : ∀ x i, fMin ≤ fComp x i) (α : ℕ → ℝ) :
    0 ≤ ppmConstG fComp x₀ fMin L α :=
  mul_nonneg (finiteSumObj_sub_nonneg hN hfMin x₀) (Real.exp_pos _).le

/-- Strict positivity of `ppmConstG` whenever `fMin < finiteSumObj fComp x₀`. -/
theorem ppmConstG_pos {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {fMin L : ℝ}
    (hfMin_lt : fMin < finiteSumObj fComp x₀) (α : ℕ → ℝ) :
    0 < ppmConstG fComp x₀ fMin L α :=
  mul_pos (sub_pos.2 hfMin_lt) (Real.exp_pos _)

/-- Sharp single-epoch approximate descent recursion for the Shuffled Proximal Point Method
(valid for all `N ≥ 1`), with multiplicative growth factor `1 + 2 * L ^ 3 * N ^ 3 * α ^ 3`. -/
theorem ppm_descent_recursion_two {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {L fMin α : ℝ} {σ : Equiv.Perm (Fin N)} {xPrev xNext : EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (hα : α ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hEpoch : IsShuffledPPMEpoch fComp α σ xPrev xNext) :
    finiteSumObj fComp xNext - fMin ≤
      (1 + 2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3) * (finiteSumObj fComp xPrev - fMin) -
        ((N : ℝ) * α / 2) * ‖gradient (finiteSumObj fComp) xPrev‖ ^ 2 -
        ((1 - L * (N : ℝ) * α) / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
  have hL_pos := hA1.L_pos; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hα_pos := hα.1; have hLNα_le := mul_le_inv_sqrt_two hN hL_pos hα.2
  obtain ⟨xTilde, _, _, htele, hW⟩ :=
    ppm_epoch_telescope_and_disp_sq hN hA1 hfMin hα_pos hLNα_le hEpoch
  let gPrev := gradient (finiteSumObj fComp) xPrev
  let gAvg := (1 / (N : ℝ)) • ∑ j : Fin N, gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1))
  have hdiff_eq : xNext - xPrev = -((N : ℝ) * α) • gAvg := by
    rw [htele]; dsimp only [gAvg]; rw [smul_smul]; congr 1; field_simp [hN_pos.ne']
  have hdesc := hA1.descent_finiteSumObj hN xPrev xNext
  have hinner_id : inner ℝ gPrev (-((N : ℝ) * α) • gAvg) = -((N : ℝ) * α / 2) * ‖gPrev‖ ^ 2 -
      ((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 + ((N : ℝ) * α / 2) * ‖gPrev - gAvg‖ ^ 2 := by
    have hsq := norm_sub_sq_real gPrev gAvg
    rw [inner_smul_right]
    have h2 : 2 * inner ℝ gPrev gAvg = ‖gPrev‖ ^ 2 + ‖gAvg‖ ^ 2 - ‖gPrev - gAvg‖ ^ 2 := by linarith
    calc -((N : ℝ) * α) * inner ℝ gPrev gAvg
        = -((N : ℝ) * α / 2) * (2 * inner ℝ gPrev gAvg) := by ring
      _ = -((N : ℝ) * α / 2) * (‖gPrev‖ ^ 2 + ‖gAvg‖ ^ 2 - ‖gPrev - gAvg‖ ^ 2) := by rw [h2]
      _ = -((N : ℝ) * α / 2) * ‖gPrev‖ ^ 2 - ((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 +
            ((N : ℝ) * α / 2) * ‖gPrev - gAvg‖ ^ 2 := by ring
  have hgPrev_eq : gPrev = (1 / (N : ℝ)) • ∑ j : Fin N, gradient (fun z ↦ fComp z (σ j)) xPrev := by
    dsimp only [gPrev]; rw [hA1.gradient_finiteSumObj xPrev]; congr 1
    exact (sum_perm_comp σ (fun j ↦ gradient (fun z ↦ fComp z j) xPrev)).symm
  have hg_diff_sq : ‖gPrev - gAvg‖ ^ 2 ≤
      (L ^ 2 / (N : ℝ)) * ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2 := by
    have hvec_diff : gPrev - gAvg = (1 / (N : ℝ)) • ∑ j : Fin N,
        (gradient (fun z ↦ fComp z (σ j)) xPrev -
          gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1))) := by
      rw [hgPrev_eq]; dsimp only [gAvg]; rw [← smul_sub, ← Finset.sum_sub_distrib]
    have hnorm_sum : ‖gPrev - gAvg‖ ≤ (1 / (N : ℝ)) * L *
        ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ := by
      rw [hvec_diff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ j : Fin N, (gradient (fun z ↦ fComp z (σ j)) xPrev -
              gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1)))‖
          ≤ ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ j)) xPrev -
              gradient (fun z ↦ fComp z (σ j)) (xTilde (j.val + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, L * ‖xTilde (j.val + 1) - xPrev‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_sub_rev]; exact hA1.lipschitz_comp (σ j) (xTilde (j.val + 1)) xPrev
        _ = L * ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ := by rw [← Finset.mul_sum]
    have hcs := sq_sum_le_card_mul_sum_sq Finset.univ
      (fun j : Fin N ↦ ‖xTilde (j.val + 1) - xPrev‖)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2; rw [mul_pow] at hsq
    calc ‖gPrev - gAvg‖ ^ 2
        ≤ ((1 / (N : ℝ)) * L) ^ 2 * ((N : ℝ) * ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2) :=
          hsq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = (L ^ 2 / (N : ℝ)) * ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2 := by
          field_simp [hN_pos.ne']
  have hnorm_diff : ‖xNext - xPrev‖ ^ 2 = ((N : ℝ) * α) ^ 2 * ‖gAvg‖ ^ 2 := by
    rw [hdiff_eq, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_pow]
  have havg_eq : ((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 =
      (1 / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
    rw [hnorm_diff]; field_simp [hN_pos.ne', hα_pos.ne']
  have herr_le : ((N : ℝ) * α / 2) * ‖gPrev - gAvg‖ ^ 2 ≤
      2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3 * (finiteSumObj fComp xPrev - fMin) := by
    calc ((N : ℝ) * α / 2) * ‖gPrev - gAvg‖ ^ 2
        ≤ ((N : ℝ) * α / 2) * ((L ^ 2 / (N : ℝ)) *
            ∑ j : Fin N, ‖xTilde (j.val + 1) - xPrev‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hg_diff_sq (by positivity)
      _ ≤ ((N : ℝ) * α / 2) * ((L ^ 2 / (N : ℝ)) *
            (4 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by positivity)) (by positivity)
      _ = 2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3 * (finiteSumObj fComp xPrev - fMin) := by
          field_simp [hN_pos.ne']; ring
  have hcomb : -((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 + L / 2 * ‖xNext - xPrev‖ ^ 2 =
      -((1 - L * (N : ℝ) * α) / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
    have h1 : -((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 = -(1 / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
      linarith [havg_eq]
    rw [h1]; field_simp [hN_pos.ne', hα_pos.ne']; ring
  have hinner_desc : inner ℝ gPrev (xNext - xPrev) = -((N : ℝ) * α / 2) * ‖gPrev‖ ^ 2 -
      ((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 + ((N : ℝ) * α / 2) * ‖gPrev - gAvg‖ ^ 2 := by
    rw [hdiff_eq, hinner_id]
  have h_expand : (1 + 2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3) * (finiteSumObj fComp xPrev - fMin) =
      (finiteSumObj fComp xPrev - fMin) +
        2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3 * (finiteSumObj fComp xPrev - fMin) := by ring
  rw [norm_sub_rev xPrev xNext, hinner_desc] at hdesc
  linarith [hdesc, hcomb, herr_le, h_expand]

/-- Single-epoch approximate descent recursion for the Shuffled Proximal Point Method
(valid for all `N ≥ 1`), with multiplicative growth factor `1 + 6 * L ^ 3 * N ^ 3 * α ^ 3`. -/
theorem ppm_descent_recursion {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {L fMin α : ℝ} {σ : Equiv.Perm (Fin N)} {xPrev xNext : EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (hα : α ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hEpoch : IsShuffledPPMEpoch fComp α σ xPrev xNext) :
    finiteSumObj fComp xNext - fMin ≤
      (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3) * (finiteSumObj fComp xPrev - fMin) -
        ((N : ℝ) * α / 2) * ‖gradient (finiteSumObj fComp) xPrev‖ ^ 2 -
        ((1 - L * (N : ℝ) * α) / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
  have h2 := ppm_descent_recursion_two hN hA1 hfMin hα hEpoch
  have hL_pos := hA1.L_pos; have hα_pos := hα.1
  have hgrow : (1 + 2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3) * (finiteSumObj fComp xPrev - fMin) ≤
      (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3) * (finiteSumObj fComp xPrev - fMin) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ L ^ 3 * (N : ℝ) ^ 3 * α ^ 3 by positivity])
      (finiteSumObj_sub_nonneg hN hfMin xPrev)
  linarith

/-- Approximate descent property and uniform objective upper bound for any trajectory of the
Shuffled Proximal Point Method (`N ≥ 1`), under `α_t ∈ (0, 1 / (√2 * L * N)]` and
`Summable (fun t ↦ α (t + 1) ^ 3)`. -/
theorem ppm_approx_descent {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (hTraj : IsShuffledPPMTrajectory fComp x₀ α σ x)
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∀ t : ℕ, finiteSumObj fComp (x t) - fMin ≤ ppmConstG fComp x₀ fMin L α) ∧
      (∀ t ≥ 1, finiteSumObj fComp (x t) ≤ finiteSumObj fComp (x (t - 1)) -
        ((N : ℝ) * α t / 2) * ‖gradient (finiteSumObj fComp) (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 +
        2 * ppmConstG fComp x₀ fMin L α * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3) := by
  have hL_pos := hA1.L_pos
  have h1LNα_pos : ∀ t ≥ 1, 0 < 1 - L * (N : ℝ) * α t := fun t ht ↦ by
    have hLNα := mul_le_inv_sqrt_two hN hL_pos (hα_mem t ht).2
    have hlt1 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.2 (by norm_num))]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hprod : ∀ t : ℕ, finiteSumObj fComp (x t) - fMin ≤ (finiteSumObj fComp x₀ - fMin) *
      ∏ j ∈ Finset.range t, (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := by
    intro t
    induction t with
    | zero => rw [hTraj.zero, Finset.range_zero, Finset.prod_empty, mul_one]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k; have hαk1 := (hα_mem (k + 1) hk1).1
      have hrec := ppm_descent_recursion hN hA1 hfMin (hα_mem (k + 1) hk1) (hTraj.step hk1)
      rw [Nat.add_sub_cancel] at hrec
      have hgrad_nonneg : 0 ≤ ((N : ℝ) * α (k + 1) / 2) *
          ‖gradient (finiteSumObj fComp) (x k)‖ ^ 2 := by positivity
      have hdiff_nonneg : 0 ≤ ((1 - L * (N : ℝ) * α (k + 1)) / (2 * (N : ℝ) * α (k + 1))) *
          ‖x (k + 1) - x k‖ ^ 2 := by have h2 := (h1LNα_pos (k + 1) hk1).le; positivity
      have hstep : finiteSumObj fComp (x (k + 1)) - fMin ≤
          (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (k + 1) ^ 3) * (finiteSumObj fComp (x k) - fMin) := by
        linarith
      calc finiteSumObj fComp (x (k + 1)) - fMin
          ≤ (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (k + 1) ^ 3) * (finiteSumObj fComp (x k) - fMin) :=
            hstep
        _ ≤ (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (k + 1) ^ 3) * ((finiteSumObj fComp x₀ - fMin) *
              ∏ j ∈ Finset.range k, (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (finiteSumObj fComp x₀ - fMin) *
              ∏ j ∈ Finset.range (k + 1), (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := by
            rw [Finset.prod_range_succ]; ring
  have hsumm := hα_cube.mul_left (6 * L ^ 3 * (N : ℝ) ^ 3)
  have hbound : ∀ t : ℕ, finiteSumObj fComp (x t) - fMin ≤ ppmConstG fComp x₀ fMin L α := by
    intro t
    have hprod_le : ∏ j ∈ Finset.range t, (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) ≤
        Real.exp (∑' j : ℕ, 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := by
      calc ∏ j ∈ Finset.range t, (1 + 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3)
          ≤ ∏ j ∈ Finset.range t, Real.exp (6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) :=
            Finset.prod_le_prod₀
              (fun j _ ↦ by have := (hα_mem (j + 1) (Nat.succ_pos j)).1; positivity)
              (fun j _ ↦ by rw [add_comm]; exact Real.add_one_le_exp _)
        _ = Real.exp (∑ j ∈ Finset.range t, 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' j : ℕ, 6 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) :=
            Real.exp_le_exp.2 (hsumm.sum_le_tsum (Finset.range t) fun j _ ↦ by
              have := (hα_mem (j + 1) (Nat.succ_pos j)).1; positivity)
    rw [ppmConstG_apply]
    exact (hprod t).trans (mul_le_mul_of_nonneg_left hprod_le (finiteSumObj_sub_nonneg hN hfMin x₀))
  refine ⟨hbound, fun t ht ↦ ?_⟩
  have hrec2 := ppm_descent_recursion_two hN hA1 hfMin (hα_mem t ht) (hTraj.step ht)
  have hcoeff_nonneg : 0 ≤ 2 * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3 := by
    have := (hα_mem t ht).1; positivity
  have herr_bound : 2 * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3 * (finiteSumObj fComp (x (t - 1)) - fMin) ≤
      2 * ppmConstG fComp x₀ fMin L α * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (hbound (t - 1)) hcoeff_nonneg]
  linarith

/-- Epoch step-length bound for the Shuffled Proximal Point Method (`N ≥ 1`):
`‖x t - x (t - 1)‖ ≤ 2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * ppmConstG fComp x₀ fMin L α) * α t`
for all `t ≥ 1`. -/
theorem ppm_norm_iter_sub_le {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (hTraj : IsShuffledPPMTrajectory fComp x₀ α σ x)
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) {t : ℕ} (ht : 1 ≤ t) :
    ‖x t - x (t - 1)‖ ≤
      2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * ppmConstG fComp x₀ fMin L α) * α t := by
  have hL_pos := hA1.L_pos; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hα_pos := (hα_mem t ht).1; have hLNα_le := mul_le_inv_sqrt_two hN hL_pos (hα_mem t ht).2
  obtain ⟨xTilde, _, _, htele, hW⟩ :=
    ppm_epoch_telescope_and_disp_sq hN hA1 hfMin hα_pos hLNα_le (hTraj.step ht)
  set G : ℝ := ppmConstG fComp x₀ fMin L α
  have hG_bound := (ppm_approx_descent hN hA1 hfMin hTraj hα_mem hα_cube).1 (t - 1)
  let sLG : ℝ := Real.sqrt (L * G)
  have hsLG_nonneg : 0 ≤ sLG := Real.sqrt_nonneg _
  have hsLG_sq : sLG ^ 2 = L * G :=
    Real.sq_sqrt (mul_nonneg hL_pos.le (ppmConstG_nonneg hN hfMin α))
  have hW_G : ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ ^ 2 ≤
      4 * L * (N : ℝ) ^ 3 * α t ^ 2 * G :=
    hW.trans (mul_le_mul_of_nonneg_left hG_bound (by positivity))
  have hdisp_sum : ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ ≤ 2 * (N : ℝ) ^ 2 * α t * sLG := by
    have hcs := sq_sum_le_card_mul_sum_sq Finset.univ
      (fun j : Fin N ↦ ‖xTilde (j.val + 1) - x (t - 1)‖)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq_le : (∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖) ^ 2 ≤
        (2 * (N : ℝ) ^ 2 * α t * sLG) ^ 2 := by
      calc (∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖) ^ 2
          ≤ (N : ℝ) * ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ ^ 2 := hcs
        _ ≤ (N : ℝ) * (4 * L * (N : ℝ) ^ 3 * α t ^ 2 * G) :=
            mul_le_mul_of_nonneg_left hW_G hN_pos.le
        _ = (2 * (N : ℝ) ^ 2 * α t) ^ 2 * sLG ^ 2 := by rw [hsLG_sq]; ring
        _ = (2 * (N : ℝ) ^ 2 * α t * sLG) ^ 2 := by ring
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ norm_nonneg _),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2 * α t * sLG)]
    exact Real.sqrt_le_sqrt hsq_le
  have hgrad_sum : ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖ ≤
      Real.sqrt 2 * (N : ℝ) * sLG := by
    have hcs := sq_sum_le_card_mul_sum_sq Finset.univ
      (fun j : Fin N ↦ ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq_sum : ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖ ^ 2 ≤
        2 * L * (N : ℝ) * G := by
      calc ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖ ^ 2
          ≤ ∑ j : Fin N, 2 * L * (fComp (x (t - 1)) (σ t j) - fMin) :=
            Finset.sum_le_sum fun j _ ↦ hA1.norm_gradient_comp_sq_le hfMin (σ t j) (x (t - 1))
        _ = 2 * L * ∑ j : Fin N, (fComp (x (t - 1)) j - fMin) := by
            rw [← Finset.mul_sum, sum_perm_comp (σ t) (fun j ↦ fComp (x (t - 1)) j - fMin)]
        _ = 2 * L * (N : ℝ) * (finiteSumObj fComp (x (t - 1)) - fMin) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, finiteSumObj_apply]; field_simp [hN_pos.ne']
        _ ≤ 2 * L * (N : ℝ) * G := mul_le_mul_of_nonneg_left hG_bound (by positivity)
    have hsq_le : (∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖) ^ 2 ≤
        (Real.sqrt 2 * (N : ℝ) * sLG) ^ 2 := by
      calc (∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖) ^ 2
          ≤ (N : ℝ) * ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖ ^ 2 := hcs
        _ ≤ (N : ℝ) * (2 * L * (N : ℝ) * G) := mul_le_mul_of_nonneg_left hsq_sum hN_pos.le
        _ = (Real.sqrt 2) ^ 2 * (N : ℝ) ^ 2 * sLG ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), hsLG_sq]; ring
        _ = (Real.sqrt 2 * (N : ℝ) * sLG) ^ 2 := by ring
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ norm_nonneg _),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * (N : ℝ) * sLG)]
    exact Real.sqrt_le_sqrt hsq_le
  have hnorm_total : ‖x t - x (t - 1)‖ ≤
      α t * (L * ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ +
        ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖) := by
    rw [htele, norm_smul, norm_neg, Real.norm_of_nonneg hα_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    calc ‖∑ j : Fin N, gradient (fun z ↦ fComp z (σ t j)) (xTilde (j.val + 1))‖
        ≤ ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (xTilde (j.val + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin N, (‖gradient (fun z ↦ fComp z (σ t j)) (xTilde (j.val + 1)) -
            gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖ +
            ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖) :=
          Finset.sum_le_sum fun j _ ↦ norm_le_norm_sub_add _ _
      _ ≤ ∑ j : Fin N, (L * ‖xTilde (j.val + 1) - x (t - 1)‖ +
            ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖) :=
          Finset.sum_le_sum fun j _ ↦
            add_le_add (hA1.lipschitz_comp (σ t j) (xTilde (j.val + 1)) (x (t - 1))) le_rfl
      _ = L * ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ +
            ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdisp_sqrt2 : L * ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ ≤
      Real.sqrt 2 * (N : ℝ) * sLG := by
    have hmul : L * ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ ≤
        2 * (L * (N : ℝ) * α t) * (N : ℝ) * sLG := by
      linarith [mul_le_mul_of_nonneg_left hdisp_sum hL_pos.le]
    have h2 : 2 * (L * (N : ℝ) * α t) * (N : ℝ) * sLG ≤ 2 * (1 / Real.sqrt 2) * (N : ℝ) * sLG :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLNα_le (by norm_num)) hN_pos.le) hsLG_nonneg
    have h2sqrt : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      calc 2 * (1 / Real.sqrt 2) = (Real.sqrt 2) ^ 2 / Real.sqrt 2 := by
            rw [Real.sq_sqrt (by norm_num)]; ring
        _ = Real.sqrt 2 := by rw [sq, mul_div_cancel_right₀ _ hpos]
    rw [h2sqrt] at h2; exact hmul.trans h2
  calc ‖x t - x (t - 1)‖
      ≤ α t * (L * ∑ j : Fin N, ‖xTilde (j.val + 1) - x (t - 1)‖ +
          ∑ j : Fin N, ‖gradient (fun z ↦ fComp z (σ t j)) (x (t - 1))‖) := hnorm_total
    _ ≤ α t * (Real.sqrt 2 * (N : ℝ) * sLG + Real.sqrt 2 * (N : ℝ) * sLG) :=
        mul_le_mul_of_nonneg_left (add_le_add hdisp_sqrt2 hgrad_sum) hα_pos.le
    _ = 2 * Real.sqrt 2 * (N : ℝ) * sLG * α t := by ring

end ApproxDescentPPM

end Papers.arxiv_2110_04926

end
