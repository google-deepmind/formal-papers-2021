module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Arango, "Oscillation time and damping
   coefficients in a nonlinear pendulum", arXiv:2101.09400, https://arxiv.org/abs/2101.09400.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Pendulum Definitions, Linearized Solution, Energy Stability, and Phase Flow

Core definitions and foundational well-posedness results for the damped nonlinear pendulum
$$\ddot{x} + 2\alpha \dot{x} + x(1 + f(x)) = 0$$
from Section 1 and Section 2 of Jaime Arango, *Oscillation time and damping coefficients in a
nonlinear pendulum* (`arXiv:2101.09400v2`).

## Main declarations

* `Papers.«arxiv-2101.09400».HasSofteningRestoringForce`: Working hypothesis on the nonlinear
  restoring force factor `f : ℝ → ℝ` near `0` (smooth, locally even, and
  `f(x) = -a * x ^ 2 + O(|x| ^ 4)` with `a > 0`).
* `Papers.«arxiv-2101.09400».IsPendulumPhaseSolOn`,
  `Papers.«arxiv-2101.09400».IsPendulumPhaseSol`: Phase-space solution predicates for
  `x' = v`, `v' = -2 * α * v - x * (1 + f x)`.
* `Papers.«arxiv-2101.09400».underdampedFreq`, `Papers.«arxiv-2101.09400».linearPendulumX`,
  `Papers.«arxiv-2101.09400».linearPendulumV`, `Papers.«arxiv-2101.09400».linearOscillationTime`:
  Closed-form underdamped linear solution (`f ≡ 0`) and linear oscillation period
  `2 * π / √(1 - α ^ 2)`.
* `Papers.«arxiv-2101.09400».pendulumEnergy`,
  `Papers.«arxiv-2101.09400».hasDerivAt_pendulumEnergy`: Mechanical energy Lyapunov function
  and its dissipation rate `-2 * α * v(t) ^ 2 ≤ 0`.
* `Papers.«arxiv-2101.09400».pendulumX`, `Papers.«arxiv-2101.09400».pendulumV`: Canonical phase
  flow starting at `(x₀, 0)`, with global forward existence, uniqueness, and uniform stability
  in `α ∈ [0, 1)` for small `|x₀|`.
* `Papers.«arxiv-2101.09400».duffingRestoringForce`,
  `Papers.«arxiv-2101.09400».mathPendulumRestoringForce`: Concrete nonlinear pendulum models
  satisfying `HasSofteningRestoringForce`.

## Source correspondence

* `\label{eq:pendulum}`, `\label{eq:pendulum-phase}`: `IsPendulumPhaseSolOn`,
  `IsPendulumPhaseSol`.
* `\label{main_assumption}`: `HasSofteningRestoringForce`.
* `\label{eq:linear_xv}`: `underdampedFreq`, `linearPendulumX`, `linearPendulumV`,
  `linearOscillationTime`, and `isPendulumPhaseSol_linearPendulum`.
* Section 1 & Section 2 well-posedness and stability of `(0, 0)`: `pendulumEnergy`,
  `exists_forward_pendulum_sol_and_stable`, `pendulumX`, `pendulumV`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2101_09400

open Set Filter MeasureTheory intervalIntegral
open scoped Topology NNReal

/-! ### 1. Working Hypothesis on the Restoring Force -/

/-- Working hypothesis on the nonlinear restoring force factor `f : ℝ → ℝ` near `0`:
`f` is smooth, locally even on `(-ε, ε)`, and satisfies `f(x) = -a * x ^ 2 + O(|x| ^ 4)`
with `a > 0`. -/
def HasSofteningRestoringForce (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ 0 < a ∧
    ∃ ε > 0, ∃ C ≥ 0, ∀ x : ℝ, |x| < ε →
      f (-x) = f x ∧ |f x + a * x ^ 2| ≤ C * |x| ^ 4

/-- Unfolding lemma for `HasSofteningRestoringForce`. -/
theorem hasSofteningRestoringForce_def (f : ℝ → ℝ) (a : ℝ) :
    HasSofteningRestoringForce f a =
      (ContDiff ℝ ⊤ f ∧ 0 < a ∧
        ∃ ε > 0, ∃ C ≥ 0, ∀ x : ℝ, |x| < ε →
          f (-x) = f x ∧ |f x + a * x ^ 2| ≤ C * |x| ^ 4) := rfl

lemma HasSofteningRestoringForce.contDiff {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) : ContDiff ℝ ⊤ f := hf.1

lemma HasSofteningRestoringForce.a_pos {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) : 0 < a := hf.2.1

/-- Under `HasSofteningRestoringForce f a`, we have `f 0 = 0`, `deriv f 0 = 0`, and
`f x < 0` for all sufficiently small nonzero `x`. -/
lemma HasSofteningRestoringForce.exists_local_bounds {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    f 0 = 0 ∧ deriv f 0 = 0 ∧
      ∃ ε₀ > 0, ∀ x : ℝ, |x| < ε₀ →
        f (-x) = f x ∧ |f x| ≤ 1 / 2 ∧ (x ≠ 0 → f x < 0) := by
  obtain ⟨hsm, ha, ε, hε, C, hC, hloc⟩ := hf
  have hf0 : f 0 = 0 := by
    have h0 := (hloc 0 (by simpa using hε)).2
    simpa using h0
  have hdf0 : deriv f 0 = 0 := by
    have hd : HasDerivAt f (deriv f 0) 0 :=
      (hsm.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd_neg : HasDerivAt (fun x ↦ f (-x)) (-deriv f 0) 0 := by
      have h1 : HasDerivAt f (deriv f 0) (-0) := by simpa using hd
      have hcomp : HasDerivAt (f ∘ fun x : ℝ ↦ -x) (deriv f 0 * (-1)) 0 :=
        h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      convert hcomp using 1
      · rfl
      · ring
    have hev : (fun x ↦ f (-x)) =ᶠ[𝓝 (0 : ℝ)] f := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact (hloc x hx).1
    have h_eq : -deriv f 0 = deriv f 0 := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd
    linarith
  let ε₁ := min ε (min (Real.sqrt (a / (2 * (C + 1)))) (Real.sqrt (1 / (3 * (a + 1)))))
  have hε₁ : 0 < ε₁ := by
    refine lt_min hε (lt_min ?_ ?_)
    · exact Real.sqrt_pos.mpr (by positivity)
    · exact Real.sqrt_pos.mpr (by positivity)
  refine ⟨hf0, hdf0, ε₁, hε₁, fun x hx ↦ ?_⟩
  have hxε : |x| < ε := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_a : |x| < Real.sqrt (a / (2 * (C + 1))) :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hx_b : |x| < Real.sqrt (1 / (3 * (a + 1))) :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hx2_a : x ^ 2 ≤ a / (2 * (C + 1)) := by
    have hsq : |x| ^ 2 ≤ (Real.sqrt (a / (2 * (C + 1)))) ^ 2 := by gcongr
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
  have hx2_b : x ^ 2 ≤ 1 / (3 * (a + 1)) := by
    have hsq : |x| ^ 2 ≤ (Real.sqrt (1 / (3 * (a + 1)))) ^ 2 := by gcongr
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
  obtain ⟨heven, hrem⟩ := hloc x hxε
  have h2 : C * |x| ^ 4 ≤ (a / 2) * x ^ 2 := by
    have h4 : |x| ^ 4 = x ^ 2 * x ^ 2 := by
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [h4]
    calc C * (x ^ 2 * x ^ 2)
      _ ≤ (C + 1) * (x ^ 2 * (a / (2 * (C + 1)))) := by gcongr; linarith
      _ = (a / 2) * x ^ 2 := by field_simp
  refine ⟨heven, ?_, ?_⟩
  · have h1 : |f x| ≤ C * |x| ^ 4 + a * x ^ 2 := by
      have htri : |f x| - |-(a * x ^ 2)| ≤ |f x - -(a * x ^ 2)| := abs_sub_abs_le_abs_sub _ _
      have habs : |-(a * x ^ 2)| = a * x ^ 2 := by
        rw [abs_neg, abs_mul, abs_of_pos ha, abs_of_nonneg (sq_nonneg x)]
      have hsub : f x - -(a * x ^ 2) = f x + a * x ^ 2 := by ring
      rw [habs, hsub] at htri
      linarith
    calc |f x|
      _ ≤ (a / 2) * x ^ 2 + a * x ^ 2 := by linarith
      _ ≤ (3 * a / 2) * (1 / (3 * (a + 1))) := by
        have : (a / 2) * x ^ 2 + a * x ^ 2 = (3 * a / 2) * x ^ 2 := by ring
        rw [this]
        gcongr
      _ ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < 2 * (a + 1) := by positivity
        have hprod :
            (3 * a / 2) * (1 / (3 * (a + 1))) * (2 * (a + 1)) ≤ (1 / 2) * (2 * (a + 1)) := by
          have hl : (3 * a / 2) * (1 / (3 * (a + 1))) * (2 * (a + 1)) = a := by
            field_simp
          have hr : (1 / 2 : ℝ) * (2 * (a + 1)) = a + 1 := by ring
          rw [hl, hr]
          linarith
        exact le_of_mul_le_mul_right hprod hpos
  · intro hx0
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hup : f x + a * x ^ 2 ≤ C * |x| ^ 4 := le_trans (le_abs_self _) hrem
    nlinarith

/-! ### 2. Phase-Space Pendulum System and Linearized Solution -/

/-- Phase-space vector field `(v, -2 * α * v - x * (1 + f x))` of the damped nonlinear pendulum. -/
def pendulumRHS (f : ℝ → ℝ) (α : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -2 * α * z.2 - z.1 * (1 + f z.1))

theorem pendulumRHS_def (f : ℝ → ℝ) (α : ℝ) (z : ℝ × ℝ) :
    pendulumRHS f α z = (z.2, -2 * α * z.2 - z.1 * (1 + f z.1)) := rfl

@[simp]
theorem pendulumRHS_apply (f : ℝ → ℝ) (α : ℝ) (x v : ℝ) :
    pendulumRHS f α (x, v) = (v, -2 * α * v - x * (1 + f x)) := rfl

/-- Predicate that `(x, v)` solves the phase-space pendulum ODE on a time set `S ⊆ ℝ`. -/
def IsPendulumPhaseSolOn (f : ℝ → ℝ) (α : ℝ) (S : Set ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt (fun s ↦ (x s, v s)) (pendulumRHS f α (x t, v t)) S t

/-- Global phase-space solution of the damped nonlinear pendulum on `ℝ`. -/
def IsPendulumPhaseSol (f : ℝ → ℝ) (α : ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s ↦ (x s, v s)) (pendulumRHS f α (x t, v t)) t

/-- Underdamped natural frequency `ω(α) = √(1 - α ^ 2)` for `α ∈ [0, 1)`. -/
noncomputable def underdampedFreq (α : ℝ) : ℝ :=
  Real.sqrt (1 - α ^ 2)

theorem underdampedFreq_def (α : ℝ) : underdampedFreq α = Real.sqrt (1 - α ^ 2) := rfl

lemma underdampedFreq_pos {α : ℝ} (hα : α < 1) (hα' : -1 < α) : 0 < underdampedFreq α := by
  unfold underdampedFreq
  exact Real.sqrt_pos.mpr (by nlinarith)

lemma underdampedFreq_sq {α : ℝ} (hα : α ^ 2 ≤ 1) : (underdampedFreq α) ^ 2 = 1 - α ^ 2 := by
  unfold underdampedFreq
  exact Real.sq_sqrt (sub_nonneg.mpr hα)

lemma alpha_sq_add_underdampedFreq_sq {α : ℝ} (hα : α ^ 2 ≤ 1) :
    α ^ 2 + (underdampedFreq α) ^ 2 = 1 := by
  rw [underdampedFreq_sq hα]
  ring

/-- Closed-form position `x_l(t)` of the linearized underdamped pendulum (`f ≡ 0`). -/
noncomputable def linearPendulumX (x₀ α t : ℝ) : ℝ :=
  let ω := underdampedFreq α;
  Real.exp (-α * t) / ω * (ω * Real.cos (ω * t) + α * Real.sin (ω * t)) * x₀

theorem linearPendulumX_def (x₀ α t : ℝ) :
    linearPendulumX x₀ α t =
      Real.exp (-α * t) / underdampedFreq α *
        (underdampedFreq α * Real.cos (underdampedFreq α * t) +
          α * Real.sin (underdampedFreq α * t)) * x₀ := rfl

/-- Closed-form velocity `v_l(t)` of the linearized underdamped pendulum (`f ≡ 0`). -/
noncomputable def linearPendulumV (x₀ α t : ℝ) : ℝ :=
  let ω := underdampedFreq α;
  -(Real.exp (-α * t) / ω) * Real.sin (ω * t) * x₀

theorem linearPendulumV_def (x₀ α t : ℝ) :
    linearPendulumV x₀ α t =
      -(Real.exp (-α * t) / underdampedFreq α) * Real.sin (underdampedFreq α * t) * x₀ := rfl

/-- Linear underdamped oscillation time `τ_l(α) = 2 * π / √(1 - α ^ 2)`. -/
noncomputable def linearOscillationTime (α : ℝ) : ℝ :=
  2 * Real.pi / underdampedFreq α

@[simp]
theorem linearPendulumX_zero (x₀ α : ℝ) (hα0 : -1 < α) (hα1 : α < 1) :
    linearPendulumX x₀ α 0 = x₀ := by
  have hω : underdampedFreq α ≠ 0 := (underdampedFreq_pos hα1 hα0).ne'
  simp only [linearPendulumX, mul_zero, Real.exp_zero, Real.cos_zero, mul_one,
    Real.sin_zero, add_zero]
  field_simp

@[simp]
theorem linearPendulumV_zero (x₀ α : ℝ) :
    linearPendulumV x₀ α 0 = 0 := by
  simp [linearPendulumV]

theorem hasDerivAt_linearPendulumX (x₀ α t : ℝ) (hα0 : -1 < α) (hα1 : α < 1) :
    HasDerivAt (linearPendulumX x₀ α) (linearPendulumV x₀ α t) t := by
  have hω : underdampedFreq α ≠ 0 := (underdampedFreq_pos hα1 hα0).ne'
  have hω2 : α ^ 2 + (underdampedFreq α) ^ 2 = 1 :=
    alpha_sq_add_underdampedFreq_sq (by nlinarith)
  set ω := underdampedFreq α
  have hlin_a : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hlin_w : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s ↦ Real.exp (-α * s) / ω)
      ((-α * Real.exp (-α * t)) / ω) t := by
    convert ((Real.hasDerivAt_exp (-α * t)).comp t hlin_a).div_const ω using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun s ↦ ω * Real.cos (ω * s) + α * Real.sin (ω * s))
      (ω * (-Real.sin (ω * t) * ω) + α * (Real.cos (ω * t) * ω)) t := by
    have hc : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin_w
    have hs : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin_w
    exact (hc.const_mul ω).add (hs.const_mul α)
  convert ((h1.mul h2).mul_const x₀) using 1
  · rfl
  · have hcancel :
        ((-α * Real.exp (-α * t)) / ω * (ω * Real.cos (ω * t) + α * Real.sin (ω * t)) +
          Real.exp (-α * t) / ω * (ω * (-Real.sin (ω * t) * ω) + α * (Real.cos (ω * t) * ω))) =
        -(Real.exp (-α * t) / ω) * Real.sin (ω * t) * (α ^ 2 + ω ^ 2) := by
      field_simp
      ring
    dsimp only [linearPendulumV]
    rw [hcancel]
    simp only [ω, hω2]
    ring

theorem hasDerivAt_linearPendulumV (x₀ α t : ℝ) (hα0 : -1 < α) (hα1 : α < 1) :
    HasDerivAt (linearPendulumV x₀ α)
      (-2 * α * linearPendulumV x₀ α t - linearPendulumX x₀ α t) t := by
  have hω : underdampedFreq α ≠ 0 := (underdampedFreq_pos hα1 hα0).ne'
  set ω := underdampedFreq α
  have hlin_a : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hlin_w : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s ↦ -(Real.exp (-α * s) / ω))
      (-((-α * Real.exp (-α * t)) / ω)) t := by
    convert (((Real.hasDerivAt_exp (-α * t)).comp t hlin_a).div_const ω).neg using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin_w
  convert ((h1.mul h2).mul_const x₀) using 1
  · rfl
  · dsimp only [linearPendulumX, linearPendulumV, ω]
    field_simp
    ring

theorem isPendulumPhaseSol_linearPendulum (x₀ α : ℝ) (hα0 : -1 < α) (hα1 : α < 1) :
    IsPendulumPhaseSol (fun _ ↦ 0) α (linearPendulumX x₀ α) (linearPendulumV x₀ α) := by
  intro t
  convert (hasDerivAt_linearPendulumX x₀ α t hα0 hα1).prodMk
    (hasDerivAt_linearPendulumV x₀ α t hα0 hα1) using 1
  simp [pendulumRHS]

/-! ### 3. Mechanical Energy and Uniform Stability -/

/-- Mechanical energy `E(x, v) = v ^ 2 / 2 + ∫_0^x u * (1 + f u) du` of the pendulum. -/
noncomputable def pendulumEnergy (f : ℝ → ℝ) (x v : ℝ) : ℝ :=
  v ^ 2 / 2 + ∫ u in (0 : ℝ)..x, u * (1 + f u)

theorem pendulumEnergy_def (f : ℝ → ℝ) (x v : ℝ) :
    pendulumEnergy f x v = v ^ 2 / 2 + ∫ u in (0 : ℝ)..x, u * (1 + f u) := rfl

theorem hasDerivAt_pendulumEnergy {f : ℝ → ℝ} (hf : Continuous f) {α : ℝ}
    {x v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-2 * α * v t - x t * (1 + f (x t))) t) :
    HasDerivAt (fun s ↦ pendulumEnergy f (x s) (v s)) (-2 * α * (v t) ^ 2) t := by
  have hcont : Continuous (fun u : ℝ ↦ u * (1 + f u)) := by fun_prop
  have hV : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, u * (1 + f u))
      (x t * (1 + f (x t))) (x t) :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 (x t))
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hkin : HasDerivAt (fun s ↦ (v s) ^ 2 / 2)
      (v t * (-2 * α * v t - x t * (1 + f (x t)))) t := by
    convert (hv.pow 2).div_const 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hcomp : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..x s, u * (1 + f u))
      (x t * (1 + f (x t)) * v t) t := hV.comp t hx
  convert hkin.add hcomp using 1
  · rfl
  · ring

theorem pendulumEnergy_nonincreasing {f : ℝ → ℝ} (hf : Continuous f) {α : ℝ} (hα : 0 ≤ α)
    {x v : ℝ → ℝ} (hsol : IsPendulumPhaseSol f α x v) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    pendulumEnergy f (x t₂) (v t₂) ≤ pendulumEnergy f (x t₁) (v t₁) := by
  have hcomp : ∀ t : ℝ, HasDerivAt x (v t) t ∧
      HasDerivAt v (-2 * α * v t - x t * (1 + f (x t))) t := fun t ↦
    ⟨(hsol t).fst, (hsol t).snd⟩
  apply antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_pendulumEnergy hf (hcomp t).1 (hcomp t).2).differentiableAt)
    (fun t ↦ ?_) ht
  rw [(hasDerivAt_pendulumEnergy hf (hcomp t).1 (hcomp t).2).deriv]
  have hv2 : 0 ≤ (v t) ^ 2 := sq_nonneg (v t)
  nlinarith

theorem pendulumEnergy_eq_initial {f : ℝ → ℝ} (hf : Continuous f)
    {x v : ℝ → ℝ} (hsol : IsPendulumPhaseSol f 0 x v) (t : ℝ) :
    pendulumEnergy f (x t) (v t) = pendulumEnergy f (x 0) (v 0) := by
  have hcomp : ∀ s : ℝ, HasDerivAt x (v s) s ∧
      HasDerivAt v (-2 * 0 * v s - x s * (1 + f (x s))) s := fun s ↦
    ⟨(hsol s).fst, (hsol s).snd⟩
  apply is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_pendulumEnergy hf (hcomp s).1 (hcomp s).2).differentiableAt)
  intro s
  rw [(hasDerivAt_pendulumEnergy hf (hcomp s).1 (hcomp s).2).deriv]
  ring

/-- Quadratic potential bounds `x ^ 2 / 4 ≤ ∫_0^x u * (1 + f u) du ≤ 3 * x ^ 2 / 4`
whenever `|f u| ≤ 1 / 2` on `[0, x]` (or `[x, 0]`). -/
theorem potential_bounds_of_abs_le_half {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ}
    (hb : ∀ u : ℝ, |u| ≤ ε → |f u| ≤ 1 / 2) {x : ℝ} (hx : |x| ≤ ε) :
    x ^ 2 / 4 ≤ ∫ u in (0 : ℝ)..x, u * (1 + f u) ∧
      ∫ u in (0 : ℝ)..x, u * (1 + f u) ≤ 3 * x ^ 2 / 4 := by
  have hcont_f : Continuous (fun u : ℝ ↦ u * (1 + f u)) := by fun_prop
  have hcont_lo : Continuous (fun u : ℝ ↦ u / 2) := by fun_prop
  have hcont_hi : Continuous (fun u : ℝ ↦ 3 * u / 2) := by fun_prop
  have hint_lo : ∫ u in (0 : ℝ)..x, u / 2 = x ^ 2 / 4 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 4) (u / 2) u := by
      intro u _
      convert ((hasDerivAt_id u).pow 2).div_const 4 using 1
      · rfl
      · norm_num; ring
    rw [integral_eq_sub_of_hasDerivAt hd (hcont_lo.intervalIntegrable 0 x)]
    ring
  have hint_hi : ∫ u in (0 : ℝ)..x, 3 * u / 2 = 3 * x ^ 2 / 4 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x, HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2 / 4) (3 * u / 2) u := by
      intro u _
      convert (((hasDerivAt_id u).pow 2).const_mul 3).div_const 4 using 1
      · rfl
      · norm_num; ring
    rw [integral_eq_sub_of_hasDerivAt hd (hcont_hi.intervalIntegrable 0 x)]
    ring
  rcases le_total 0 x with h0x | hx0
  · refine ⟨?_, ?_⟩
    · rw [← hint_lo]
      apply integral_mono_on h0x (hcont_lo.intervalIntegrable 0 x) (hcont_f.intervalIntegrable 0 x)
      intro u hu
      have huε : |u| ≤ ε := by
        rw [abs_of_nonneg hu.1]
        exact hu.2.trans (by rwa [abs_of_nonneg h0x] at hx)
      have hfu := (abs_le.mp (hb u huε)).1
      nlinarith [hu.1]
    · rw [← hint_hi]
      apply integral_mono_on h0x (hcont_f.intervalIntegrable 0 x) (hcont_hi.intervalIntegrable 0 x)
      intro u hu
      have huε : |u| ≤ ε := by
        rw [abs_of_nonneg hu.1]
        exact hu.2.trans (by rwa [abs_of_nonneg h0x] at hx)
      have hfu := (abs_le.mp (hb u huε)).2
      nlinarith [hu.1]
  · refine ⟨?_, ?_⟩
    · rw [← hint_lo, integral_symm x 0, integral_symm x 0, neg_le_neg_iff]
      apply integral_mono_on hx0 (hcont_f.intervalIntegrable x 0) (hcont_lo.intervalIntegrable x 0)
      intro u hu
      have huε : |u| ≤ ε := by
        rw [abs_of_nonpos hu.2]
        have : -x ≤ ε := by rwa [abs_of_nonpos hx0] at hx
        linarith [hu.1]
      have hfu := (abs_le.mp (hb u huε)).1
      nlinarith [hu.2]
    · rw [← hint_hi, integral_symm x 0, integral_symm x 0, neg_le_neg_iff]
      apply integral_mono_on hx0 (hcont_hi.intervalIntegrable x 0) (hcont_f.intervalIntegrable x 0)
      intro u hu
      have huε : |u| ≤ ε := by
        rw [abs_of_nonpos hu.2]
        have : -x ≤ ε := by rwa [abs_of_nonpos hx0] at hx
        linarith [hu.1]
      have hfu := (abs_le.mp (hb u huε)).2
      nlinarith [hu.2]

/-! ### 4. Global Existence, Uniqueness, and Canonical Phase Flow -/

/-- Clamping map `max (-R) (min R x)` used to localize the nonlinear restoring force. -/
private def clampR (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma clampR_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampR R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  simp [clampR, min_eq_right h2, max_eq_right h1]

private lemma clampR_mem_Icc {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clampR R x ∈ Icc (-R) R := by
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma lipschitzWith_clampR (R : ℝ) : LipschitzWith 1 (clampR R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampR]
  have h1 : |min R x - min R y| ≤ |x - y| := by
    rcases le_total R x with hRx | hxR <;> rcases le_total R y with hRy | hyR
    · simp [min_eq_left hRx, min_eq_left hRy]
    · simp only [min_eq_left hRx, min_eq_right hyR]
      rw [abs_of_nonneg (sub_nonneg.mpr hyR), abs_of_nonneg (sub_nonneg.mpr (hyR.trans hRx))]
      linarith
    · simp only [min_eq_right hxR, min_eq_left hRy]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxR),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (hxR.trans hRy))]
      linarith
    · simp [min_eq_right hxR, min_eq_right hyR]
  rcases le_total (-R) (min R x) with hmx | hxm <;>
    rcases le_total (-R) (min R y) with hmy | hym
  · simpa [max_eq_right hmx, max_eq_right hmy] using h1
  · simp only [max_eq_right hmx, max_eq_left hym]
    rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
    have h2 : min R x - min R y ≤ |min R x - min R y| := le_abs_self _
    linarith
  · simp only [max_eq_left hxm, max_eq_right hmy]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmy)]
    have h2 : min R y - min R x ≤ |min R x - min R y| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · simp [max_eq_left hxm, max_eq_left hym]

private noncomputable def truncPendulumRHS (f : ℝ → ℝ) (R α : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -2 * α * z.2 - clampR R z.1 * (1 + f (clampR R z.1)))

private lemma exists_lipschitzWith_truncPendulumRHS {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {R : ℝ} (hR : 0 < R) (α : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (truncPendulumRHS f R α) := by
  let g : ℝ → ℝ := fun u ↦ u * (1 + f u)
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_id.mul (contDiff_const.add hf)
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  have hg_cont_deriv : Continuous (deriv g) := hg_smooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc (a := -R) (b := R).exists_bound_of_continuousOn
    hg_cont_deriv.continuousOn
  let Kg : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hKg : LipschitzOnWith Kg g (Icc (-R) R) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun u _ ↦ hg_diff.differentiableAt)
      (fun u hu ↦ ?_) (convex_Icc (-R) R)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact (hM u hu).trans (le_max_left M 0)
  refine ⟨⟨max 1 (2 * |α| + Kg), by positivity⟩, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [truncPendulumRHS, Real.dist_eq]
  change max |z₁.2 - z₂.2|
      |(-2 * α * z₁.2 - clampR R z₁.1 * (1 + f (clampR R z₁.1))) -
        (-2 * α * z₂.2 - clampR R z₂.1 * (1 + f (clampR R z₂.1)))| ≤
    max 1 (2 * |α| + Kg) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2|
  have hd1 : |z₁.2 - z₂.2| ≤ max 1 (2 * |α| + Kg) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
    calc |z₁.2 - z₂.2|
      _ ≤ 1 * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
          linarith [le_max_right |z₁.1 - z₂.1| |z₁.2 - z₂.2|]
      _ ≤ max 1 (2 * |α| + Kg) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
          gcongr; exact le_max_left _ _
  have hc1 : |clampR R z₁.1 - clampR R z₂.1| ≤ |z₁.1 - z₂.1| := by
    simpa [Real.dist_eq] using (lipschitzWith_clampR R).dist_le_mul z₁.1 z₂.1
  have hglip : |clampR R z₁.1 * (1 + f (clampR R z₁.1)) -
      clampR R z₂.1 * (1 + f (clampR R z₂.1))| ≤ Kg * |z₁.1 - z₂.1| := by
    have hsub := hKg.dist_le_mul (clampR R z₁.1) (clampR_mem_Icc hR.le z₁.1)
      (clampR R z₂.1) (clampR_mem_Icc hR.le z₂.1)
    simp only [Real.dist_eq, g] at hsub
    calc _ ≤ Kg * |clampR R z₁.1 - clampR R z₂.1| := hsub
      _ ≤ Kg * |z₁.1 - z₂.1| := by gcongr
  have hd2 : |(-2 * α * z₁.2 - clampR R z₁.1 * (1 + f (clampR R z₁.1))) -
      (-2 * α * z₂.2 - clampR R z₂.1 * (1 + f (clampR R z₂.1)))| ≤
      max 1 (2 * |α| + Kg) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
    have htri : |(-2 * α * z₁.2 - clampR R z₁.1 * (1 + f (clampR R z₁.1))) -
        (-2 * α * z₂.2 - clampR R z₂.1 * (1 + f (clampR R z₂.1)))| ≤
        2 * |α| * |z₁.2 - z₂.2| +
          |clampR R z₁.1 * (1 + f (clampR R z₁.1)) -
            clampR R z₂.1 * (1 + f (clampR R z₂.1))| := by
      have heq : (-2 * α * z₁.2 - clampR R z₁.1 * (1 + f (clampR R z₁.1))) -
          (-2 * α * z₂.2 - clampR R z₂.1 * (1 + f (clampR R z₂.1))) =
          (-2 * α) * (z₁.2 - z₂.2) -
            (clampR R z₁.1 * (1 + f (clampR R z₁.1)) -
              clampR R z₂.1 * (1 + f (clampR R z₂.1))) := by ring
      rw [heq]
      calc _ ≤ |(-2 * α) * (z₁.2 - z₂.2)| +
            |clampR R z₁.1 * (1 + f (clampR R z₁.1)) -
              clampR R z₂.1 * (1 + f (clampR R z₂.1))| := abs_sub _ _
        _ = 2 * |α| * |z₁.2 - z₂.2| + _ := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc _ ≤ 2 * |α| * |z₁.2 - z₂.2| + Kg * |z₁.1 - z₂.1| := by linarith
      _ ≤ (2 * |α| + Kg) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
          have := le_max_left |z₁.1 - z₂.1| |z₁.2 - z₂.2|
          have := le_max_right |z₁.1 - z₂.1| |z₁.2 - z₂.2|
          nlinarith [abs_nonneg α, NNReal.coe_nonneg Kg]
      _ ≤ max 1 (2 * |α| + Kg) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
          gcongr; exact le_max_right _ _
  exact max_le hd1 hd2

/-- Forward step-by-step Picard–Lindelöf existence on `[0, (n + 1) * δ]` for a globally
Lipschitz vector field on a Banach space `E : Type`. -/
private theorem exists_forward_sol_of_lipschitz_steps {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hK : LipschitzWith K F)
    (z₀ : E) (n : ℕ) :
    ∃ z : ℝ → E, z 0 = z₀ ∧
      ∀ t ∈ Icc 0 ((n + 1 : ℕ) * (1 / (2 * ((K + 1 : ℝ≥0) : ℝ)))),
        HasDerivWithinAt z (F (z t))
          (Icc 0 ((n + 1 : ℕ) * (1 / (2 * ((K + 1 : ℝ≥0) : ℝ))))) t := by
  let L₀ : ℝ≥0 := K + 1
  have hL₀ : (0 : ℝ) < L₀ := by positivity
  have hL₀_ge : (1 : ℝ) ≤ L₀ := by
    dsimp [L₀]; linarith [NNReal.coe_nonneg K]
  let δ : ℝ := 1 / (2 * L₀)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ (t₁ : ℝ) (w₁ : E), ∃ w : ℝ → E, w t₁ = w₁ ∧
      ∀ t ∈ Icc (t₁ - δ) (t₁ + δ), HasDerivWithinAt w (F (w t)) (Icc (t₁ - δ) (t₁ + δ)) t := by
    intro t₁ w₁
    let M : ℝ≥0 := ⟨‖F w₁‖ + 1, by positivity⟩
    let a : ℝ≥0 := ⟨L₀ * M + 1, by positivity⟩
    let L : ℝ≥0 := ⟨L₀ * a + M, by positivity⟩
    have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := t₁ - δ) (tmax := t₁ + δ)
        ⟨t₁, by simp [hδ.le]⟩ w₁ a 0 L L₀ := by
      refine IsPicardLindelof.of_time_independent ?_ ?_ ?_
      · intro x hx
        rw [Metric.mem_closedBall] at hx
        have hlip := hK.dist_le_mul x w₁
        rw [dist_eq_norm] at hlip
        have hF : ‖F x‖ ≤ ‖F x - F w₁‖ + ‖F w₁‖ := norm_le_norm_sub_add _ _
        have hL₀K : (K : ℝ) ≤ (L₀ : ℝ) := by dsimp [L₀]; linarith
        have hL_val : (L : ℝ) = (L₀ : ℝ) * (a : ℝ) + (M : ℝ) := rfl
        have ha_val : (a : ℝ) = (L₀ : ℝ) * (M : ℝ) + 1 := rfl
        have hM_val : (M : ℝ) = ‖F w₁‖ + 1 := rfl
        rw [hL_val, ha_val, hM_val]
        rw [ha_val, hM_val] at hx
        nlinarith [NNReal.coe_nonneg K, dist_nonneg (x := x) (y := w₁)]
      · exact (hK.weaken (by simp [L₀])).lipschitzOnWith
      · change (L : ℝ) * max ((t₁ + δ) - t₁) (t₁ - (t₁ - δ)) ≤ (a : ℝ) - (0 : ℝ≥0)
        have hmax : max ((t₁ + δ) - t₁) (t₁ - (t₁ - δ)) = δ := by
          rw [add_sub_cancel_left, sub_sub_cancel, max_self]
        rw [hmax, NNReal.coe_zero, sub_zero]
        have hL_val : (L : ℝ) = (L₀ : ℝ) * ((L₀ : ℝ) * (M : ℝ) + 1) + (M : ℝ) := rfl
        have ha_val : (a : ℝ) = (L₀ : ℝ) * (M : ℝ) + 1 := rfl
        rw [hL_val, ha_val]
        have h1 : ((L₀ : ℝ) * ((L₀ : ℝ) * (M : ℝ) + 1) + (M : ℝ)) * δ =
            ((L₀ : ℝ) * (M : ℝ) + 1) / 2 + (M : ℝ) / (2 * (L₀ : ℝ)) := by
          dsimp [δ]; field_simp
        rw [h1]
        have h2 : (M : ℝ) / (2 * (L₀ : ℝ)) ≤ ((L₀ : ℝ) * (M : ℝ) + 1) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM_nn : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
          have hL₀_sq : (1 : ℝ) ≤ (L₀ : ℝ) ^ 2 := by nlinarith
          nlinarith
        linarith
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  induction n with
  | zero =>
    obtain ⟨w, hw0, hw⟩ := hstep 0 z₀
    refine ⟨w, hw0, fun t ht ↦ ?_⟩
    have hsub : Icc (0 : ℝ) ((0 + 1 : ℕ) * δ) ⊆ Icc (0 - δ) (0 + δ) := by
      intro s hs; exact ⟨by linarith [hs.1], by simpa using hs.2⟩
    exact (hw t (hsub ht)).mono hsub
  | succ k ih =>
    obtain ⟨z₁, hz₁0, hz₁⟩ := ih
    let tk : ℝ := (k + 1 : ℕ) * δ
    obtain ⟨w, hw0, hw⟩ := hstep tk (z₁ tk)
    let z : ℝ → E := fun t ↦ if t ≤ tk then z₁ t else w t
    have htk_nonneg : 0 ≤ tk := by positivity
    have htk_mem : tk ∈ Icc (0 : ℝ) tk := ⟨htk_nonneg, le_rfl⟩
    have hw_sub : Icc tk (tk + δ) ⊆ Icc (tk - δ) (tk + δ) := by
      intro s hs; exact ⟨by linarith [hs.1], hs.2⟩
    have h_next : ((k + 1 + 1 : ℕ) * δ) = tk + δ := by
      dsimp [tk]; push_cast; ring
    refine ⟨z, by simp [z, htk_nonneg, hz₁0], ?_⟩
    have h_union : Icc (0 : ℝ) ((k + 1 + 1 : ℕ) * δ) = Icc 0 tk ∪ Icc tk (tk + δ) := by
      rw [h_next]
      ext t
      simp only [mem_Icc, mem_union]
      constructor
      · intro ht
        rcases le_total t tk with h | h
        · left; exact ⟨ht.1, h⟩
        · right; exact ⟨h, ht.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith, h2⟩
    rw [h_union]
    intro t ht
    rcases lt_trichotomy t tk with hlt | rfl | hgt
    · have hev : z =ᶠ[𝓝[Icc 0 tk] t] z₁ :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Iio tk, Iio_mem_nhds hlt, fun s hs ↦ ite_eq_left (le_of_lt hs)⟩)
      have hmem1 : t ∈ Icc 0 tk := by
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨h1, le_of_lt hlt⟩
        · exfalso; linarith
      have hd1 : HasDerivWithinAt z (F (z t)) (Icc 0 tk) t := by
        have hz_eq : z t = z₁ t := ite_eq_left (le_of_lt hlt)
        rw [hz_eq]
        exact (hz₁ t hmem1).congr_of_eventuallyEq_of_mem hev hmem1
      have hnhds : Icc (0 : ℝ) tk ∈ 𝓝[Icc 0 tk ∪ Icc tk (tk + δ)] t := by
        rw [mem_nhdsWithin]
        refine ⟨Iio tk, isOpen_Iio, hlt, ?_⟩
        intro s hs
        have hlt_s : s < tk := hs.1
        rcases hs.2 with hs1 | hs1
        · exact hs1
        · exfalso; linarith [hs1.1]
      exact HasDerivWithinAt.mono_of_mem_nhdsWithin hd1 hnhds
    · have hz_tk : z tk = z₁ tk := ite_eq_left le_rfl
      have hd_left : HasDerivWithinAt z (F (z tk)) (Icc 0 tk) tk := by
        rw [hz_tk]
        refine (hz₁ tk htk_mem).congr (fun s hs ↦ ite_eq_left hs.2) (ite_eq_left le_rfl)
      have hd_right : HasDerivWithinAt z (F (z tk)) (Icc tk (tk + δ)) tk := by
        rw [hz_tk, ← hw0]
        refine (hw tk (hw_sub ⟨le_rfl, by linarith⟩)).mono hw_sub |>.congr (fun s hs ↦ ?_) ?_
        · by_cases hstk : s ≤ tk
          · have hseq : s = tk := le_antisymm hstk hs.1
            simp [z, hseq, hw0]
          · simp [z, hstk]
        · simp [z, hw0]
      exact hd_left.union hd_right
    · have hev : z =ᶠ[𝓝[Icc tk (tk + δ)] t] w :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioi tk, Ioi_mem_nhds hgt, fun s hs ↦ ite_eq_right (not_le_of_gt hs)⟩)
      have hmem2 : t ∈ Icc tk (tk + δ) := by
        rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩
        · exfalso; linarith
        · exact ⟨le_of_lt hgt, h2⟩
      have hd2 : HasDerivWithinAt z (F (z t)) (Icc tk (tk + δ)) t := by
        have hz_eq : z t = w t := ite_eq_right (not_le_of_gt hgt)
        rw [hz_eq]
        exact ((hw t (hw_sub hmem2)).mono hw_sub).congr_of_eventuallyEq_of_mem hev hmem2
      have hnhds : Icc tk (tk + δ) ∈ 𝓝[Icc 0 tk ∪ Icc tk (tk + δ)] t := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi tk, isOpen_Ioi, hgt, ?_⟩
        intro s hs
        have hgt_s : tk < s := hs.1
        rcases hs.2 with hs1 | hs1
        · exfalso; linarith [hs1.2]
        · exact hs1
      exact HasDerivWithinAt.mono_of_mem_nhdsWithin hd2 hnhds

/-- Any globally Lipschitz autonomous vector field on a Banach space `E : Type` admits a global
solution on `ℝ` for every initial condition `z(0) = z₀`. -/
private theorem exists_global_sol_of_lipschitz {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hK : LipschitzWith K F)
    (z₀ : E) :
    ∃ z : ℝ → E, z 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt z (F (z t)) t := by
  let L₀ : ℝ≥0 := K + 1
  have hL₀ : (0 : ℝ) < L₀ := by positivity
  let δ : ℝ := 1 / (2 * L₀)
  have hδ : 0 < δ := by positivity
  have hK_neg : LipschitzWith K (fun x ↦ -F x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist_neg_neg] using hK.dist_le_mul x y
  choose z_fwd hz_fwd0 hz_fwd using exists_forward_sol_of_lipschitz_steps hK z₀
  choose w_bwd hw_bwd0 hw_bwd using exists_forward_sol_of_lipschitz_steps hK_neg z₀
  let idx (t : ℝ) : ℕ := Nat.ceil (|t| / δ)
  have hidx_bound (t : ℝ) : |t| ≤ ((idx t + 1 : ℕ) * δ) := by
    have h1 : |t| / δ ≤ idx t := Nat.le_ceil _
    have h2 : |t| ≤ (idx t : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    have h3 : (idx t : ℝ) * δ ≤ ((idx t + 1 : ℕ) * δ) := by push_cast; nlinarith
    linarith
  let z : ℝ → E := fun t ↦ if 0 ≤ t then z_fwd (idx t) t else w_bwd (idx t) (-t)
  have h_fwd_agree : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) ((min n m + 1 : ℕ) * δ),
      z_fwd n t = z_fwd m t := by
    intro n m
    have hsub_n : Icc (0 : ℝ) ((min n m + 1 : ℕ) * δ) ⊆ Icc 0 ((n + 1 : ℕ) * δ) := by
      apply Icc_subset_Icc_right; gcongr; exact min_le_left _ _
    have hsub_m : Icc (0 : ℝ) ((min n m + 1 : ℕ) * δ) ⊆ Icc 0 ((m + 1 : ℕ) * δ) := by
      apply Icc_subset_Icc_right; gcongr; exact min_le_right _ _
    exact ODE_solution_unique (fun _ ↦ hK)
      (fun t ht ↦ ((hz_fwd n t (hsub_n ht)).mono hsub_n).continuousWithinAt)
      (fun t ht ↦ HasDerivWithinAt.mono_of_mem_nhdsWithin
        ((hz_fwd n t (hsub_n ⟨ht.1, ht.2.le⟩)).mono hsub_n)
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
      (fun t ht ↦ ((hz_fwd m t (hsub_m ht)).mono hsub_m).continuousWithinAt)
      (fun t ht ↦ HasDerivWithinAt.mono_of_mem_nhdsWithin
        ((hz_fwd m t (hsub_m ⟨ht.1, ht.2.le⟩)).mono hsub_m)
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
      (by rw [hz_fwd0, hz_fwd0])
  have h_bwd_agree : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) ((min n m + 1 : ℕ) * δ),
      w_bwd n t = w_bwd m t := by
    intro n m
    have hsub_n : Icc (0 : ℝ) ((min n m + 1 : ℕ) * δ) ⊆ Icc 0 ((n + 1 : ℕ) * δ) := by
      apply Icc_subset_Icc_right; gcongr; exact min_le_left _ _
    have hsub_m : Icc (0 : ℝ) ((min n m + 1 : ℕ) * δ) ⊆ Icc 0 ((m + 1 : ℕ) * δ) := by
      apply Icc_subset_Icc_right; gcongr; exact min_le_right _ _
    exact ODE_solution_unique (fun _ ↦ hK_neg)
      (fun t ht ↦ ((hw_bwd n t (hsub_n ht)).mono hsub_n).continuousWithinAt)
      (fun t ht ↦ HasDerivWithinAt.mono_of_mem_nhdsWithin
        ((hw_bwd n t (hsub_n ⟨ht.1, ht.2.le⟩)).mono hsub_n)
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
      (fun t ht ↦ ((hw_bwd m t (hsub_m ht)).mono hsub_m).continuousWithinAt)
      (fun t ht ↦ HasDerivWithinAt.mono_of_mem_nhdsWithin
        ((hw_bwd m t (hsub_m ⟨ht.1, ht.2.le⟩)).mono hsub_m)
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
      (by rw [hw_bwd0, hw_bwd0])
  refine ⟨z, by simp [z, hz_fwd0], fun t ↦ ?_⟩
  let N : ℕ := idx t + 1
  have hTN : |t| < ((N + 1 : ℕ) * δ) := by
    have h1 := hidx_bound t
    have h2 : ((idx t + 1 : ℕ) * δ) < ((N + 1 : ℕ) * δ) := by
      dsimp [N]; push_cast; nlinarith
    linarith
  have hz_eq_fwd : ∀ s ∈ Icc (0 : ℝ) ((N + 1 : ℕ) * δ), z s = z_fwd N s := by
    intro s hs
    simp only [z, ite_eq_left hs.1]
    apply h_fwd_agree (idx s) N s
    refine ⟨hs.1, ?_⟩
    have hs1 : |s| ≤ ((idx s + 1 : ℕ) * δ) := hidx_bound s
    rw [abs_of_nonneg hs.1] at hs1
    rcases le_total (idx s) N with hle | hge
    · rwa [min_eq_left hle]
    · rw [min_eq_right hge]; exact hs.2
  have hz_eq_bwd : ∀ s ∈ Icc (-((N + 1 : ℕ) * δ)) 0, z s = w_bwd N (-s) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [z, hz_fwd0, hw_bwd0]
    · have hs_neg : ¬ (0 ≤ s) := not_le_of_gt (lt_of_le_of_ne hs.2 hs0)
      simp only [z, ite_eq_right hs_neg]
      apply h_bwd_agree (idx s) N (-s)
      refine ⟨by linarith [hs.2], ?_⟩
      have hs1 : |s| ≤ ((idx s + 1 : ℕ) * δ) := hidx_bound s
      rw [abs_of_nonpos hs.2] at hs1
      rcases le_total (idx s) N with hle | hge
      · rw [min_eq_left hle]; exact hs1
      · rw [min_eq_right hge]; linarith [hs.1]
  have hN_pos : 0 < ((N + 1 : ℕ) * δ) := by positivity
  have hneg_maps : MapsTo (fun s : ℝ ↦ -s) (Icc (-((N + 1 : ℕ) * δ)) 0)
      (Icc 0 ((N + 1 : ℕ) * δ)) := by
    intro s hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hmem : t ∈ Ioo (-((N + 1 : ℕ) * δ)) 0 := ⟨by
      have := abs_of_neg hlt; linarith, hlt⟩
    have hw_neg : HasDerivWithinAt (fun s ↦ w_bwd N (-s)) (F (w_bwd N (-t)))
        (Icc (-((N + 1 : ℕ) * δ)) 0) t := by
      have hneg_mem : -t ∈ Icc (0 : ℝ) ((N + 1 : ℕ) * δ) :=
        ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hd_bwd : HasDerivWithinAt (w_bwd N) (-F (w_bwd N (-t)))
          (Icc 0 ((N + 1 : ℕ) * δ)) (-t) := hw_bwd N (-t) hneg_mem
      have hd_n : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1 : ℝ)
          (Icc (-((N + 1 : ℕ) * δ)) 0) t := (hasDerivAt_neg t).hasDerivWithinAt
      have hcomp := hd_bwd.hasFDerivWithinAt.comp_hasDerivWithinAt t hd_n hneg_maps
      convert hcomp using 1
      · rfl
      · simp
    have hd := hw_neg.hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
    have hev : z =ᶠ[𝓝 t] (fun s ↦ w_bwd N (-s)) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      exact ⟨Ioo (-((N + 1 : ℕ) * δ)) 0, Ioo_mem_nhds hmem.1 hmem.2,
        fun s hs ↦ hz_eq_bwd s ⟨hs.1.le, hs.2.le⟩⟩
    rw [hz_eq_bwd t ⟨hmem.1.le, hmem.2.le⟩]
    exact hd.congr_of_eventuallyEq hev
  · have hd_left : HasDerivWithinAt z (F (z 0)) (Icc (-((N + 1 : ℕ) * δ)) 0) 0 := by
      have hw0 : HasDerivWithinAt (fun s ↦ w_bwd N (-s)) (F (w_bwd N (-0)))
          (Icc (-((N + 1 : ℕ) * δ)) 0) 0 := by
        have hd_bwd_0 : HasDerivWithinAt (w_bwd N) (-F (w_bwd N 0))
            (Icc 0 ((N + 1 : ℕ) * δ)) 0 := hw_bwd N 0 ⟨le_rfl, hN_pos.le⟩
        have hd_bwd : HasDerivWithinAt (w_bwd N) (-F (w_bwd N (-0)))
            (Icc 0 ((N + 1 : ℕ) * δ)) (-0) := by
          simpa only [neg_zero] using hd_bwd_0
        have hd_n : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1 : ℝ)
            (Icc (-((N + 1 : ℕ) * δ)) 0) 0 := (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        have hcomp := hd_bwd.hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hd_n hneg_maps
        convert hcomp using 1
        · rfl
        · simp
      rw [hz_eq_bwd 0 ⟨by linarith, le_rfl⟩]
      exact hw0.congr (fun s hs ↦ hz_eq_bwd s hs) (hz_eq_bwd 0 ⟨by linarith, le_rfl⟩)
    have hd_right : HasDerivWithinAt z (F (z 0)) (Icc 0 ((N + 1 : ℕ) * δ)) 0 := by
      rw [hz_eq_fwd 0 ⟨le_rfl, hN_pos.le⟩]
      exact (hz_fwd N 0 ⟨le_rfl, hN_pos.le⟩).congr
        (fun s hs ↦ hz_eq_fwd s hs) (hz_eq_fwd 0 ⟨le_rfl, hN_pos.le⟩)
    have hunion := hd_left.union hd_right
    have hnhds : Icc (-((N + 1 : ℕ) * δ)) 0 ∪ Icc 0 ((N + 1 : ℕ) * δ) ∈ 𝓝 (0 : ℝ) := by
      rw [Icc_union_Icc_eq_Icc (by linarith) hN_pos.le]
      exact Icc_mem_nhds (by linarith) hN_pos
    exact hunion.hasDerivAt hnhds
  · have hmem : t ∈ Ioo (0 : ℝ) ((N + 1 : ℕ) * δ) := ⟨hgt, by
      have := abs_of_pos hgt; linarith⟩
    have hd := (hz_fwd N t ⟨hmem.1.le, hmem.2.le⟩).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
    have hev : z =ᶠ[𝓝 t] z_fwd N := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      exact ⟨Ioo (0 : ℝ) ((N + 1 : ℕ) * δ), Ioo_mem_nhds hmem.1 hmem.2,
        fun s hs ↦ hz_eq_fwd s ⟨hs.1.le, hs.2.le⟩⟩
    rw [hz_eq_fwd t ⟨hmem.1.le, hmem.2.le⟩]
    exact hd.congr_of_eventuallyEq hev

/-- Canonical phase flow `(pendulumX f x₀ α t, pendulumV f x₀ α t)` of the nonlinear pendulum
with initial state `(x₀, 0)`. -/
noncomputable def pendulumPhaseFlow (f : ℝ → ℝ) (x₀ α : ℝ) : ℝ → ℝ × ℝ :=
  by
    classical
    exact if h : ∃ z : ℝ → ℝ × ℝ,
        z 0 = (x₀, 0) ∧ (∀ t ≥ 0, HasDerivAt z (pendulumRHS f α (z t)) t) ∧
          (∃ M : ℝ, ∀ t ≥ 0, |(z t).1| ≤ M)
      then Classical.choose h
      else fun t ↦ (linearPendulumX x₀ α t, linearPendulumV x₀ α t)

/-- Position coordinate `x(t, x₀, α)` of the nonlinear pendulum starting at `(x₀, 0)`. -/
noncomputable def pendulumX (f : ℝ → ℝ) (x₀ α t : ℝ) : ℝ :=
  (pendulumPhaseFlow f x₀ α t).1

/-- Velocity coordinate `v(t, x₀, α)` of the nonlinear pendulum starting at `(x₀, 0)`. -/
noncomputable def pendulumV (f : ℝ → ℝ) (x₀ α t : ℝ) : ℝ :=
  (pendulumPhaseFlow f x₀ α t).2

/-- Global forward existence, uniqueness, and uniform stability of the pendulum phase flow
for small initial displacement `|x₀| ≤ δ` and all `α ≥ 0`. -/
theorem exists_forward_pendulum_sol_and_stable {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hb : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2) :
    ∃ δ > 0, δ ≤ ε₀ ∧ ∀ (x₀ : ℝ), |x₀| ≤ δ → ∀ (α : ℝ), 0 ≤ α →
      pendulumX f x₀ α 0 = x₀ ∧ pendulumV f x₀ α 0 = 0 ∧
        (∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
          (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t) ∧
        (∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀) := by
  let δ : ℝ := ε₀ / 2
  have hδ : 0 < δ := by positivity
  have hδ_le : δ ≤ ε₀ := by dsimp [δ]; linarith
  have hδ_lt : δ < ε₀ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, hδ_le, fun x₀ hx₀ α hα ↦ ?_⟩
  have hx₀_le_ε₀ : |x₀| ≤ ε₀ := hx₀.trans hδ_le
  have hx₀_sq : 3 * x₀ ^ 2 / 4 < ε₀ ^ 2 / 4 := by
    have hsq : |x₀| ^ 2 ≤ (ε₀ / 2) ^ 2 := by gcongr
    rw [sq_abs] at hsq
    nlinarith
  have h_ex : ∃ z : ℝ → ℝ × ℝ,
      z 0 = (x₀, 0) ∧ (∀ t ≥ 0, HasDerivAt z (pendulumRHS f α (z t)) t) ∧
        (∃ M : ℝ, ∀ t ≥ 0, |(z t).1| ≤ M) := by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_truncPendulumRHS hf hε₀ α
    obtain ⟨z, hz0, hz⟩ := exists_global_sol_of_lipschitz hK (x₀, 0)
    have hz_bound : ∀ t ≥ 0, |(z t).1| < ε₀ := by
      intro t ht
      let gR : ℝ → ℝ := fun u ↦ clampR ε₀ u * (1 + f (clampR ε₀ u))
      have hcont_gR : Continuous gR := by
        have hc : Continuous (clampR ε₀) := (lipschitzWith_clampR ε₀).continuous
        fun_prop
      let ER : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 / 2 + ∫ u in (0 : ℝ)..p.1, gR u
      have hd_ER : ∀ s : ℝ, HasDerivAt (fun τ ↦ ER (z τ)) (-2 * α * (z s).2 ^ 2) s := by
        intro s
        have hzs : HasDerivAt (fun τ ↦ ((z τ).1, (z τ).2))
            ((z s).2, -2 * α * (z s).2 - gR (z s).1) s := hz s
        have hxs : HasDerivAt (fun τ ↦ (z τ).1) (z s).2 s := hzs.fst
        have hvs : HasDerivAt (fun τ ↦ (z τ).2) (-2 * α * (z s).2 - gR (z s).1) s := hzs.snd
        have hV : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, gR u) (gR (z s).1) (z s).1 :=
          integral_hasDerivAt_right (hcont_gR.intervalIntegrable 0 (z s).1)
            (hcont_gR.stronglyMeasurableAtFilter _ _) hcont_gR.continuousAt
        have hkin : HasDerivAt (fun τ ↦ (z τ).2 ^ 2 / 2)
            ((z s).2 * (-2 * α * (z s).2 - gR (z s).1)) s := by
          convert (hvs.pow 2).div_const 2 using 1
          norm_num; ring
        have hcomp : HasDerivAt ((fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, gR u) ∘ fun τ ↦ (z τ).1)
            (gR (z s).1 * (z s).2) s := hV.comp s hxs
        convert hkin.add hcomp using 1
        · rfl
        · ring
      have hER_le : ER (z t) ≤ ER (z 0) := by
        apply antitone_of_deriv_nonpos (fun s ↦ (hd_ER s).differentiableAt) (fun s ↦ ?_) ht
        rw [(hd_ER s).deriv]
        have : 0 ≤ (z s).2 ^ 2 := sq_nonneg _
        nlinarith
      have hER0 : ER (z 0) ≤ 3 * x₀ ^ 2 / 4 := by
        rw [hz0]
        simp only [ER, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
        have heq : ∫ u in (0 : ℝ)..x₀, gR u = ∫ u in (0 : ℝ)..x₀, u * (1 + f u) := by
          apply integral_congr
          intro u hu
          have huε : |u| ≤ ε₀ := by
            have habs_u : |u| ≤ |x₀| := by
              rcases le_total 0 x₀ with h | h
              · rw [uIcc_of_le h] at hu
                rw [abs_of_nonneg hu.1, abs_of_nonneg h]; exact hu.2
              · rw [uIcc_of_ge h] at hu
                rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]
            exact habs_u.trans hx₀_le_ε₀
          simp [gR, clampR_eq_self huε]
        rw [heq]
        exact (potential_bounds_of_abs_le_half hf.continuous hb hx₀_le_ε₀).2
      have hpot_lo : ∀ y : ℝ, min (y ^ 2 / 4) (ε₀ ^ 2 / 4) ≤ ∫ u in (0 : ℝ)..y, gR u := by
        intro y
        rcases le_total |y| ε₀ with hyε | hεy
        · refine le_trans (min_le_left (y ^ 2 / 4) (ε₀ ^ 2 / 4)) ?_
          have heq : ∫ u in (0 : ℝ)..y, gR u = ∫ u in (0 : ℝ)..y, u * (1 + f u) := by
            apply integral_congr
            intro u hu
            rcases le_total 0 y with h | h
            · rw [uIcc_of_le h] at hu
              have huε : |u| ≤ ε₀ := by
                rw [abs_of_nonneg hu.1]; exact hu.2.trans (by rwa [abs_of_nonneg h] at hyε)
              simp [gR, clampR_eq_self huε]
            · rw [uIcc_of_ge h] at hu
              have huε : |u| ≤ ε₀ := by
                rw [abs_of_nonpos hu.2]; have : -y ≤ ε₀ := by rwa [abs_of_nonpos h] at hyε
                linarith [hu.1]
              simp [gR, clampR_eq_self huε]
          rw [heq]
          exact (potential_bounds_of_abs_le_half hf.continuous hb hyε).1
        · refine le_trans (min_le_right (y ^ 2 / 4) (ε₀ ^ 2 / 4)) ?_
          rcases le_total 0 y with h0y | hy0
          · have hε_le_y : ε₀ ≤ y := by rwa [abs_of_nonneg h0y] at hεy
            rw [← integral_add_adjacent_intervals
              (hcont_gR.intervalIntegrable 0 ε₀) (hcont_gR.intervalIntegrable ε₀ y)]
            have h1 : ε₀ ^ 2 / 4 ≤ ∫ u in (0 : ℝ)..ε₀, gR u := by
              have heq : ∫ u in (0 : ℝ)..ε₀, gR u = ∫ u in (0 : ℝ)..ε₀, u * (1 + f u) := by
                apply integral_congr
                intro u hu
                rw [uIcc_of_le hε₀.le] at hu
                have huε : |u| ≤ ε₀ := by rw [abs_of_nonneg hu.1]; exact hu.2
                simp [gR, clampR_eq_self huε]
              rw [heq]
              exact (potential_bounds_of_abs_le_half hf.continuous hb (by rw [abs_of_pos hε₀])).1
            have h2 : 0 ≤ ∫ u in ε₀..y, gR u := by
              apply integral_nonneg hε_le_y
              intro u hu
              have hc : clampR ε₀ u = ε₀ := by
                simp [clampR, min_eq_left hu.1, max_eq_right (by linarith : -ε₀ ≤ ε₀)]
              have hfε := (abs_le.mp (hb ε₀ (by rw [abs_of_pos hε₀]))).1
              dsimp [gR]; rw [hc]
              nlinarith [hu.1]
            linarith
          · have hy_le_ε : y ≤ -ε₀ := by
              have : -y ≥ ε₀ := by rwa [abs_of_nonpos hy0] at hεy
              linarith
            rw [← integral_add_adjacent_intervals
              (hcont_gR.intervalIntegrable 0 (-ε₀)) (hcont_gR.intervalIntegrable (-ε₀) y)]
            have h1 : ε₀ ^ 2 / 4 ≤ ∫ u in (0 : ℝ)..(-ε₀), gR u := by
              have heq : ∫ u in (0 : ℝ)..(-ε₀), gR u = ∫ u in (0 : ℝ)..(-ε₀), u * (1 + f u) := by
                apply integral_congr
                intro u hu
                rw [uIcc_of_ge (by linarith)] at hu
                have huε : |u| ≤ ε₀ := by rw [abs_of_nonpos hu.2]; linarith [hu.1]
                simp [gR, clampR_eq_self huε]
              rw [heq]
              have h := (potential_bounds_of_abs_le_half hf.continuous hb
                (by rw [abs_neg, abs_of_pos hε₀])).1
              linarith [show (-ε₀) ^ 2 / 4 = ε₀ ^ 2 / 4 by ring]
            have h2 : 0 ≤ ∫ u in (-ε₀)..y, gR u := by
              have hneg : 0 ≤ ∫ u in y..(-ε₀), (-gR u) := by
                apply intervalIntegral.integral_nonneg hy_le_ε
                intro u hu
                have hc : clampR ε₀ u = -ε₀ := by
                  have hmin : min ε₀ u = u := min_eq_right (by linarith [hu.2])
                  simp [clampR, hmin, max_eq_left hu.2]
                have hfε := (abs_le.mp (hb (-ε₀) (by rw [abs_neg, abs_of_pos hε₀]))).1
                dsimp [gR]; rw [hc]
                nlinarith [hu.2]
              rw [intervalIntegral.integral_neg] at hneg
              rw [integral_symm y (-ε₀)]
              exact hneg
            linarith
      have hpot_t := hpot_lo (z t).1
      have hv_sq : 0 ≤ (z t).2 ^ 2 / 2 := by positivity
      have hER_expand : (z t).2 ^ 2 / 2 + ∫ u in (0 : ℝ)..(z t).1, gR u ≤ 3 * x₀ ^ 2 / 4 :=
        hER_le.trans hER0
      have hmin_lt : min ((z t).1 ^ 2 / 4) (ε₀ ^ 2 / 4) < ε₀ ^ 2 / 4 := by
        linarith
      have hxt_sq : (z t).1 ^ 2 < ε₀ ^ 2 := by
        rcases le_total ((z t).1 ^ 2 / 4) (ε₀ ^ 2 / 4) with hle | hge
        · rw [min_eq_left hle] at hmin_lt; linarith
        · rw [min_eq_right hge] at hmin_lt; linarith [lt_irrefl (ε₀ ^ 2 / 4)]
      have habs_lt : |(z t).1| < |ε₀| := sq_lt_sq.mp hxt_sq
      rwa [abs_of_pos hε₀] at habs_lt
    refine ⟨z, hz0, fun t ht ↦ ?_, ⟨ε₀, fun t ht ↦ (hz_bound t ht).le⟩⟩
    convert hz t using 1
    simp [truncPendulumRHS, pendulumRHS, clampR_eq_self (hz_bound t ht).le]
  classical
  have hflow_eq : pendulumPhaseFlow f x₀ α = Classical.choose h_ex := dite_eq_left h_ex
  set z := Classical.choose h_ex
  have hz0 : z 0 = (x₀, 0) := (Classical.choose_spec h_ex).1
  have hsol_fwd : ∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
      (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t := by
    intro t ht
    have h1 : (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s)) = z := by
      ext s <;> simp [pendulumX, pendulumV, hflow_eq]
    have h2 : pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t) =
        pendulumRHS f α (z t) := by
      simp [pendulumX, pendulumV, hflow_eq]
    rw [h1, h2]
    exact (Classical.choose_spec h_ex).2.1 t ht
  have hx_init : pendulumX f x₀ α 0 = x₀ := by simp [pendulumX, hflow_eq, hz0]
  have hv_init : pendulumV f x₀ α 0 = 0 := by simp [pendulumV, hflow_eq, hz0]
  refine ⟨hx_init, hv_init, hsol_fwd, fun t ht ↦ ?_⟩
  have hcomp : ∀ s ≥ 0,
      HasDerivAt (pendulumX f x₀ α) (pendulumV f x₀ α s) s ∧
      HasDerivAt (pendulumV f x₀ α)
        (-2 * α * pendulumV f x₀ α s - pendulumX f x₀ α s * (1 + f (pendulumX f x₀ α s))) s :=
    fun s hs ↦ ⟨(hsol_fwd s hs).fst, (hsol_fwd s hs).snd⟩
  have hE_antitone : ∀ s ≥ 0,
      pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s) ≤
        pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact le_rfl
    · apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
        (fun u hu ↦ (hasDerivAt_pendulumEnergy hf.continuous (hcomp u hu.1).1
          (hcomp u hu.1).2).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hasDerivAt_pendulumEnergy hf.continuous (hcomp u hu.1.le).1
            (hcomp u hu.1.le).2).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hasDerivAt_pendulumEnergy hf.continuous (hcomp u hu.1.le).1
            (hcomp u hu.1.le).2).deriv]
          have : 0 ≤ (pendulumV f x₀ α u) ^ 2 := sq_nonneg _
          nlinarith)
        ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hE0 : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4 := by
    rw [hx_init, hv_init]
    simp only [pendulumEnergy, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
    exact (potential_bounds_of_abs_le_half hf.continuous hb hx₀_le_ε₀).2
  have hx_le_ε₀ : |pendulumX f x₀ α t| ≤ ε₀ := by
    by_contra hnot
    push Not at hnot
    have hcont_x : ContinuousOn (fun s ↦ |pendulumX f x₀ α s|) (Icc 0 t) :=
      continuous_abs.comp_continuousOn
        (fun s hs ↦ (hcomp s hs.1).1.continuousAt.continuousWithinAt)
    have h0_lt : |pendulumX f x₀ α 0| < ε₀ := by
      rw [hx_init]; exact lt_of_le_of_lt hx₀ hδ_lt
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht hcont_x ⟨h0_lt.le, hnot.le⟩
    have hseq' : |pendulumX f x₀ α s| = ε₀ := hseq
    have hEs_le : pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s) ≤ 3 * x₀ ^ 2 / 4 :=
      (hE_antitone s hs.1).trans hE0
    have hpot_s := (potential_bounds_of_abs_le_half hf.continuous hb hseq'.le).1
    have hv_s : 0 ≤ (pendulumV f x₀ α s) ^ 2 / 2 := by positivity
    have hxs_sq : (pendulumX f x₀ α s) ^ 2 = ε₀ ^ 2 := by
      rw [← sq_abs, hseq']
    dsimp [pendulumEnergy] at hEs_le
    linarith
  have hEt_le : pendulumEnergy f (pendulumX f x₀ α t) (pendulumV f x₀ α t) ≤ 3 * x₀ ^ 2 / 4 :=
    (hE_antitone t ht).trans hE0
  have hpot_t := (potential_bounds_of_abs_le_half hf.continuous hb hx_le_ε₀).1
  dsimp [pendulumEnergy] at hEt_le
  have hxt_sq : (pendulumX f x₀ α t) ^ 2 < ε₀ ^ 2 := by
    have : 0 ≤ (pendulumV f x₀ α t) ^ 2 / 2 := by positivity
    linarith
  have hvt_sq : (pendulumV f x₀ α t) ^ 2 < ε₀ ^ 2 := by
    have : 0 ≤ (pendulumX f x₀ α t) ^ 2 / 4 := by positivity
    linarith
  have hxt_abs : |pendulumX f x₀ α t| < |ε₀| := sq_lt_sq.mp hxt_sq
  have hvt_abs : |pendulumV f x₀ α t| < |ε₀| := sq_lt_sq.mp hvt_sq
  rw [abs_of_pos hε₀] at hxt_abs hvt_abs
  exact ⟨hxt_abs, hvt_abs⟩

/-- Uniqueness of solutions to the nonlinear pendulum ODE on `[0, T]` inside `[-ε₀, ε₀] × ℝ`. -/
theorem pendulum_sol_unique_on_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {α T : ℝ} {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (h1 : IsPendulumPhaseSolOn f α (Icc 0 T) x₁ v₁)
    (h2 : IsPendulumPhaseSolOn f α (Icc 0 T) x₂ v₂)
    (hb1 : ∀ t ∈ Icc 0 T, |x₁ t| ≤ ε₀)
    (hb2 : ∀ t ∈ Icc 0 T, |x₂ t| ≤ ε₀)
    (hinit : (x₁ 0, v₁ 0) = (x₂ 0, v₂ 0)) :
    EqOn (fun t ↦ (x₁ t, v₁ t)) (fun t ↦ (x₂ t, v₂ t)) (Icc 0 T) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_truncPendulumRHS hf hε₀ α
  refine ODE_solution_unique (fun _ ↦ hK)
    (fun t ht ↦ (h1 t ht).continuousWithinAt)
    (fun t ht ↦ ?_)
    (fun t ht ↦ (h2 t ht).continuousWithinAt)
    (fun t ht ↦ ?_)
    hinit
  · have hd := HasDerivWithinAt.mono_of_mem_nhdsWithin (h1 t ⟨ht.1, ht.2.le⟩)
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
    convert hd using 1
    simp [truncPendulumRHS, pendulumRHS, clampR_eq_self (hb1 t ⟨ht.1, ht.2.le⟩)]
  · have hd := HasDerivWithinAt.mono_of_mem_nhdsWithin (h2 t ⟨ht.1, ht.2.le⟩)
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
    convert hd using 1
    simp [truncPendulumRHS, pendulumRHS, clampR_eq_self (hb2 t ⟨ht.1, ht.2.le⟩)]

/-! ### 5. Concrete Nonlinear Pendulum Witnesses -/

/-- Softening Duffing restoring force factor `f(x) = -a * x ^ 2`. -/
def duffingRestoringForce (a x : ℝ) : ℝ := -a * x ^ 2

theorem hasSofteningRestoringForce_duffing {a : ℝ} (ha : 0 < a) :
    HasSofteningRestoringForce (duffingRestoringForce a) a := by
  refine ⟨?_, ha, 1, zero_lt_one, 0, le_rfl, fun x _ ↦ ⟨?_, ?_⟩⟩
  · unfold duffingRestoringForce; fun_prop
  · simp [duffingRestoringForce]
  · simp [duffingRestoringForce]

/-- Mathematical pendulum restoring force factor `f(x) = sin x / x - 1` (`f(0) = 0`),
so that `x * (1 + f x) = sin x`. -/
noncomputable def mathPendulumRestoringForce (x : ℝ) : ℝ := Real.sinc x - 1

theorem mul_one_add_mathPendulumRestoringForce (x : ℝ) :
    x * (1 + mathPendulumRestoringForce x) = Real.sin x := by
  simp only [mathPendulumRestoringForce, add_sub_cancel]
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

private lemma contDiff_real_sinc : ContDiff ℝ ⊤ Real.sinc := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    obtain ⟨p, hp⟩ := Real.analyticAt_sin (x := (0 : ℝ))
    have hd : HasFPowerSeriesAt (dslope Real.sin 0) (FormalMultilinearSeries.fslope p) 0 :=
      hp.dslope_fslope
    rw [Real.sinc_eq_dslope]
    exact hd.analyticAt.contDiffAt
  · have hdiv : ContDiffAt ℝ ⊤ (fun y : ℝ ↦ Real.sin y / y) x :=
      (Real.contDiff_sin.contDiffAt).div contDiffAt_id hx
    refine hdiv.congr_of_eventuallyEq ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨{0}ᶜ, isOpen_ne.mem_nhds hx, fun y hy ↦ ?_⟩
    exact Real.sinc_of_ne_zero hy

theorem hasSofteningRestoringForce_mathPendulum :
    HasSofteningRestoringForce mathPendulumRestoringForce (1 / 6) := by
  refine ⟨contDiff_real_sinc.sub contDiff_const, by norm_num, 1, zero_lt_one, 1, zero_le_one,
    fun x hx ↦ ⟨?_, ?_⟩⟩
  · simp [mathPendulumRestoringForce]
  · by_cases hx0 : x = 0
    · simp [hx0, mathPendulumRestoringForce]
    · have hsin : |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 := by
        have hb := Real.sin_bound (show |x| ≤ 1 by linarith)
        have h120 : |x| ^ 5 / 120 ≤ |x| ^ 5 := by
          have : 0 ≤ |x| ^ 5 := pow_nonneg (abs_nonneg x) 5
          linarith
        linarith
      have hdiv : |mathPendulumRestoringForce x + 1 / 6 * x ^ 2| =
          |Real.sin x - (x - x ^ 3 / 6)| / |x| := by
        rw [← abs_div]
        congr 1
        simp only [mathPendulumRestoringForce]
        rw [Real.sinc_of_ne_zero hx0]
        field_simp
        ring
      rw [hdiv]
      calc |Real.sin x - (x - x ^ 3 / 6)| / |x|
        _ ≤ |x| ^ 5 / |x| := by gcongr
        _ = 1 * |x| ^ 4 := by
          have hxabs : |x| ≠ 0 := abs_ne_zero.mpr hx0
          field_simp

end Papers.arxiv_2101_09400
