module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif O. Ibragimov, Farrukh Mukhammadiev,
   "On functions whose mean value abscissas are Stolarsky means of endpoints", arXiv:2109.04199,
   https://arxiv.org/abs/2109.04199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeanInequalities.StolarskyMean.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2109_04199.DifferentialEquation
public import Papers.arxiv_2109_04199.Smoothness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Functions with Stolarsky Mean Value Abscissas

This module completes the formalization under standard Lean axioms of Sections 1 and 2 of
Zarif O. Ibragimov and Farrukh Mukhammadiev,
"On functions whose mean value abscissas are Stolarsky means of endpoints" (`arXiv:2109.04199v2`).

## Main declarations

* `IsStolarskyFDESol`, `isStolarskyFDESol_def`, `isStolarskyFDESol_iff`: predicate for
  solutions on `(0, ∞)` to the Stolarsky mean-value functional-differential equation.
* `contDiffOn_of_stolarskyMean_mvt`, `isStolarskyODESol_of_stolarskyMean_mvt`: infinite
  differentiability on `(0, ∞)` and reduction of the Stolarsky FDE to the third-order Euler-type
  differential equation for all `α : ℝ`.
* `exists_eq_rpow_of_stolarskyMean_mvt`, `exists_eq_rpow_mul_log_of_stolarskyMean_mvt`,
  `stolarskyMean_mvt_classification`: full classification of differentiable solutions on `(0, ∞)`
  in both the non-exceptional (`α ∉ {0, 1}`) and exceptional (`α ∈ {0, 1}`) parameter regimes.
* `stolarskyMean_mvt_of_eq_rpow`, `stolarskyMean_mvt_of_eq_rpow_mul_log`,
  `stolarskyMean_mvt_iff_of_ne`, `stolarskyMean_mvt_iff_of_mem`: converse verification and full
  if-and-only-if characterizations.
* `eq_of_rpow_basis_eqOn`, `eq_of_rpow_mul_log_basis_eqOn`: linear independence / uniqueness of
  coefficients in the three-dimensional solution spaces on `(0, ∞)`.
* `exists_eq_div_add_of_sqrt_mul_mvt`, `sqrt_mul_mvt_iff`: geometric-mean specialization (`α = -1`).
* `quadratic_parabola_mvt`, `haruki_aczel_parabola_iff`: introductory parabola property and
  global Haruki–Aczél characterization of quadratic polynomials on `ℝ`.
* Concrete non-degenerate solution witnesses for `α = 3`, `α = 0`, `α = 1`, and `α = -1`.

## Source correspondence

* `main.tex`, Section 1:
  * `\eqref{prop.parabola}` and Haruki–Aczél (lines 96–109): `quadratic_parabola_mvt`,
    `haruki_aczel_parabola_iff`
  * `\eqref{FDE.stolyar}` (lines 117–119): `IsStolarskyFDESol`
  * Theorem 1 (``, `\eqref{sol.case.1}`, `\eqref{sol.case.2}`, lines 158–178):
    `exists_eq_rpow_of_stolarskyMean_mvt`, `exists_eq_rpow_mul_log_of_stolarskyMean_mvt`,
    `stolarskyMean_mvt_classification`
  * Corollary 2 (`\eqref{prop.hyperbola}`, `\eqref{gm.sol.}`, lines 185–199):
    `exists_eq_div_add_of_sqrt_mul_mvt`, `sqrt_mul_mvt_iff`
  * Converse verification (lines 202–203): `stolarskyMean_mvt_of_eq_rpow`,
    `stolarskyMean_mvt_of_eq_rpow_mul_log`, `stolarskyMean_mvt_iff_of_ne`,
    `stolarskyMean_mvt_iff_of_mem`
* `main.tex`, Section 2:
  * Lemma 1 (``, lines 217–221): `contDiffOn_of_stolarskyMean_mvt`
  * Proof of Theorem 1 and three-dimensional solution spaces (lines 283–397):
    `isStolarskyODESol_of_stolarskyMean_mvt`, `eq_of_rpow_basis_eqOn`,
    `eq_of_rpow_mul_log_basis_eqOn`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04199

open Filter Set PaperLib
open scoped Topology ContDiff

/-! ### 1. The Stolarsky Mean-Value Functional-Differential Equation -/

/-- The Stolarsky mean-value functional-differential equation on `(0, ∞)`:
`f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)` for all `a, b > 0`. -/
def IsStolarskyFDESol (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)

/-- Definitional unfolding lemma for `IsStolarskyFDESol`. -/
theorem isStolarskyFDESol_def (α : ℝ) (f : ℝ → ℝ) :
    IsStolarskyFDESol α f =
      (∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) :=
  rfl

/-- Equivalence characterization of `IsStolarskyFDESol`. -/
@[simp, grind =]
theorem isStolarskyFDESol_iff (α : ℝ) (f : ℝ → ℝ) :
    IsStolarskyFDESol α f ↔
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b) :=
  Iff.rfl

/-! ### 2. Smoothness Bootstrap and Third-Order ODE Reduction -/

/-- Every differentiable function `f : ℝ → ℝ` on `(0, ∞)` satisfying the Stolarsky mean-value
functional-differential equation for some parameter `α : ℝ` is infinitely differentiable on
`(0, ∞)`. -/
theorem contDiffOn_of_stolarskyMean_mvt (α : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) :
    ContDiffOn ℝ ∞ f (Set.Ioi 0) := by
  refine contDiffOn_Ioi_of_stolarsky_offdiag α hf ?_ ?_ ?_
  · intro hα0 hα1 y hy h hh x hx heq
    have hyh : 0 < y + h := add_pos hy hh
    have hS_pos : 0 < Real.stolarskyMean α y (y + h) := Real.stolarskyMean_pos α hy hyh
    have hmul := Real.stolarskyMean_rpow_sub_one_mul hα0 hα1 hy hyh
    rw [add_sub_cancel_left] at hmul
    have hpow : (Real.stolarskyMean α y (y + h)) ^ (α - 1) = x ^ (α - 1) := by
      apply mul_left_cancel₀ (mul_ne_zero hα0 hh.ne')
      rw [hmul, heq]
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hS_eq : Real.stolarskyMean α y (y + h) = x := by
      calc
        Real.stolarskyMean α y (y + h)
            = ((Real.stolarskyMean α y (y + h)) ^ (α - 1)) ^ (1 / (α - 1)) := by
          rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hα1', Real.rpow_one]
        _ = (x ^ (α - 1)) ^ (1 / (α - 1)) := by rw [hpow]
        _ = x := by rw [← Real.rpow_mul hx.le, mul_one_div_cancel hα1', Real.rpow_one]
    have hres := hfde y hy (y + h) hyh
    rwa [add_sub_cancel_left, hS_eq] at hres
  · intro hα0 y hy h hh x hx heq
    subst hα0
    have hyh : 0 < y + h := add_pos hy hh
    have hmul := Real.stolarskyMean_zero_inv_mul hy hyh
    rw [add_sub_cancel_left] at hmul
    have hinv : (Real.stolarskyMean 0 y (y + h))⁻¹ = x⁻¹ := by
      apply mul_left_cancel₀ hh.ne'
      rw [hmul, heq, div_eq_mul_inv]
    have hS_eq : Real.stolarskyMean 0 y (y + h) = x := inv_inj.mp hinv
    have hres := hfde y hy (y + h) hyh
    rwa [add_sub_cancel_left, hS_eq] at hres
  · intro hα1 y hy h hh x hx heq
    subst hα1
    have hyh : 0 < y + h := add_pos hy hh
    have hS_pos : 0 < Real.stolarskyMean 1 y (y + h) := Real.stolarskyMean_pos 1 hy hyh
    have hmul := Real.stolarskyMean_one_log_add_one_mul hy hyh
    rw [add_sub_cancel_left] at hmul
    have hlog : Real.log (Real.stolarskyMean 1 y (y + h)) = Real.log x := by
      apply add_right_cancel (b := (1 : ℝ))
      apply mul_left_cancel₀ hh.ne'
      rw [hmul, heq]
    have hS_eq : Real.stolarskyMean 1 y (y + h) = x := Real.log_injOn_pos hS_pos hx hlog
    have hres := hfde y hy (y + h) hyh
    rwa [add_sub_cancel_left, hS_eq] at hres

/-- Predicate-form smoothness bootstrap: every differentiable solution `f` on `(0, ∞)` of
`IsStolarskyFDESol α f` is infinitely differentiable on `(0, ∞)`. -/
theorem contDiffOn_of_isStolarskyFDESol (α : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hfde : IsStolarskyFDESol α f) :
    ContDiffOn ℝ ∞ f (Set.Ioi 0) :=
  contDiffOn_of_stolarskyMean_mvt α hf ((isStolarskyFDESol_iff α f).mp hfde)

/-- Every differentiable solution `f` on `(0, ∞)` of the Stolarsky mean-value FDE for `α : ℝ`
satisfies the third-order Euler-type ODE `IsStolarskyODESol α f` on `(0, ∞)`. -/
theorem isStolarskyODESol_of_stolarskyMean_mvt (α : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) :
    IsStolarskyODESol α f := by
  have hC3 : ContDiffOn ℝ 3 f (Set.Ioi 0) :=
    (contDiffOn_of_stolarskyMean_mvt α hf hfde).of_le (by simp)
  refine isStolarskyODESol_of_mean_expansion hC3 hfde fun t ht ↦ ?_
  by_cases hα0 : α = 0
  · subst hα0
    refine (tendsto_stolarskyMean_zero ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have htr : 0 < t + r := add_pos ht hr
    have hne : t ≠ t + r := (lt_add_of_pos_right t hr).ne
    rw [Real.stolarskyMean_zero_of_pos_ne ht htr hne, add_sub_cancel_left]
  · by_cases hα1 : α = 1
    · subst hα1
      refine (tendsto_stolarskyMean_one ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have htr : 0 < t + r := add_pos ht hr
      have hne : t ≠ t + r := (lt_add_of_pos_right t hr).ne
      rw [Real.stolarskyMean_def, ite_eq_left ⟨ht, htr⟩, ite_eq_right hne, ite_eq_right one_ne_zero,
        ite_eq_left rfl, Real.identricMean_of_pos_ne ht htr hne, add_sub_cancel_left]
    · refine (tendsto_stolarskyMean_of_ne_zero_of_ne_one hα0 hα1 ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have htr : 0 < t + r := add_pos ht hr
      have hne : t ≠ t + r := (lt_add_of_pos_right t hr).ne
      rw [Real.stolarskyMean_of_pos_ne hα0 hα1 ht htr hne, add_sub_cancel_left]

/-- Predicate-form ODE reduction: every differentiable solution `f` on `(0, ∞)` of
`IsStolarskyFDESol α f` satisfies `IsStolarskyODESol α f`. -/
theorem isStolarskyODESol_of_isStolarskyFDESol (α : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hfde : IsStolarskyFDESol α f) :
    IsStolarskyODESol α f :=
  isStolarskyODESol_of_stolarskyMean_mvt α hf ((isStolarskyFDESol_iff α f).mp hfde)

/-! ### 3. Main Classification, Converse Verification, and Coefficient Uniqueness -/

/-- Classification of differentiable solutions on `(0, ∞)` to the Stolarsky mean-value FDE for
`α ∉ {0, 1}`: every solution has the form `f x = c₁ * x ^ α + c₂ * x + c₃` on `(0, ∞)`. -/
theorem exists_eq_rpow_of_stolarskyMean_mvt {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃ :=
  exists_eq_rpow_of_isStolarskyODESol hα0 hα1
    ((contDiffOn_of_stolarskyMean_mvt α hf hfde).of_le (by simp))
    (isStolarskyODESol_of_stolarskyMean_mvt α hf hfde)

/-- Predicate-form classification for `α ∉ {0, 1}`. -/
theorem exists_eq_rpow_of_isStolarskyFDESol {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hfde : IsStolarskyFDESol α f) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃ :=
  exists_eq_rpow_of_stolarskyMean_mvt hα0 hα1 hf ((isStolarskyFDESol_iff α f).mp hfde)

/-- Classification of differentiable solutions on `(0, ∞)` to the Stolarsky mean-value FDE for
`α ∈ {0, 1}`: every solution has the form `f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃` on
`(0, ∞)`. -/
theorem exists_eq_rpow_mul_log_of_stolarskyMean_mvt {α : ℝ} (hα : α = 0 ∨ α = 1) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃ :=
  exists_eq_rpow_mul_log_of_isStolarskyODESol hα
    ((contDiffOn_of_stolarskyMean_mvt α hf hfde).of_le (by simp))
    (isStolarskyODESol_of_stolarskyMean_mvt α hf hfde)

/-- Predicate-form classification for `α ∈ {0, 1}`. -/
theorem exists_eq_rpow_mul_log_of_isStolarskyFDESol {α : ℝ} (hα : α = 0 ∨ α = 1) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hfde : IsStolarskyFDESol α f) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃ :=
  exists_eq_rpow_mul_log_of_stolarskyMean_mvt hα hf ((isStolarskyFDESol_iff α f).mp hfde)

/-- Unified classification of differentiable solutions on `(0, ∞)` to the Stolarsky mean-value FDE
for every `α : ℝ`. -/
theorem stolarskyMean_mvt_classification (α : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) :
    ((α ≠ 0 ∧ α ≠ 1) → ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃) ∧
      ((α = 0 ∨ α = 1) →
        ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃) :=
  ⟨fun h ↦ exists_eq_rpow_of_stolarskyMean_mvt h.1 h.2 hf hfde,
    fun h ↦ exists_eq_rpow_mul_log_of_stolarskyMean_mvt h hf hfde⟩

/-- Converse verification for `α ∉ {0, 1}`: every function equal on `(0, ∞)` to
`c₁ * x ^ α + c₂ * x + c₃` is differentiable on `(0, ∞)` and satisfies the Stolarsky mean-value
functional-differential equation. -/
theorem stolarskyMean_mvt_of_eq_rpow {α c₁ c₂ c₃ : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {f : ℝ → ℝ}
    (hf_eq : ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃) :
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b) := by
  let g : ℝ → ℝ := fun x ↦ c₁ * x ^ α + c₂ * x + c₃
  have hderiv : ∀ z > 0, HasDerivAt f (c₁ * α * z ^ (α - 1) + c₂) z := by
    intro z hz
    have hgz : HasDerivAt g (c₁ * α * z ^ (α - 1) + c₂) z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ c₁ * x ^ α) (c₁ * (α * z ^ (α - 1))) z :=
        (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul c₁
      have h2 : HasDerivAt (fun x : ℝ ↦ c₂ * x) c₂ z := by
        simpa using (hasDerivAt_id z).const_mul c₂
      exact ((h1.add h2).add_const c₃).congr_deriv (by ring)
    have hev : g =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
      exact (hf_eq x hx).symm
    exact hgz.congr_of_eventuallyEq hev.symm
  refine ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, fun a ha b hb ↦ ?_⟩
  have hS : 0 < Real.stolarskyMean α a b := Real.stolarskyMean_pos α ha hb
  rw [(hderiv (Real.stolarskyMean α a b) hS).deriv, hf_eq b hb, hf_eq a ha]
  have hmul := Real.stolarskyMean_rpow_sub_one_mul hα0 hα1 ha hb
  calc
    c₁ * b ^ α + c₂ * b + c₃ - (c₁ * a ^ α + c₂ * a + c₃)
        = c₁ * (b ^ α - a ^ α) + c₂ * (b - a) := by ring
    _ = c₁ * (α * (b - a) * (Real.stolarskyMean α a b) ^ (α - 1)) + c₂ * (b - a) := by
      rw [hmul]
    _ = (b - a) * (c₁ * α * (Real.stolarskyMean α a b) ^ (α - 1) + c₂) := by ring

/-- Converse verification for `α ∈ {0, 1}`: every function equal on `(0, ∞)` to
`c₁ * x ^ α * Real.log x + c₂ * x + c₃` is differentiable on `(0, ∞)` and satisfies the Stolarsky
mean-value functional-differential equation. -/
theorem stolarskyMean_mvt_of_eq_rpow_mul_log {α c₁ c₂ c₃ : ℝ} (hα : α = 0 ∨ α = 1) {f : ℝ → ℝ}
    (hf_eq : ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃) :
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b) := by
  rcases hα with rfl | rfl
  · let g : ℝ → ℝ := fun x ↦ c₁ * Real.log x + c₂ * x + c₃
    have hf_eq' : ∀ x > 0, f x = g x := by
      intro x hx
      simpa [g] using hf_eq x hx
    have hderiv : ∀ z > 0, HasDerivAt f (c₁ * z⁻¹ + c₂) z := by
      intro z hz
      have hgz : HasDerivAt g (c₁ * z⁻¹ + c₂) z := by
        have h1 : HasDerivAt (fun x : ℝ ↦ c₁ * Real.log x) (c₁ * z⁻¹) z :=
          (Real.hasDerivAt_log hz.ne').const_mul c₁
        have h2 : HasDerivAt (fun x : ℝ ↦ c₂ * x) c₂ z := by
          simpa using (hasDerivAt_id z).const_mul c₂
        exact (h1.add h2).add_const c₃
      have hev : g =ᶠ[𝓝 z] f := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
        exact (hf_eq' x hx).symm
      exact hgz.congr_of_eventuallyEq hev.symm
    refine ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, fun a ha b hb ↦ ?_⟩
    have hS : 0 < Real.stolarskyMean 0 a b := Real.stolarskyMean_pos 0 ha hb
    rw [(hderiv (Real.stolarskyMean 0 a b) hS).deriv, hf_eq' b hb, hf_eq' a ha]
    have hmul := Real.stolarskyMean_zero_inv_mul ha hb
    calc
      g b - g a = c₁ * (Real.log b - Real.log a) + c₂ * (b - a) := by dsimp [g]; ring
      _ = c₁ * ((b - a) * (Real.stolarskyMean 0 a b)⁻¹) + c₂ * (b - a) := by rw [hmul]
      _ = (b - a) * (c₁ * (Real.stolarskyMean 0 a b)⁻¹ + c₂) := by ring
  · let g : ℝ → ℝ := fun x ↦ c₁ * x * Real.log x + c₂ * x + c₃
    have hf_eq' : ∀ x > 0, f x = g x := by
      intro x hx
      simpa [g] using hf_eq x hx
    have hderiv : ∀ z > 0, HasDerivAt f (c₁ * (Real.log z + 1) + c₂) z := by
      intro z hz
      have hgz : HasDerivAt g (c₁ * (Real.log z + 1) + c₂) z := by
        have hmul : HasDerivAt (fun x : ℝ ↦ c₁ * x * Real.log x)
            (c₁ * 1 * Real.log z + (c₁ * z) * z⁻¹) z :=
          ((hasDerivAt_id z).const_mul c₁).fun_mul (Real.hasDerivAt_log hz.ne')
        have h1 : HasDerivAt (fun x : ℝ ↦ c₁ * x * Real.log x) (c₁ * (Real.log z + 1)) z := by
          refine hmul.congr_deriv ?_
          rw [mul_one, mul_assoc, mul_inv_cancel₀ hz.ne', mul_one]
          ring
        have h2 : HasDerivAt (fun x : ℝ ↦ c₂ * x) c₂ z := by
          simpa using (hasDerivAt_id z).const_mul c₂
        exact (h1.add h2).add_const c₃
      have hev : g =ᶠ[𝓝 z] f := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
        exact (hf_eq' x hx).symm
      exact hgz.congr_of_eventuallyEq hev.symm
    refine ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, fun a ha b hb ↦ ?_⟩
    have hS : 0 < Real.stolarskyMean 1 a b := Real.stolarskyMean_pos 1 ha hb
    rw [(hderiv (Real.stolarskyMean 1 a b) hS).deriv, hf_eq' b hb, hf_eq' a ha]
    have hmul := Real.stolarskyMean_one_log_add_one_mul ha hb
    calc
      g b - g a = c₁ * (b * Real.log b - a * Real.log a) + c₂ * (b - a) := by
        dsimp [g]; ring
      _ = c₁ * ((b - a) * (Real.log (Real.stolarskyMean 1 a b) + 1)) + c₂ * (b - a) := by
        rw [hmul]
      _ = (b - a) * (c₁ * (Real.log (Real.stolarskyMean 1 a b) + 1) + c₂) := by ring

/-- Full characterization of differentiable solutions on `(0, ∞)` to the Stolarsky mean-value
functional-differential equation for `α ∉ {0, 1}`. -/
theorem stolarskyMean_mvt_iff_of_ne {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (f : ℝ → ℝ) :
    (DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃ :=
  ⟨fun ⟨hf, hfde⟩ ↦ exists_eq_rpow_of_stolarskyMean_mvt hα0 hα1 hf hfde,
    fun ⟨_, _, _, h⟩ ↦ stolarskyMean_mvt_of_eq_rpow hα0 hα1 h⟩

/-- Predicate-form characterization for `α ∉ {0, 1}`. -/
theorem isStolarskyFDESol_iff_of_ne {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (f : ℝ → ℝ) :
    (DifferentiableOn ℝ f (Set.Ioi 0) ∧ IsStolarskyFDESol α f) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃ := by
  rw [isStolarskyFDESol_iff]
  exact stolarskyMean_mvt_iff_of_ne hα0 hα1 f

/-- Full characterization of differentiable solutions on `(0, ∞)` to the Stolarsky mean-value
functional-differential equation for `α ∈ {0, 1}`. -/
theorem stolarskyMean_mvt_iff_of_mem {α : ℝ} (hα : α = 0 ∨ α = 1) (f : ℝ → ℝ) :
    (DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (Real.stolarskyMean α a b)) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃ :=
  ⟨fun ⟨hf, hfde⟩ ↦ exists_eq_rpow_mul_log_of_stolarskyMean_mvt hα hf hfde,
    fun ⟨_, _, _, h⟩ ↦ stolarskyMean_mvt_of_eq_rpow_mul_log hα h⟩

/-- Predicate-form characterization for `α ∈ {0, 1}`. -/
theorem isStolarskyFDESol_iff_of_mem {α : ℝ} (hα : α = 0 ∨ α = 1) (f : ℝ → ℝ) :
    (DifferentiableOn ℝ f (Set.Ioi 0) ∧ IsStolarskyFDESol α f) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃ := by
  rw [isStolarskyFDESol_iff]
  exact stolarskyMean_mvt_iff_of_mem hα f

/-- Uniqueness of coefficients in `span {1, x, x ^ α}` on `(0, ∞)` when `α ∉ {0, 1}`. -/
theorem eq_of_rpow_basis_eqOn {α c₁ c₂ c₃ d₁ d₂ d₃ : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (h : ∀ x > 0, c₁ * x ^ α + c₂ * x + c₃ = d₁ * x ^ α + d₂ * x + d₃) :
    c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h4 := h 4 (by norm_num)
  rw [Real.one_rpow] at h1
  have h4_eq : (4 : ℝ) ^ α = ((2 : ℝ) ^ α) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_two]
  rw [h4_eq] at h4
  have hcomb : (c₁ - d₁) * (((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ α - 2)) = 0 := by linarith
  have h2α_ne_one : (2 : ℝ) ^ α ≠ 1 := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg).ne
    · exact (Real.one_lt_rpow (by norm_num) hpos).ne'
  have h2α_ne_two : (2 : ℝ) ^ α ≠ 2 := by
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · have hlt2 : (2 : ℝ) ^ α < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
      exact hlt2.ne
    · exact absurd rfl hα1
    · have hgt2 : (2 : ℝ) < (2 : ℝ) ^ α := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt
      exact hgt2.ne'
  have hfac : ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ α - 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h2α_ne_one) (sub_ne_zero.mpr h2α_ne_two)
  have hc1 : c₁ = d₁ := sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hfac)
  subst hc1
  have hc2 : c₂ = d₂ := by linarith
  subst hc2
  have hc3 : c₃ = d₃ := by linarith
  exact ⟨rfl, rfl, hc3⟩

/-- Uniqueness of coefficients in `span {1, x, x ^ α * Real.log x}` on `(0, ∞)` when
`α ∈ {0, 1}`. -/
theorem eq_of_rpow_mul_log_basis_eqOn {α c₁ c₂ c₃ d₁ d₂ d₃ : ℝ} (hα : α = 0 ∨ α = 1)
    (h : ∀ x > 0,
      c₁ * x ^ α * Real.log x + c₂ * x + c₃ = d₁ * x ^ α * Real.log x + d₂ * x + d₃) :
    c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h4 := h 4 (by norm_num)
  simp only [Real.log_one, mul_zero, zero_add] at h1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hlog4] at h4
  rcases hα with rfl | rfl
  · simp only [Real.rpow_zero, mul_one] at h2 h4
    have hcomb : (c₁ - d₁) * Real.log 2 = 0 := by linarith
    have hc1 : c₁ = d₁ := sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hlog2)
    subst hc1
    have hc2 : c₂ = d₂ := by linarith
    subst hc2
    have hc3 : c₃ = d₃ := by linarith
    exact ⟨rfl, rfl, hc3⟩
  · simp only [Real.rpow_one] at h2 h4
    have hcomb : (c₁ - d₁) * Real.log 2 = 0 := by linarith
    have hc1 : c₁ = d₁ := sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hlog2)
    subst hc1
    have hc2 : c₂ = d₂ := by linarith
    subst hc2
    have hc3 : c₃ = d₃ := by linarith
    exact ⟨rfl, rfl, hc3⟩

/-! ### 4. Geometric Mean Specialization and Haruki–Aczél Parabola Theorem -/

/-- Geometric mean specialization (`α = -1`): every differentiable function `f` on `(0, ∞)`
satisfying `f b - f a = (b - a) * deriv f √(a * b)` for all `a, b > 0` has the form
`f x = c₁ / x + c₂ * x + c₃` on `(0, ∞)`. -/
theorem exists_eq_div_add_of_sqrt_mul_mvt {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f √(a * b)) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ / x + c₂ * x + c₃ := by
  have hfde' : ∀ a > 0, ∀ b > 0,
      f b - f a = (b - a) * deriv f (Real.stolarskyMean (-1) a b) := by
    intro a ha b hb
    rw [Real.stolarskyMean_neg_one ha hb]
    exact hfde a ha b hb
  obtain ⟨c₁, c₂, c₃, h⟩ :=
    exists_eq_rpow_of_stolarskyMean_mvt (α := -1) (by norm_num) (by norm_num) hf hfde'
  refine ⟨c₁, c₂, c₃, fun x hx ↦ ?_⟩
  rw [h x hx, Real.rpow_neg_one, div_eq_mul_inv]

/-- Converse for the geometric-mean equation on `(0, ∞)`. -/
theorem sqrt_mul_mvt_of_eq_div_add {c₁ c₂ c₃ : ℝ} {f : ℝ → ℝ}
    (hf_eq : ∀ x > 0, f x = c₁ / x + c₂ * x + c₃) :
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f √(a * b) := by
  have hf_eq' : ∀ x > 0, f x = c₁ * x ^ (-1 : ℝ) + c₂ * x + c₃ := by
    intro x hx
    rw [hf_eq x hx, Real.rpow_neg_one, div_eq_mul_inv]
  obtain ⟨hdiff, hfde⟩ :=
    stolarskyMean_mvt_of_eq_rpow (α := -1) (by norm_num) (by norm_num) hf_eq'
  refine ⟨hdiff, fun a ha b hb ↦ ?_⟩
  rw [← Real.stolarskyMean_neg_one ha hb]
  exact hfde a ha b hb

/-- Full characterization of differentiable solutions on `(0, ∞)` to the geometric-mean
mean-value equation `f b - f a = (b - a) * deriv f √(a * b)`. -/
theorem sqrt_mul_mvt_iff (f : ℝ → ℝ) :
    (DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f √(a * b)) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ / x + c₂ * x + c₃ :=
  ⟨fun ⟨hf, hfde⟩ ↦ exists_eq_div_add_of_sqrt_mul_mvt hf hfde,
    fun ⟨_, _, _, h⟩ ↦ sqrt_mul_mvt_of_eq_div_add h⟩

/-- Quadratic polynomials satisfy the arithmetic-mean Lagrange mean-value property everywhere on
`ℝ`. -/
theorem quadratic_parabola_mvt (c₁ c₂ c₃ a b : ℝ) :
    let f : ℝ → ℝ := fun x ↦ c₁ * x ^ 2 + c₂ * x + c₃
    f b - f a = (b - a) * deriv f ((a + b) / 2) := by
  intro f
  have hd : HasDerivAt f (2 * c₁ * ((a + b) / 2) + c₂) ((a + b) / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ c₁ * x ^ 2) (c₁ * (2 * ((a + b) / 2) ^ 1)) ((a + b) / 2) :=
      (hasDerivAt_pow 2 ((a + b) / 2)).const_mul c₁
    have h2 : HasDerivAt (fun x : ℝ ↦ c₂ * x) c₂ ((a + b) / 2) := by
      simpa using (hasDerivAt_id ((a + b) / 2)).const_mul c₂
    refine ((h1.add h2).add_const c₃).congr_deriv ?_
    ring
  rw [hd.deriv]
  dsimp [f]
  ring

/-- Global Haruki–Aczél characterization of quadratic polynomials on `ℝ`: a differentiable function
`f : ℝ → ℝ` satisfies `f b - f a = (b - a) * deriv f ((a + b) / 2)` for all `a, b : ℝ` if and
only if `f` is a quadratic polynomial on `ℝ`. -/
theorem haruki_aczel_parabola_iff (f : ℝ → ℝ) :
    (Differentiable ℝ f ∧ ∀ a b : ℝ, f b - f a = (b - a) * deriv f ((a + b) / 2)) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x : ℝ, f x = c₁ * x ^ 2 + c₂ * x + c₃ := by
  constructor
  · rintro ⟨hf, hfde⟩
    have hf_pos : DifferentiableOn ℝ f (Set.Ioi 0) := hf.differentiableOn
    have hfde_pos : ∀ a > 0, ∀ b > 0,
        f b - f a = (b - a) * deriv f (Real.stolarskyMean 2 a b) := by
      intro a ha b hb
      rw [Real.stolarskyMean_two ha hb]
      exact hfde a b
    obtain ⟨c₁, c₂, c₃, hc⟩ :=
      exists_eq_rpow_of_stolarskyMean_mvt (α := 2) (by norm_num) (by norm_num) hf_pos hfde_pos
    have hc_sq : ∀ u > 0, f u = c₁ * u ^ 2 + c₂ * u + c₃ := by
      intro u hu
      simpa [Real.rpow_two] using hc u hu
    refine ⟨c₁, c₂, c₃, fun x ↦ ?_⟩
    let b : ℝ := |x| + 2
    have hb : 0 < b := by positivity
    have hz : 0 < (x + b) / 2 := by
      have hx_le : -|x| ≤ x := neg_abs_le x
      dsimp [b]
      linarith
    let p : ℝ → ℝ := fun u ↦ c₁ * u ^ 2 + c₂ * u + c₃
    have hev : f =ᶠ[𝓝 ((x + b) / 2)] p := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with u hu
      exact hc_sq u hu
    have hp_deriv : HasDerivAt p (2 * c₁ * ((x + b) / 2) + c₂) ((x + b) / 2) := by
      have h1 : HasDerivAt (fun u : ℝ ↦ c₁ * u ^ 2)
          (c₁ * (2 * ((x + b) / 2) ^ 1)) ((x + b) / 2) :=
        (hasDerivAt_pow 2 ((x + b) / 2)).const_mul c₁
      have h2 : HasDerivAt (fun u : ℝ ↦ c₂ * u) c₂ ((x + b) / 2) := by
        simpa using (hasDerivAt_id ((x + b) / 2)).const_mul c₂
      refine ((h1.add h2).add_const c₃).congr_deriv ?_
      ring
    have hderiv_f : deriv f ((x + b) / 2) = c₁ * (x + b) + c₂ := by
      rw [hev.deriv_eq, hp_deriv.deriv]
      ring
    have hfb : f b = c₁ * b ^ 2 + c₂ * b + c₃ := hc_sq b hb
    have hrel := hfde x b
    rw [hderiv_f, hfb] at hrel
    linarith
  · rintro ⟨c₁, c₂, c₃, hf_eq⟩
    have hf_fun : f = fun x ↦ c₁ * x ^ 2 + c₂ * x + c₃ := funext hf_eq
    refine ⟨?_, fun a b ↦ ?_⟩
    · rw [hf_fun]
      intro x
      exact (((differentiableAt_id.pow 2).const_mul c₁).add
        (differentiableAt_id.const_mul c₂)).add_const c₃
    · rw [hf_fun]
      exact quadratic_parabola_mvt c₁ c₂ c₃ a b

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate solution witness in the non-exceptional regime (`α = 3`):
`f x = x ^ (3 : ℝ)` satisfies the Stolarsky FDE on `(0, ∞)` and is non-affine
(`iteratedDeriv 2 f 1 = 6 ≠ 0`). -/
theorem rpow_three_witness_stolarskyMean_mvt :
    let f : ℝ → ℝ := fun x ↦ x ^ (3 : ℝ)
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      IsStolarskyFDESol 3 f ∧
      iteratedDeriv 2 f 1 = 6 ∧ iteratedDeriv 2 f 1 ≠ 0 := by
  intro f
  obtain ⟨hdiff, hfde⟩ :=
    stolarskyMean_mvt_of_eq_rpow (α := 3) (c₁ := 1) (c₂ := 0) (c₃ := 0)
      (by norm_num) (by norm_num) (f := f) (fun x _ ↦ by dsimp [f]; ring)
  have hd1 : ∀ x > 0, deriv f x = 3 * x ^ (2 : ℝ) := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (p := (3 : ℝ)) (Or.inl hx.ne')).deriv
    change deriv (fun t : ℝ ↦ t ^ (3 : ℝ)) x = 3 * x ^ (2 : ℝ)
    rw [h, show (3 : ℝ) - 1 = 2 from by norm_num]
  have hev : deriv f =ᶠ[𝓝 1] fun x : ℝ ↦ 3 * x ^ (2 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hd1 x hx
  have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ (2 : ℝ)) (3 * (2 * (1 : ℝ) ^ ((2 : ℝ) - 1))) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul 3
  have hit2 : iteratedDeriv 2 f 1 = 6 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd2.deriv]
    norm_num
  exact ⟨hdiff, (isStolarskyFDESol_iff 3 f).mpr hfde, hit2, by rw [hit2]; norm_num⟩

/-- Non-degenerate solution witness in the logarithmic regime (`α = 0`):
`Real.log` satisfies the Stolarsky FDE on `(0, ∞)` and is non-affine
(`iteratedDeriv 2 Real.log 1 = -1 ≠ 0`). -/
theorem log_witness_stolarskyMean_mvt :
    DifferentiableOn ℝ Real.log (Set.Ioi 0) ∧
      IsStolarskyFDESol 0 Real.log ∧
      iteratedDeriv 2 Real.log 1 = -1 ∧ iteratedDeriv 2 Real.log 1 ≠ 0 := by
  obtain ⟨hdiff, hfde⟩ :=
    stolarskyMean_mvt_of_eq_rpow_mul_log (α := 0) (c₁ := 1) (c₂ := 0) (c₃ := 0)
      (Or.inl rfl) (f := Real.log) (fun x _ ↦ by simp)
  have hev : deriv Real.log =ᶠ[𝓝 1] Inv.inv := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (Real.hasDerivAt_log hx.ne').deriv
  have hit2 : iteratedDeriv 2 Real.log 1 = -1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (hasDerivAt_inv one_ne_zero).deriv]
    norm_num
  exact ⟨hdiff, (isStolarskyFDESol_iff 0 Real.log).mpr hfde, hit2, by rw [hit2]; norm_num⟩

/-- Non-degenerate solution witness in the identric regime (`α = 1`):
`f x = x * Real.log x` satisfies the Stolarsky FDE on `(0, ∞)` and is non-affine
(`iteratedDeriv 2 f 1 = 1 ≠ 0`). -/
theorem mul_log_witness_stolarskyMean_mvt :
    let f : ℝ → ℝ := fun x ↦ x * Real.log x
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      IsStolarskyFDESol 1 f ∧
      iteratedDeriv 2 f 1 = 1 ∧ iteratedDeriv 2 f 1 ≠ 0 := by
  intro f
  obtain ⟨hdiff, hfde⟩ :=
    stolarskyMean_mvt_of_eq_rpow_mul_log (α := 1) (c₁ := 1) (c₂ := 0) (c₃ := 0)
      (Or.inr rfl) (f := f) (fun x _ ↦ by dsimp [f]; simp)
  have hd1 : ∀ x > 0, deriv f x = Real.log x + 1 := by
    intro x hx
    have hmul : HasDerivAt f (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
    rw [hmul.deriv, one_mul, mul_inv_cancel₀ hx.ne']
  have hev : deriv f =ᶠ[𝓝 1] fun x : ℝ ↦ Real.log x + 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hd1 x hx
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log x + 1) ((1 : ℝ)⁻¹) 1 :=
    (Real.hasDerivAt_log one_ne_zero).add_const 1
  have hit2 : iteratedDeriv 2 f 1 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd2.deriv]
    norm_num
  exact ⟨hdiff, (isStolarskyFDESol_iff 1 f).mpr hfde, hit2, by rw [hit2]; norm_num⟩

/-- Non-degenerate solution witness in the geometric-mean regime (`α = -1`):
`f x = 1 / x` satisfies the geometric-mean MVT equation on `(0, ∞)` and is non-affine
(`iteratedDeriv 2 f 1 = 2 ≠ 0`). -/
theorem inv_witness_sqrt_mul_mvt :
    let f : ℝ → ℝ := fun x ↦ 1 / x
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      (∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f √(a * b)) ∧
      iteratedDeriv 2 f 1 = 2 ∧ iteratedDeriv 2 f 1 ≠ 0 := by
  intro f
  obtain ⟨hdiff, hfde⟩ :=
    sqrt_mul_mvt_of_eq_div_add (c₁ := 1) (c₂ := 0) (c₃ := 0) (f := f)
      (fun x _ ↦ by dsimp [f]; ring)
  have hd1 : ∀ x > 0, deriv f x = -(x ^ 2)⁻¹ := by
    intro x hx
    have hinv : HasDerivAt f (-(x ^ 2)⁻¹) x := by
      simpa [f, one_div] using hasDerivAt_inv hx.ne'
    exact hinv.deriv
  have hev : deriv f =ᶠ[𝓝 1] fun x : ℝ ↦ -(x ^ 2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hd1 x hx
  have hd2 := ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).fun_neg
  have hit2 : iteratedDeriv 2 f 1 = 2 := by
    have hd2' :
        deriv (fun x : ℝ ↦ -(x ^ 2)⁻¹) 1 =
          -(-(↑(2 : ℕ) * (1 : ℝ) ^ (2 - 1)) / ((1 : ℝ) ^ 2) ^ 2) :=
      hd2.deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd2']
    norm_num
  exact ⟨hdiff, hfde, hit2, by rw [hit2]; norm_num⟩

end Papers.arxiv_2109_04199
