module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import PaperLib.Dynamics.TransientCenter.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lyapunov-Net Architecture and Positive Definiteness

This module formalizes the Section III preamble and Section III-A of Gaby, Zhang, and Ye,
*"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation"*
(`arXiv:2109.13359v2`).

Given an autonomous dynamical system `x' = f(x)` on a domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` with equilibrium at `0`, we formalize:
1. **Orbital derivatives, positive definiteness, Lyapunov functions, and `δ`-accurate Lyapunov
   functions** (Definition 1, ``, Equation (1), and trajectory decay / finite-time
   exit bounds on the punctured domain `Ω_δ = Ω \ B(0; δ)`), reusing `Dynamics.orbitalDeriv`.
2. **The Lyapunov-Net architecture** `V_θ(x) = |φ_θ(x) - φ_θ(0)| + αbar * ‖x‖` (Equation (2),
   ``), its automatic positive definiteness for any base network `φ_θ` and parameters
   `θ`, its concrete instantiation on `NeuralNetwork.ANNChain d 1`, its Fréchet and orbital
   derivatives on both positive (`φ 0 < φ x`) and negative (`φ x < φ 0`) branches, and Remarks 1–4
   (generalized lower-bound and penalty compositions `genLyapunovNet`, quadratic and logarithmic
   lower bounds `quadLowerBound` and `logLowerBound`, Lipschitz continuity inheritance, and
   shifted equilibria `lyapunovNetAt`).

## Source correspondence

From `lyapunov_net.tex`:
- Section III preamble, Definition 1 (``, lines 209–213): `orbitalDeriv`,
  `IsPositiveDefiniteOn`, `IsLyapunovFunctionOn`.
- Section III preamble, Equation (1) and ultimate boundedness discussion (lines 215–228):
  `puncturedDomain`, `IsDeltaAccurateLyapunovOn`,
  `isLyapunovFunctionOn_iff_forall_pos_isDeltaAccurateLyapunovOn`,
  `trajectory_decay_on_puncturedDomain`, `trajectory_exit_time_le_on_puncturedDomain`.
- Section III-A, Equation (2) (``, lines 249–261): `lyapunovNet`,
  `isPositiveDefiniteOn_lyapunovNet`, `annScalarRealize`, `annLyapunovNet`,
  `isPositiveDefiniteOn_annLyapunovNet`.
- Section III-A, Remarks 1–4 (lines 263–276): `genLyapunovNet`,
  `isPositiveDefiniteOn_genLyapunovNet`, `quadLowerBound`, `isPositiveDefiniteOn_quadLowerBound`,
  `logLowerBound`, `isPositiveDefiniteOn_logLowerBound`, `lipschitzWith_lyapunovNet`,
  `lipschitzOnWith_lyapunovNet`, `lyapunovNetAt`, `isPositiveDefiniteAtOn_lyapunovNetAt`,
  `IsLyapunovFunctionOn.const_smul`.

## Formalization Notes

None. (`affineLayerOfParams` and `annChainOfParams` mirror `NeuralNetwork.AffineLayer.ofParams`
and `NeuralNetwork.ANNChain.ofParams` from
`PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension`, which currently fails to build
under Lean `v4.36.0` in upstream dependencies.)
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork

/-! ### 1. Orbital Derivative, Positive Definiteness, and Lyapunov Functions -/

section LyapunovDefs

/-- The orbital derivative (Lie derivative) `DV(x) · f(x) = fderiv ℝ V x (f x)` of a scalar
candidate Lyapunov function `V : EuclideanSpace ℝ (Fin d) → ℝ` along a vector field
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `x`, wrapping the canonical
`Dynamics.orbitalDeriv`. -/
noncomputable abbrev orbitalDeriv {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Dynamics.orbitalDeriv f V x

lemma orbitalDeriv_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv V f x = fderiv ℝ V x (f x) :=
  Dynamics.orbitalDeriv_def f V x

@[simp, grind =]
lemma orbitalDeriv_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv V f x = fderiv ℝ V x (f x) :=
  Dynamics.orbitalDeriv_def f V x

@[grind =]
lemma orbitalDeriv_zero_right {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv V 0 x = 0 :=
  Dynamics.orbitalDeriv_zero_field V x

/-- Scaling `V` by a scalar `c : ℝ` scales its orbital derivative by `c`. -/
theorem orbitalDeriv_smul_left {d : ℕ} (c : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv (c • V) f x = c * orbitalDeriv V f x :=
  Dynamics.orbitalDeriv_const_mul f c V x

/-- Additivity of the orbital derivative in `V` when `V₁` and `V₂` are differentiable at `x`. -/
theorem orbitalDeriv_add_left {d : ℕ} {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)}
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x) :
    orbitalDeriv (V₁ + V₂) f x = orbitalDeriv V₁ f x + orbitalDeriv V₂ f x :=
  Dynamics.orbitalDeriv_add f hV₁ hV₂

/-- Coordinate expansion of the orbital derivative:
`DV(x) · f(x) = ∑ i : Fin d, (∂_i V(x)) * f_i(x)`. -/
theorem orbitalDeriv_eq_sum_coord {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv V f x =
      ∑ i : Fin d, fderiv ℝ V x (EuclideanSpace.single i 1) * (f x) i := by
  have hdecomp : f x = ∑ i : Fin d, (f x) i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [orbitalDeriv_def]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A scalar function `V : EuclideanSpace ℝ (Fin d) → ℝ` is positive definite on `Ω`
(Definition 1(i), ``) if `0 ≤ V x` for all `x ∈ Ω` and `V x = 0 ↔ x = 0` for all
`x ∈ Ω`. -/
def IsPositiveDefiniteOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 ≤ V x) ∧ (∀ x ∈ Ω, V x = 0 ↔ x = 0)

lemma isPositiveDefiniteOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPositiveDefiniteOn Ω V = ((∀ x ∈ Ω, 0 ≤ V x) ∧ (∀ x ∈ Ω, V x = 0 ↔ x = 0)) := by rfl

@[simp, grind =]
theorem isPositiveDefiniteOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPositiveDefiniteOn Ω V ↔ (∀ x ∈ Ω, 0 ≤ V x) ∧ (∀ x ∈ Ω, V x = 0 ↔ x = 0) := by rfl

namespace IsPositiveDefiniteOn

theorem nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsPositiveDefiniteOn Ω V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : 0 ≤ V x :=
  h.1 x hx

theorem eq_zero_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsPositiveDefiniteOn Ω V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : V x = 0 ↔ x = 0 :=
  h.2 x hx

theorem apply_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsPositiveDefiniteOn Ω V)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω) : V 0 = 0 :=
  (h.2 0 h0).mpr rfl

theorem pos_of_ne_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsPositiveDefiniteOn Ω V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hne : x ≠ 0) : 0 < V x :=
  lt_of_le_of_ne (h.nonneg hx) (Ne.symm ((h.eq_zero_iff hx).not.mpr hne))

theorem mono {d : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsPositiveDefiniteOn Ω₂ V)
    (hsub : Ω₁ ⊆ Ω₂) : IsPositiveDefiniteOn Ω₁ V :=
  ⟨fun x hx ↦ h.1 x (hsub hx), fun x hx ↦ h.2 x (hsub hx)⟩

theorem const_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsPositiveDefiniteOn Ω V)
    {c : ℝ} (hc : 0 < c) : IsPositiveDefiniteOn Ω (c • V) := by
  refine ⟨fun x hx ↦ mul_nonneg hc.le (h.nonneg hx), fun x hx ↦ ?_⟩
  simp [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', h.eq_zero_iff hx]

end IsPositiveDefiniteOn

/-- Positive definiteness of `V` on `Ω` around a general equilibrium point `xstar`
(Remark 4, Section III-A, line 275): `0 ≤ V x` and `V x = 0 ↔ x = xstar` for all `x ∈ Ω`. -/
def IsPositiveDefiniteAtOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xstar : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 ≤ V x) ∧ (∀ x ∈ Ω, V x = 0 ↔ x = xstar)

lemma isPositiveDefiniteAtOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xstar : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPositiveDefiniteAtOn Ω xstar V =
      ((∀ x ∈ Ω, 0 ≤ V x) ∧ (∀ x ∈ Ω, V x = 0 ↔ x = xstar)) := by rfl

@[simp, grind =]
theorem isPositiveDefiniteAtOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {xstar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPositiveDefiniteAtOn Ω xstar V ↔
      (∀ x ∈ Ω, 0 ≤ V x) ∧ (∀ x ∈ Ω, V x = 0 ↔ x = xstar) := by rfl

@[grind =]
theorem isPositiveDefiniteAtOn_zero_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPositiveDefiniteAtOn Ω 0 V ↔ IsPositiveDefiniteOn Ω V := by rfl

/-- **Lyapunov Function (Definition 1, ``)**:
`V : EuclideanSpace ℝ (Fin d) → ℝ` is a Lyapunov function on `Ω` for the dynamical system
`x' = f(x)` if (i) `V` is positive definite on `Ω`, and (ii) `V` has strictly negative orbital
derivative `DV(x) · f(x) < 0` for all `x ∈ Ω` with `x ≠ 0`. -/
def IsLyapunovFunctionOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsPositiveDefiniteOn Ω V ∧ ∀ x ∈ Ω, x ≠ 0 → orbitalDeriv V f x < 0

lemma isLyapunovFunctionOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLyapunovFunctionOn Ω f V =
      (IsPositiveDefiniteOn Ω V ∧ ∀ x ∈ Ω, x ≠ 0 → orbitalDeriv V f x < 0) := by rfl

@[simp, grind =]
theorem isLyapunovFunctionOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLyapunovFunctionOn Ω f V ↔
      IsPositiveDefiniteOn Ω V ∧ ∀ x ∈ Ω, x ≠ 0 → orbitalDeriv V f x < 0 := by rfl

namespace IsLyapunovFunctionOn

theorem isPositiveDefiniteOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLyapunovFunctionOn Ω f V) :
    IsPositiveDefiniteOn Ω V := h.1

theorem orbitalDeriv_neg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLyapunovFunctionOn Ω f V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hne : x ≠ 0) :
    orbitalDeriv V f x < 0 :=
  h.2 x hx hne

theorem mono {d : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLyapunovFunctionOn Ω₂ f V)
    (hsub : Ω₁ ⊆ Ω₂) : IsLyapunovFunctionOn Ω₁ f V :=
  ⟨h.1.mono hsub, fun x hx hne ↦ h.2 x (hsub hx) hne⟩

/-- **Positive Scaling Invariance of Lyapunov Functions (Remark 3, Section III-A, line 272)**:
if `V` is a Lyapunov function on `Ω` for `f` and `0 < c`, then `c • V` is also a Lyapunov function
on `Ω` for `f`. -/
theorem const_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLyapunovFunctionOn Ω f V)
    {c : ℝ} (hc : 0 < c) : IsLyapunovFunctionOn Ω f (c • V) := by
  refine ⟨h.1.const_smul hc, fun x hx hne ↦ ?_⟩
  rw [orbitalDeriv_smul_left]
  exact mul_neg_of_pos_of_neg hc (h.orbitalDeriv_neg hx hne)

end IsLyapunovFunctionOn

/-- The punctured problem domain `Ω_δ := Ω \ B(0; δ)` obtained by excluding the open ball of
radius `δ` centered at the equilibrium `0` (Section III preamble, line 215). -/
noncomputable def puncturedDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω \ Metric.ball 0 δ

lemma puncturedDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    puncturedDomain Ω δ = Ω \ Metric.ball 0 δ := by rfl

@[simp, grind =]
theorem mem_puncturedDomain_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ puncturedDomain Ω δ ↔ x ∈ Ω ∧ δ ≤ ‖x‖ := by
  simp [puncturedDomain_def, Metric.mem_ball, dist_zero_right]

theorem puncturedDomain_subset {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    puncturedDomain Ω δ ⊆ Ω :=
  Set.sdiff_subset

theorem puncturedDomain_antitone {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    puncturedDomain Ω δ₂ ⊆ puncturedDomain Ω δ₁ := by
  intro x hx
  rw [mem_puncturedDomain_iff] at hx ⊢
  exact ⟨hx.1, hδ.trans hx.2⟩

theorem norm_pos_of_mem_puncturedDomain {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ puncturedDomain Ω δ) : 0 < ‖x‖ :=
  hδ.trans_le (mem_puncturedDomain_iff.mp hx).2

theorem ne_zero_of_mem_puncturedDomain {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ puncturedDomain Ω δ) : x ≠ 0 :=
  norm_pos_iff.mp (norm_pos_of_mem_puncturedDomain hδ hx)

/-- **`δ`-Accurate Lyapunov Function (Section III preamble, Equation (1), lines 219–224)**:
`V : EuclideanSpace ℝ (Fin d) → ℝ` is a `δ`-accurate Lyapunov function on `Ω` for `x' = f(x)` if
`V` is positive definite on `Ω` and `DV(x) · f(x) < 0` for all `x ∈ Ω_δ = Ω \ B(0; δ)`. -/
def IsDeltaAccurateLyapunovOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsPositiveDefiniteOn Ω V ∧ ∀ x ∈ puncturedDomain Ω δ, orbitalDeriv V f x < 0

lemma isDeltaAccurateLyapunovOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDeltaAccurateLyapunovOn Ω δ f V =
      (IsPositiveDefiniteOn Ω V ∧ ∀ x ∈ puncturedDomain Ω δ, orbitalDeriv V f x < 0) := by rfl

@[simp, grind =]
theorem isDeltaAccurateLyapunovOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDeltaAccurateLyapunovOn Ω δ f V ↔
      IsPositiveDefiniteOn Ω V ∧ ∀ x ∈ puncturedDomain Ω δ, orbitalDeriv V f x < 0 := by rfl

/-- Every exact Lyapunov function on `Ω` is a `δ`-accurate Lyapunov function on `Ω` for all
`δ > 0`. -/
theorem IsLyapunovFunctionOn.isDeltaAccurateLyapunovOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLyapunovFunctionOn Ω f V)
    {δ : ℝ} (hδ : 0 < δ) : IsDeltaAccurateLyapunovOn Ω δ f V :=
  ⟨h.1, fun x hx ↦ h.2 x (puncturedDomain_subset Ω δ hx) (ne_zero_of_mem_puncturedDomain hδ hx)⟩

namespace IsDeltaAccurateLyapunovOn

theorem mono_delta {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {δ₁ δ₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsDeltaAccurateLyapunovOn Ω δ₁ f V)
    (hδ : δ₁ ≤ δ₂) : IsDeltaAccurateLyapunovOn Ω δ₂ f V :=
  ⟨h.1, fun x hx ↦ h.2 x (puncturedDomain_antitone Ω hδ hx)⟩

theorem const_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsDeltaAccurateLyapunovOn Ω δ f V)
    {c : ℝ} (hc : 0 < c) : IsDeltaAccurateLyapunovOn Ω δ f (c • V) := by
  refine ⟨h.1.const_smul hc, fun x hx ↦ ?_⟩
  rw [orbitalDeriv_smul_left]
  exact mul_neg_of_pos_of_neg hc (h.2 x hx)

end IsDeltaAccurateLyapunovOn

/-- **Asymptotic Recovery as `δ → 0` (Section III preamble, line 228)**:
`V` is an exact Lyapunov function on `Ω` if and only if `V` is a `δ`-accurate Lyapunov function on
`Ω` for every `δ > 0`. -/
theorem isLyapunovFunctionOn_iff_forall_pos_isDeltaAccurateLyapunovOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLyapunovFunctionOn Ω f V ↔ ∀ δ > 0, IsDeltaAccurateLyapunovOn Ω δ f V := by
  constructor
  · exact fun h δ hδ ↦ h.isDeltaAccurateLyapunovOn hδ
  · intro h
    refine ⟨(h 1 one_pos).1, fun x hx hne ↦ ?_⟩
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hne
    exact (h ‖x‖ hnorm).2 x (mem_puncturedDomain_iff.mpr ⟨hx, le_rfl⟩)

/-- **Trajectory Decay Along a Uniformly Negative Orbital Derivative in `Ω_δ`
(Section III preamble, lines 226–228)**:
if a trajectory `x : ℝ → EuclideanSpace ℝ (Fin d)` of `x' = f(x)` remains in `Ω_δ` on `[0, T]`
(`0 ≤ T`) and `V` is differentiable along `x(t)` with `DV(y) · f(y) ≤ -c₀` on `Ω_δ`, then
`V (x T) ≤ V (x 0) - c₀ * T`. -/
theorem trajectory_decay_on_puncturedDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ c₀ T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t)
    (hV_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ V (x t))
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ puncturedDomain Ω δ)
    (horb : ∀ y ∈ puncturedDomain Ω δ, orbitalDeriv V f y ≤ -c₀) :
    V (x T) ≤ V (x 0) - c₀ * T := by
  let g : ℝ → ℝ := fun t ↦ V (x t) + c₀ * t
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (orbitalDeriv V f (x t) + c₀) t := by
    intro t ht
    have hcomp : HasDerivAt (fun s ↦ V (x s)) (orbitalDeriv V f (x t)) t :=
      (hV_diff t ht).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    have hlin : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ t := by
      simpa using (hasDerivAt_id t).const_mul c₀
    exact hcomp.add hlin
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_antitone : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hle := horb (x t) (hx_mem t (interior_subset ht))
    linarith
  have hle : g T ≤ g 0 :=
    hg_antitone ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  dsimp only [g] at hle
  linarith

/-- **Finite-Time Exit Bound from `Ω_δ` (Section III preamble, lines 226–228)**:
under the hypotheses of `trajectory_decay_on_puncturedDomain`, if `0 < c₀` and `0 ≤ V (x T)` (which
holds automatically when `IsPositiveDefiniteOn Ω V`), then `T ≤ V (x 0) / c₀`, so no trajectory can
remain in `Ω_δ = Ω \ B(0; δ)` beyond time `V (x 0) / c₀`. -/
theorem trajectory_exit_time_le_on_puncturedDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ c₀ T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hT : 0 ≤ T) (hc₀ : 0 < c₀) (hVT : 0 ≤ V (x T))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t)
    (hV_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ V (x t))
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ puncturedDomain Ω δ)
    (horb : ∀ y ∈ puncturedDomain Ω δ, orbitalDeriv V f y ≤ -c₀) :
    T ≤ V (x 0) / c₀ := by
  have hdecay := trajectory_decay_on_puncturedDomain hT hderiv hV_diff hx_mem horb
  rw [le_div_iff₀ hc₀]
  linarith

end LyapunovDefs

/-! ### 2. Subsection III-A: Lyapunov-Net Architecture and Properties -/

section LyapunovNetArch

/-- **Lyapunov-Net Architecture (Section III-A, Equation (2), ``, line 253)**:
given a base scalar function `φ : EuclideanSpace ℝ (Fin d) → ℝ` and user parameter `αbar : ℝ`,
`lyapunovNet φ αbar x := |φ x - φ 0| + αbar * ‖x‖`. -/
noncomputable def lyapunovNet {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |φ x - φ 0| + αbar * ‖x‖

lemma lyapunovNet_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovNet φ αbar x = |φ x - φ 0| + αbar * ‖x‖ := by rfl

@[simp, grind =]
lemma lyapunovNet_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovNet φ αbar x = |φ x - φ 0| + αbar * ‖x‖ := by rfl

@[grind =]
lemma lyapunovNet_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ) :
    lyapunovNet φ αbar 0 = 0 := by
  simp

/-- Lower bound `V_θ(x) ≥ αbar * ‖x‖` (Section III-A, line 258). -/
theorem le_lyapunovNet {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    αbar * ‖x‖ ≤ lyapunovNet φ αbar x := by
  rw [lyapunovNet_def]
  linarith [abs_nonneg (φ x - φ 0)]

theorem lyapunovNet_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {αbar : ℝ} (hα : 0 ≤ αbar) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lyapunovNet φ αbar x :=
  (mul_nonneg hα (norm_nonneg x)).trans (le_lyapunovNet φ αbar x)

/-- Strict positivity `V_θ(x) ≥ αbar * ‖x‖ > 0` for all `x ≠ 0` when `0 < αbar`
(Section III-A, line 258). -/
theorem lyapunovNet_pos_of_ne_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {αbar : ℝ} (hα : 0 < αbar) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < lyapunovNet φ αbar x :=
  (mul_pos hα (norm_pos_iff.mpr hx)).trans_le (le_lyapunovNet φ αbar x)

@[grind =]
theorem lyapunovNet_eq_zero_iff {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {αbar : ℝ} (hα : 0 < αbar) (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovNet φ αbar x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (lyapunovNet_pos_of_ne_zero φ hα hx).ne' h
  · rintro rfl
    exact lyapunovNet_zero φ αbar

/-- **Automatic Positive Definiteness of Lyapunov-Net (Section III-A, lines 257–261)**:
for any base function `φ : EuclideanSpace ℝ (Fin d) → ℝ`, domain `Ω`, and `0 < αbar`,
`lyapunovNet φ αbar` is positive definite on `Ω` and vanishes only at `0`. -/
theorem isPositiveDefiniteOn_lyapunovNet {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {αbar : ℝ} (hα : 0 < αbar) :
    IsPositiveDefiniteOn Ω (lyapunovNet φ αbar) :=
  ⟨fun x _ ↦ lyapunovNet_nonneg φ hα.le x,
    fun x _ ↦ lyapunovNet_eq_zero_iff φ hα x⟩

/-- When `φ` is differentiable at `x ≠ 0` and `φ 0 < φ x`, `lyapunovNet φ αbar` has Fréchet
derivative `fderiv ℝ φ x + αbar • fderiv ℝ norm x` at `x`. -/
theorem hasFDerivAt_lyapunovNet_of_gt {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ≠ 0) (hgt : φ 0 < φ x) :
    HasFDerivAt (lyapunovNet φ αbar)
      (fderiv ℝ φ x + αbar • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x) x := by
  have hev : ∀ᶠ y in nhds x, φ 0 < φ y :=
    hφ.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)
  have heq : (fun y ↦ (φ y - φ 0) + αbar * ‖y‖) =ᶠ[nhds x] lyapunovNet φ αbar := by
    filter_upwards [hev] with y hy
    simp [abs_of_pos (sub_pos.mpr hy)]
  have h1 : HasFDerivAt (fun y ↦ φ y - φ 0) (fderiv ℝ φ x) x :=
    hφ.hasFDerivAt.sub_const (φ 0)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ αbar * ‖y‖)
      (αbar • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x) x :=
    ((differentiableAt_id.norm ℝ hx).hasFDerivAt.const_smul αbar)
  exact (h1.add h2).congr_of_eventuallyEq heq.symm

/-- Fréchet derivative of `lyapunovNet φ αbar` at `x ≠ 0` when `φ` is differentiable at `x` and
`φ 0 < φ x`. -/
theorem fderiv_lyapunovNet_of_gt {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ≠ 0) (hgt : φ 0 < φ x) :
    fderiv ℝ (lyapunovNet φ αbar) x =
      fderiv ℝ φ x + αbar • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
  (hasFDerivAt_lyapunovNet_of_gt hφ hx hgt).fderiv

/-- Orbital derivative of `lyapunovNet φ αbar` along `f` at `x ≠ 0` when `φ` is differentiable at
`x` and `φ 0 < φ x`. -/
theorem orbitalDeriv_lyapunovNet_of_gt {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ≠ 0) (hgt : φ 0 < φ x) :
    orbitalDeriv (lyapunovNet φ αbar) f x =
      orbitalDeriv φ f x +
        αbar * orbitalDeriv (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) f x := by
  simp [fderiv_lyapunovNet_of_gt hφ hx hgt]

/-- When `φ` is differentiable at `x ≠ 0` and `φ x < φ 0`, `lyapunovNet φ αbar` has Fréchet
derivative `-fderiv ℝ φ x + αbar • fderiv ℝ norm x` at `x`. -/
theorem hasFDerivAt_lyapunovNet_of_lt {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ≠ 0) (hlt : φ x < φ 0) :
    HasFDerivAt (lyapunovNet φ αbar)
      (-fderiv ℝ φ x + αbar • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x) x := by
  have hev : ∀ᶠ y in nhds x, φ y < φ 0 :=
    hφ.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)
  have heq : (fun y ↦ (φ 0 - φ y) + αbar * ‖y‖) =ᶠ[nhds x] lyapunovNet φ αbar := by
    filter_upwards [hev] with y hy
    simp [abs_of_neg (sub_neg.mpr hy)]
  have h1 : HasFDerivAt (fun y ↦ φ 0 - φ y) (-fderiv ℝ φ x) x :=
    hφ.hasFDerivAt.const_sub (φ 0)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ αbar * ‖y‖)
      (αbar • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x) x :=
    ((differentiableAt_id.norm ℝ hx).hasFDerivAt.const_smul αbar)
  exact (h1.add h2).congr_of_eventuallyEq heq.symm

/-- Fréchet derivative of `lyapunovNet φ αbar` at `x ≠ 0` when `φ` is differentiable at `x` and
`φ x < φ 0`. -/
theorem fderiv_lyapunovNet_of_lt {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ≠ 0) (hlt : φ x < φ 0) :
    fderiv ℝ (lyapunovNet φ αbar) x =
      -fderiv ℝ φ x + αbar • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
  (hasFDerivAt_lyapunovNet_of_lt hφ hx hlt).fderiv

/-- Orbital derivative of `lyapunovNet φ αbar` along `f` at `x ≠ 0` when `φ` is differentiable at
`x` and `φ x < φ 0`. -/
theorem orbitalDeriv_lyapunovNet_of_lt {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ≠ 0) (hlt : φ x < φ 0) :
    orbitalDeriv (lyapunovNet φ αbar) f x =
      -orbitalDeriv φ f x +
        αbar * orbitalDeriv (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) f x := by
  simp [fderiv_lyapunovNet_of_lt hφ hx hlt]

/-- Construct an `AffineLayer m n` from a flat parameter vector `θ : Fin (n * (m + 1)) → ℝ`,
encoding row `i`'s weights in the first `m` entries and bias in entry `Fin.last m` via
`finProdFinEquiv : Fin n × Fin (m + 1) ≃ Fin (n * (m + 1))`. -/
@[expose] def affineLayerOfParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) : AffineLayer m n where
  weight i j := θ (finProdFinEquiv (i, j.castSucc))
  bias i := θ (finProdFinEquiv (i, Fin.last m))

lemma affineLayerOfParams_def {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) :
    affineLayerOfParams θ =
      ⟨fun i j ↦ θ (finProdFinEquiv (i, j.castSucc)),
        fun i ↦ θ (finProdFinEquiv (i, Fin.last m))⟩ := by rfl

@[simp, grind =]
lemma weight_affineLayerOfParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) (i : Fin n) (j : Fin m) :
    (affineLayerOfParams θ).weight i j = θ (finProdFinEquiv (i, j.castSucc)) := by rfl

@[simp, grind =]
lemma bias_affineLayerOfParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) (i : Fin n) :
    (affineLayerOfParams θ).bias i = θ (finProdFinEquiv (i, Fin.last m)) := by rfl

@[grind =]
lemma eval_affineLayerOfParams_apply {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ)
    (x : Fin m → ℝ) (i : Fin n) :
    (affineLayerOfParams θ).eval x i =
      (∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j) +
        θ (finProdFinEquiv (i, Fin.last m)) := by rfl

/-- Populate an `ANNChain m n` of the same layer-width shape as a template chain `c₀` from a flat
parameter vector `θ : Fin c₀.paramCount → ℝ`. -/
@[expose] def annChainOfParams :
    {m n : ℕ} → (c₀ : ANNChain m n) → (Fin c₀.paramCount → ℝ) → ANNChain m n
  | _, _, ANNChain.single _, θ => ANNChain.single (affineLayerOfParams θ)
  | m, _, @ANNChain.cons _ k _ _ tail₀, θ =>
      ANNChain.cons (affineLayerOfParams fun p ↦ θ (Fin.castAdd tail₀.paramCount p))
        (annChainOfParams tail₀ fun q ↦ θ (Fin.natAdd (k * (m + 1)) q))

@[simp, grind =]
lemma annChainOfParams_single {m n : ℕ} (L₀ : AffineLayer m n) (θ : Fin (n * (m + 1)) → ℝ) :
    annChainOfParams (ANNChain.single L₀) θ = ANNChain.single (affineLayerOfParams θ) := by rfl

@[simp, grind =]
lemma annChainOfParams_cons {m k n : ℕ} (head₀ : AffineLayer m k) (tail₀ : ANNChain k n)
    (θ : Fin (k * (m + 1) + tail₀.paramCount) → ℝ) :
    annChainOfParams (ANNChain.cons head₀ tail₀) θ =
      ANNChain.cons (affineLayerOfParams fun p ↦ θ (Fin.castAdd tail₀.paramCount p))
        (annChainOfParams tail₀ fun q ↦ θ (Fin.natAdd (k * (m + 1)) q)) := by rfl

@[simp, grind =]
lemma paramCount_annChainOfParams {m n : ℕ} (c₀ : ANNChain m n) (θ : Fin c₀.paramCount → ℝ) :
    (annChainOfParams c₀ θ).paramCount = c₀.paramCount := by
  induction c₀ with
  | single _ => rfl
  | cons head₀ tail₀ ih =>
    change _ + (annChainOfParams tail₀ _).paramCount = _ + tail₀.paramCount
    rw [ih]; rfl

/-- Scalar realization `φ_θ : EuclideanSpace ℝ (Fin d) → ℝ` of a template neural network chain
`c₀ : ANNChain d 1` with activation `σ : ℝ → ℝ` and trainable parameter vector
`θ : Fin c₀.paramCount → ℝ` (Section III-A, line 249). -/
def annScalarRealize {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ)
    (θ : Fin c₀.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (annChainOfParams c₀ θ).realize σ x.ofLp 0

lemma annScalarRealize_def {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ)
    (θ : Fin c₀.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annScalarRealize c₀ σ θ x = (annChainOfParams c₀ θ).realize σ x.ofLp 0 := by rfl

@[simp, grind =]
lemma annScalarRealize_apply {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ)
    (θ : Fin c₀.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annScalarRealize c₀ σ θ x = (annChainOfParams c₀ θ).realize σ x.ofLp 0 := by rfl

/-- **Parameterized Feedforward Lyapunov-Net (Section III-A, Equation (2), lines 249–261)**:
`V_θ(x) = |φ_θ(x) - φ_θ(0)| + αbar * ‖x‖` where `φ_θ = annScalarRealize c₀ σ θ` is a deep neural
network of architecture `c₀ : ANNChain d 1`, activation `σ : ℝ → ℝ`, and parameter vector
`θ : Fin c₀.paramCount → ℝ`. -/
noncomputable def annLyapunovNet {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ) (αbar : ℝ)
    (θ : Fin c₀.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lyapunovNet (annScalarRealize c₀ σ θ) αbar x

lemma annLyapunovNet_def {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ) (αbar : ℝ)
    (θ : Fin c₀.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annLyapunovNet c₀ σ αbar θ x = lyapunovNet (annScalarRealize c₀ σ θ) αbar x := by rfl

@[simp, grind =]
lemma annLyapunovNet_apply {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ) (αbar : ℝ)
    (θ : Fin c₀.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annLyapunovNet c₀ σ αbar θ x =
      |annScalarRealize c₀ σ θ x - annScalarRealize c₀ σ θ 0| + αbar * ‖x‖ := by rfl

@[grind =]
lemma annLyapunovNet_zero {d : ℕ} (c₀ : ANNChain d 1) (σ : ℝ → ℝ) (αbar : ℝ)
    (θ : Fin c₀.paramCount → ℝ) :
    annLyapunovNet c₀ σ αbar θ 0 = 0 :=
  lyapunovNet_zero _ _

/-- **Universal Positive Definiteness of `annLyapunovNet` (Section III-A, lines 260–261)**:
for *any* network architecture `c₀ : ANNChain d 1`, activation function `σ : ℝ → ℝ`, parameter
vector `θ : Fin c₀.paramCount → ℝ`, domain `Ω`, and `0 < αbar`, `annLyapunovNet c₀ σ αbar θ` is
positive definite on `Ω`. -/
theorem isPositiveDefiniteOn_annLyapunovNet {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c₀ : ANNChain d 1) (σ : ℝ → ℝ)
    {αbar : ℝ} (hα : 0 < αbar) (θ : Fin c₀.paramCount → ℝ) :
    IsPositiveDefiniteOn Ω (annLyapunovNet c₀ σ αbar θ) :=
  isPositiveDefiniteOn_lyapunovNet Ω (annScalarRealize c₀ σ θ) hα

/-! #### Remarks 1–4 on the Lyapunov-Net Architecture -/

/-- **Generalized Lyapunov-Net Architecture (Remarks 1 & 2, Section III-A, lines 265–270)**:
`V(x) = ψ(φ(x) - φ(0)) + r(x)` for a vector-valued network
`φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)`, a nonnegative penalty function
`ψ : EuclideanSpace ℝ (Fin m) → ℝ` with `ψ(0) = 0`, and a positive definite lower-bound function
`r : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def genLyapunovNet {d m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ψ (φ x - φ 0) + r x

lemma genLyapunovNet_def {d m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    genLyapunovNet ψ r φ x = ψ (φ x - φ 0) + r x := by rfl

@[simp, grind =]
lemma genLyapunovNet_apply {d m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    genLyapunovNet ψ r φ x = ψ (φ x - φ 0) + r x := by rfl

/-- Any generalized Lyapunov-Net `ψ(φ(x) - φ(0)) + r(x)` with `ψ ≥ 0`, `ψ(0) = 0`, and positive
definite `r` is positive definite on `Ω` (Remarks 1 & 2, lines 265–270). -/
theorem isPositiveDefiniteOn_genLyapunovNet {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {r : EuclideanSpace ℝ (Fin d) → ℝ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_zero : ψ 0 = 0)
    (hr : IsPositiveDefiniteOn Ω r) :
    IsPositiveDefiniteOn Ω (genLyapunovNet ψ r φ) := by
  refine ⟨fun x hx ↦ add_nonneg (hψ_nonneg _) (hr.nonneg hx), fun x hx ↦ ?_⟩
  rw [genLyapunovNet_def]
  constructor
  · intro hsum
    have hr0 : r x = 0 := by linarith [hψ_nonneg (φ x - φ 0), hr.nonneg hx]
    exact (hr.eq_zero_iff hx).mp hr0
  · rintro rfl
    have hr0 : r 0 = 0 := (hr.eq_zero_iff hx).mpr rfl
    simp [hψ_zero, hr0]

/-- Quadratic positive-definite lower-bound function `r(x) = αbar * ‖x‖ ^ 2`
(Remark 1, Section III-A, line 265). -/
noncomputable def quadLowerBound {d : ℕ} (αbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  αbar * ‖x‖ ^ 2

lemma quadLowerBound_def {d : ℕ} (αbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadLowerBound αbar x = αbar * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
lemma quadLowerBound_apply {d : ℕ} (αbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadLowerBound αbar x = αbar * ‖x‖ ^ 2 := by rfl

@[grind =]
lemma quadLowerBound_zero {d : ℕ} (αbar : ℝ) :
    quadLowerBound αbar (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp

theorem isPositiveDefiniteOn_quadLowerBound {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {αbar : ℝ} (hα : 0 < αbar) :
    IsPositiveDefiniteOn Ω (quadLowerBound αbar) := by
  refine ⟨fun x _ ↦ mul_nonneg hα.le (sq_nonneg ‖x‖), fun x _ ↦ ?_⟩
  simp [hα.ne']

/-- Logarithmic positive-definite lower-bound function `r(x) = αbar * log (1 + ‖x‖ ^ 2)`
(Remark 1, Section III-A, line 265). -/
noncomputable def logLowerBound {d : ℕ} (αbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  αbar * Real.log (1 + ‖x‖ ^ 2)

lemma logLowerBound_def {d : ℕ} (αbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logLowerBound αbar x = αbar * Real.log (1 + ‖x‖ ^ 2) := by rfl

@[simp, grind =]
lemma logLowerBound_apply {d : ℕ} (αbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logLowerBound αbar x = αbar * Real.log (1 + ‖x‖ ^ 2) := by rfl

@[grind =]
lemma logLowerBound_zero {d : ℕ} (αbar : ℝ) :
    logLowerBound αbar (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp

theorem isPositiveDefiniteOn_logLowerBound {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {αbar : ℝ} (hα : 0 < αbar) :
    IsPositiveDefiniteOn Ω (logLowerBound αbar) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · refine mul_nonneg hα.le (Real.log_nonneg ?_)
    linarith [sq_nonneg ‖x‖]
  · rw [logLowerBound_def, mul_eq_zero, or_iff_right hα.ne']
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have hne_neg_one : 1 + ‖x‖ ^ 2 ≠ -1 := by linarith [sq_nonneg ‖x‖]
    rw [Real.log_eq_zero, or_iff_right hpos.ne', or_iff_left hne_neg_one]
    simp

/-- **Lipschitz Continuity of Lyapunov-Net (Remark 2, Section III-A, line 270)**:
if `φ` is `K`-Lipschitz on `EuclideanSpace ℝ (Fin d)` and `0 ≤ αbar`, then `lyapunovNet φ αbar` is
`(K + Real.toNNReal αbar)`-Lipschitz. -/
theorem lipschitzWith_lyapunovNet {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : NNReal} {αbar : ℝ} (hφ : LipschitzWith K φ) (hα : 0 ≤ αbar) :
    LipschitzWith (K + Real.toNNReal αbar) (lyapunovNet φ αbar) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, lyapunovNet_def, lyapunovNet_def,
    show (|φ x - φ 0| + αbar * ‖x‖) - (|φ y - φ 0| + αbar * ‖y‖) =
      (|φ x - φ 0| - |φ y - φ 0|) + (αbar * (‖x‖ - ‖y‖)) by ring]
  have h1 : |(|φ x - φ 0| - |φ y - φ 0|)| ≤ (K : ℝ) * dist x y := by
    calc |(|φ x - φ 0| - |φ y - φ 0|)|
        ≤ |(φ x - φ 0) - (φ y - φ 0)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = dist (φ x) (φ y) := by rw [Real.dist_eq]; ring_nf
      _ ≤ (K : ℝ) * dist x y := hφ.dist_le_mul x y
  have h2 : |αbar * (‖x‖ - ‖y‖)| ≤ αbar * dist x y := by
    rw [abs_mul, abs_of_nonneg hα, dist_eq_norm_sub]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hα
  calc |(|φ x - φ 0| - |φ y - φ 0|) + αbar * (‖x‖ - ‖y‖)|
      ≤ |(|φ x - φ 0| - |φ y - φ 0|)| + |αbar * (‖x‖ - ‖y‖)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y + αbar * dist x y := add_le_add h1 h2
    _ = ↑(K + Real.toNNReal αbar) * dist x y := by
        rw [NNReal.coe_add, Real.coe_toNNReal αbar hα, add_mul]

/-- **Domain-Restricted Lipschitz Continuity of Lyapunov-Net (Remark 2, Section III-A, line 270)**:
if `φ` is `K`-Lipschitz on `Ω` and `0 ≤ αbar`, then `lyapunovNet φ αbar` is
`(K + Real.toNNReal αbar)`-Lipschitz on `Ω`. -/
theorem lipschitzOnWith_lyapunovNet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : NNReal} {αbar : ℝ} (hφ : LipschitzOnWith K φ Ω) (hα : 0 ≤ αbar) :
    LipschitzOnWith (K + Real.toNNReal αbar) (lyapunovNet φ αbar) Ω := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hφ ⊢
  intro x hx y hy
  rw [Real.dist_eq, lyapunovNet_def, lyapunovNet_def,
    show (|φ x - φ 0| + αbar * ‖x‖) - (|φ y - φ 0| + αbar * ‖y‖) =
      (|φ x - φ 0| - |φ y - φ 0|) + (αbar * (‖x‖ - ‖y‖)) by ring]
  have h1 : |(|φ x - φ 0| - |φ y - φ 0|)| ≤ (K : ℝ) * dist x y := by
    calc |(|φ x - φ 0| - |φ y - φ 0|)|
        ≤ |(φ x - φ 0) - (φ y - φ 0)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = dist (φ x) (φ y) := by rw [Real.dist_eq]; ring_nf
      _ ≤ (K : ℝ) * dist x y := hφ x hx y hy
  have h2 : |αbar * (‖x‖ - ‖y‖)| ≤ αbar * dist x y := by
    rw [abs_mul, abs_of_nonneg hα, dist_eq_norm_sub]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hα
  calc |(|φ x - φ 0| - |φ y - φ 0|) + αbar * (‖x‖ - ‖y‖)|
      ≤ |(|φ x - φ 0| - |φ y - φ 0|)| + |αbar * (‖x‖ - ‖y‖)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y + αbar * dist x y := add_le_add h1 h2
    _ = ↑(K + Real.toNNReal αbar) * dist x y := by
        rw [NNReal.coe_add, Real.coe_toNNReal αbar hα, add_mul]

/-- **Shifted Lyapunov-Net Around Equilibrium `xstar` (Remark 4, Section III-A, line 275)**:
`V(x) = |φ(x) - φ(xstar)| + αbar * ‖x - xstar‖`. -/
noncomputable def lyapunovNetAt {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (xstar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |φ x - φ xstar| + αbar * ‖x - xstar‖

lemma lyapunovNetAt_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (xstar x : EuclideanSpace ℝ (Fin d)) :
    lyapunovNetAt φ αbar xstar x = |φ x - φ xstar| + αbar * ‖x - xstar‖ := by rfl

@[simp, grind =]
lemma lyapunovNetAt_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (xstar x : EuclideanSpace ℝ (Fin d)) :
    lyapunovNetAt φ αbar xstar x = |φ x - φ xstar| + αbar * ‖x - xstar‖ := by rfl

@[grind =]
lemma lyapunovNetAt_self {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (xstar : EuclideanSpace ℝ (Fin d)) :
    lyapunovNetAt φ αbar xstar xstar = 0 := by
  simp

@[grind =]
lemma lyapunovNetAt_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (αbar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovNetAt φ αbar 0 x = lyapunovNet φ αbar x := by
  simp

/-- Positive definiteness of `lyapunovNetAt φ αbar xstar` around `xstar` for any `0 < αbar`
(Remark 4, Section III-A, line 275). -/
theorem isPositiveDefiniteAtOn_lyapunovNetAt {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xstar : EuclideanSpace ℝ (Fin d)) {αbar : ℝ} (hα : 0 < αbar) :
    IsPositiveDefiniteAtOn Ω xstar (lyapunovNetAt φ αbar xstar) := by
  refine ⟨fun x _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg hα.le (norm_nonneg _)), fun x _ ↦ ?_⟩
  rw [lyapunovNetAt_def]
  constructor
  · intro h
    have hnorm : ‖x - xstar‖ = 0 := by
      have h1 : 0 ≤ |φ x - φ xstar| := abs_nonneg _
      have h2 : 0 ≤ αbar * ‖x - xstar‖ := mul_nonneg hα.le (norm_nonneg _)
      have hmul : αbar * ‖x - xstar‖ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hα.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    simp

end LyapunovNetArch

end Papers.arxiv_2109_13359
