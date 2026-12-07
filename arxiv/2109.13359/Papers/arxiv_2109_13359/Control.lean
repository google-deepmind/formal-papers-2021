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

public import PaperLib.Optimization.Control.ControlLyapunov.Basic
public import Papers.arxiv_2109_13359.Architecture
public import Papers.arxiv_2109_13359.Risk

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Control-Lyapunov Framework, Inverted Pendulum Control, and Sublevel ROA

This module formalizes Section III-D and Section IV-D of Gaby, Zhang, and Ye,
*"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation"*
(`arXiv:2109.13359v2`).

We formalize:
1. **Control-Lyapunov function (CLF) framework**: closed-loop vector fields `closedLoopField f u`,
   parameterized vector-valued neural controllers `annVecRealize`, componentwise box-constrained
   output transformations `boundedTanhControl β u` mapping into `(-β, β)^n ⊆ [-β, β]^n`, the
   control-Lyapunov pair predicate `IsControlLyapunovPairOn`, and the population and empirical
   control-Lyapunov risk functionals `clfLyapunovRisk` and `empiricalClfLyapunovRisk` together
   with their zero-risk characterizations.
2. **Inverted pendulum control and Region of Attraction (ROA) sublevel sets**: the controlled
   inverted pendulum dynamics `invertedPendulumField` (and `benchmarkInvertedPendulumField`),
   single-layer linear state-feedback control policies `linearControlPolicy A` realized as
   zero-bias single-layer neural controllers `annVecRealize`, closed-loop origin equilibrium, and
   forward invariance of Lyapunov sublevel sets `sublevelROA V c`.

## Source correspondence

From `lyapunov_net.tex`:
- Section III-D (``, Equation (7), ``,
  lines 515–539): `closedLoopField`, `annVecRealize`, `boundedTanhControl`,
  `abs_boundedTanhControl_apply_lt`, `boundedTanhControl_apply_mem_Icc`, `IsControlLyapunovPairOn`,
  `clfLyapunovRisk`, `clfLyapunovRisk_nonneg`, `clfLyapunovRisk_eq_zero_of_orbitalDeriv_le`,
  `orbitalDeriv_le_of_clfLyapunovRisk_eq_zero`,
  `isControlLyapunovPairOn_lyapunovNet_of_clfLyapunovRisk_eq_zero`, `empiricalClfLyapunovRisk`,
  `empiricalClfLyapunovRisk_nonneg`, `empiricalClfLyapunovRisk_eq_zero_iff`.
- Section IV-D (``, lines 706–737): `invertedPendulumField`,
  `invertedPendulumField_zero`, `benchmarkInvertedPendulumField`, `linearControlPolicy`,
  `linearControlParams`, `ofParams_linearControlParams`,
  `annVecRealize_single_linearControlParams`, `closedLoopField_invertedPendulum_linear_zero`,
  `sublevelROA`, `zero_mem_sublevelROA_of_isPositiveDefiniteOn`, `sublevelROA_mono`,
  `trajectory_mem_sublevelROA_of_orbitalDeriv_nonpos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork

/-! ### 1. Control-Lyapunov Function (CLF) Framework -/

section ControlLyapunov

/-- The closed-loop vector field `x ↦ f x (u x)` obtained by substituting a state-feedback
control policy `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` into a controlled
dynamical system
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)`. -/
def closedLoopField {d n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  f x (u x)

lemma closedLoopField_def {d n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    closedLoopField f u x = f x (u x) := by rfl

@[simp, grind =]
lemma closedLoopField_apply {d n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    closedLoopField f u x = f x (u x) := by rfl

/-- If the controlled system has an equilibrium at `(0, 0)` and the control policy vanishes at
`0`, then the closed-loop vector field vanishes at `0`. -/
theorem closedLoopField_zero_of_eq_zero {d n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : u 0 = 0) (hf : f 0 0 = 0) :
    closedLoopField f u 0 = 0 := by
  simp [hu, hf]

/-- Vector-valued Euclidean realization
`u_η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` of a template neural network chain
`c_u : ANNChain d n` with activation `σ : ℝ → ℝ` and parameter vector
`η : Fin c_u.paramCount → ℝ`. -/
noncomputable def annVecRealize {d n : ℕ} (c_u : ANNChain d n) (σ : ℝ → ℝ)
    (η : Fin c_u.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((annChainOfParams c_u η).realize σ x.ofLp)

lemma annVecRealize_def {d n : ℕ} (c_u : ANNChain d n) (σ : ℝ → ℝ)
    (η : Fin c_u.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annVecRealize c_u σ η x =
      WithLp.toLp 2 ((annChainOfParams c_u η).realize σ x.ofLp) := by rfl

@[simp, grind =]
lemma annVecRealize_apply {d n : ℕ} (c_u : ANNChain d n) (σ : ℝ → ℝ)
    (η : Fin c_u.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    annVecRealize c_u σ η x i = (annChainOfParams c_u η).realize σ x.ofLp i := by rfl

/-- Componentwise `β * tanh(·)` output-layer transformation restricting a vector-valued control
policy `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` to the box `[-β, β]^n`. -/
noncomputable def boundedTanhControl {d n : ℕ} (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ β * Real.tanh (u x i))

lemma boundedTanhControl_def {d n : ℕ} (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    boundedTanhControl β u x =
      WithLp.toLp 2 (fun i : Fin n ↦ β * Real.tanh (u x i)) := by rfl

@[simp, grind =]
lemma boundedTanhControl_apply {d n : ℕ} (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    boundedTanhControl β u x i = β * Real.tanh (u x i) := by rfl

/-- If an unconstrained control policy vanishes at `x`, then `boundedTanhControl β u` also
vanishes at `x`. -/
@[simp, grind =]
theorem boundedTanhControl_zero_of_eq_zero {d n : ℕ} (β : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : u x = 0) :
    boundedTanhControl β u x = 0 := by
  ext i
  simp [hu]

private lemma abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos z),
    div_lt_one (Real.cosh_pos z)]
  have hsq : Real.cosh z ^ 2 - |Real.sinh z| ^ 2 = 1 := by
    rw [sq_abs]
    exact Real.cosh_sq_sub_sinh_sq z
  nlinarith [Real.cosh_pos z, abs_nonneg (Real.sinh z)]

/-- Each coordinate of `boundedTanhControl β u x` has magnitude strictly less than `β` when
`0 < β`. -/
theorem abs_boundedTanhControl_apply_lt {d n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    |boundedTanhControl β u x i| < β := by
  rw [boundedTanhControl_apply, abs_mul, abs_of_pos hβ]
  exact mul_lt_of_lt_one_right hβ (abs_tanh_lt_one (u x i))

/-- Each coordinate of `boundedTanhControl β u x` lies in the closed interval `[-β, β]` when
`0 ≤ β`. -/
theorem boundedTanhControl_apply_mem_Icc {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    boundedTanhControl β u x i ∈ Set.Icc (-β) β := by
  rw [Set.mem_Icc, ← abs_le, boundedTanhControl_apply, abs_mul, abs_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ (abs_tanh_lt_one (u x i)).le

/-- A pair `(V, u)` consisting of a candidate function `V : EuclideanSpace ℝ (Fin d) → ℝ` and a
state-feedback control policy `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` is a
control-Lyapunov pair on `Ω` for `x' = f(x, u)` if `V` is a Lyapunov function on `Ω` for the
closed-loop system `closedLoopField f u`. -/
def IsControlLyapunovPairOn {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLyapunovFunctionOn Ω (closedLoopField f u) V

lemma isControlLyapunovPairOn_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsControlLyapunovPairOn Ω f V u = IsLyapunovFunctionOn Ω (closedLoopField f u) V := by rfl

@[simp, grind =]
theorem isControlLyapunovPairOn_iff {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    IsControlLyapunovPairOn Ω f V u ↔
      IsPositiveDefiniteOn Ω V ∧
        ∀ x ∈ Ω, x ≠ 0 → orbitalDeriv V (closedLoopField f u) x < 0 := by
  rw [isControlLyapunovPairOn_def, isLyapunovFunctionOn_iff]

/-- The population control-Lyapunov risk functional
`ℓ_CLF(V, u) = (1 / |Ω|) * ∫ x in Ω, (DV(x) · f(x, u(x)) + γ * ‖x‖)_+^2 dx`. -/
noncomputable def clfLyapunovRisk {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  lyapunovRisk Ω (closedLoopField f u) γ V

lemma clfLyapunovRisk_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    clfLyapunovRisk Ω f γ V u = lyapunovRisk Ω (closedLoopField f u) γ V := by rfl

@[simp, grind =]
lemma clfLyapunovRisk_apply {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    clfLyapunovRisk Ω f γ V u =
      (MeasureTheory.volume.real Ω)⁻¹ *
        ∫ x in Ω, (posPart (orbitalDeriv V (closedLoopField f u) x + γ * ‖x‖)) ^ 2 := by
  rw [clfLyapunovRisk_def, lyapunovRisk_def]

/-- The population control-Lyapunov risk functional is always nonnegative. -/
theorem clfLyapunovRisk_nonneg {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ clfLyapunovRisk Ω f γ V u := by
  rw [clfLyapunovRisk_def]
  exact lyapunovRisk_nonneg Ω (closedLoopField f u) γ V

/-- If the closed-loop orbital derivative satisfies `DV(x) · f(x, u(x)) ≤ -γ * ‖x‖` throughout
`Ω`, then `clfLyapunovRisk Ω f γ V u = 0`. -/
theorem clfLyapunovRisk_eq_zero_of_orbitalDeriv_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (h : ∀ x ∈ Ω, orbitalDeriv V (closedLoopField f u) x ≤ -γ * ‖x‖) :
    clfLyapunovRisk Ω f γ V u = 0 := by
  rw [clfLyapunovRisk_def]
  exact lyapunovRisk_eq_zero_of_orbitalDeriv_le h

/-- Zero population control-Lyapunov risk on an open domain `Ω` with `0 < |Ω|` implies pointwise
closed-loop orbital derivative decay `DV(x) · f(x, u(x)) ≤ -γ * ‖x‖` throughout `Ω`. -/
theorem orbitalDeriv_le_of_clfLyapunovRisk_eq_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω)
    (hΩ_vol : 0 < MeasureTheory.volume.real Ω)
    (hcont : ContinuousOn (fun x ↦ orbitalDeriv V (closedLoopField f u) x) Ω)
    (hint : MeasureTheory.IntegrableOn
      (fun x ↦ (posPart (orbitalDeriv V (closedLoopField f u) x + γ * ‖x‖)) ^ 2)
      Ω MeasureTheory.volume)
    (hrisk : clfLyapunovRisk Ω f γ V u = 0) :
    ∀ x ∈ Ω, orbitalDeriv V (closedLoopField f u) x ≤ -γ * ‖x‖ := by
  rw [clfLyapunovRisk_def] at hrisk
  exact orbitalDeriv_le_of_lyapunovRisk_eq_zero hΩ_open hΩ_vol hcont hint hrisk

/-- When `0 < αbar` and `0 < γ`, zero population control-Lyapunov risk on an open domain `Ω`
with `0 < |Ω|` certifies that `(lyapunovNet φ αbar, u)` is an exact control-Lyapunov pair on
`Ω`. -/
theorem isControlLyapunovPairOn_lyapunovNet_of_clfLyapunovRisk_eq_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {αbar γ : ℝ}
    (hα : 0 < αbar) (hγ : 0 < γ)
    (hΩ_open : IsOpen Ω)
    (hΩ_vol : 0 < MeasureTheory.volume.real Ω)
    (hcont : ContinuousOn
      (fun x ↦ orbitalDeriv (lyapunovNet φ αbar) (closedLoopField f u) x) Ω)
    (hint : MeasureTheory.IntegrableOn
      (fun x ↦
        (posPart (orbitalDeriv (lyapunovNet φ αbar) (closedLoopField f u) x + γ * ‖x‖)) ^ 2)
      Ω MeasureTheory.volume)
    (hrisk : clfLyapunovRisk Ω f γ (lyapunovNet φ αbar) u = 0) :
    IsControlLyapunovPairOn Ω f (lyapunovNet φ αbar) u := by
  rw [isControlLyapunovPairOn_def]
  rw [clfLyapunovRisk_def] at hrisk
  exact isLyapunovFunctionOn_lyapunovNet_of_lyapunovRisk_eq_zero
    hα hγ hΩ_open hΩ_vol hcont hint hrisk

/-- The empirical control-Lyapunov risk functional at sampled collocation points
`pts : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalClfLyapunovRisk {d n N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  empiricalLyapunovRisk pts (closedLoopField f u) γ V

lemma empiricalClfLyapunovRisk_def {d n N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    empiricalClfLyapunovRisk pts f γ V u =
      empiricalLyapunovRisk pts (closedLoopField f u) γ V := by rfl

@[simp, grind =]
lemma empiricalClfLyapunovRisk_apply {d n N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    empiricalClfLyapunovRisk pts f γ V u =
      (N : ℝ)⁻¹ *
        ∑ i : Fin N,
          (posPart (orbitalDeriv V (closedLoopField f u) (pts i) + γ * ‖pts i‖)) ^ 2 := by
  rw [empiricalClfLyapunovRisk_def, empiricalLyapunovRisk_def]

/-- The empirical control-Lyapunov risk functional is always nonnegative. -/
theorem empiricalClfLyapunovRisk_nonneg {d n N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ empiricalClfLyapunovRisk pts f γ V u := by
  rw [empiricalClfLyapunovRisk_def]
  exact empiricalLyapunovRisk_nonneg pts (closedLoopField f u) γ V

/-- For `0 < N`, `empiricalClfLyapunovRisk pts f γ V u = 0` if and only if
`DV(pts i) · f(pts i, u(pts i)) ≤ -γ * ‖pts i‖` at every sampled collocation point `pts i`. -/
theorem empiricalClfLyapunovRisk_eq_zero_iff {d n N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    empiricalClfLyapunovRisk pts f γ V u = 0 ↔
      ∀ i : Fin N, orbitalDeriv V (closedLoopField f u) (pts i) ≤ -γ * ‖pts i‖ := by
  rw [empiricalClfLyapunovRisk_def]
  exact empiricalLyapunovRisk_eq_zero_iff hN pts (closedLoopField f u) γ V

end ControlLyapunov

/-! ### 2. Inverted Pendulum Control System and Sublevel Region of Attraction (ROA) -/

section InvertedPendulumAndROA

/-- Controlled vector field for the two-dimensional inverted pendulum with state `x = (θ, θ')`,
control input `u : EuclideanSpace ℝ (Fin 1)`, gravitational acceleration `g`, pendulum length `l`,
mass `m`, and friction coefficient `β`, governed by
`m * l^2 * θ'' = m * g * l * sin θ - β * θ' + u 0`. -/
noncomputable def invertedPendulumField (g l m β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![x 1, (g / l) * Real.sin (x 0) - (β / (m * l ^ 2)) * x 1 + (1 / (m * l ^ 2)) * u 0]

lemma invertedPendulumField_def (g l m β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    invertedPendulumField g l m β x u =
      WithLp.toLp 2
        ![x 1, (g / l) * Real.sin (x 0) - (β / (m * l ^ 2)) * x 1 +
          (1 / (m * l ^ 2)) * u 0] := by rfl

@[simp, grind =]
lemma invertedPendulumField_apply_zero (g l m β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    invertedPendulumField g l m β x u 0 = x 1 := by rfl

@[simp, grind =]
lemma invertedPendulumField_apply_one (g l m β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    invertedPendulumField g l m β x u 1 =
      (g / l) * Real.sin (x 0) - (β / (m * l ^ 2)) * x 1 + (1 / (m * l ^ 2)) * u 0 := by rfl

/-- The upright unactuated equilibrium `(x, u) = (0, 0)` is a stationary point of the inverted
pendulum dynamics. -/
@[simp, grind =]
theorem invertedPendulumField_zero (g l m β : ℝ) :
    invertedPendulumField g l m β 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Experimental specialization of the inverted pendulum dynamics with `g = 9.82`, `l = 0.5`,
`m = 0.15`, and `β = 0.1`. -/
noncomputable def benchmarkInvertedPendulumField :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  invertedPendulumField (982 / 100) (1 / 2) (15 / 100) (1 / 10)

lemma benchmarkInvertedPendulumField_def :
    benchmarkInvertedPendulumField =
      invertedPendulumField (982 / 100) (1 / 2) (15 / 100) (1 / 10) := by rfl

/-- Single-layer linear state-feedback control policy `u(x) = A *ᵥ x` parameterized by a feedback
gain matrix `A : Matrix (Fin n) (Fin d) ℝ`. -/
def linearControlPolicy {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

lemma linearControlPolicy_def {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearControlPolicy A x = WithLp.toLp 2 (A.mulVec x.ofLp) := by rfl

@[simp, grind =]
lemma linearControlPolicy_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    linearControlPolicy A x i = (A.mulVec x.ofLp) i := by rfl

/-- Every linear state-feedback control policy vanishes at the origin `0`. -/
@[simp, grind =]
theorem linearControlPolicy_zero {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    linearControlPolicy A 0 = 0 := by
  ext i
  simp

/-- Parameter vector `η : Fin (n * (d + 1)) → ℝ` encoding a gain matrix
`A : Matrix (Fin n) (Fin d) ℝ` with zero bias in a single-layer network `AffineLayer d n`. -/
def linearControlParams {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    Fin (n * (d + 1)) → ℝ :=
  fun p ↦
    Fin.lastCases (0 : ℝ) (A (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

lemma linearControlParams_def {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    linearControlParams A =
      fun p ↦
        Fin.lastCases (0 : ℝ) (A (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2 := by
  rfl

/-- `affineLayerOfParams (linearControlParams A)` recovers the zero-bias linear layer `⟨A, 0⟩`. -/
@[simp, grind =]
theorem ofParams_linearControlParams {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    affineLayerOfParams (linearControlParams A) = ⟨A, 0⟩ := by
  ext i j
  · rw [weight_affineLayerOfParams, linearControlParams_def]
    change Fin.lastCases (0 : ℝ)
      (A (finProdFinEquiv.symm (finProdFinEquiv (i, j.castSucc))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, j.castSucc))).2 = A i j
    rw [Equiv.symm_apply_apply]
    simp
  · rw [bias_affineLayerOfParams, linearControlParams_def]
    change Fin.lastCases (0 : ℝ)
      (A (finProdFinEquiv.symm (finProdFinEquiv (i, Fin.last d))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, Fin.last d))).2 = (0 : ℝ)
    rw [Equiv.symm_apply_apply]
    simp

/-- Every linear feedback control policy `linearControlPolicy A` is realized by a single-layer
neural network `annVecRealize (ANNChain.single L₀) σ (linearControlParams A)` for any template
layer `L₀ : AffineLayer d n` and activation `σ : ℝ → ℝ`. -/
theorem annVecRealize_single_linearControlParams {d n : ℕ}
    (L₀ : AffineLayer d n) (σ : ℝ → ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annVecRealize (ANNChain.single L₀) σ (linearControlParams A) x =
      linearControlPolicy A x := by
  have h1 := annVecRealize_def (ANNChain.single L₀) σ (linearControlParams A) x
  rw [h1, linearControlPolicy_def,
    annChainOfParams_single, ofParams_linearControlParams, ANNChain.realize_single]
  ext i
  simp

/-- Under any linear state-feedback policy `linearControlPolicy A`, the closed-loop inverted
pendulum system has an equilibrium at `0`. -/
@[grind =]
theorem closedLoopField_invertedPendulum_linear_zero (g l m β : ℝ)
    (A : Matrix (Fin 1) (Fin 2) ℝ) :
    closedLoopField (invertedPendulumField g l m β) (linearControlPolicy A) 0 = 0 :=
  closedLoopField_zero_of_eq_zero (linearControlPolicy_zero A) (invertedPendulumField_zero g l m β)

/-- The sublevel-set Region of Attraction (ROA) estimate `{x | V x ≤ c}` of a candidate Lyapunov
function `V : EuclideanSpace ℝ (Fin d) → ℝ` at level `c : ℝ`. -/
abbrev sublevelROA {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  PaperLib.Dynamics.sublevelSet V c

lemma sublevelROA_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    sublevelROA V c = {x | V x ≤ c} := by
  ext x
  exact PaperLib.Dynamics.mem_sublevelSet_iff V c x

@[grind =]
theorem mem_sublevelROA_iff {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sublevelROA V c ↔ V x ≤ c :=
  PaperLib.Dynamics.mem_sublevelSet_iff V c x

/-- If `V` is positive definite on `Ω` with `0 ∈ Ω` and `0 ≤ c`, then the equilibrium `0` belongs
to `sublevelROA V c`. -/
theorem zero_mem_sublevelROA_of_isPositiveDefiniteOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hV : IsPositiveDefiniteOn Ω V) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω)
    (hc : 0 ≤ c) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ sublevelROA V c :=
  PaperLib.Dynamics.zero_mem_sublevelSet (hV.apply_zero h0) hc

/-- Monotonicity of `sublevelROA V c` with respect to the level threshold `c`. -/
theorem sublevelROA_mono {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    sublevelROA V c₁ ⊆ sublevelROA V c₂ := by
  intro x hx
  rw [mem_sublevelROA_iff] at hx ⊢
  exact le_trans hx hc

/-- Forward invariance of `sublevelROA V c` along trajectories of `x' = f(x)`: if a trajectory
`x : ℝ → EuclideanSpace ℝ (Fin d)` on `[0, T]` (`0 ≤ T`) starts in `sublevelROA V c`, `V` is
differentiable along `x(t)`, and `orbitalDeriv V f (x t) ≤ 0` for all `t ∈ [0, T]`, then
`x T ∈ sublevelROA V c`. -/
theorem trajectory_mem_sublevelROA_of_orbitalDeriv_nonpos {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {c T : ℝ} (hT : 0 ≤ T)
    (hx0 : x 0 ∈ sublevelROA V c)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t)
    (hV_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ V (x t))
    (horb : ∀ t ∈ Set.Icc 0 T, orbitalDeriv V f (x t) ≤ 0) :
    x T ∈ sublevelROA V c := by
  rw [mem_sublevelROA_iff] at hx0 ⊢
  let g : ℝ → ℝ := fun t ↦ V (x t)
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (orbitalDeriv V f (x t)) t := by
    intro t ht
    rw [orbitalDeriv_def]
    exact (hV_diff t ht).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_antitone : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ horb t (interior_subset ht))
  exact (hg_antitone ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT).trans hx0

end InvertedPendulumAndROA

end Papers.arxiv_2109_13359
