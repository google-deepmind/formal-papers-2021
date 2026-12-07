module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell,
   Sebastian Walcher, "On the anti-quasi-steady-state conditions of enzyme kinetics",
   arXiv:2112.04098 (v3), https://arxiv.org/abs/2112.04098, DOI:
   https://doi.org/10.1016/j.mbs.2022.108870. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04098.LocalAttractivity
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Tangency Condition and Timescale Distortion for Michaelis--Menten QSSA

Formalizes Section 4 of Eilertsen, Schnell, and Walcher (`arXiv:2112.04098v3`):

1. Slow eigenvector slope `α` of `mmJacobianZero` at `(0, 0)` and the identity
   `λ₁ = -k₁ e₀ + k_{-1} α`.
2. Tangency violation parameter `μ = |k_{-1}(g'(0) - α) / λ₁| = |1 - h'(0) / λ₁|` and the
   timescale distortion factor `exp(μ)` over the slow characteristic time `|λ₁|⁻¹`.
3. Specialization to the standard and total QSSA (`h'(0) = -k₂ e₀ / K_M = -k₂ ε_RS`), the
   auxiliary function `q(x)` with `q(k₁ e₀) = λ₁ - h'(0)`, its exact derivatives `q'(x)` and
   `q''(x) > 0`, strict convexity `StrictConvexOn ℝ (Ici 0) q`, and strict timescale
   underestimation `|h'(0)| > |λ₁|` (`μ > 0`).
4. Elementary parameter bounds `max((e₀ - K_M) / (2 K_M), 0) ≤ μ ≤ ε_RS`.
5. Calder--Siegel `σ`-isocline `σ(s) = α e₀ s / (e₀ + α s)`, exact tangency `μ = 0`, and
   its reduced substrate differential equation.

## Main declarations

- `Papers.arxiv_2112_04098.slowEigenvectorSlope`: slow eigenvector slope `α > 0`.
- `Papers.arxiv_2112_04098.tangencyViolation`: tangency violation `μ`.
- `Papers.arxiv_2112_04098.sqssLinearSlope`: sQSSA/tQSSA linear slope `-k₂ e₀ / K_M`.
- `Papers.arxiv_2112_04098.tangencyAuxQ`, `Papers.arxiv_2112_04098.tangencyAuxQDeriv`,
  `Papers.arxiv_2112_04098.tangencyAuxQDeriv2`: auxiliary convexity function `q(x)` and its
  first two derivatives.
- `Papers.arxiv_2112_04098.strictConvexOn_tangencyAuxQ`: strict convexity of `q` on `[0, ∞)`.
- `Papers.arxiv_2112_04098.sqssTangencyViolation_pos`: strict underestimation `μ > 0` for sQSSA.
- `Papers.arxiv_2112_04098.sqssTangencyViolation_bounds`: bounds
  `max((e₀ - K_M) / (2 K_M), 0) ≤ μ ≤ ε_RS`.
- `Papers.arxiv_2112_04098.calderSiegelSigma`,
  `Papers.arxiv_2112_04098.calderSiegelReducedDrift`: Calder--Siegel `σ`-isocline with `μ = 0`.

## Source correspondence

* `main.tex`: Section 4, and Appendix equations for `q'(x)` and `q''(x)`.

## Formalization Notes

In `main.tex`, equation `(27)` writes
`\dot{s} -\frac{e_0 s}{e_0 + \alpha s}(k_1 e_0 + k_{-1} \alpha)` instead of
`\dot{s} = -\frac{e_0 s}{e_0 + \alpha s}(k_1 e_0 - k_{-1} \alpha)`
(`= \frac{\lambda_1 e_0 s}{e_0 + \alpha s}`).
Here `calderSiegelReducedDrift` formalizes the exact substitution from `(2)`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04098

noncomputable section

open Real Set

/-- Slow eigenvector slope
`α = (-k_{-1} - k₂ + k₁ e₀ + √((k_{-1} + k₂ + k₁ e₀)² - 4 k₁ k₂ e₀)) / (2 k_{-1})`. -/
def slowEigenvectorSlope (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (-(km₁ + k₂) + k₁ * e₀ + Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)) / (2 * km₁)

theorem slowEigenvectorSlope_def (k₁ km₁ k₂ e₀ : ℝ) :
    slowEigenvectorSlope k₁ km₁ k₂ e₀ =
      (-(km₁ + k₂) + k₁ * e₀ + Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)) / (2 * km₁) :=
  rfl

/-- Identity `λ₁ = -k₁ e₀ + k_{-1} α` relating the slow eigenvalue to `α`. -/
theorem mmSlowEigenvalue_eq_slope {k₁ km₁ k₂ e₀ : ℝ} (hkm₁ : km₁ ≠ 0) :
    mmSlowEigenvalue k₁ km₁ k₂ e₀ = -k₁ * e₀ + km₁ * slowEigenvectorSlope k₁ km₁ k₂ e₀ := by
  rw [mmSlowEigenvalue_def, slowEigenvectorSlope_def]
  field_simp [hkm₁]
  ring

/-- `(1, α)` is an eigenvector of `mmJacobianZero` with eigenvalue `λ₁`. -/
theorem mmJacobianZero_mulVec_slowEigenvector {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hkm₁_ne : km₁ ≠ 0) :
    (mmJacobianZero k₁ km₁ k₂ e₀).mulVec ![1, slowEigenvectorSlope k₁ km₁ k₂ e₀] =
      mmSlowEigenvalue k₁ km₁ k₂ e₀ • ![1, slowEigenvectorSlope k₁ km₁ k₂ e₀] := by
  have hD : 0 ≤ mmCharDiscriminant k₁ km₁ k₂ e₀ :=
    mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
  set r := Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)
  have hr2 : r ^ 2 = (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ := by
    dsimp [r]; rw [Real.sq_sqrt hD, mmCharDiscriminant_def]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, mmJacobianZero_zero_zero, mmJacobianZero_zero_one, Pi.smul_apply,
      smul_eq_mul, mul_one]
    rw [mmSlowEigenvalue_eq_slope hkm₁_ne]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, mmJacobianZero_one_zero, mmJacobianZero_one_one, Pi.smul_apply,
      smul_eq_mul, mul_one]
    rw [mmSlowEigenvalue_def, slowEigenvectorSlope_def]
    change k₁ * e₀ + -(km₁ + k₂) * ((-(km₁ + k₂) + k₁ * e₀ + r) / (2 * km₁)) =
      (-(km₁ + k₂ + k₁ * e₀) + r) / 2 * ((-(km₁ + k₂) + k₁ * e₀ + r) / (2 * km₁))
    field_simp [hkm₁_ne]
    nlinarith [hr2]

/-- Strict positivity `α > 0` of the slow eigenvector slope for `k₁, k_{-1}, e₀ > 0`. -/
theorem slowEigenvectorSlope_pos {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (_hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    0 < slowEigenvectorSlope k₁ km₁ k₂ e₀ := by
  have hdiff : (k₁ * e₀ - (km₁ + k₂)) ^ 2 < mmCharDiscriminant k₁ km₁ k₂ e₀ := by
    rw [mmCharDiscriminant_def]
    have hpos : 0 < 4 * km₁ * k₁ * e₀ := by positivity
    linarith
  have hlt : |k₁ * e₀ - (km₁ + k₂)| < Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
  have hneg : -(k₁ * e₀ - (km₁ + k₂)) ≤ |k₁ * e₀ - (km₁ + k₂)| := neg_le_abs _
  rw [slowEigenvectorSlope_def]
  exact div_pos (by linarith) (by positivity)

/-- Linear slope `h'(0) = -k₁ e₀ + k_{-1} g'(0)` of the reduced substrate equation on `c = g(s)`. -/
def qssLinearSlope (k₁ km₁ e₀ gPrimeZero : ℝ) : ℝ :=
  -k₁ * e₀ + km₁ * gPrimeZero

theorem qssLinearSlope_def (k₁ km₁ e₀ gPrimeZero : ℝ) :
    qssLinearSlope k₁ km₁ e₀ gPrimeZero = -k₁ * e₀ + km₁ * gPrimeZero :=
  rfl

/-- Local tangency violation `μ = |k_{-1} (g'(0) - α) / λ₁|`. -/
def tangencyViolation (k₁ km₁ k₂ e₀ gPrimeZero : ℝ) : ℝ :=
  |km₁ * (gPrimeZero - slowEigenvectorSlope k₁ km₁ k₂ e₀) / mmSlowEigenvalue k₁ km₁ k₂ e₀|

theorem tangencyViolation_def (k₁ km₁ k₂ e₀ gPrimeZero : ℝ) :
    tangencyViolation k₁ km₁ k₂ e₀ gPrimeZero =
      |km₁ * (gPrimeZero - slowEigenvectorSlope k₁ km₁ k₂ e₀) / mmSlowEigenvalue k₁ km₁ k₂ e₀| :=
  rfl

/-- Equivalent expressions `μ = |h'(0) - λ₁| / |λ₁| = |1 - h'(0) / λ₁|`. -/
theorem tangencyViolation_eq_abs_one_sub {k₁ km₁ k₂ e₀ gPrimeZero : ℝ}
    (hkm₁ : km₁ ≠ 0) (hlam₁ : mmSlowEigenvalue k₁ km₁ k₂ e₀ ≠ 0) :
    tangencyViolation k₁ km₁ k₂ e₀ gPrimeZero =
      |qssLinearSlope k₁ km₁ e₀ gPrimeZero - mmSlowEigenvalue k₁ km₁ k₂ e₀| /
        |mmSlowEigenvalue k₁ km₁ k₂ e₀| ∧
    tangencyViolation k₁ km₁ k₂ e₀ gPrimeZero =
      |1 - qssLinearSlope k₁ km₁ e₀ gPrimeZero / mmSlowEigenvalue k₁ km₁ k₂ e₀| := by
  have hdiff : km₁ * (gPrimeZero - slowEigenvectorSlope k₁ km₁ k₂ e₀) =
      qssLinearSlope k₁ km₁ e₀ gPrimeZero - mmSlowEigenvalue k₁ km₁ k₂ e₀ := by
    rw [qssLinearSlope_def, mmSlowEigenvalue_eq_slope hkm₁]
    ring
  rw [tangencyViolation_def, hdiff, abs_div]
  refine ⟨rfl, ?_⟩
  rw [← abs_div, sub_div, div_self hlam₁, abs_sub_comm]

/-- Exact tangency `g'(0) = α` holds if and only if `μ = 0`. -/
theorem tangencyViolation_eq_zero_iff {k₁ km₁ k₂ e₀ gPrimeZero : ℝ}
    (hkm₁ : km₁ ≠ 0) (hlam₁ : mmSlowEigenvalue k₁ km₁ k₂ e₀ ≠ 0) :
    tangencyViolation k₁ km₁ k₂ e₀ gPrimeZero = 0 ↔
      gPrimeZero = slowEigenvectorSlope k₁ km₁ k₂ e₀ := by
  rw [tangencyViolation_def, abs_eq_zero, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  simp [hkm₁, hlam₁]

/-- Over the slow characteristic time `|λ₁|⁻¹`, the exponential trajectory distortion factor
`exp(|h'(0) - λ₁| / |λ₁|)` equals `exp(μ)`. -/
theorem timescaleDistortion_eq_exp_tangencyViolation {k₁ km₁ k₂ e₀ gPrimeZero : ℝ}
    (hkm₁ : km₁ ≠ 0) (hlam₁ : mmSlowEigenvalue k₁ km₁ k₂ e₀ ≠ 0) :
    Real.exp (|qssLinearSlope k₁ km₁ e₀ gPrimeZero - mmSlowEigenvalue k₁ km₁ k₂ e₀| /
      |mmSlowEigenvalue k₁ km₁ k₂ e₀|) =
      Real.exp (tangencyViolation k₁ km₁ k₂ e₀ gPrimeZero) := by
  rw [(tangencyViolation_eq_abs_one_sub hkm₁ hlam₁).1]

/-- Derivative of the sQSS manifold `s ↦ e₀ s / (K_M + s)` at `s = 0` equals `e₀ / K_M = ε_RS`. -/
theorem hasDerivAt_sqssManifold_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) :
    HasDerivAt (sqssManifold k₁ km₁ k₂ e₀) (epsRS k₁ km₁ k₂ e₀) 0 := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  have hnum : HasDerivAt (fun s : ℝ ↦ e₀ * s) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul e₀
  have hden : HasDerivAt (fun s : ℝ ↦ michaelisConst k₁ km₁ k₂ + s) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (michaelisConst k₁ km₁ k₂)
  have hdiv := hnum.div hden (by linarith)
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (sqssManifold_def k₁ km₁ k₂ e₀ s).symm)
  rw [epsRS_def]
  field_simp [hKM.ne']
  ring

/-- Linear slope `h'(0) = -k₂ e₀ / K_M = -k₂ ε_RS` shared by the sQSSA and tQSSA manifolds. -/
def sqssLinearSlope (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  -(k₂ * e₀ / michaelisConst k₁ km₁ k₂)

theorem sqssLinearSlope_def (k₁ km₁ k₂ e₀ : ℝ) :
    sqssLinearSlope k₁ km₁ k₂ e₀ = -(k₂ * e₀ / michaelisConst k₁ km₁ k₂) :=
  rfl

/-- Substituting `g'(0) = ε_RS` into `qssLinearSlope` gives `sqssLinearSlope = -k₂ ε_RS`. -/
theorem qssLinearSlope_sqss {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : k₁ ≠ 0) (hkm₂ : km₁ + k₂ ≠ 0) :
    qssLinearSlope k₁ km₁ e₀ (epsRS k₁ km₁ k₂ e₀) = sqssLinearSlope k₁ km₁ k₂ e₀ ∧
      sqssLinearSlope k₁ km₁ k₂ e₀ = -k₂ * epsRS k₁ km₁ k₂ e₀ := by
  have hKM : michaelisConst k₁ km₁ k₂ ≠ 0 := by
    rw [michaelisConst_def]; exact div_ne_zero hkm₂ hk₁
  rw [qssLinearSlope_def, sqssLinearSlope_def, epsRS_def, michaelisConst_def]
  constructor
  · field_simp [hk₁, hkm₂, hKM]; ring
  · ring

/-- Auxiliary quadratic discriminant `η(x) = (x + k_{-1} + k₂)² - 4 k₂ x` in `q(x)`. -/
def tangencyAuxEta (km₁ k₂ x : ℝ) : ℝ :=
  (x + km₁ + k₂) ^ 2 - 4 * k₂ * x

theorem tangencyAuxEta_def (km₁ k₂ x : ℝ) :
    tangencyAuxEta km₁ k₂ x = (x + km₁ + k₂) ^ 2 - 4 * k₂ * x :=
  rfl

/-- Sum-of-squares decomposition `η(x) = (x + k_{-1} - k₂)² + 4 k_{-1} k₂`. -/
theorem tangencyAuxEta_eq_sum_sq (km₁ k₂ x : ℝ) :
    tangencyAuxEta km₁ k₂ x = (x + km₁ - k₂) ^ 2 + 4 * km₁ * k₂ := by
  rw [tangencyAuxEta_def]; ring

/-- Uniform lower bound `4 k_{-1} k₂ ≤ η(x)` for all `x ∈ ℝ`. -/
theorem four_mul_le_tangencyAuxEta (km₁ k₂ x : ℝ) :
    4 * km₁ * k₂ ≤ tangencyAuxEta km₁ k₂ x := by
  rw [tangencyAuxEta_eq_sum_sq]
  linarith [sq_nonneg (x + km₁ - k₂)]

/-- Strict positivity `0 < η(x)` for all `x ∈ ℝ` whenever `k_{-1} > 0` and `k₂ > 0`. -/
theorem tangencyAuxEta_pos {km₁ k₂ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (x : ℝ) :
    0 < tangencyAuxEta km₁ k₂ x :=
  lt_of_lt_of_le (by positivity) (four_mul_le_tangencyAuxEta km₁ k₂ x)

/-- Auxiliary function `q(x)` measuring `λ₁ - h'(0)` as a function of `x = k₁ e₀`. -/
def tangencyAuxQ (k₁ km₁ k₂ x : ℝ) : ℝ :=
  (-(km₁ + k₂ + x) + Real.sqrt (tangencyAuxEta km₁ k₂ x)) / 2 +
    catalyticRatio k₁ k₂ * x / michaelisConst k₁ km₁ k₂

theorem tangencyAuxQ_def (k₁ km₁ k₂ x : ℝ) :
    tangencyAuxQ k₁ km₁ k₂ x =
      (-(km₁ + k₂ + x) + Real.sqrt (tangencyAuxEta km₁ k₂ x)) / 2 +
        catalyticRatio k₁ k₂ * x / michaelisConst k₁ km₁ k₂ :=
  rfl

/-- Exact first derivative `q'(x)` of `tangencyAuxQ`. -/
def tangencyAuxQDeriv (km₁ k₂ x : ℝ) : ℝ :=
  -(1 / 2) + k₂ / (km₁ + k₂) +
    (1 / 2) * ((x + km₁ - k₂) / Real.sqrt (tangencyAuxEta km₁ k₂ x))

theorem tangencyAuxQDeriv_def (km₁ k₂ x : ℝ) :
    tangencyAuxQDeriv km₁ k₂ x =
      -(1 / 2) + k₂ / (km₁ + k₂) +
        (1 / 2) * ((x + km₁ - k₂) / Real.sqrt (tangencyAuxEta km₁ k₂ x)) :=
  rfl

/-- Exact second derivative `q''(x) = 2 k_{-1} k₂ / η(x)^{3/2}` of `tangencyAuxQ`. -/
def tangencyAuxQDeriv2 (km₁ k₂ x : ℝ) : ℝ :=
  2 * km₁ * k₂ / (tangencyAuxEta km₁ k₂ x * Real.sqrt (tangencyAuxEta km₁ k₂ x))

theorem tangencyAuxQDeriv2_def (km₁ k₂ x : ℝ) :
    tangencyAuxQDeriv2 km₁ k₂ x =
      2 * km₁ * k₂ / (tangencyAuxEta km₁ k₂ x * Real.sqrt (tangencyAuxEta km₁ k₂ x)) :=
  rfl

/-- Strict positivity `q''(x) > 0` for all `x ∈ ℝ` when `k_{-1} > 0` and `k₂ > 0`. -/
theorem tangencyAuxQDeriv2_pos {km₁ k₂ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (x : ℝ) :
    0 < tangencyAuxQDeriv2 km₁ k₂ x := by
  have heta : 0 < tangencyAuxEta km₁ k₂ x := tangencyAuxEta_pos hkm₁ hk₂ x
  have hsqrt : 0 < Real.sqrt (tangencyAuxEta km₁ k₂ x) := Real.sqrt_pos.mpr heta
  rw [tangencyAuxQDeriv2_def]
  positivity

/-- Vanishing at the origin: `q(0) = 0` when `k_{-1} + k₂ ≥ 0`. -/
theorem tangencyAuxQ_zero {k₁ km₁ k₂ : ℝ} (hkm₂ : 0 ≤ km₁ + k₂) :
    tangencyAuxQ k₁ km₁ k₂ 0 = 0 := by
  rw [tangencyAuxQ_def, tangencyAuxEta_def]
  have h1 : (0 + km₁ + k₂) ^ 2 - 4 * k₂ * 0 = (km₁ + k₂) ^ 2 := by ring
  rw [h1, Real.sqrt_sq hkm₂]
  ring

/-- Vanishing of the first derivative at the origin: `q'(0) = 0` when `k_{-1} + k₂ > 0`. -/
theorem tangencyAuxQDeriv_zero {km₁ k₂ : ℝ} (hkm₂ : 0 < km₁ + k₂) :
    tangencyAuxQDeriv km₁ k₂ 0 = 0 := by
  rw [tangencyAuxQDeriv_def, tangencyAuxEta_def]
  have h1 : (0 + km₁ + k₂) ^ 2 - 4 * k₂ * 0 = (km₁ + k₂) ^ 2 := by ring
  rw [h1, Real.sqrt_sq hkm₂.le]
  field_simp [hkm₂.ne']
  ring

/-- Evaluation `q(k₁ e₀) = λ₁ - h'(0)`. -/
theorem tangencyAuxQ_at_k₁e₀ {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : k₁ ≠ 0) (hkm₂ : km₁ + k₂ ≠ 0) :
    tangencyAuxQ k₁ km₁ k₂ (k₁ * e₀) =
      mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ := by
  have hKM : michaelisConst k₁ km₁ k₂ ≠ 0 := by
    rw [michaelisConst_def]; exact div_ne_zero hkm₂ hk₁
  rw [tangencyAuxQ_def, tangencyAuxEta_def, mmSlowEigenvalue_def, mmCharDiscriminant_def,
    sqssLinearSlope_def, catalyticRatio_def, michaelisConst_def]
  have heta : (k₁ * e₀ + km₁ + k₂) ^ 2 - 4 * k₂ * (k₁ * e₀) =
      (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ := by ring
  rw [heta]
  field_simp [hk₁, hkm₂, hKM]
  ring

/-- Derivative of `tangencyAuxEta km₁ k₂` at any `x : ℝ` is `2 (x + k_{-1} - k₂)`. -/
theorem hasDerivAt_tangencyAuxEta (km₁ k₂ x : ℝ) :
    HasDerivAt (tangencyAuxEta km₁ k₂) (2 * (x + km₁ - k₂)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + km₁ + k₂) 1 x :=
    ((hasDerivAt_id x).add_const km₁).add_const k₂
  have hpow : HasDerivAt (fun t : ℝ ↦ (t + km₁ + k₂) ^ 2) (2 * (x + km₁ + k₂) ^ 1 * 1) x :=
    hlin.pow 2
  have hsub : HasDerivAt (fun t : ℝ ↦ 4 * k₂ * t) (4 * k₂) x := by
    simpa using (hasDerivAt_id x).const_mul (4 * k₂)
  exact ((hpow.sub hsub).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (tangencyAuxEta_def km₁ k₂ t).symm)

/-- First derivative of `tangencyAuxQ k₁ km₁ k₂` at any `x : ℝ`. -/
theorem hasDerivAt_tangencyAuxQ {k₁ km₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (x : ℝ) :
    HasDerivAt (tangencyAuxQ k₁ km₁ k₂) (tangencyAuxQDeriv km₁ k₂ x) x := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hKM : michaelisConst k₁ km₁ k₂ ≠ 0 := by
    rw [michaelisConst_def]; exact div_ne_zero hkm₂.ne' hk₁
  have heta_pos : 0 < tangencyAuxEta km₁ k₂ x := tangencyAuxEta_pos hkm₁ hk₂ x
  have hsqrt_pos : 0 < Real.sqrt (tangencyAuxEta km₁ k₂ x) := Real.sqrt_pos.mpr heta_pos
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (tangencyAuxEta km₁ k₂ t))
      (1 / (2 * Real.sqrt (tangencyAuxEta km₁ k₂ x)) * (2 * (x + km₁ - k₂))) x :=
    (Real.hasDerivAt_sqrt heta_pos.ne').comp x (hasDerivAt_tangencyAuxEta km₁ k₂ x)
  have hlin1 : HasDerivAt (fun t : ℝ ↦ -(km₁ + k₂ + t)) (-1) x :=
    ((hasDerivAt_id x).const_add (km₁ + k₂)).neg
  have hhalf : HasDerivAt
      (fun t : ℝ ↦ (-(km₁ + k₂ + t) + Real.sqrt (tangencyAuxEta km₁ k₂ t)) / 2)
      ((-1 + 1 / (2 * Real.sqrt (tangencyAuxEta km₁ k₂ x)) * (2 * (x + km₁ - k₂))) / 2) x :=
    (hlin1.add hsqrt).div_const 2
  have hlin2 : HasDerivAt (fun t : ℝ ↦ catalyticRatio k₁ k₂ * t / michaelisConst k₁ km₁ k₂)
      (catalyticRatio k₁ k₂ / michaelisConst k₁ km₁ k₂) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ catalyticRatio k₁ k₂ * t) (catalyticRatio k₁ k₂) x := by
      simpa using (hasDerivAt_id x).const_mul (catalyticRatio k₁ k₂)
    exact hmul.div_const (michaelisConst k₁ km₁ k₂)
  refine ((hhalf.add hlin2).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (tangencyAuxQ_def k₁ km₁ k₂ t).symm)
  rw [tangencyAuxQDeriv_def, catalyticRatio_def, michaelisConst_def]
  field_simp [hk₁, hkm₂.ne', hKM, hsqrt_pos.ne']
  ring

/-- Second derivative of `tangencyAuxQ` (`HasDerivAt tangencyAuxQDeriv tangencyAuxQDeriv2`). -/
theorem hasDerivAt_tangencyAuxQDeriv {km₁ k₂ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (x : ℝ) :
    HasDerivAt (tangencyAuxQDeriv km₁ k₂) (tangencyAuxQDeriv2 km₁ k₂ x) x := by
  have heta_pos : 0 < tangencyAuxEta km₁ k₂ x := tangencyAuxEta_pos hkm₁ hk₂ x
  have hsqrt_pos : 0 < Real.sqrt (tangencyAuxEta km₁ k₂ x) := Real.sqrt_pos.mpr heta_pos
  have hnum : HasDerivAt (fun t : ℝ ↦ t + km₁ - k₂) 1 x :=
    ((hasDerivAt_id x).add_const km₁).sub_const k₂
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (tangencyAuxEta km₁ k₂ t))
      (1 / (2 * Real.sqrt (tangencyAuxEta km₁ k₂ x)) * (2 * (x + km₁ - k₂))) x :=
    (Real.hasDerivAt_sqrt heta_pos.ne').comp x (hasDerivAt_tangencyAuxEta km₁ k₂ x)
  have hquot := (hnum.div hden hsqrt_pos.ne').const_mul (1 / 2 : ℝ)
  have hfull := (hasDerivAt_const x (-(1 / 2) + k₂ / (km₁ + k₂))).add hquot
  refine (hfull.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (tangencyAuxQDeriv_def km₁ k₂ t).symm)
  rw [tangencyAuxQDeriv2_def]
  have hsq : Real.sqrt (tangencyAuxEta km₁ k₂ x) ^ 2 = tangencyAuxEta km₁ k₂ x :=
    Real.sq_sqrt heta_pos.le
  have heta_eq : tangencyAuxEta km₁ k₂ x = (x + km₁ - k₂) ^ 2 + 4 * km₁ * k₂ :=
    tangencyAuxEta_eq_sum_sq km₁ k₂ x
  field_simp [heta_pos.ne', hsqrt_pos.ne']
  nlinarith [hsq, heta_eq]

/-- Strict convexity of `q` on `[0, ∞)` for `k₁, k_{-1}, k₂ > 0`. -/
theorem strictConvexOn_tangencyAuxQ {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    StrictConvexOn ℝ (Ici 0) (tangencyAuxQ k₁ km₁ k₂) := by
  have hderiv : deriv (tangencyAuxQ k₁ km₁ k₂) = tangencyAuxQDeriv km₁ k₂ :=
    funext fun x ↦ (hasDerivAt_tangencyAuxQ hk₁.ne' hkm₁ hk₂ x).deriv
  have hcont : Continuous (tangencyAuxQ k₁ km₁ k₂) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_tangencyAuxQ hk₁.ne' hkm₁ hk₂ x).continuousAt
  have huniv : StrictConvexOn ℝ univ (tangencyAuxQ k₁ km₁ k₂) := by
    refine strictConvexOn_univ_of_deriv2_pos hcont fun x ↦ ?_
    change 0 < deriv (deriv (tangencyAuxQ k₁ km₁ k₂)) x
    rw [hderiv, (hasDerivAt_tangencyAuxQDeriv hkm₁ hk₂ x).deriv]
    exact tangencyAuxQDeriv2_pos hkm₁ hk₂ x
  exact huniv.subset (subset_univ _) (convex_Ici 0)

/-- Strict positivity `q(x) > 0` for all `x > 0` when `k₁, k_{-1}, k₂ > 0`. -/
theorem tangencyAuxQ_pos {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    {x : ℝ} (hx : 0 < x) :
    0 < tangencyAuxQ k₁ km₁ k₂ x := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hq_diff : ∀ t ∈ Icc 0 x,
      HasDerivAt (tangencyAuxQ k₁ km₁ k₂) (tangencyAuxQDeriv km₁ k₂ t) t :=
    fun t _ ↦ hasDerivAt_tangencyAuxQ hk₁.ne' hkm₁ hk₂ t
  have hq_cont : ContinuousOn (tangencyAuxQ k₁ km₁ k₂) (Icc 0 x) :=
    fun t ht ↦ (hq_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (tangencyAuxQ k₁ km₁ k₂)
    (tangencyAuxQDeriv km₁ k₂) hx hq_cont (fun t ht ↦ hq_diff t (Ioo_subset_Icc_self ht))
  have hqp_diff : ∀ t ∈ Icc 0 c,
      HasDerivAt (tangencyAuxQDeriv km₁ k₂) (tangencyAuxQDeriv2 km₁ k₂ t) t :=
    fun t _ ↦ hasDerivAt_tangencyAuxQDeriv hkm₁ hk₂ t
  have hqp_cont : ContinuousOn (tangencyAuxQDeriv km₁ k₂) (Icc 0 c) :=
    fun t ht ↦ (hqp_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨d, hd, hmd⟩ := exists_hasDerivAt_eq_slope (tangencyAuxQDeriv km₁ k₂)
    (tangencyAuxQDeriv2 km₁ k₂) hc.1 hqp_cont (fun t ht ↦ hqp_diff t (Ioo_subset_Icc_self ht))
  rw [tangencyAuxQDeriv_zero hkm₂, sub_zero, sub_zero] at hmd
  have hqpc_pos : 0 < tangencyAuxQDeriv km₁ k₂ c := by
    have h1 : tangencyAuxQDeriv km₁ k₂ c = tangencyAuxQDeriv2 km₁ k₂ d * c :=
      (div_eq_iff hc.1.ne').mp hmd.symm
    rw [h1]
    exact mul_pos (tangencyAuxQDeriv2_pos hkm₁ hk₂ d) hc.1
  rw [tangencyAuxQ_zero hkm₂.le, sub_zero, sub_zero] at hmc
  have hqx_eq : tangencyAuxQ k₁ km₁ k₂ x = tangencyAuxQDeriv km₁ k₂ c * x :=
    (div_eq_iff hx.ne').mp hmc.symm
  rw [hqx_eq]
  exact mul_pos hqpc_pos hx

/-- **Strict timescale underestimation of sQSSA/tQSSA**:
for `k₁, k_{-1}, k₂, e₀ > 0`, `|h'(0)| > |λ₁|` and `μ = h'(0) / λ₁ - 1 > 0`. -/
theorem sqssTangencyViolation_pos {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    |mmSlowEigenvalue k₁ km₁ k₂ e₀| < |sqssLinearSlope k₁ km₁ k₂ e₀| ∧
      tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) =
        sqssLinearSlope k₁ km₁ k₂ e₀ / mmSlowEigenvalue k₁ km₁ k₂ e₀ - 1 ∧
      0 < tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁.le hk₂
  have hlam₁_neg : mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 :=
    (mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁.le hk₂ he₀).2
  have hq_pos : 0 < mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ := by
    rw [← tangencyAuxQ_at_k₁e₀ hk₁.ne' hkm₂.ne']
    exact tangencyAuxQ_pos hk₁ hkm₁ hk₂ (mul_pos hk₁ he₀)
  have hh_neg : sqssLinearSlope k₁ km₁ k₂ e₀ < 0 := by linarith
  have hratio_gt_one : 1 < sqssLinearSlope k₁ km₁ k₂ e₀ / mmSlowEigenvalue k₁ km₁ k₂ e₀ := by
    rw [one_lt_div_of_neg hlam₁_neg]
    linarith
  have hmu_eq : tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) =
      sqssLinearSlope k₁ km₁ k₂ e₀ / mmSlowEigenvalue k₁ km₁ k₂ e₀ - 1 := by
    rw [(tangencyViolation_eq_abs_one_sub hkm₁.ne' hlam₁_neg.ne).2,
      (qssLinearSlope_sqss hk₁.ne' hkm₂.ne').1, abs_sub_comm, abs_of_pos (by linarith)]
  refine ⟨?_, hmu_eq, by linarith⟩
  rw [abs_of_neg hlam₁_neg, abs_of_neg hh_neg]
  linarith

/-- Elementary square-root inequality `1 - x ≤ √(1 - x) ≤ 1 - x / 2` for `0 ≤ x ≤ 1`. -/
theorem sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ Real.sqrt (1 - x) ∧ Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  have hnonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  constructor
  · calc 1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by nlinarith)
  · have hhalf : 0 ≤ 1 - x / 2 := by linarith
    rw [← Real.sqrt_sq hhalf]
    apply Real.sqrt_le_sqrt
    nlinarith

/-- Bounds `-2 k₂ e₀ / (K_M + e₀) ≤ λ₁ ≤ -k₂ e₀ / (K_M + e₀)` on the slow eigenvalue. -/
theorem mmSlowEigenvalue_bounds {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    -(2 * k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) ≤ mmSlowEigenvalue k₁ km₁ k₂ e₀ ∧
      mmSlowEigenvalue k₁ km₁ k₂ e₀ ≤ -(k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  set A := km₁ + k₂ + k₁ * e₀
  have hA : 0 < A := by dsimp [A]; linarith [mul_pos hk₁ he₀]
  set x := 4 * k₁ * k₂ * e₀ / A ^ 2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (sq_pos_of_pos hA)]
    have hD := mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
    rw [mmCharDiscriminant_def] at hD
    dsimp [A]; linarith
  have hsqrt_eq : Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) = A * Real.sqrt (1 - x) := by
    have hdisc : mmCharDiscriminant k₁ km₁ k₂ e₀ = A ^ 2 * (1 - x) := by
      rw [mmCharDiscriminant_def]; dsimp [x, A]; field_simp [hA.ne']
    rw [hdisc, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hlam_eq : mmSlowEigenvalue k₁ km₁ k₂ e₀ = A / 2 * (-1 + Real.sqrt (1 - x)) := by
    rw [mmSlowEigenvalue_def, hsqrt_eq]; dsimp [A]; ring
  have hsb := sqrt_one_sub_bounds hx0 hx1
  have hA_eq : A = k₁ * (michaelisConst k₁ km₁ k₂ + e₀) := by
    dsimp [A]; rw [michaelisConst_def]; field_simp [hk₁.ne']
  rw [hlam_eq]
  constructor
  · calc -(2 * k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀))
        = A / 2 * (-1 + (1 - x)) := by
          dsimp [x]; rw [hA_eq]; field_simp [hk₁.ne', hKM.ne']; ring
      _ ≤ A / 2 * (-1 + Real.sqrt (1 - x)) :=
          mul_le_mul_of_nonneg_left (by linarith [hsb.1]) (by positivity)
  · calc A / 2 * (-1 + Real.sqrt (1 - x))
        ≤ A / 2 * (-1 + (1 - x / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [hsb.2]) (by positivity)
      _ = -(k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) := by
          dsimp [x]; rw [hA_eq]; field_simp [hk₁.ne', hKM.ne']; ring

/-- Reciprocal bounds `-(K_M + e₀) / (k₂ e₀) ≤ λ₁⁻¹ ≤ -(K_M + e₀) / (2 k₂ e₀)`. -/
theorem inv_mmSlowEigenvalue_bounds {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    -((michaelisConst k₁ km₁ k₂ + e₀) / (k₂ * e₀)) ≤ (mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ ∧
      (mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ ≤
        -((michaelisConst k₁ km₁ k₂ + e₀) / (2 * k₂ * e₀)) := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  have hb := mmSlowEigenvalue_bounds hk₁ hkm₁ hk₂ he₀
  have hlam_neg : mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 :=
    (mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁ hk₂ he₀).2
  have h1 : 0 < k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) := by positivity
  have h2 : 0 < 2 * k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) := by positivity
  constructor
  · have hinv := (inv_le_inv_of_neg (neg_lt_zero.mpr h1) hlam_neg).mpr hb.2
    rw [inv_neg, inv_div] at hinv
    exact hinv
  · have hinv := (inv_le_inv_of_neg hlam_neg (neg_lt_zero.mpr h2)).mpr hb.1
    rw [inv_neg, inv_div] at hinv
    exact hinv

/-- Elementary bounds `max((e₀ - K_M) / (2 K_M), 0) ≤ μ ≤ ε_RS` on the sQSSA tangency violation. -/
theorem sqssTangencyViolation_bounds {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    max ((e₀ - michaelisConst k₁ km₁ k₂) / (2 * michaelisConst k₁ km₁ k₂)) 0 ≤
      tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) ∧
    tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) ≤ epsRS k₁ km₁ k₂ e₀ := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁.le hk₂
  have hpos := sqssTangencyViolation_pos hk₁ hkm₁ hk₂ he₀
  have hinv := inv_mmSlowEigenvalue_bounds hk₁ hkm₁.le hk₂ he₀
  have hmu_eq : tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) =
      -(k₂ * e₀ / michaelisConst k₁ km₁ k₂) * (mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ - 1 := by
    rw [hpos.2.1, sqssLinearSlope_def, div_eq_mul_inv]
  have hfactor_pos : 0 < k₂ * e₀ / michaelisConst k₁ km₁ k₂ := by positivity
  constructor
  · refine max_le ?_ hpos.2.2.le
    rw [hmu_eq]
    have hmul : (k₂ * e₀ / michaelisConst k₁ km₁ k₂) *
        ((michaelisConst k₁ km₁ k₂ + e₀) / (2 * k₂ * e₀)) ≤
        (k₂ * e₀ / michaelisConst k₁ km₁ k₂) * -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith [hinv.2]) hfactor_pos.le
    have hsimp : (k₂ * e₀ / michaelisConst k₁ km₁ k₂) *
        ((michaelisConst k₁ km₁ k₂ + e₀) / (2 * k₂ * e₀)) - 1 =
        (e₀ - michaelisConst k₁ km₁ k₂) / (2 * michaelisConst k₁ km₁ k₂) := by
      field_simp [hk₂.ne', he₀.ne', hKM.ne']; ring
    linarith
  · rw [hmu_eq, epsRS_def]
    have hmul : (k₂ * e₀ / michaelisConst k₁ km₁ k₂) * -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ ≤
        (k₂ * e₀ / michaelisConst k₁ km₁ k₂) *
          ((michaelisConst k₁ km₁ k₂ + e₀) / (k₂ * e₀)) :=
      mul_le_mul_of_nonneg_left (by linarith [hinv.1]) hfactor_pos.le
    have hsimp : (k₂ * e₀ / michaelisConst k₁ km₁ k₂) *
        ((michaelisConst k₁ km₁ k₂ + e₀) / (k₂ * e₀)) - 1 =
        e₀ / michaelisConst k₁ km₁ k₂ := by
      field_simp [hk₂.ne', he₀.ne', hKM.ne']; ring
    linarith

/-- Section 4 amplification example `(k₁, k_{-1}, k₂, e₀) = (1, 10, 1 / 100, 10)`:
geometric tangency holds (`|ε_RS - α| < 10⁻³`), yet the amplification factor `k_{-1} / |λ₁|`
forces `μ > 9 / 10` (`exp(μ) > 2.4`). -/
theorem geometricTangency_amplification_example :
    |epsRS 1 10 (1 / 100) 10 - slowEigenvectorSlope 1 10 (1 / 100) 10| < 1 / 1000 ∧
      9 / 10 < tangencyViolation 1 10 (1 / 100) 10 (epsRS 1 10 (1 / 100) 10) := by
  have hD : mmCharDiscriminant 1 10 (1 / 100) 10 = 4000001 / 10000 := by
    rw [mmCharDiscriminant_def]; norm_num
  set r := Real.sqrt (mmCharDiscriminant 1 10 (1 / 100) 10)
  have hr_gt : 20000002 / 1000000 < r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20000002 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_lt : r < 20000003 / 1000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20000003 / 1000000)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have heps : epsRS 1 10 (1 / 100) 10 = 1000 / 1001 := by
    rw [epsRS_def, michaelisConst_def]; norm_num
  have hα : slowEigenvectorSlope 1 10 (1 / 100) 10 = (-(1 / 100) + r) / 20 := by
    rw [slowEigenvectorSlope_def]; change (-(10 + 1 / 100) + 1 * 10 + r) / (2 * 10) = _; ring
  constructor
  · rw [heps, hα, abs_lt]
    constructor <;> linarith
  · have hpos := sqssTangencyViolation_pos (k₁ := 1) (km₁ := 10) (k₂ := 1 / 100) (e₀ := 10)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    rw [hpos.2.1, sqssLinearSlope_def, michaelisConst_def, mmSlowEigenvalue_def]
    change -(1 / 100 * 10 / ((10 + 1 / 100) / 1)) /
        ((-(10 + 1 / 100 + 1 * 10) + r) / 2) - 1 > 9 / 10
    have hlam_neg : (-(10 + 1 / 100 + 1 * 10) + r) / 2 < 0 := by linarith
    rw [gt_iff_lt, lt_sub_iff_add_lt, lt_div_iff_of_neg hlam_neg]
    linarith

/-- Calder--Siegel `σ`-isocline `σ(s) = α e₀ s / (e₀ + α s)`. -/
def calderSiegelSigma (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  slowEigenvectorSlope k₁ km₁ k₂ e₀ * e₀ * s /
    (e₀ + slowEigenvectorSlope k₁ km₁ k₂ e₀ * s)

theorem calderSiegelSigma_def (k₁ km₁ k₂ e₀ s : ℝ) :
    calderSiegelSigma k₁ km₁ k₂ e₀ s =
      slowEigenvectorSlope k₁ km₁ k₂ e₀ * e₀ * s /
        (e₀ + slowEigenvectorSlope k₁ km₁ k₂ e₀ * s) :=
  rfl

/-- Derivative of the Calder--Siegel `σ`-isocline at `s = 0` equals `α`. -/
theorem hasDerivAt_calderSiegelSigma_zero {k₁ km₁ k₂ e₀ : ℝ} (he₀ : e₀ ≠ 0) :
    HasDerivAt (calderSiegelSigma k₁ km₁ k₂ e₀) (slowEigenvectorSlope k₁ km₁ k₂ e₀) 0 := by
  set α := slowEigenvectorSlope k₁ km₁ k₂ e₀
  have hnum : HasDerivAt (fun s : ℝ ↦ α * e₀ * s) (α * e₀) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (α * e₀)
  have hden : HasDerivAt (fun s : ℝ ↦ e₀ + α * s) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).const_add e₀
  have hdiv := hnum.div hden (by simp [he₀])
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (calderSiegelSigma_def k₁ km₁ k₂ e₀ s).symm)
  field_simp [he₀]
  ring

/-- Tangency violation vanishes identically (`μ = 0`) on the Calder--Siegel `σ`-isocline. -/
theorem tangencyViolation_calderSiegelSigma_eq_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hkm₁ : km₁ ≠ 0) (hlam₁ : mmSlowEigenvalue k₁ km₁ k₂ e₀ ≠ 0) :
    tangencyViolation k₁ km₁ k₂ e₀ (slowEigenvectorSlope k₁ km₁ k₂ e₀) = 0 :=
  (tangencyViolation_eq_zero_iff hkm₁ hlam₁).mpr rfl

/-- Reduced substrate drift `-(e₀ s / (e₀ + α s)) (k₁ e₀ - k_{-1} α) = λ₁ e₀ s / (e₀ + α s)`
obtained by substituting `c = σ(s)` into `mmDrift`. -/
def calderSiegelReducedDrift (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  -(e₀ * s / (e₀ + slowEigenvectorSlope k₁ km₁ k₂ e₀ * s)) *
    (k₁ * e₀ - km₁ * slowEigenvectorSlope k₁ km₁ k₂ e₀)

theorem calderSiegelReducedDrift_def (k₁ km₁ k₂ e₀ s : ℝ) :
    calderSiegelReducedDrift k₁ km₁ k₂ e₀ s =
      -(e₀ * s / (e₀ + slowEigenvectorSlope k₁ km₁ k₂ e₀ * s)) *
        (k₁ * e₀ - km₁ * slowEigenvectorSlope k₁ km₁ k₂ e₀) :=
  rfl

/-- Evaluating `(mmDrift (s, σ(s))).1` yields `calderSiegelReducedDrift`, whose derivative at
`s = 0` equals `λ₁`. -/
theorem mmDrift_fst_calderSiegelSigma {k₁ km₁ k₂ e₀ s : ℝ}
    (hkm₁ : km₁ ≠ 0) (hdenom : e₀ + slowEigenvectorSlope k₁ km₁ k₂ e₀ * s ≠ 0) :
    (mmDrift k₁ km₁ k₂ e₀ (s, calderSiegelSigma k₁ km₁ k₂ e₀ s)).1 =
      calderSiegelReducedDrift k₁ km₁ k₂ e₀ s ∧
    calderSiegelReducedDrift k₁ km₁ k₂ e₀ s =
      mmSlowEigenvalue k₁ km₁ k₂ e₀ * e₀ * s /
        (e₀ + slowEigenvectorSlope k₁ km₁ k₂ e₀ * s) := by
  have hdenom' : e₀ + s * slowEigenvectorSlope k₁ km₁ k₂ e₀ ≠ 0 := by rwa [mul_comm]
  rw [mmDrift_apply, calderSiegelSigma_def, calderSiegelReducedDrift_def,
    mmSlowEigenvalue_eq_slope hkm₁]
  constructor
  · field_simp [hdenom, hdenom']; ring
  · field_simp [hdenom, hdenom']; ring

/-- Derivative of `calderSiegelReducedDrift` at `s = 0` is `λ₁`. -/
theorem hasDerivAt_calderSiegelReducedDrift_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hkm₁ : km₁ ≠ 0) (he₀ : e₀ ≠ 0) :
    HasDerivAt (calderSiegelReducedDrift k₁ km₁ k₂ e₀) (mmSlowEigenvalue k₁ km₁ k₂ e₀) 0 := by
  set α := slowEigenvectorSlope k₁ km₁ k₂ e₀
  have hnum : HasDerivAt (fun s : ℝ ↦ e₀ * s) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul e₀
  have hden : HasDerivAt (fun s : ℝ ↦ e₀ + α * s) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).const_add e₀
  have hdiv := (hnum.div hden (by simp [he₀])).neg.mul_const (k₁ * e₀ - km₁ * α)
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (calderSiegelReducedDrift_def k₁ km₁ k₂ e₀ s).symm)
  rw [mmSlowEigenvalue_eq_slope hkm₁]
  field_simp [he₀]
  ring

end

end Papers.arxiv_2112_04098
