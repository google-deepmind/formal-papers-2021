module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Jhe Lu, Wenrui Hao, Chun Liu, John
   Lowengrub, Shuwang Li, "Nonlinear simulation of vascular tumor growth with chemotaxis and the
   control of necrosis", arXiv:2107.11701v2, https://arxiv.org/abs/2107.11701, DOI:
   https://doi.org/10.1016/j.jcp.2022.111153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Filter
public import TauCeti.Analysis.SpecialFunctions.BesselI
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Linear Stability Analysis: Polar PDEs, Modified Bessel Modes, and Perturbed Nutrient System

This module formalizes the linear stability analysis setup for a radially symmetric vascular tumor
with a fixed necrotic core of radius `R₀` and a perturbed outer interface
`r(θ, t) = R(t) + δ(t) cos(l θ)` (alongside the complex Fourier mode formulation).

All results are proved under standard Lean axioms on canonical `Real.besselI` and `Real.besselK`
carriers, covering modified Bessel derivative recurrences, polar modified Helmholtz and Laplace
basis modes, the radial nutrient system `(A₁, A₂)` and its `R₀ → 0+` and `β → +∞` limits, the
first-order perturbed nutrient system `(B₁, B₂)` with Wronskian reduction and limits, and
first-order `HasDerivAt` boundary traces at `δ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11701

open Filter MeasureTheory Set Topology

/-! ### Modified Bessel Derivative Recurrences and Strict Monotonicity -/

/-- Lowering derivative recurrence `I_ν'(x) = I_{ν - 1}(x) - (ν / x) I_ν(x)` for `x ≠ 0`. -/
theorem hasDerivAt_besselI_sub (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI ν) (Real.besselI (ν - 1) x - ν / x * Real.besselI ν x) x := by
  have h2 : Real.besselI (ν - 1) x - Real.besselI (ν + 1) x = 2 * (ν / x * Real.besselI ν x) := by
    simpa [mul_div_assoc, mul_assoc] using Real.besselI_sub_besselI ν hx
  exact (Real.hasDerivAt_besselI ν hx).congr_deriv (by linarith)

/-- Pointwise derivative `deriv (Real.besselI ν) x = I_{ν - 1}(x) - (ν / x) I_ν(x)`. -/
theorem deriv_besselI_sub (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (Real.besselI ν) x = Real.besselI (ν - 1) x - ν / x * Real.besselI ν x :=
  (hasDerivAt_besselI_sub ν hx).deriv

/-- Derivative of `I₀`: `I₀'(x) = I₁(x)` for every real `x`. -/
theorem hasDerivAt_besselI_zero (x : ℝ) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  have h : HasDerivAt (Real.besselI 0)
      ((Real.besselI (-1 : ℝ) x + Real.besselI 1 x) / 2) x := by
    simpa using Real.hasDerivAt_besselI_int 0 x
  have hneg : Real.besselI (-1 : ℝ) x = Real.besselI 1 x := by
    simpa using Real.besselI_neg_int 1 x
  exact h.congr_deriv (by rw [hneg]; ring)

/-- Pointwise derivative `deriv (Real.besselI 0) x = Real.besselI 1 x`. -/
theorem deriv_besselI_zero (x : ℝ) : deriv (Real.besselI 0) x = Real.besselI 1 x :=
  (hasDerivAt_besselI_zero x).deriv

/-- Derivative of `I₁`: `I₁'(x) = I₀(x) - I₁(x) / x` for `x ≠ 0`. -/
theorem hasDerivAt_besselI_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI 1) (Real.besselI 0 x - Real.besselI 1 x / x) x :=
  (hasDerivAt_besselI_sub 1 hx).congr_deriv (by simp [one_div, inv_mul_eq_div])

/-- Pointwise derivative `deriv (Real.besselI 1) x = I₀(x) - I₁(x) / x`. -/
theorem deriv_besselI_one {x : ℝ} (hx : x ≠ 0) :
    deriv (Real.besselI 1) x = Real.besselI 0 x - Real.besselI 1 x / x :=
  (hasDerivAt_besselI_one hx).deriv

/-- Lowering derivative recurrence `K_ν'(x) = -K_{ν - 1}(x) - (ν / x) K_ν(x)` for `x > 0`. -/
theorem hasDerivAt_besselK_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK ν) (-Real.besselK (ν - 1) x - ν / x * Real.besselK ν x) x := by
  have h2 : Real.besselK (ν + 1) x - Real.besselK (ν - 1) x = 2 * (ν / x * Real.besselK ν x) := by
    simpa [mul_div_assoc, mul_assoc] using Real.besselK_add_one_sub_besselK_sub_one ν hx
  exact (Real.hasDerivAt_besselK ν hx).congr_deriv (by linarith)

/-- Pointwise derivative `deriv (Real.besselK ν) x = -K_{ν - 1}(x) - (ν / x) K_ν(x)`. -/
theorem deriv_besselK_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (Real.besselK ν) x = -Real.besselK (ν - 1) x - ν / x * Real.besselK ν x :=
  (hasDerivAt_besselK_sub ν hx).deriv

/-- Raising derivative recurrence `K_ν'(x) = (ν / x) K_ν(x) - K_{ν + 1}(x)` for `x > 0`. -/
theorem hasDerivAt_besselK_add (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK ν) (ν / x * Real.besselK ν x - Real.besselK (ν + 1) x) x := by
  have h2 : Real.besselK (ν + 1) x - Real.besselK (ν - 1) x = 2 * (ν / x * Real.besselK ν x) := by
    simpa [mul_div_assoc, mul_assoc] using Real.besselK_add_one_sub_besselK_sub_one ν hx
  exact (Real.hasDerivAt_besselK ν hx).congr_deriv (by linarith)

/-- Derivative of `K₀`: `K₀'(x) = -K₁(x)` for `x > 0`. -/
theorem hasDerivAt_besselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK 0) (-Real.besselK 1 x) x :=
  (hasDerivAt_besselK_add 0 hx).congr_deriv (by simp)

/-- Pointwise derivative `deriv (Real.besselK 0) x = -K₁(x)` for `x > 0`. -/
theorem deriv_besselK_zero {x : ℝ} (hx : 0 < x) :
    deriv (Real.besselK 0) x = -Real.besselK 1 x :=
  (hasDerivAt_besselK_zero hx).deriv

/-- Derivative of `K₁`: `K₁'(x) = -K₀(x) - K₁(x) / x` for `x > 0`. -/
theorem hasDerivAt_besselK_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK 1) (-Real.besselK 0 x - Real.besselK 1 x / x) x :=
  (hasDerivAt_besselK_sub 1 hx).congr_deriv (by simp [one_div, inv_mul_eq_div])

/-- Pointwise derivative `deriv (Real.besselK 1) x = -K₀(x) - K₁(x) / x` for `x > 0`. -/
theorem deriv_besselK_one {x : ℝ} (hx : 0 < x) :
    deriv (Real.besselK 1) x = -Real.besselK 0 x - Real.besselK 1 x / x :=
  (hasDerivAt_besselK_one hx).deriv

/-- For `ν ≥ 0` and `x > 0`, `I_ν'(x) > 0`. -/
theorem deriv_besselI_pos {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    0 < deriv (Real.besselI ν) x := by
  rw [Real.deriv_besselI ν hx.ne']
  have h1 : 0 < Real.besselI (ν + 1) x := Real.besselI_pos (by linarith) hx
  have h2 : 0 ≤ ν / x * Real.besselI ν x := by
    have hI : 0 < Real.besselI ν x := Real.besselI_pos (by linarith) hx
    positivity
  linarith

/-- For `x > 0`, `K_ν'(x) < 0`. -/
theorem deriv_besselK_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) : deriv (Real.besselK ν) x < 0 := by
  rw [Real.deriv_besselK_eq_neg_add_div ν hx]
  linarith [Real.besselK_pos (ν - 1) hx, Real.besselK_pos (ν + 1) hx]

/-- For `ν ≥ 0`, `Real.besselI ν` is strictly increasing on `(0, ∞)`. -/
theorem besselI_strictMonoOn {ν : ℝ} (hν : 0 ≤ ν) : StrictMonoOn (Real.besselI ν) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (Real.hasDerivAt_besselI ν (ne_of_gt hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ deriv_besselI_pos hν (by simpa [interior_Ioi] using hx))

/-- For every order `ν`, `Real.besselK ν` is strictly decreasing on `(0, ∞)`. -/
theorem besselK_strictAntiOn (ν : ℝ) : StrictAntiOn (Real.besselK ν) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (Real.hasDerivAt_besselK ν hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ deriv_besselK_neg ν (by simpa [interior_Ioi] using hx))

/-- Strict positivity of `x I_{ν - 1}(x) - ν I_ν(x)` for `ν ≥ 0` and `x > 0`. -/
theorem mul_besselI_sub_one_sub_pos {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    0 < x * Real.besselI (ν - 1) x - ν * Real.besselI ν x := by
  have hd := deriv_besselI_pos hν hx
  rw [deriv_besselI_sub ν hx.ne'] at hd
  have hmul : 0 < x * (Real.besselI (ν - 1) x - ν / x * Real.besselI ν x) := mul_pos hx hd
  have hxne : x ≠ 0 := hx.ne'
  convert hmul using 1
  field_simp [hxne]

/-! ### Polar-Coordinate Laplace and Modified Helmholtz Operators -/

/-- The planar Laplacian in polar coordinates: `r⁻¹ ∂_r (r ∂_r u) + r⁻² ∂_θ² u`. -/
def polarLaplacian (u : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  r⁻¹ * deriv (fun s ↦ s * deriv (fun t ↦ u t θ) s) r +
    r⁻¹ ^ 2 * deriv (fun φ ↦ deriv (fun ψ ↦ u r ψ) φ) θ

/-- Definitional unfolding of `polarLaplacian`. -/
theorem polarLaplacian_def (u : ℝ → ℝ → ℝ) :
    polarLaplacian u = fun r θ ↦
      r⁻¹ * deriv (fun s ↦ s * deriv (fun t ↦ u t θ) s) r +
        r⁻¹ ^ 2 * deriv (fun φ ↦ deriv (fun ψ ↦ u r ψ) φ) θ := by rfl

/-- Pointwise evaluation of `polarLaplacian`. -/
@[simp]
theorem polarLaplacian_apply (u : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarLaplacian u r θ =
      r⁻¹ * deriv (fun s ↦ s * deriv (fun t ↦ u t θ) s) r +
        r⁻¹ ^ 2 * deriv (fun φ ↦ deriv (fun ψ ↦ u r ψ) φ) θ := by rfl

/-- The planar modified Helmholtz operator in polar coordinates:
`r⁻¹ ∂_r (r ∂_r σ) + r⁻² ∂_θ² σ - σ`. -/
def polarModifiedHelmholtz (σ : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  polarLaplacian σ r θ - σ r θ

/-- Definitional unfolding of `polarModifiedHelmholtz`. -/
theorem polarModifiedHelmholtz_def (σ : ℝ → ℝ → ℝ) :
    polarModifiedHelmholtz σ = fun r θ ↦ polarLaplacian σ r θ - σ r θ := by rfl

/-- Pointwise evaluation of `polarModifiedHelmholtz`. -/
@[simp]
theorem polarModifiedHelmholtz_apply (σ : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarModifiedHelmholtz σ r θ = polarLaplacian σ r θ - σ r θ := by rfl

/-- Product-rule expansion `r⁻¹ (r u_r)_r = u_{rr} + r⁻¹ u_r` for the polar Laplacian. -/
theorem polarLaplacian_eq_expanded {u : ℝ → ℝ → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (h1 : DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ u t θ) s) r) :
    polarLaplacian u r θ =
      deriv (fun s ↦ deriv (fun t ↦ u t θ) s) r +
        r⁻¹ * deriv (fun t ↦ u t θ) r +
        r⁻¹ ^ 2 * deriv (fun φ ↦ deriv (fun ψ ↦ u r ψ) φ) θ := by
  have hd : HasDerivAt (fun s ↦ s * deriv (fun t ↦ u t θ) s)
      (1 * deriv (fun t ↦ u t θ) r + r * deriv (fun s ↦ deriv (fun t ↦ u t θ) s) r) r :=
    (hasDerivAt_id r).mul h1.hasDerivAt
  rw [polarLaplacian_apply, hd.deriv]
  field_simp [hr]
  ring

/-- Multiplying the polar modified Helmholtz operator by `r^2` yields
`r^2 ∂_r^2 σ + r ∂_r σ + ∂_θ^2 σ - r^2 σ`. -/
theorem sq_mul_polarModifiedHelmholtz {σ : ℝ → ℝ → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (h1 : DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ σ t θ) s) r) :
    r ^ 2 * polarModifiedHelmholtz σ r θ =
      r ^ 2 * deriv (fun s ↦ deriv (fun t ↦ σ t θ) s) r +
        r * deriv (fun t ↦ σ t θ) r +
        deriv (fun φ ↦ deriv (fun ψ ↦ σ r ψ) φ) θ - r ^ 2 * σ r θ := by
  rw [polarModifiedHelmholtz_apply, polarLaplacian_eq_expanded hr h1]
  field_simp [hr]

private theorem deriv_deriv_const_mul_cos (c l θ : ℝ) :
    deriv (fun φ ↦ deriv (fun ψ ↦ c * Real.cos (l * ψ)) φ) θ =
      -(l ^ 2 * (c * Real.cos (l * θ))) := by
  have h1 : ∀ φ, deriv (fun ψ ↦ c * Real.cos (l * ψ)) φ = -(c * l * Real.sin (l * φ)) := fun φ ↦ by
    have hd : HasDerivAt (fun ψ ↦ c * Real.cos (l * ψ))
        (c * (-Real.sin (l * φ) * (l * 1))) φ :=
      (((hasDerivAt_id φ).const_mul l).cos).const_mul c
    rw [hd.deriv]; ring
  rw [show (fun φ ↦ deriv (fun ψ ↦ c * Real.cos (l * ψ)) φ) =
      fun φ ↦ -(c * l * Real.sin (l * φ)) from funext h1]
  have hd2 : HasDerivAt (fun φ ↦ -(c * l * Real.sin (l * φ)))
      (-(c * l * (Real.cos (l * θ) * (l * 1)))) θ :=
    ((((hasDerivAt_id θ).const_mul l).sin).const_mul (c * l)).neg
  rw [hd2.deriv]; ring

private theorem deriv_deriv_const_mul_sin (c l θ : ℝ) :
    deriv (fun φ ↦ deriv (fun ψ ↦ c * Real.sin (l * ψ)) φ) θ =
      -(l ^ 2 * (c * Real.sin (l * θ))) := by
  have h1 : ∀ φ, deriv (fun ψ ↦ c * Real.sin (l * ψ)) φ = c * l * Real.cos (l * φ) := fun φ ↦ by
    have hd : HasDerivAt (fun ψ ↦ c * Real.sin (l * ψ))
        (c * (Real.cos (l * φ) * (l * 1))) φ :=
      (((hasDerivAt_id φ).const_mul l).sin).const_mul c
    rw [hd.deriv]; ring
  rw [show (fun φ ↦ deriv (fun ψ ↦ c * Real.sin (l * ψ)) φ) =
      fun φ ↦ c * l * Real.cos (l * φ) from funext h1]
  have hd2 : HasDerivAt (fun φ ↦ c * l * Real.cos (l * φ))
      (c * l * (-Real.sin (l * θ) * (l * 1))) θ :=
    (((hasDerivAt_id θ).const_mul l).cos).const_mul (c * l)
  rw [hd2.deriv]; ring

private theorem deriv_mul_const_fun (f : ℝ → ℝ) (a : ℝ) :
    (fun s ↦ deriv (fun t ↦ f t * a) s) = fun s ↦ deriv f s * a :=
  funext fun _ ↦ deriv_mul_const_field a

/-- Separated cosine mode `f(r) cos(l θ)` satisfies the polar modified Helmholtz equation when `f`
satisfies the order-`l` modified Bessel ODE. -/
theorem polarModifiedHelmholtz_mul_cos {f : ℝ → ℝ} {l r θ : ℝ} (hr : r ≠ 0)
    (hf1 : DifferentiableAt ℝ (deriv f) r)
    (hode : r ^ 2 * deriv (deriv f) r + r * deriv f r - (r ^ 2 + l ^ 2) * f r = 0) :
    polarModifiedHelmholtz (fun s φ ↦ f s * Real.cos (l * φ)) r θ = 0 := by
  have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ f t * Real.cos (l * θ)) s) r := by
    rw [deriv_mul_const_fun]; exact hf1.mul_const _
  have hsq := sq_mul_polarModifiedHelmholtz (σ := fun s φ ↦ f s * Real.cos (l * φ)) hr hdiff
  rw [deriv_mul_const_fun, deriv_mul_const_field, deriv_mul_const_field,
    deriv_deriv_const_mul_cos] at hsq
  have hzero : r ^ 2 * polarModifiedHelmholtz (fun s φ ↦ f s * Real.cos (l * φ)) r θ = 0 := by
    rw [hsq]
    linear_combination Real.cos (l * θ) * hode
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hr)

/-- Separated sine mode `f(r) sin(l θ)` satisfies the polar modified Helmholtz equation when `f`
satisfies the order-`l` modified Bessel ODE. -/
theorem polarModifiedHelmholtz_mul_sin {f : ℝ → ℝ} {l r θ : ℝ} (hr : r ≠ 0)
    (hf1 : DifferentiableAt ℝ (deriv f) r)
    (hode : r ^ 2 * deriv (deriv f) r + r * deriv f r - (r ^ 2 + l ^ 2) * f r = 0) :
    polarModifiedHelmholtz (fun s φ ↦ f s * Real.sin (l * φ)) r θ = 0 := by
  have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ f t * Real.sin (l * θ)) s) r := by
    rw [deriv_mul_const_fun]; exact hf1.mul_const _
  have hsq := sq_mul_polarModifiedHelmholtz (σ := fun s φ ↦ f s * Real.sin (l * φ)) hr hdiff
  rw [deriv_mul_const_fun, deriv_mul_const_field, deriv_mul_const_field,
    deriv_deriv_const_mul_sin] at hsq
  have hzero : r ^ 2 * polarModifiedHelmholtz (fun s φ ↦ f s * Real.sin (l * φ)) r θ = 0 := by
    rw [hsq]
    linear_combination Real.sin (l * θ) * hode
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hr)

/-- Separated cosine mode `f(r) cos(l θ)` is polar-harmonic when `f` satisfies the Euler ODE
`r^2 f'' + r f' - l^2 f = 0`. -/
theorem polarLaplacian_mul_cos {f : ℝ → ℝ} {l r θ : ℝ} (hr : r ≠ 0)
    (hf1 : DifferentiableAt ℝ (deriv f) r)
    (hode : r ^ 2 * deriv (deriv f) r + r * deriv f r - l ^ 2 * f r = 0) :
    polarLaplacian (fun s φ ↦ f s * Real.cos (l * φ)) r θ = 0 := by
  have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ f t * Real.cos (l * θ)) s) r := by
    rw [deriv_mul_const_fun]; exact hf1.mul_const _
  have hexp := polarLaplacian_eq_expanded (u := fun s φ ↦ f s * Real.cos (l * φ)) hr hdiff
  rw [deriv_mul_const_fun, deriv_mul_const_field, deriv_mul_const_field,
    deriv_deriv_const_mul_cos] at hexp
  rw [hexp]
  have hzero : r ^ 2 * (deriv (deriv f) r * Real.cos (l * θ) +
      r⁻¹ * (deriv f r * Real.cos (l * θ)) +
      r⁻¹ ^ 2 * -(l ^ 2 * (f r * Real.cos (l * θ)))) = 0 := by
    have hcalc : r ^ 2 * (deriv (deriv f) r * Real.cos (l * θ) +
        r⁻¹ * (deriv f r * Real.cos (l * θ)) +
        r⁻¹ ^ 2 * -(l ^ 2 * (f r * Real.cos (l * θ)))) =
        (r ^ 2 * deriv (deriv f) r + r * deriv f r - l ^ 2 * f r) * Real.cos (l * θ) := by
      field_simp [hr]; ring
    rw [hcalc, hode, zero_mul]
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hr)

private theorem differentiableAt_deriv_besselI (ν : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (Real.besselI ν)) r := by
  refine ((((Real.hasDerivAt_besselI (ν - 1) hr).differentiableAt).add
    ((Real.hasDerivAt_besselI (ν + 1) hr).differentiableAt)).div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hr] with s hs
  exact Real.deriv_besselI_eq_add_div ν hs

private theorem differentiableAt_deriv_besselK (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (Real.besselK ν)) r := by
  refine (((((Real.hasDerivAt_besselK (ν - 1) hr).differentiableAt).add
    ((Real.hasDerivAt_besselK (ν + 1) hr).differentiableAt)).neg).div_const
      2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  exact Real.deriv_besselK_eq_neg_add_div ν hs

/-- `I_l(r) cos(l θ)` solves the polar modified Helmholtz equation for `r ≠ 0`. -/
theorem polarModifiedHelmholtz_besselI_cos (l : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarModifiedHelmholtz (fun s φ ↦ Real.besselI l s * Real.cos (l * φ)) r θ = 0 :=
  polarModifiedHelmholtz_mul_cos hr (differentiableAt_deriv_besselI l hr)
    (Real.sq_mul_deriv_deriv_besselI_sub l hr)

/-- `K_l(r) cos(l θ)` solves the polar modified Helmholtz equation for `r > 0`. -/
theorem polarModifiedHelmholtz_besselK_cos (l : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarModifiedHelmholtz (fun s φ ↦ Real.besselK l s * Real.cos (l * φ)) r θ = 0 :=
  polarModifiedHelmholtz_mul_cos hr.ne' (differentiableAt_deriv_besselK l hr)
    (Real.sq_mul_deriv_deriv_besselK_sub l hr)

/-- `I_l(r) sin(l θ)` solves the polar modified Helmholtz equation for `r ≠ 0`. -/
theorem polarModifiedHelmholtz_besselI_sin (l : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarModifiedHelmholtz (fun s φ ↦ Real.besselI l s * Real.sin (l * φ)) r θ = 0 :=
  polarModifiedHelmholtz_mul_sin hr (differentiableAt_deriv_besselI l hr)
    (Real.sq_mul_deriv_deriv_besselI_sub l hr)

/-- `K_l(r) sin(l θ)` solves the polar modified Helmholtz equation for `r > 0`. -/
theorem polarModifiedHelmholtz_besselK_sin (l : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarModifiedHelmholtz (fun s φ ↦ Real.besselK l s * Real.sin (l * φ)) r θ = 0 :=
  polarModifiedHelmholtz_mul_sin hr.ne' (differentiableAt_deriv_besselK l hr)
    (Real.sq_mul_deriv_deriv_besselK_sub l hr)

/-- Radial mode `I₀(r)` solves the polar modified Helmholtz equation for `r ≠ 0`. -/
theorem polarModifiedHelmholtz_besselI_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarModifiedHelmholtz (fun s _ ↦ Real.besselI 0 s) r θ = 0 := by
  simpa using polarModifiedHelmholtz_besselI_cos 0 hr θ

/-- Radial mode `K₀(r)` solves the polar modified Helmholtz equation for `r > 0`. -/
theorem polarModifiedHelmholtz_besselK_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarModifiedHelmholtz (fun s _ ↦ Real.besselK 0 s) r θ = 0 := by
  simpa using polarModifiedHelmholtz_besselK_cos 0 hr θ

/-- Constant mode `c` is polar-harmonic. -/
theorem polarLaplacian_const (c r θ : ℝ) : polarLaplacian (fun _ _ ↦ c) r θ = 0 := by
  simp [polarLaplacian_apply]

/-- Radial logarithmic mode `log r` is polar-harmonic for `r ≠ 0`. -/
theorem polarLaplacian_log {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarLaplacian (fun s _ ↦ Real.log s) r θ = 0 := by
  have hEq : (fun s ↦ s * deriv Real.log s) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [Real.deriv_log, mul_inv_cancel₀ hs]
  rw [polarLaplacian_apply, hEq.deriv_eq]; simp

/-- Regular harmonic mode `r^l cos(l θ)` is polar-harmonic for `r ≠ 0`. -/
theorem polarLaplacian_pow_cos (l : ℕ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarLaplacian (fun s φ ↦ s ^ l * Real.cos ((l : ℝ) * φ)) r θ = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ s ^ l) = fun s ↦ (l : ℝ) * s ^ (l - 1) :=
    funext fun s ↦ (hasDerivAt_pow l s).deriv
  have hd2_at : HasDerivAt (deriv (fun s : ℝ ↦ s ^ l))
      ((l : ℝ) * ((l - 1 : ℕ) * r ^ (l - 1 - 1))) r := by
    rw [hd1]; exact (hasDerivAt_pow (l - 1) r).const_mul (l : ℝ)
  refine polarLaplacian_mul_cos hr hd2_at.differentiableAt ?_
  rw [hd2_at.deriv, hd1]
  cases l with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Singular harmonic mode `r^{-l} cos(l θ)` is polar-harmonic for `r ≠ 0`. -/
theorem polarLaplacian_zpow_neg_cos (l : ℕ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarLaplacian (fun s φ ↦ s ^ (-(l : ℤ)) * Real.cos ((l : ℝ) * φ)) r θ = 0 := by
  have hd1 : ∀ᶠ s in 𝓝 r, deriv (fun t : ℝ ↦ t ^ (-(l : ℤ))) s =
      ((-(l : ℤ) : ℤ) : ℝ) * s ^ (-(l : ℤ) - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact (hasDerivAt_zpow (-(l : ℤ)) s (Or.inl hs)).deriv
  have hd2 : HasDerivAt (deriv (fun t : ℝ ↦ t ^ (-(l : ℤ))))
      (((-(l : ℤ) : ℤ) : ℝ) * (((-(l : ℤ) - 1 : ℤ) : ℝ) * r ^ (-(l : ℤ) - 1 - 1))) r :=
    ((hasDerivAt_zpow (-(l : ℤ) - 1) r (Or.inl hr)).const_mul _).congr_of_eventuallyEq hd1
  refine polarLaplacian_mul_cos hr hd2.differentiableAt ?_
  rw [hd2.deriv, hd1.self_of_nhds]
  have h1 : r ^ (2 : ℤ) * r ^ (-(l : ℤ) - 1 - 1) = r ^ (-(l : ℤ)) := by
    rw [← zpow_add₀ hr]; congr 1; omega
  have h2 : r * r ^ (-(l : ℤ) - 1) = r ^ (-(l : ℤ)) := by
    have h : r ^ (1 : ℤ) * r ^ (-(l : ℤ) - 1) = r ^ (-(l : ℤ)) := by
      rw [← zpow_add₀ hr]; congr 1; omega
    simpa [zpow_one] using h
  rw [show r ^ 2 * (((-(l : ℤ) : ℤ) : ℝ) * (((-(l : ℤ) - 1 : ℤ) : ℝ) * r ^ (-(l : ℤ) - 1 - 1))) +
        r * (((-(l : ℤ) : ℤ) : ℝ) * r ^ (-(l : ℤ) - 1)) - (l : ℝ) ^ 2 * r ^ (-(l : ℤ)) =
      (((-(l : ℤ) : ℤ) : ℝ) * ((-(l : ℤ) - 1 : ℤ) : ℝ)) *
          (r ^ (2 : ℤ) * r ^ (-(l : ℤ) - 1 - 1)) +
        ((-(l : ℤ) : ℤ) : ℝ) * (r * r ^ (-(l : ℤ) - 1)) - (l : ℝ) ^ 2 * r ^ (-(l : ℤ)) by
      rw [zpow_two]; ring, h1, h2]
  push_cast; ring

/-- Complex Fourier mode modified Helmholtz separation identity: if `σ₀` satisfies the order-`0`
modified Bessel ODE and `σ₁` satisfies the order-`l` modified Bessel ODE, then
`σ(r, θ) = σ₀(r) + δ e^{i l θ} σ₁(r)` satisfies `(r^2 ∂_r^2 + r ∂_r + ∂_θ^2 - r^2) σ = 0`. -/
theorem complex_mode_modifiedHelmholtz {σ₀ σ₁ : ℝ → ℝ} {l δ r θ : ℝ}
    (hσ₀_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ σ₀ s)
    (hσ₀_d2 : DifferentiableAt ℝ (deriv σ₀) r)
    (hσ₁_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ σ₁ s)
    (hσ₁_d2 : DifferentiableAt ℝ (deriv σ₁) r)
    (hode₀ : r ^ 2 * deriv (deriv σ₀) r + r * deriv σ₀ r - r ^ 2 * σ₀ r = 0)
    (hode₁ : r ^ 2 * deriv (deriv σ₁) r + r * deriv σ₁ r - (r ^ 2 + l ^ 2) * σ₁ r = 0) :
    let σ : ℝ → ℝ → ℂ := fun s φ ↦
      (σ₀ s : ℂ) + (δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (φ : ℂ)) * (σ₁ s : ℂ);
    (r : ℂ) ^ 2 * deriv (fun s ↦ deriv (fun t ↦ σ t θ) s) r +
        (r : ℂ) * deriv (fun t ↦ σ t θ) r +
        deriv (fun φ ↦ deriv (fun ψ ↦ σ r ψ) φ) θ - (r : ℂ) ^ 2 * σ r θ = 0 := by
  dsimp only
  set e : ℂ := (δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (θ : ℂ))
  have hd_r_ev : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (σ₀ t : ℂ) + e * (σ₁ t : ℂ)) s) =ᶠ[𝓝 r]
      fun s : ℝ ↦ ((deriv σ₀ s : ℝ) : ℂ) + e * ((deriv σ₁ s : ℝ) : ℂ) := by
    filter_upwards [hσ₀_ev, hσ₁_ev] with s hs0 hs1
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hs0.hasDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hs1.hasDerivAt).const_mul e)).deriv
  have hd_r2 : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (σ₀ t : ℂ) + e * (σ₁ t : ℂ)) s) r =
      ((deriv (deriv σ₀) r : ℝ) : ℂ) + e * ((deriv (deriv σ₁) r : ℝ) : ℂ) := by
    rw [hd_r_ev.deriv_eq]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hσ₀_d2.hasDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hσ₁_d2.hasDerivAt).const_mul e)).deriv
  have hlin_θ : ∀ φ : ℝ,
      HasDerivAt (fun ψ : ℝ ↦ Complex.I * (l : ℂ) * (ψ : ℂ)) (Complex.I * (l : ℂ)) φ := fun φ ↦ by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_id φ)).const_mul (Complex.I * (l : ℂ))
  have hd_θ1 : ∀ φ : ℝ,
      deriv (fun ψ : ℝ ↦
        (σ₀ r : ℂ) + (δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (ψ : ℂ)) * (σ₁ r : ℂ)) φ =
      (Complex.I * (l : ℂ)) *
        ((δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (φ : ℂ)) * (σ₁ r : ℂ)) := fun φ ↦ by
    rw [((((hlin_θ φ).cexp.const_mul (δ : ℂ)).mul_const (σ₁ r : ℂ)).const_add (σ₀ r : ℂ)).deriv]
    ring
  have hd_θ2 : deriv (fun φ : ℝ ↦
      deriv (fun ψ : ℝ ↦
        (σ₀ r : ℂ) + (δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (ψ : ℂ)) * (σ₁ r : ℂ)) φ) θ =
      -(l : ℂ) ^ 2 * (e * (σ₁ r : ℂ)) := by
    rw [show (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦
        (σ₀ r : ℂ) + (δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (ψ : ℂ)) * (σ₁ r : ℂ)) φ) =
        fun φ : ℝ ↦ (Complex.I * (l : ℂ)) *
          ((δ : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (φ : ℂ)) * (σ₁ r : ℂ)) from funext hd_θ1]
    rw [((((hlin_θ θ).cexp.const_mul (δ : ℂ)).mul_const (σ₁ r : ℂ)).const_mul
      (Complex.I * (l : ℂ))).deriv]
    linear_combination (l : ℂ) ^ 2 * (e * (σ₁ r : ℂ)) * Complex.I_sq
  have hd_r1 : deriv (fun t : ℝ ↦ (σ₀ t : ℂ) + e * (σ₁ t : ℂ)) r =
      ((deriv σ₀ r : ℝ) : ℂ) + e * ((deriv σ₁ r : ℝ) : ℂ) := hd_r_ev.self_of_nhds
  rw [hd_r2, hd_r1, hd_θ2]
  linear_combination (by exact_mod_cast hode₀ :
      (r : ℂ) ^ 2 * ((deriv (deriv σ₀) r : ℝ) : ℂ) + (r : ℂ) * ((deriv σ₀ r : ℝ) : ℂ) -
        (r : ℂ) ^ 2 * (σ₀ r : ℂ) = 0) +
    e * (by exact_mod_cast hode₁ :
      (r : ℂ) ^ 2 * ((deriv (deriv σ₁) r : ℝ) : ℂ) + (r : ℂ) * ((deriv σ₁ r : ℝ) : ℂ) -
        ((r : ℂ) ^ 2 + (l : ℂ) ^ 2) * (σ₁ r : ℂ) = 0)

/-! ### Radial Nutrient System and Closed-Form Coefficients `(A₁, A₂)` -/

/-- Common denominator for the radial nutrient coefficients `A₁` and `A₂`. -/
def denomA (R₀ R β : ℝ) : ℝ :=
  Real.besselK 0 R₀ * (β * Real.besselI 0 R + Real.besselI 1 R) +
    Real.besselI 0 R₀ * (Real.besselK 1 R - β * Real.besselK 0 R)

/-- Definitional unfolding of `denomA`. -/
theorem denomA_def :
    denomA = fun R₀ R β ↦
      Real.besselK 0 R₀ * (β * Real.besselI 0 R + Real.besselI 1 R) +
        Real.besselI 0 R₀ * (Real.besselK 1 R - β * Real.besselK 0 R) := by rfl

/-- Pointwise evaluation of `denomA`. -/
@[simp]
theorem denomA_apply (R₀ R β : ℝ) :
    denomA R₀ R β =
      Real.besselK 0 R₀ * (β * Real.besselI 0 R + Real.besselI 1 R) +
        Real.besselI 0 R₀ * (Real.besselK 1 R - β * Real.besselK 0 R) := by rfl

/-- Closed-form radial nutrient coefficient `A₁`. -/
def coeffA1 (σ_u R₀ R β : ℝ) : ℝ :=
  (σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) + β * Real.besselK 0 R₀) / denomA R₀ R β

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def :
    coeffA1 = fun σ_u R₀ R β ↦
      (σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) + β * Real.besselK 0 R₀) /
        denomA R₀ R β := by rfl

/-- Pointwise evaluation of `coeffA1`. -/
@[simp]
theorem coeffA1_apply (σ_u R₀ R β : ℝ) :
    coeffA1 σ_u R₀ R β =
      (σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) + β * Real.besselK 0 R₀) /
        denomA R₀ R β := by rfl

/-- Closed-form radial nutrient coefficient `A₂`. -/
def coeffA2 (σ_u R₀ R β : ℝ) : ℝ :=
  (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R) - β * Real.besselI 0 R₀) / denomA R₀ R β

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def :
    coeffA2 = fun σ_u R₀ R β ↦
      (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R) - β * Real.besselI 0 R₀) /
        denomA R₀ R β := by rfl

/-- Pointwise evaluation of `coeffA2`. -/
@[simp]
theorem coeffA2_apply (σ_u R₀ R β : ℝ) :
    coeffA2 σ_u R₀ R β =
      (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R) - β * Real.besselI 0 R₀) /
        denomA R₀ R β := by rfl

/-- Strict positivity of `K_ν(R₀) I_ν(R) - I_ν(R₀) K_ν(R)` for `ν ≥ 0` and `0 < R₀ < R`. -/
theorem besselK_mul_besselI_sub_pos {ν R₀ R : ℝ} (hν : 0 ≤ ν) (hR₀ : 0 < R₀) (hR : R₀ < R) :
    0 < Real.besselK ν R₀ * Real.besselI ν R - Real.besselI ν R₀ * Real.besselK ν R := by
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hI_lt : Real.besselI ν R₀ < Real.besselI ν R := besselI_strictMonoOn hν hR₀ hRpos hR
  have hK_lt : Real.besselK ν R < Real.besselK ν R₀ := besselK_strictAntiOn ν hR₀ hRpos hR
  nlinarith [Real.besselI_pos (ν := ν) (by linarith) hR₀,
    Real.besselK_pos ν hR₀, Real.besselK_pos ν hRpos]

/-- Strict positivity of `denomA R₀ R β` for `0 < R₀ < R` and `0 ≤ β`. -/
theorem denomA_pos {R₀ R β : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    0 < denomA R₀ R β := by
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hcross := besselK_mul_besselI_sub_pos le_rfl hR₀ hR
  have hrew : denomA R₀ R β =
      β * (Real.besselK 0 R₀ * Real.besselI 0 R - Real.besselI 0 R₀ * Real.besselK 0 R) +
        (Real.besselK 0 R₀ * Real.besselI 1 R + Real.besselI 0 R₀ * Real.besselK 1 R) := by
    simp only [denomA_apply]; ring
  rw [hrew]
  nlinarith [Real.besselI_pos (ν := 1) (by norm_num) hRpos, Real.besselK_pos 1 hRpos,
    Real.besselI_pos (ν := 0) (by norm_num) hR₀, Real.besselK_pos 0 hR₀]

/-- `(coeffA1, coeffA2)` satisfies `A₁ I₀(R₀) + A₂ K₀(R₀) = σ_u`. -/
theorem coeffA_satisfies_dirichlet {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    coeffA1 σ_u R₀ R β * Real.besselI 0 R₀ + coeffA2 σ_u R₀ R β * Real.besselK 0 R₀ = σ_u := by
  have hd : denomA R₀ R β ≠ 0 := (denomA_pos hR₀ hR hβ).ne'
  simp only [coeffA1_apply, coeffA2_apply]; field_simp [hd]; simp only [denomA_apply]; ring

/-- `(coeffA1, coeffA2)` satisfies `A₁ I₁(R) - A₂ K₁(R) = β (1 - A₁ I₀(R) - A₂ K₀(R))`. -/
theorem coeffA_satisfies_robin {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R =
      β * (1 - coeffA1 σ_u R₀ R β * Real.besselI 0 R - coeffA2 σ_u R₀ R β * Real.besselK 0 R) := by
  have hd : denomA R₀ R β ≠ 0 := (denomA_pos hR₀ hR hβ).ne'
  simp only [coeffA1_apply, coeffA2_apply]; field_simp [hd]; simp only [denomA_apply]; ring

/-- `(coeffA1, coeffA2)` is the unique solution of the radial Dirichlet/Robin nutrient system. -/
theorem radial_nutrient_system_iff {σ_u R₀ R β a₁ a₂ : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    (a₁ * Real.besselI 0 R₀ + a₂ * Real.besselK 0 R₀ = σ_u ∧
      a₁ * Real.besselI 1 R - a₂ * Real.besselK 1 R =
        β * (1 - a₁ * Real.besselI 0 R - a₂ * Real.besselK 0 R)) ↔
      (a₁ = coeffA1 σ_u R₀ R β ∧ a₂ = coeffA2 σ_u R₀ R β) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hd : denomA R₀ R β ≠ 0 := (denomA_pos hR₀ hR hβ).ne'
    have h2' : a₁ * (β * Real.besselI 0 R + Real.besselI 1 R) -
        a₂ * (Real.besselK 1 R - β * Real.besselK 0 R) = β := by linarith
    constructor
    · rw [coeffA1_apply, eq_div_iff hd]; simp only [denomA_apply]
      linear_combination (Real.besselK 1 R - β * Real.besselK 0 R) * h1 +
        Real.besselK 0 R₀ * h2'
    · rw [coeffA2_apply, eq_div_iff hd]; simp only [denomA_apply]
      linear_combination (β * Real.besselI 0 R + Real.besselI 1 R) * h1 -
        Real.besselI 0 R₀ * h2'
  · rintro ⟨rfl, rfl⟩
    exact ⟨coeffA_satisfies_dirichlet hR₀ hR hβ, coeffA_satisfies_robin hR₀ hR hβ⟩

/-- Divergence `K₀(x) → +∞` as `x → 0+`. -/
theorem tendsto_besselK_zero_nhdsGT_zero : Tendsto (Real.besselK 0) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set T : ℝ := max (M * Real.exp 1) 1
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTM : M ≤ T * Real.exp (-1) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (M * Real.exp 1) 1) (Real.exp_pos (-1)).le
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    linarith [show M * Real.exp 1 * Real.exp (-1) = M by rw [mul_assoc, hexp, mul_one]]
  have hcosh_pos : 0 < Real.cosh T := Real.cosh_pos T
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hcosh_pos)] with x hx
  have hxle : x * Real.cosh T ≤ 1 := by
    simpa [inv_mul_cancel₀ hcosh_pos.ne'] using
      mul_le_mul_of_nonneg_right hx.2.le hcosh_pos.le
  have hint_Ioi := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx.1
  have hmono_on : ∫ _ in Ioc 0 T, Real.exp (-1) ≤
      ∫ t in Ioc 0 T, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    simp only [zero_mul, Real.cosh_zero, mul_one]
    apply Real.exp_le_exp.mpr
    have hct : Real.cosh t ≤ Real.cosh T := by
      have hge : 1 ≤ Real.exp t * Real.exp T := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith [ht.1, hTpos]
      have hdiff : Real.cosh T - Real.cosh t =
          (Real.exp T - Real.exp t) * (Real.exp t * Real.exp T - 1) /
            (2 * (Real.exp t * Real.exp T)) := by
        rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos t).ne', (Real.exp_pos T).ne']; ring
      have hnn : 0 ≤ Real.cosh T - Real.cosh t := by
        rw [hdiff]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ht.2))
          (sub_nonneg.mpr hge)) (by positivity)
      linarith
    linarith [le_trans (mul_le_mul_of_nonneg_left hct hx.1.le) hxle]
  have hmono_set : ∫ t in Ioc 0 T, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) ≤
      ∫ t in Ioi 0, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) :=
    setIntegral_mono_set hint_Ioi
      (Eventually.of_forall fun t ↦ by
        positivity [Real.exp_pos (-x * Real.cosh t), Real.cosh_pos (0 * t)])
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hval : ∫ _ in Ioc 0 T, Real.exp (-1) = T * Real.exp (-1) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hTpos.le), sub_zero, smul_eq_mul]
  rw [Real.besselK_def]; linarith

private theorem tendsto_besselI_nat_nhdsGT_zero (n : ℕ) :
    Tendsto (fun R₀ ↦ Real.besselI (n : ℝ) R₀) (𝓝[>] 0) (𝓝 (Real.besselI (n : ℝ) 0)) :=
  ((Real.continuous_besselI_natCast n).continuousAt (x := (0 : ℝ))).tendsto.mono_left
    nhdsWithin_le_nhds

private theorem tendsto_denomA_div_besselK0_nhdsGT_zero (R β : ℝ) :
    Tendsto (fun R₀ ↦ denomA R₀ R β / Real.besselK 0 R₀) (𝓝[>] 0)
      (𝓝 (β * Real.besselI 0 R + Real.besselI 1 R)) := by
  have hKinv : Tendsto (fun R₀ ↦ (Real.besselK 0 R₀)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_besselK_zero_nhdsGT_zero
  have hI0 : Tendsto (fun R₀ ↦ Real.besselI 0 R₀) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.besselI_zero] using tendsto_besselI_nat_nhdsGT_zero 0
  have h : Tendsto
      (fun R₀ ↦ (β * Real.besselI 0 R + Real.besselI 1 R) +
        Real.besselI 0 R₀ * (Real.besselK 0 R₀)⁻¹ * (Real.besselK 1 R - β * Real.besselK 0 R))
      (𝓝[>] 0) (𝓝 (β * Real.besselI 0 R + Real.besselI 1 R)) := by
    simpa using ((hI0.mul hKinv).mul_const (Real.besselK 1 R - β * Real.besselK 0 R)).const_add _
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
  have hKne : Real.besselK 0 R₀ ≠ 0 := (Real.besselK_pos 0 hR₀).ne'
  simp only [denomA_apply]; field_simp [hKne]

/-- Vanishing-core limit `A₁ → 1 / (I₀(R) + I₁(R) / β)` as `R₀ → 0+` for `R > 0`, `β > 0`. -/
theorem tendsto_coeffA1_nhdsGT_zero (σ_u : ℝ) {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ coeffA1 σ_u R₀ R β) (𝓝[>] 0)
      (𝓝 (1 / (Real.besselI 0 R + Real.besselI 1 R / β))) := by
  have hKinv : Tendsto (fun R₀ ↦ (Real.besselK 0 R₀)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_besselK_zero_nhdsGT_zero
  have hdpos : 0 < β * Real.besselI 0 R + Real.besselI 1 R := by
    have h1 := Real.besselI_zero_left_pos R
    have h2 := Real.besselI_pos (ν := 1) (by norm_num) hR
    positivity
  have hnum : Tendsto
      (fun R₀ ↦ (σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) + β * Real.besselK 0 R₀) /
        Real.besselK 0 R₀) (𝓝[>] 0) (𝓝 β) := by
    have h : Tendsto
        (fun R₀ ↦ σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) * (Real.besselK 0 R₀)⁻¹ + β)
        (𝓝[>] 0) (𝓝 β) := by
      simpa using (hKinv.const_mul (σ_u * (Real.besselK 1 R - β * Real.besselK 0 R))).add_const β
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
    field_simp [(Real.besselK_pos 0 hR₀).ne']
  have hlim : β / (β * Real.besselI 0 R + Real.besselI 1 R) =
      1 / (Real.besselI 0 R + Real.besselI 1 R / β) := by
    have hi0 := Real.besselI_zero_left_pos R
    have hi1 := Real.besselI_pos (ν := 1) (by norm_num) hR
    have h1 : Real.besselI 0 R + Real.besselI 1 R / β ≠ 0 := by positivity
    field_simp [hβ.ne', hdpos.ne', h1]
  rw [← hlim]
  refine (hnum.div (tendsto_denomA_div_besselK0_nhdsGT_zero R β) hdpos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
  simp only [Pi.div_apply, coeffA1_apply, div_div_div_cancel_right₀ (Real.besselK_pos 0 hR₀).ne']

/-- Vanishing-core limit `A₂ → 0` as `R₀ → 0+` for `R > 0`, `β > 0`. -/
theorem tendsto_coeffA2_nhdsGT_zero (σ_u : ℝ) {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ coeffA2 σ_u R₀ R β) (𝓝[>] 0) (𝓝 0) := by
  have hKinv : Tendsto (fun R₀ ↦ (Real.besselK 0 R₀)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_besselK_zero_nhdsGT_zero
  have hI0 : Tendsto (fun R₀ ↦ Real.besselI 0 R₀) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.besselI_zero] using tendsto_besselI_nat_nhdsGT_zero 0
  have hdpos : 0 < β * Real.besselI 0 R + Real.besselI 1 R := by
    have h1 := Real.besselI_zero_left_pos R
    have h2 := Real.besselI_pos (ν := 1) (by norm_num) hR
    positivity
  have hnum : Tendsto
      (fun R₀ ↦ (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R) - β * Real.besselI 0 R₀) /
        Real.besselK 0 R₀) (𝓝[>] 0) (𝓝 0) := by
    have h := ((hI0.const_mul β).const_sub
      (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R))).mul hKinv
    simpa [div_eq_mul_inv] using h
  have hquot := hnum.div (tendsto_denomA_div_besselK0_nhdsGT_zero R β) hdpos.ne'
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
  simp only [Pi.div_apply, coeffA2_apply, div_div_div_cancel_right₀ (Real.besselK_pos 0 hR₀).ne']

private theorem tendsto_denomA_div_beta_atTop (R₀ R : ℝ) :
    Tendsto (fun β ↦ denomA R₀ R β / β) atTop
      (𝓝 (Real.besselK 0 R₀ * Real.besselI 0 R - Real.besselI 0 R₀ * Real.besselK 0 R)) := by
  have h : Tendsto
      (fun β ↦ (Real.besselK 0 R₀ * Real.besselI 0 R - Real.besselI 0 R₀ * Real.besselK 0 R) +
        (Real.besselK 0 R₀ * Real.besselI 1 R + Real.besselI 0 R₀ * Real.besselK 1 R) * β⁻¹)
      atTop (𝓝 (Real.besselK 0 R₀ * Real.besselI 0 R - Real.besselI 0 R₀ * Real.besselK 0 R)) := by
    simpa using (tendsto_inv_atTop_zero.const_mul
      (Real.besselK 0 R₀ * Real.besselI 1 R + Real.besselI 0 R₀ * Real.besselK 1 R)).const_add _
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [denomA_apply]; field_simp [hβ.ne']; ring

/-- Dirichlet limit of `A₁` as `β → +∞` for `0 < R₀ < R`. -/
theorem tendsto_coeffA1_atTop (σ_u : ℝ) {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) :
    Tendsto (fun β ↦ coeffA1 σ_u R₀ R β) atTop
      (𝓝 ((Real.besselK 0 R₀ - σ_u * Real.besselK 0 R) /
        (Real.besselK 0 R₀ * Real.besselI 0 R - Real.besselI 0 R₀ * Real.besselK 0 R))) := by
  have hcross := besselK_mul_besselI_sub_pos le_rfl hR₀ hR
  have hnum : Tendsto
      (fun β ↦ (σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) + β * Real.besselK 0 R₀) / β)
      atTop (𝓝 (Real.besselK 0 R₀ - σ_u * Real.besselK 0 R)) := by
    have h : Tendsto
        (fun β ↦ Real.besselK 0 R₀ - σ_u * Real.besselK 0 R + σ_u * Real.besselK 1 R * β⁻¹)
        atTop (𝓝 (Real.besselK 0 R₀ - σ_u * Real.besselK 0 R)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (σ_u * Real.besselK 1 R)).const_add _
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    field_simp [hβ.ne']; ring
  refine (hnum.div (tendsto_denomA_div_beta_atTop R₀ R) hcross.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [Pi.div_apply, coeffA1_apply, div_div_div_cancel_right₀ hβ.ne']

/-- Dirichlet limit of `A₂` as `β → +∞` for `0 < R₀ < R`. -/
theorem tendsto_coeffA2_atTop (σ_u : ℝ) {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) :
    Tendsto (fun β ↦ coeffA2 σ_u R₀ R β) atTop
      (𝓝 ((σ_u * Real.besselI 0 R - Real.besselI 0 R₀) /
        (Real.besselK 0 R₀ * Real.besselI 0 R - Real.besselI 0 R₀ * Real.besselK 0 R))) := by
  have hcross := besselK_mul_besselI_sub_pos le_rfl hR₀ hR
  have hnum : Tendsto
      (fun β ↦ (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R) - β * Real.besselI 0 R₀) / β)
      atTop (𝓝 (σ_u * Real.besselI 0 R - Real.besselI 0 R₀)) := by
    have h : Tendsto
        (fun β ↦ σ_u * Real.besselI 0 R - Real.besselI 0 R₀ + σ_u * Real.besselI 1 R * β⁻¹)
        atTop (𝓝 (σ_u * Real.besselI 0 R - Real.besselI 0 R₀)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (σ_u * Real.besselI 1 R)).const_add _
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    field_simp [hβ.ne']; ring
  refine (hnum.div (tendsto_denomA_div_beta_atTop R₀ R) hcross.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [Pi.div_apply, coeffA2_apply, div_div_div_cancel_right₀ hβ.ne']

/-! ### First-Order Perturbed Nutrient System and Wronskian Reduction -/

/-- Radial-solution forcing combination in the first-order perturbed Robin boundary condition. -/
def pertSourceA (σ_u R₀ R β : ℝ) : ℝ :=
  coeffA1 σ_u R₀ R β * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
    coeffA2 σ_u R₀ R β * ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R)

/-- Definitional unfolding of `pertSourceA`. -/
theorem pertSourceA_def :
    pertSourceA = fun σ_u R₀ R β ↦
      coeffA1 σ_u R₀ R β * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
        coeffA2 σ_u R₀ R β * ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R) := by rfl

/-- Pointwise evaluation of `pertSourceA`. -/
@[simp]
theorem pertSourceA_apply (σ_u R₀ R β : ℝ) :
    pertSourceA σ_u R₀ R β =
      coeffA1 σ_u R₀ R β * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
        coeffA2 σ_u R₀ R β * ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R) := by rfl

/-- Common denominator for the first-order perturbed nutrient coefficients `B₁` and `B₂`. -/
def denomB (l : ℕ) (R₀ R β : ℝ) : ℝ :=
  Real.besselI (l : ℝ) R₀ *
      (((l : ℝ) - β * R) * Real.besselK (l : ℝ) R + R * Real.besselK ((l : ℝ) - 1) R) +
    Real.besselK (l : ℝ) R₀ *
      ((β * R - (l : ℝ)) * Real.besselI (l : ℝ) R + R * Real.besselI ((l : ℝ) - 1) R)

/-- Definitional unfolding of `denomB`. -/
theorem denomB_def :
    denomB = fun (l : ℕ) R₀ R β ↦
      Real.besselI (l : ℝ) R₀ *
          (((l : ℝ) - β * R) * Real.besselK (l : ℝ) R + R * Real.besselK ((l : ℝ) - 1) R) +
        Real.besselK (l : ℝ) R₀ *
          ((β * R - (l : ℝ)) * Real.besselI (l : ℝ) R + R * Real.besselI ((l : ℝ) - 1) R) := by
  rfl

/-- Pointwise evaluation of `denomB`. -/
@[simp]
theorem denomB_apply (l : ℕ) (R₀ R β : ℝ) :
    denomB l R₀ R β =
      Real.besselI (l : ℝ) R₀ *
          (((l : ℝ) - β * R) * Real.besselK (l : ℝ) R + R * Real.besselK ((l : ℝ) - 1) R) +
        Real.besselK (l : ℝ) R₀ *
          ((β * R - (l : ℝ)) * Real.besselI (l : ℝ) R + R * Real.besselI ((l : ℝ) - 1) R) := by
  rfl

/-- Closed-form first-order perturbed nutrient coefficient `B₁`. -/
def coeffB1 (l : ℕ) (σ_u R₀ R β : ℝ) : ℝ :=
  -(Real.besselK (l : ℝ) R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β

/-- Definitional unfolding of `coeffB1`. -/
theorem coeffB1_def :
    coeffB1 = fun (l : ℕ) σ_u R₀ R β ↦
      -(Real.besselK (l : ℝ) R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β := by rfl

/-- Pointwise evaluation of `coeffB1`. -/
@[simp]
theorem coeffB1_apply (l : ℕ) (σ_u R₀ R β : ℝ) :
    coeffB1 l σ_u R₀ R β =
      -(Real.besselK (l : ℝ) R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β := by rfl

/-- Closed-form first-order perturbed nutrient coefficient `B₂`. -/
def coeffB2 (l : ℕ) (σ_u R₀ R β : ℝ) : ℝ :=
  (Real.besselI (l : ℝ) R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β

/-- Definitional unfolding of `coeffB2`. -/
theorem coeffB2_def :
    coeffB2 = fun (l : ℕ) σ_u R₀ R β ↦
      (Real.besselI (l : ℝ) R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β := by rfl

/-- Pointwise evaluation of `coeffB2`. -/
@[simp]
theorem coeffB2_apply (l : ℕ) (σ_u R₀ R β : ℝ) :
    coeffB2 l σ_u R₀ R β =
      (Real.besselI (l : ℝ) R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β := by rfl

/-- Strict positivity of `denomB l R₀ R β` for `0 < R₀ < R` and `0 ≤ β`. -/
theorem denomB_pos {l : ℕ} {R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    0 < denomB l R₀ R β := by
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hcross := besselK_mul_besselI_sub_pos hl0 hR₀ hR
  have hIderiv := mul_besselI_sub_one_sub_pos hl0 hRpos
  have hI₀ : 0 < Real.besselI l R₀ := Real.besselI_pos (by linarith) hR₀
  have hK₀ : 0 < Real.besselK l R₀ := Real.besselK_pos l hR₀
  have hKderiv : 0 < (l : ℝ) * Real.besselK l R + R * Real.besselK ((l : ℝ) - 1) R := by
    nlinarith [Real.besselK_pos l hRpos, Real.besselK_pos ((l : ℝ) - 1) hRpos]
  have ht1 : 0 ≤ β * R *
      (Real.besselK l R₀ * Real.besselI l R - Real.besselI l R₀ * Real.besselK l R) :=
    mul_nonneg (mul_nonneg hβ hRpos.le) hcross.le
  have hrew : denomB l R₀ R β =
      β * R * (Real.besselK l R₀ * Real.besselI l R - Real.besselI l R₀ * Real.besselK l R) +
      Real.besselK l R₀ * (R * Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * Real.besselI l R) +
      Real.besselI l R₀ * ((l : ℝ) * Real.besselK l R + R * Real.besselK ((l : ℝ) - 1) R) := by
    simp only [denomB_apply]; ring
  rw [hrew]
  linarith [mul_pos hK₀ hIderiv, mul_pos hI₀ hKderiv]

/-- `(coeffB1, coeffB2)` satisfies `B₁ I_l(R₀) + B₂ K_l(R₀) = 0`. -/
theorem coeffB_satisfies_dirichlet {l : ℕ} {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    coeffB1 l σ_u R₀ R β * Real.besselI l R₀ + coeffB2 l σ_u R₀ R β * Real.besselK l R₀ = 0 := by
  have hd : denomB l R₀ R β ≠ 0 := (denomB_pos hR₀ hR hβ).ne'
  simp only [coeffB1_apply, coeffB2_apply]; field_simp [hd]; ring

/-- `(coeffB1, coeffB2)` satisfies the first-order perturbed outer Robin boundary condition. -/
theorem coeffB_satisfies_robin {l : ℕ} {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    coeffB1 l σ_u R₀ R β * (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI l R) -
        coeffB2 l σ_u R₀ R β * (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) / R * Real.besselK l R) +
        coeffA1 σ_u R₀ R β * (Real.besselI 0 R - 1 / R * Real.besselI 1 R) +
        coeffA2 σ_u R₀ R β * (Real.besselK 0 R + 1 / R * Real.besselK 1 R) =
      -β * (coeffB1 l σ_u R₀ R β * Real.besselI l R + coeffB2 l σ_u R₀ R β * Real.besselK l R +
        coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R) := by
  have hd : denomB l R₀ R β ≠ 0 := (denomB_pos hR₀ hR hβ).ne'
  have hRne : R ≠ 0 := (lt_trans hR₀ hR).ne'
  simp only [coeffB1_apply, coeffB2_apply]; field_simp [hd, hRne]
  simp only [denomB_apply, pertSourceA_apply]; ring

/-- `(coeffB1, coeffB2)` is the unique solution of the first-order perturbed nutrient system. -/
theorem perturbed_nutrient_system_iff {l : ℕ} {σ_u R₀ R β b₁ b₂ : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    (b₁ * Real.besselI l R₀ + b₂ * Real.besselK l R₀ = 0 ∧
      b₁ * (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI l R) -
          b₂ * (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) / R * Real.besselK l R) +
          coeffA1 σ_u R₀ R β * (Real.besselI 0 R - 1 / R * Real.besselI 1 R) +
          coeffA2 σ_u R₀ R β * (Real.besselK 0 R + 1 / R * Real.besselK 1 R) =
        -β * (b₁ * Real.besselI l R + b₂ * Real.besselK l R +
          coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R)) ↔
      (b₁ = coeffB1 l σ_u R₀ R β ∧ b₂ = coeffB2 l σ_u R₀ R β) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hd : denomB l R₀ R β ≠ 0 := (denomB_pos hR₀ hR hβ).ne'
    have hRne : R ≠ 0 := (lt_trans hR₀ hR).ne'
    have h2' :
        b₁ * ((β * R - l) * Real.besselI l R + R * Real.besselI ((l : ℝ) - 1) R) -
          b₂ * (((l : ℝ) - β * R) * Real.besselK l R + R * Real.besselK ((l : ℝ) - 1) R) =
        -pertSourceA σ_u R₀ R β := by
      have hm := congrArg (fun t ↦ R * t) h2
      simp only [pertSourceA_apply]
      field_simp [hRne] at hm
      linarith
    constructor
    · rw [coeffB1_apply, eq_div_iff hd]; simp only [denomB_apply]
      linear_combination (((l : ℝ) - β * R) * Real.besselK l R +
        R * Real.besselK ((l : ℝ) - 1) R) * h1 + Real.besselK l R₀ * h2'
    · rw [coeffB2_apply, eq_div_iff hd]; simp only [denomB_apply]
      linear_combination ((β * R - l) * Real.besselI l R +
        R * Real.besselI ((l : ℝ) - 1) R) * h1 - Real.besselI l R₀ * h2'
  · rintro ⟨rfl, rfl⟩
    exact ⟨coeffB_satisfies_dirichlet hR₀ hR hβ, coeffB_satisfies_robin hR₀ hR hβ⟩

/-- Wronskian reduction of `denomA R₀ R β * pertSourceA σ_u R₀ R β` via
`I₀(R) K₁(R) + I₁(R) K₀(R) = 1 / R`. -/
theorem denomA_mul_pertSourceA {σ_u R₀ R β : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    denomA R₀ R β * pertSourceA σ_u R₀ R β =
      σ_u * (β * (1 / R - β) + 1) +
        β * Real.besselK 0 R₀ * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
        β * Real.besselI 0 R₀ * ((β * R - 1) * Real.besselK 1 R - R * Real.besselK 0 R) := by
  have hd : denomA R₀ R β ≠ 0 := (denomA_pos hR₀ hR hβ).ne'
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hW : Real.besselI 0 R * Real.besselK 1 R + Real.besselI 1 R * Real.besselK 0 R = 1 / R := by
    simpa using Real.besselI_mul_besselK_add_one_add 0 hRpos
  simp only [pertSourceA_apply, coeffA1_apply, coeffA2_apply]
  have hclear : denomA R₀ R β *
      ((σ_u * (Real.besselK 1 R - β * Real.besselK 0 R) + β * Real.besselK 0 R₀) / denomA R₀ R β *
          ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
        (σ_u * (β * Real.besselI 0 R + Real.besselI 1 R) - β * Real.besselI 0 R₀) / denomA R₀ R β *
          ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R)) =
      σ_u * (R + β - β ^ 2 * R) *
          (Real.besselI 0 R * Real.besselK 1 R + Real.besselI 1 R * Real.besselK 0 R) +
        β * Real.besselK 0 R₀ * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
        β * Real.besselI 0 R₀ * ((β * R - 1) * Real.besselK 1 R - R * Real.besselK 0 R) := by
    field_simp [hd]; ring
  rw [hclear, hW]
  have hRne : R ≠ 0 := hRpos.ne'
  field_simp [hRne]; ring

/-- Wronskian-reduced closed-form formula for `B₁` in terms of `denomA * denomB`. -/
theorem coeffB1_wronskian_eq (l : ℕ) {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    coeffB1 l σ_u R₀ R β =
      -(Real.besselK l R₀ *
          (σ_u * (β * (1 / R - β) + 1) +
            β * Real.besselK 0 R₀ * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
            β * Real.besselI 0 R₀ * ((β * R - 1) * Real.besselK 1 R - R * Real.besselK 0 R))) /
        (denomA R₀ R β * denomB l R₀ R β) := by
  have hd : denomA R₀ R β ≠ 0 := (denomA_pos hR₀ hR hβ).ne'
  rw [← denomA_mul_pertSourceA hR₀ hR hβ, coeffB1_apply]
  rw [show -(Real.besselK l R₀ * (denomA R₀ R β * pertSourceA σ_u R₀ R β)) =
      denomA R₀ R β * (-(Real.besselK l R₀ * pertSourceA σ_u R₀ R β)) by ring]
  exact (mul_div_mul_left _ _ hd).symm

/-- Wronskian-reduced closed-form formula for `B₂` in terms of `denomA * denomB`. -/
theorem coeffB2_wronskian_eq (l : ℕ) {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    coeffB2 l σ_u R₀ R β =
      -(Real.besselI l R₀ *
          (σ_u * (β ^ 2 - β / R - 1) +
            β * Real.besselK 0 R₀ *
              (Real.besselI 1 R - R * (β * Real.besselI 1 R + Real.besselI 0 R)) +
            β * Real.besselI 0 R₀ * ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R))) /
        (denomA R₀ R β * denomB l R₀ R β) := by
  have hd : denomA R₀ R β ≠ 0 := (denomA_pos hR₀ hR hβ).ne'
  have hneg :
      σ_u * (β ^ 2 - β / R - 1) +
        β * Real.besselK 0 R₀ *
          (Real.besselI 1 R - R * (β * Real.besselI 1 R + Real.besselI 0 R)) +
        β * Real.besselI 0 R₀ * ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R) =
      -(denomA R₀ R β * pertSourceA σ_u R₀ R β) := by
    rw [denomA_mul_pertSourceA hR₀ hR hβ]; ring
  rw [hneg, coeffB2_apply]
  rw [show -(Real.besselI l R₀ * -(denomA R₀ R β * pertSourceA σ_u R₀ R β)) =
      denomA R₀ R β * (Real.besselI l R₀ * pertSourceA σ_u R₀ R β) by ring]
  exact (mul_div_mul_left _ _ hd).symm

/-- Dirichlet limit of `B₁` as `β → +∞` for `0 < R₀ < R`. -/
theorem tendsto_coeffB1_atTop {l : ℕ} (σ_u : ℝ) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) :
    Tendsto (fun β ↦ coeffB1 l σ_u R₀ R β) atTop
      (𝓝 (-(R * Real.besselK l R₀ *
              (Real.besselI 1 R * Real.besselK 0 R₀ + Real.besselI 0 R₀ * Real.besselK 1 R) -
            σ_u * Real.besselK l R₀) /
        (R * (Real.besselI 0 R₀ * Real.besselK 0 R - Real.besselI 0 R * Real.besselK 0 R₀) *
          (Real.besselI l R₀ * Real.besselK l R - Real.besselI l R * Real.besselK l R₀)))) := by
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hcross0 := besselK_mul_besselI_sub_pos le_rfl hR₀ hR
  have hcrossl := besselK_mul_besselI_sub_pos (Nat.cast_nonneg l) hR₀ hR
  set d0 := Real.besselI 0 R₀ * Real.besselK 0 R - Real.besselI 0 R * Real.besselK 0 R₀
  set dl := Real.besselI l R₀ * Real.besselK l R - Real.besselI l R * Real.besselK l R₀
  have hd_pos : 0 < R * d0 * dl := by
    rw [mul_assoc]
    exact mul_pos hRpos (mul_pos_of_neg_of_neg (by simp only [d0]; linarith)
      (by simp only [dl]; linarith))
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  set c2 := R * Real.besselK l R₀ *
      (Real.besselI 1 R * Real.besselK 0 R₀ + Real.besselI 0 R₀ * Real.besselK 1 R) -
    σ_u * Real.besselK l R₀
  set c1 := Real.besselK l R₀ *
      (σ_u / R + Real.besselK 0 R₀ * (R * Real.besselI 0 R - Real.besselI 1 R) -
        Real.besselI 0 R₀ * (Real.besselK 1 R + R * Real.besselK 0 R))
  set c0 := Real.besselK l R₀ * σ_u
  set a0 := Real.besselK 0 R₀ * Real.besselI 1 R + Real.besselI 0 R₀ * Real.besselK 1 R
  set b0 :=
    Real.besselI l R₀ * ((l : ℝ) * Real.besselK l R + R * Real.besselK ((l : ℝ) - 1) R) +
      Real.besselK l R₀ * (R * Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * Real.besselI l R)
  have hnum : Tendsto (fun β ↦ -(c2 + c1 * β⁻¹ + c0 * β⁻¹ ^ 2)) atTop (𝓝 (-c2)) := by
    simpa using (((hinv.const_mul c1).const_add c2).add ((hinv.pow 2).const_mul c0)).neg
  have hden : Tendsto (fun β ↦ (-d0 + a0 * β⁻¹) * (-(R * dl) + b0 * β⁻¹))
      atTop (𝓝 (R * d0 * dl)) := by
    have h1 : Tendsto (fun β ↦ -d0 + a0 * β⁻¹) atTop (𝓝 (-d0)) := by
      simpa using (hinv.const_mul a0).const_add (-d0)
    have h2 : Tendsto (fun β ↦ -(R * dl) + b0 * β⁻¹) atTop (𝓝 (-(R * dl))) := by
      simpa using (hinv.const_mul b0).const_add (-(R * dl))
    convert h1.mul h2 using 2; ring
  refine (hnum.div hden hd_pos.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβne : β ≠ 0 := hβ.ne'
  rw [Pi.div_apply, coeffB1_wronskian_eq l hR₀ hR hβ.le]
  rw [show -(Real.besselK l R₀ *
          (σ_u * (β * (1 / R - β) + 1) +
            β * Real.besselK 0 R₀ * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
            β * Real.besselI 0 R₀ * ((β * R - 1) * Real.besselK 1 R - R * Real.besselK 0 R))) =
        β ^ 2 * -(c2 + c1 * β⁻¹ + c0 * β⁻¹ ^ 2) by
      simp only [c2, c1, c0]; field_simp [hβne, hRpos.ne']; ring,
    show denomA R₀ R β * denomB l R₀ R β =
        β ^ 2 * ((-d0 + a0 * β⁻¹) * (-(R * dl) + b0 * β⁻¹)) by
      simp only [denomA_apply, denomB_apply, d0, dl, a0, b0]; field_simp [hβne]; ring]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 hβne)).symm

/-- Dirichlet limit of `B₂` as `β → +∞` for `0 < R₀ < R`. -/
theorem tendsto_coeffB2_atTop {l : ℕ} (σ_u : ℝ) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) :
    Tendsto (fun β ↦ coeffB2 l σ_u R₀ R β) atTop
      (𝓝 (-(σ_u * Real.besselI l R₀ -
            R * Real.besselI l R₀ *
              (Real.besselI 1 R * Real.besselK 0 R₀ + Real.besselI 0 R₀ * Real.besselK 1 R)) /
        (R * (Real.besselI 0 R₀ * Real.besselK 0 R - Real.besselI 0 R * Real.besselK 0 R₀) *
          (Real.besselI l R₀ * Real.besselK l R - Real.besselI l R * Real.besselK l R₀)))) := by
  have hKpos : 0 < Real.besselK l R₀ := Real.besselK_pos l hR₀
  have h1 := (tendsto_coeffB1_atTop (l := l) σ_u hR₀ hR).const_mul
    (-(Real.besselI l R₀ / Real.besselK l R₀))
  have hlim :
      -(Real.besselI l R₀ / Real.besselK l R₀) *
        (-(R * Real.besselK l R₀ *
            (Real.besselI 1 R * Real.besselK 0 R₀ + Real.besselI 0 R₀ * Real.besselK 1 R) -
          σ_u * Real.besselK l R₀) /
        (R * (Real.besselI 0 R₀ * Real.besselK 0 R - Real.besselI 0 R * Real.besselK 0 R₀) *
          (Real.besselI l R₀ * Real.besselK l R - Real.besselI l R * Real.besselK l R₀))) =
      -(σ_u * Real.besselI l R₀ -
          R * Real.besselI l R₀ *
            (Real.besselI 1 R * Real.besselK 0 R₀ + Real.besselI 0 R₀ * Real.besselK 1 R)) /
        (R * (Real.besselI 0 R₀ * Real.besselK 0 R - Real.besselI 0 R * Real.besselK 0 R₀) *
          (Real.besselI l R₀ * Real.besselK l R - Real.besselI l R * Real.besselK l R₀)) := by
    field_simp [hKpos.ne']; ring
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  have hbc := coeffB_satisfies_dirichlet (l := l) (σ_u := σ_u) hR₀ hR hβ
  have hKne : Real.besselK l R₀ ≠ 0 := hKpos.ne'
  symm; field_simp [hKne]; linarith

/-- For `1 ≤ l`, `(K_l(R₀))⁻¹ → 0` as `R₀ → 0+`. -/
theorem tendsto_inv_besselK_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun R₀ ↦ (Real.besselK l R₀)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hl)
  have hK := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hlpos
  have hpow : Tendsto (fun R₀ : ℝ ↦ R₀ ^ (l : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun R₀ : ℝ ↦ R₀ ^ (l : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (l : ℝ))) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (l : ℝ) (Or.inr hlpos.le)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [Real.zero_rpow hlpos.ne'] using hc
  have hlim_pos : 0 < (2 : ℝ) ^ ((l : ℝ) - 1) * Real.Gamma (l : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hlpos)
  have hq := hpow.div hK hlim_pos.ne'
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
  have hrp : R₀ ^ (l : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR₀ _).ne'
  simp only [Pi.div_apply]; field_simp [hrp]

/-- For `1 ≤ l`, the Bessel ratio `I_l(R₀) / K_l(R₀) → 0` as `R₀ → 0+`. -/
theorem tendsto_besselI_div_besselK_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun R₀ ↦ Real.besselI l R₀ / Real.besselK l R₀) (𝓝[>] 0) (𝓝 0) := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hl)
  have hI := Real.tendsto_rpow_neg_mul_besselI_nhdsGT (l : ℝ)
  have hK := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hlpos
  have h2l : (0 : ℝ) < 2 * (l : ℝ) := by positivity
  have hpow : Tendsto (fun R₀ : ℝ ↦ R₀ ^ (2 * (l : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun R₀ : ℝ ↦ R₀ ^ (2 * (l : ℝ))) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 * (l : ℝ)))) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (2 * (l : ℝ)) (Or.inr h2l.le)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [Real.zero_rpow h2l.ne'] using hc
  have hlim_pos : 0 < (2 : ℝ) ^ ((l : ℝ) - 1) * Real.Gamma (l : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hlpos)
  have hq := (hpow.mul hI).div hK hlim_pos.ne'
  simp only [zero_mul, zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
  have hrp : R₀ ^ (l : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR₀ _).ne'
  have hadd : R₀ ^ (2 * (l : ℝ)) * R₀ ^ (-(l : ℝ)) = R₀ ^ (l : ℝ) := by
    rw [← Real.rpow_add hR₀]; congr 1; ring
  simp only [Pi.div_apply]
  rw [← mul_assoc, hadd, mul_div_mul_left _ _ hrp]

/-- Vanishing-core limit of `pertSourceA σ_u R₀ R β` as `R₀ → 0+`. -/
theorem tendsto_pertSourceA_nhdsGT_zero (σ_u : ℝ) {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ pertSourceA σ_u R₀ R β) (𝓝[>] 0)
      (𝓝 (((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) /
        (Real.besselI 0 R + Real.besselI 1 R / β))) := by
  have hsum := ((tendsto_coeffA1_nhdsGT_zero σ_u hR hβ).mul_const
      ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R)).add
    ((tendsto_coeffA2_nhdsGT_zero σ_u hR hβ).mul_const
      ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R))
  have hlim :
      1 / (Real.besselI 0 R + Real.besselI 1 R / β) *
          ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) +
        0 * ((1 - β * R) * Real.besselK 1 R + R * Real.besselK 0 R) =
      ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) /
        (Real.besselI 0 R + Real.besselI 1 R / β) := by ring
  rw [hlim] at hsum
  exact hsum.congr fun R₀ ↦ (pertSourceA_apply σ_u R₀ R β).symm

/-- Vanishing-core limit of `B₁` as `R₀ → 0+` for `1 ≤ l`, `R > 0`, and `β > 0`. -/
theorem tendsto_coeffB1_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l) (σ_u : ℝ) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ coeffB1 l σ_u R₀ R β) (𝓝[>] 0)
      (𝓝 (-((((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R) /
          (Real.besselI 0 R + Real.besselI 1 R / β)) /
        ((β * R - l) * Real.besselI l R + R * Real.besselI ((l : ℝ) - 1) R)))) := by
  set d_lim : ℝ := (β * R - l) * Real.besselI l R + R * Real.besselI ((l : ℝ) - 1) R
  have hd_lim_pos : 0 < d_lim := by
    have h1 := mul_besselI_sub_one_sub_pos (Nat.cast_nonneg l) hR
    have h2 : 0 < Real.besselI l R :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) hR
    have hrew : d_lim = β * R * Real.besselI l R +
        (R * Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * Real.besselI l R) := by
      simp only [d_lim]; ring
    rw [hrew]; linarith [mul_pos (mul_pos hβ hR) h2]
  have hnum := (tendsto_pertSourceA_nhdsGT_zero σ_u hR hβ).neg
  have hden : Tendsto
      (fun R₀ ↦ (Real.besselI l R₀ / Real.besselK l R₀) *
          (((l : ℝ) - β * R) * Real.besselK l R + R * Real.besselK ((l : ℝ) - 1) R) + d_lim)
      (𝓝[>] 0) (𝓝 d_lim) := by
    simpa using ((tendsto_besselI_div_besselK_nhdsGT_zero hl).mul_const
      (((l : ℝ) - β * R) * Real.besselK l R + R * Real.besselK ((l : ℝ) - 1) R)).add_const d_lim
  have hq := hnum.div hden hd_lim_pos.ne'
  rw [neg_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R₀ hR₀
  have hKne : Real.besselK l R₀ ≠ 0 := (Real.besselK_pos l hR₀).ne'
  simp only [Pi.div_apply, coeffB1_apply, denomB_apply, d_lim]
  field_simp [hKne]

/-- Vanishing-core limit `B₂ → 0` as `R₀ → 0+` for `1 ≤ l`, `R > 0`, and `β > 0`. -/
theorem tendsto_coeffB2_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l) (σ_u : ℝ) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ coeffB2 l σ_u R₀ R β) (𝓝[>] 0) (𝓝 0) := by
  have h1 := ((tendsto_besselI_div_besselK_nhdsGT_zero hl).neg).mul
    (tendsto_coeffB1_nhdsGT_zero hl σ_u hR hβ)
  simp only [neg_zero, zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with R₀ hR₀
  have hbc := coeffB_satisfies_dirichlet (l := l) (σ_u := σ_u) hR₀.1 hR₀.2 hβ.le
  have hKne : Real.besselK l R₀ ≠ 0 := (Real.besselK_pos l hR₀.1).ne'
  field_simp [hKne]; linarith

/-- Exact Wronskian identity for the first-order necrotic-boundary nutrient flux:
`R₀ (B₁ I_{l - 1}(R₀) - B₂ K_{l - 1}(R₀)) = B₁ / K_l(R₀)`. -/
theorem mul_necroticPertFlux_eq {l : ℕ} {σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    R₀ * (coeffB1 l σ_u R₀ R β * Real.besselI ((l : ℝ) - 1) R₀ -
        coeffB2 l σ_u R₀ R β * Real.besselK ((l : ℝ) - 1) R₀) =
      coeffB1 l σ_u R₀ R β / Real.besselK l R₀ := by
  have hd : denomB l R₀ R β ≠ 0 := (denomB_pos hR₀ hR hβ).ne'
  have hKne : Real.besselK l R₀ ≠ 0 := (Real.besselK_pos l hR₀).ne'
  have hW : Real.besselI ((l : ℝ) - 1) R₀ * Real.besselK l R₀ +
      Real.besselI l R₀ * Real.besselK ((l : ℝ) - 1) R₀ = 1 / R₀ := by
    simpa [sub_add_cancel] using Real.besselI_mul_besselK_add_one_add ((l : ℝ) - 1) hR₀
  simp only [coeffB1_apply, coeffB2_apply]
  have hfac :
      R₀ * (-(Real.besselK l R₀ * pertSourceA σ_u R₀ R β) / denomB l R₀ R β *
          Real.besselI ((l : ℝ) - 1) R₀ -
        Real.besselI l R₀ * pertSourceA σ_u R₀ R β / denomB l R₀ R β *
          Real.besselK ((l : ℝ) - 1) R₀) =
      -(R₀ * (Real.besselI ((l : ℝ) - 1) R₀ * Real.besselK l R₀ +
          Real.besselI l R₀ * Real.besselK ((l : ℝ) - 1) R₀) *
        pertSourceA σ_u R₀ R β / denomB l R₀ R β) := by ring
  rw [hfac, hW]
  field_simp [hR₀.ne', hd, hKne]

/-- Vanishing-core limit `R₀ (B₁ I_{l - 1}(R₀) - B₂ K_{l - 1}(R₀)) → 0` as `R₀ → 0+`. -/
theorem tendsto_mul_necroticPertFlux_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l) (σ_u : ℝ) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) :
    Tendsto
      (fun R₀ ↦ R₀ * (coeffB1 l σ_u R₀ R β * Real.besselI ((l : ℝ) - 1) R₀ -
        coeffB2 l σ_u R₀ R β * Real.besselK ((l : ℝ) - 1) R₀)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_coeffB1_nhdsGT_zero hl σ_u hR hβ).mul (tendsto_inv_besselK_nhdsGT_zero hl)
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with R₀ hR₀
  rw [mul_necroticPertFlux_eq hR₀.1 hR₀.2 hβ.le, div_eq_mul_inv]

/-- Vanishing-core limit `R₀ (A₁ I₁(R₀) - A₂ K₁(R₀)) → 0` as `R₀ → 0+`. -/
theorem tendsto_mul_necroticRadialFlux_nhdsGT_zero (σ_u : ℝ) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) :
    Tendsto
      (fun R₀ ↦ R₀ * (coeffA1 σ_u R₀ R β * Real.besselI 1 R₀ -
        coeffA2 σ_u R₀ R β * Real.besselK 1 R₀)) (𝓝[>] 0) (𝓝 0) := by
  have hI1 : Tendsto (fun R₀ ↦ Real.besselI 1 R₀) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.besselI_zero] using tendsto_besselI_nat_nhdsGT_zero 1
  have hRK1 : Tendsto (fun R₀ ↦ R₀ * Real.besselK 1 R₀) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.rpow_one, Real.rpow_zero, Real.Gamma_one] using
      Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) zero_lt_one
  have hid : Tendsto (fun R₀ : ℝ ↦ R₀) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hsub := (hid.mul ((tendsto_coeffA1_nhdsGT_zero σ_u hR hβ).mul hI1)).sub
    ((tendsto_coeffA2_nhdsGT_zero σ_u hR hβ).mul hRK1)
  simp only [mul_zero, zero_mul, sub_self] at hsub
  exact hsub.congr fun _ ↦ by ring

/-! ### First-Order Boundary Traces and Linearization via `HasDerivAt` at `δ = 0` -/

/-- First-order perturbed nutrient ansatz
`σ(r) = A₁ I₀(r) + A₂ K₀(r) + δ e (B₁ I_l(r) + B₂ K_l(r))` for an angular factor `e`. -/
def perturbedNutrient (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ r : ℝ) : ℝ :=
  A₁ * Real.besselI 0 r + A₂ * Real.besselK 0 r +
    δ * e * (B₁ * Real.besselI (l : ℝ) r + B₂ * Real.besselK (l : ℝ) r)

/-- Definitional unfolding of `perturbedNutrient`. -/
theorem perturbedNutrient_def (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ : ℝ) :
    perturbedNutrient A₁ A₂ B₁ B₂ l e δ = fun r ↦
      A₁ * Real.besselI 0 r + A₂ * Real.besselK 0 r +
        δ * e * (B₁ * Real.besselI (l : ℝ) r + B₂ * Real.besselK (l : ℝ) r) := by rfl

/-- Pointwise evaluation of `perturbedNutrient`. -/
@[simp]
theorem perturbedNutrient_apply (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ r : ℝ) :
    perturbedNutrient A₁ A₂ B₁ B₂ l e δ r =
      A₁ * Real.besselI 0 r + A₂ * Real.besselK 0 r +
        δ * e * (B₁ * Real.besselI (l : ℝ) r + B₂ * Real.besselK (l : ℝ) r) := by rfl

/-- Closed-form radial derivative `∂_r σ` of the perturbed nutrient ansatz. -/
def perturbedNutrientDerivR (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ r : ℝ) : ℝ :=
  A₁ * Real.besselI 1 r - A₂ * Real.besselK 1 r +
    δ * e * (B₁ * (Real.besselI ((l : ℝ) - 1) r - (l : ℝ) / r * Real.besselI (l : ℝ) r) -
      B₂ * (Real.besselK ((l : ℝ) - 1) r + (l : ℝ) / r * Real.besselK (l : ℝ) r))

/-- Definitional unfolding of `perturbedNutrientDerivR`. -/
theorem perturbedNutrientDerivR_def (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ : ℝ) :
    perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ = fun r ↦
      A₁ * Real.besselI 1 r - A₂ * Real.besselK 1 r +
        δ * e * (B₁ * (Real.besselI ((l : ℝ) - 1) r - (l : ℝ) / r * Real.besselI (l : ℝ) r) -
          B₂ * (Real.besselK ((l : ℝ) - 1) r + (l : ℝ) / r * Real.besselK (l : ℝ) r)) := by rfl

/-- Pointwise evaluation of `perturbedNutrientDerivR`. -/
@[simp]
theorem perturbedNutrientDerivR_apply (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ r : ℝ) :
    perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ r =
      A₁ * Real.besselI 1 r - A₂ * Real.besselK 1 r +
        δ * e * (B₁ * (Real.besselI ((l : ℝ) - 1) r - (l : ℝ) / r * Real.besselI (l : ℝ) r) -
          B₂ * (Real.besselK ((l : ℝ) - 1) r + (l : ℝ) / r * Real.besselK (l : ℝ) r)) := by rfl

/-- Radial derivative of `perturbedNutrient` for `r > 0`. -/
theorem hasDerivAt_perturbedNutrient_r (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (perturbedNutrient A₁ A₂ B₁ B₂ l e δ)
      (perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ r) r := by
  rw [perturbedNutrient_def, perturbedNutrientDerivR_apply]
  have htot := (((hasDerivAt_besselI_zero r).const_mul A₁).add
      ((hasDerivAt_besselK_zero hr).const_mul A₂)).add
    ((((hasDerivAt_besselI_sub l hr.ne').const_mul B₁).add
      ((hasDerivAt_besselK_sub l hr).const_mul B₂)).const_mul (δ * e))
  exact htot.congr_deriv (by ring)

/-- Pointwise radial derivative identity for `perturbedNutrient`. -/
theorem deriv_perturbedNutrient_r (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    deriv (perturbedNutrient A₁ A₂ B₁ B₂ l e δ) r =
      perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ r :=
  (hasDerivAt_perturbedNutrient_r A₁ A₂ B₁ B₂ l e δ hr).deriv

/-- Zeroth-order outer boundary value of `σ` at `r = R + δ e`, `δ = 0`. -/
theorem perturbedNutrient_outer_zero (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e R : ℝ) :
    perturbedNutrient A₁ A₂ B₁ B₂ l e 0 (R + 0 * e) =
      A₁ * Real.besselI 0 R + A₂ * Real.besselK 0 R := by
  simp [perturbedNutrient_apply]

/-- First-order Taylor coefficient (`HasDerivAt` at `δ = 0`) of `δ ↦ σ(R + δ e, δ)` on `Γ`. -/
theorem hasDerivAt_perturbedNutrient_outer (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e : ℝ)
    {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun δ ↦ perturbedNutrient A₁ A₂ B₁ B₂ l e δ (R + δ * e))
      (e * (A₁ * Real.besselI 1 R - A₂ * Real.besselK 1 R +
        B₁ * Real.besselI l R + B₂ * Real.besselK l R)) 0 := by
  simp only [perturbedNutrient_apply]
  have hr : HasDerivAt (fun δ : ℝ ↦ R + δ * e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add R
  have hr0 : R + (0 : ℝ) * e = R := by ring
  have hI0 : HasDerivAt (fun δ ↦ Real.besselI 0 (R + δ * e)) (Real.besselI 1 R * e) 0 := by
    simpa only [Function.comp_def, hr0] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_besselI_zero (R + 0 * e)) hr
  have hK0 : HasDerivAt (fun δ ↦ Real.besselK 0 (R + δ * e)) (-Real.besselK 1 R * e) 0 := by
    simpa only [Function.comp_def, hr0] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_besselK_zero (by rwa [hr0] : 0 < R + 0 * e)) hr
  have hIl : HasDerivAt (fun δ ↦ Real.besselI l (R + δ * e))
      ((Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI l R) * e) 0 := by
    simpa only [Function.comp_def, hr0] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_besselI_sub l (by rw [hr0]; exact hR.ne')) hr
  have hKl : HasDerivAt (fun δ ↦ Real.besselK l (R + δ * e))
      ((-Real.besselK ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselK l R) * e) 0 := by
    simpa only [Function.comp_def, hr0] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_besselK_sub l (by rwa [hr0] : 0 < R + 0 * e)) hr
  have hmul := ((hasDerivAt_id (0 : ℝ)).mul_const e).mul
    ((hIl.const_mul B₁).add (hKl.const_mul B₂))
  refine (((hI0.const_mul A₁).add (hK0.const_mul A₂)).add hmul).congr_deriv ?_
  simp only [Pi.add_apply, id_eq, zero_mul, add_zero]; ring

/-- Zeroth-order radial flux `∂_r σ` at `r = R + δ e`, `δ = 0`. -/
theorem perturbedNutrientDerivR_outer_zero (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e R : ℝ) :
    perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e 0 (R + 0 * e) =
      A₁ * Real.besselI 1 R - A₂ * Real.besselK 1 R := by
  simp [perturbedNutrientDerivR_apply]

/-- First-order Taylor coefficient (`HasDerivAt` at `δ = 0`) of `δ ↦ ∂_r σ(R + δ e, δ)` on `Γ`. -/
theorem hasDerivAt_perturbedNutrientDerivR_outer (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e : ℝ)
    {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun δ ↦ perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ (R + δ * e))
      (e * (A₁ * (Real.besselI 0 R - Real.besselI 1 R / R) +
        A₂ * (Real.besselK 0 R + Real.besselK 1 R / R) +
        B₁ * (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * (Real.besselI l R / R)) -
        B₂ * (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) * (Real.besselK l R / R)))) 0 := by
  simp only [perturbedNutrientDerivR_apply]
  have hr : HasDerivAt (fun δ : ℝ ↦ R + δ * e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add R
  have hr0 : R + (0 : ℝ) * e = R := by ring
  have hI1 : HasDerivAt (fun δ ↦ Real.besselI 1 (R + δ * e))
      ((Real.besselI 0 R - Real.besselI 1 R / R) * e) 0 := by
    simpa only [Function.comp_def, hr0] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_besselI_one (by rw [hr0]; exact hR.ne')) hr
  have hK1 : HasDerivAt (fun δ ↦ Real.besselK 1 (R + δ * e))
      ((-Real.besselK 0 R - Real.besselK 1 R / R) * e) 0 := by
    simpa only [Function.comp_def, hr0] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_besselK_one (by rwa [hr0] : 0 < R + 0 * e)) hr
  have hdiffI : ∀ ν : ℝ, DifferentiableAt ℝ (fun δ ↦ Real.besselI ν (R + δ * e)) 0 := fun ν ↦
    (HasDerivAt.comp (0 : ℝ)
      (Real.hasDerivAt_besselI ν (by rw [hr0]; exact hR.ne')) hr).differentiableAt
  have hdiffK : ∀ ν : ℝ, DifferentiableAt ℝ (fun δ ↦ Real.besselK ν (R + δ * e)) 0 := fun ν ↦
    (HasDerivAt.comp (0 : ℝ)
      (Real.hasDerivAt_besselK ν (by rwa [hr0] : 0 < R + 0 * e)) hr).differentiableAt
  have hinv_r : DifferentiableAt ℝ (fun δ : ℝ ↦ (l : ℝ) / (R + δ * e)) 0 :=
    (differentiableAt_const (l : ℝ)).div hr.differentiableAt (by rw [hr0]; exact hR.ne')
  have hg_diff : DifferentiableAt ℝ
      (fun δ ↦ B₁ * (Real.besselI ((l : ℝ) - 1) (R + δ * e) -
          (l : ℝ) / (R + δ * e) * Real.besselI l (R + δ * e)) -
        B₂ * (Real.besselK ((l : ℝ) - 1) (R + δ * e) +
          (l : ℝ) / (R + δ * e) * Real.besselK l (R + δ * e))) 0 :=
    (((hdiffI _).sub (hinv_r.mul (hdiffI _))).const_mul B₁).sub
      (((hdiffK _).add (hinv_r.mul (hdiffK _))).const_mul B₂)
  have hmul := ((hasDerivAt_id (0 : ℝ)).mul_const e).mul hg_diff.hasDerivAt
  refine (((hI1.const_mul A₁).sub (hK1.const_mul A₂)).add hmul).congr_deriv ?_
  simp only [id_eq, zero_mul, add_zero]; ring

/-- Simplified necrotic-boundary nutrient flux: when `B₁ I_l(R₀) + B₂ K_l(R₀) = 0`, the
`l / R₀` terms cancel identically. -/
theorem perturbedNutrientDerivR_necrotic_simplified (A₁ A₂ B₁ B₂ : ℝ) (l : ℕ) (e δ R₀ : ℝ)
    (hbc : B₁ * Real.besselI l R₀ + B₂ * Real.besselK l R₀ = 0) :
    perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ R₀ =
      A₁ * Real.besselI 1 R₀ - A₂ * Real.besselK 1 R₀ +
        δ * e * (B₁ * Real.besselI ((l : ℝ) - 1) R₀ - B₂ * Real.besselK ((l : ℝ) - 1) R₀) := by
  simp only [perturbedNutrientDerivR_apply]
  linear_combination -(δ * e * ((l : ℝ) / R₀)) * hbc

/-- Specialization of the simplified necrotic-boundary flux to `(coeffA1, coeffA2, coeffB1,
coeffB2)`. -/
theorem deriv_perturbedNutrient_necrotic_exact {l : ℕ}
    (σ_u e δ : ℝ) {R₀ R β : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    deriv (perturbedNutrient (coeffA1 σ_u R₀ R β) (coeffA2 σ_u R₀ R β)
        (coeffB1 l σ_u R₀ R β) (coeffB2 l σ_u R₀ R β) l e δ) R₀ =
      coeffA1 σ_u R₀ R β * Real.besselI 1 R₀ - coeffA2 σ_u R₀ R β * Real.besselK 1 R₀ +
        δ * e * (coeffB1 l σ_u R₀ R β * Real.besselI ((l : ℝ) - 1) R₀ -
          coeffB2 l σ_u R₀ R β * Real.besselK ((l : ℝ) - 1) R₀) := by
  rw [deriv_perturbedNutrient_r _ _ _ _ l e δ hR₀]
  exact perturbedNutrientDerivR_necrotic_simplified _ _ _ _ l e δ R₀
    (coeffB_satisfies_dirichlet hR₀ hR hβ)

/-- Full first-order boundary-value equivalence: for `0 < R₀ < R`, `0 ≤ β`, and `e ≠ 0`,
`(A₁, A₂, B₁, B₂)` satisfies both boundary residuals to first order in `δ` at `δ = 0` iff it
equals `(coeffA1, coeffA2, coeffB1, coeffB2)`. -/
theorem perturbedNutrient_firstOrder_bc_iff {l : ℕ}
    {σ_u R₀ R β e A₁ A₂ B₁ B₂ : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (he : e ≠ 0) :
    let resDir : ℝ → ℝ := fun δ ↦ perturbedNutrient A₁ A₂ B₁ B₂ l e δ R₀ - σ_u;
    let resRob : ℝ → ℝ := fun δ ↦
      perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ (R + δ * e) -
        β * (1 - perturbedNutrient A₁ A₂ B₁ B₂ l e δ (R + δ * e));
    (resDir 0 = 0 ∧ deriv resDir 0 = 0 ∧ resRob 0 = 0 ∧ deriv resRob 0 = 0) ↔
      (A₁ = coeffA1 σ_u R₀ R β ∧ A₂ = coeffA2 σ_u R₀ R β ∧
        B₁ = coeffB1 l σ_u R₀ R β ∧ B₂ = coeffB2 l σ_u R₀ R β) := by
  dsimp only
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hdDir : HasDerivAt (fun δ ↦ perturbedNutrient A₁ A₂ B₁ B₂ l e δ R₀ - σ_u)
      (e * (B₁ * Real.besselI l R₀ + B₂ * Real.besselK l R₀)) 0 := by
    simp only [perturbedNutrient_apply]
    exact (((((hasDerivAt_id (0 : ℝ)).mul_const e).mul_const _).const_add _).sub_const
      σ_u).congr_deriv (by ring)
  have hdRob : HasDerivAt
      (fun δ ↦ perturbedNutrientDerivR A₁ A₂ B₁ B₂ l e δ (R + δ * e) -
        β * (1 - perturbedNutrient A₁ A₂ B₁ B₂ l e δ (R + δ * e)))
      (e * (A₁ * (Real.besselI 0 R - Real.besselI 1 R / R) +
        A₂ * (Real.besselK 0 R + Real.besselK 1 R / R) +
        B₁ * (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * (Real.besselI l R / R)) -
        B₂ * (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) * (Real.besselK l R / R)) +
        β * (A₁ * Real.besselI 1 R - A₂ * Real.besselK 1 R +
          B₁ * Real.besselI l R + B₂ * Real.besselK l R))) 0 :=
    ((hasDerivAt_perturbedNutrientDerivR_outer A₁ A₂ B₁ B₂ l e hRpos).sub
      (((hasDerivAt_perturbedNutrient_outer A₁ A₂ B₁ B₂ l e hRpos).const_sub 1).const_mul
        β)).congr_deriv (by ring)
  rw [hdDir.deriv, hdRob.deriv, perturbedNutrient_outer_zero, perturbedNutrientDerivR_outer_zero]
  simp only [perturbedNutrient_apply, zero_mul, add_zero]
  have hRne : R ≠ 0 := hRpos.ne'
  constructor
  · rintro ⟨hD0, hD1, hR0, hR1⟩
    have hA : A₁ = coeffA1 σ_u R₀ R β ∧ A₂ = coeffA2 σ_u R₀ R β :=
      (radial_nutrient_system_iff hR₀ hR hβ).mp ⟨by linarith, by linarith⟩
    rcases hA with ⟨rfl, rfl⟩
    have hB_rob0 := (mul_eq_zero.mp hR1).resolve_left he
    have hB := (perturbed_nutrient_system_iff hR₀ hR hβ).mp
      ⟨(mul_eq_zero.mp hD1).resolve_left he, by field_simp [hRne] at hB_rob0 ⊢; linarith⟩
    exact ⟨rfl, rfl, hB.1, hB.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have hBR := coeffB_satisfies_robin (l := l) (σ_u := σ_u) hR₀ hR hβ
    refine ⟨by linarith [coeffA_satisfies_dirichlet (σ_u := σ_u) hR₀ hR hβ],
      by rw [coeffB_satisfies_dirichlet hR₀ hR hβ, mul_zero],
      by linarith [coeffA_satisfies_robin (σ_u := σ_u) hR₀ hR hβ], ?_⟩
    refine mul_eq_zero_of_right e ?_
    field_simp [hRne] at hBR ⊢
    linarith

end Papers.arxiv_2107_11701
