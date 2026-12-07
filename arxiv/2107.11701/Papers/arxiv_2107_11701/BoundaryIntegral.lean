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

public import PaperLib.NumericalAnalysis.BoundaryElement.GreenThirdIdentity
public import PaperLib.NumericalAnalysis.BoundaryElement.ModifiedHelmholtzKernel
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import TauCeti.Analysis.SpecialFunctions.BesselI
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.NumericalAnalysis.BoundaryElement.AnnulusGreenIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Direct Boundary Integral Formulations for Modified Helmholtz and Laplace Equations

This module formalizes Section 4.1–4.3 of Lu–Hao–Liu–Lowengrub–Li, deriving the direct boundary
integral method (BIM) formulations for the planar modified Helmholtz nutrient field and the
harmonic modified-pressure field on an annular tumor domain `Ω` bounded by an inner necrotic
interface `Γ₀` and an outer tumor interface `Γ`.

All results are proved under standard Lean axioms on canonical `ℂ` and `EuclideanSpace ℝ (Fin 2)`
carriers using `BoundaryElement.green_third_identity_modifiedHelmholtz_annulus`,
`BoundaryElement.green_third_identity_annulus`, `BoundaryElement.planarModifiedHelmholtzKernel`,
and `TauCeti.planarNewtonianKernel`. Alongside the general jump-limit derivations of the two
coupled 2×2 boundary-operator systems, we provide unconditional non-vacuous verifications on
circles and concentric annuli `0 < R₀ < R`: double-layer jump relations for constant densities,
exact single- and double-layer circle potentials, full satisfaction of the 2×2 Laplace BIM system
by all radial harmonic pressure fields `C₁ + C₂ log ‖z‖`, and full satisfaction of the annular
modified Helmholtz Green's representation by all radial nutrient fields
`A₁ I₀(‖z‖) + A₂ K₀(‖z‖)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11701

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

/-! ### Section 1: Fundamental Solutions and Parameterized Layer Potential Operators -/

/-- The planar fundamental solution `G_{x}(z) = (1 / (2π)) K₀(|x - z|)` of the modified Helmholtz
operator `Δ G - G = -δ`. -/
def mhFundamental (x z : ℂ) : ℝ :=
  BoundaryElement.planarModifiedHelmholtzKernel (x - z)

/-- Definitional unfolding of `mhFundamental`. -/
theorem mhFundamental_def :
    mhFundamental = fun x z ↦ BoundaryElement.planarModifiedHelmholtzKernel (x - z) := by rfl

/-- Pointwise evaluation of `mhFundamental`. -/
@[simp]
theorem mhFundamental_apply (x z : ℂ) :
    mhFundamental x z = BoundaryElement.planarModifiedHelmholtzKernel (x - z) := by rfl

/-- Explicit Bessel formula `mhFundamental x z = (2π)⁻¹ K₀(‖x - z‖)`. -/
theorem mhFundamental_eq_besselK (x z : ℂ) :
    mhFundamental x z = (2 * Real.pi)⁻¹ * Real.besselK 0 ‖x - z‖ := by
  rw [mhFundamental_apply, BoundaryElement.planarModifiedHelmholtzKernel_def]

/-- Symmetry of the modified Helmholtz fundamental solution: `G_{x}(z) = G_{z}(x)`. -/
theorem mhFundamental_comm (x z : ℂ) : mhFundamental x z = mhFundamental z x := by
  rw [mhFundamental_apply, mhFundamental_apply,
    BoundaryElement.planarModifiedHelmholtzKernel_sub_comm]

/-- Off the diagonal `z ≠ x`, `z ↦ G_{x}(z)` satisfies `Δ_z G_{x}(z) = G_{x}(z)`. -/
theorem laplacian_mhFundamental {x z : ℂ} (hzx : z ≠ x) :
    Δ (fun w : ℂ ↦ mhFundamental x w) z = mhFundamental x z := by
  have hfun : (fun w : ℂ ↦ mhFundamental x w) =
      fun w : ℂ ↦ BoundaryElement.planarModifiedHelmholtzKernel (w - x) := by
    ext w; exact mhFundamental_comm x w
  rw [hfun, BoundaryElement.laplacian_planarModifiedHelmholtzKernel_sub hzx,
    mhFundamental_comm, mhFundamental_apply]

/-- The planar fundamental solution `Φ_{x}(z) = -(1 / (2π)) ln |x - z|` of the Laplace operator
`Δ Φ = -δ`. -/
def laplaceFundamental (x z : ℂ) : ℝ :=
  TauCeti.planarNewtonianKernel (x - z)

/-- Definitional unfolding of `laplaceFundamental`. -/
theorem laplaceFundamental_def :
    laplaceFundamental = fun x z ↦ TauCeti.planarNewtonianKernel (x - z) := by rfl

/-- Pointwise evaluation of `laplaceFundamental`. -/
@[simp]
theorem laplaceFundamental_apply (x z : ℂ) :
    laplaceFundamental x z = TauCeti.planarNewtonianKernel (x - z) := by rfl

/-- Explicit logarithmic formula `laplaceFundamental x z = (2π)⁻¹ ln (1 / ‖x - z‖)`. -/
theorem laplaceFundamental_eq_log_inv (x z : ℂ) :
    laplaceFundamental x z = (2 * Real.pi)⁻¹ * Real.log (1 / ‖x - z‖) := by
  rw [laplaceFundamental_apply, TauCeti.planarNewtonianKernel_def, one_div, Real.log_inv]
  ring

/-- Symmetry of the Laplace fundamental solution: `Φ_{x}(z) = Φ_{z}(x)`. -/
theorem laplaceFundamental_comm (x z : ℂ) :
    laplaceFundamental x z = laplaceFundamental z x := by
  rw [laplaceFundamental_apply, laplaceFundamental_apply,
    TauCeti.planarNewtonianKernel_sub_comm]

/-- Off the diagonal `z ≠ x`, `z ↦ Φ_{x}(z)` is harmonic (`Δ_z Φ_{x}(z) = 0`). -/
theorem laplacian_laplaceFundamental {x z : ℂ} (hzx : z ≠ x) :
    Δ (fun w : ℂ ↦ laplaceFundamental x w) z = 0 := by
  have hfun : (fun w : ℂ ↦ laplaceFundamental x w) =
      fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - x) := by
    ext w; exact laplaceFundamental_comm x w
  rw [hfun]
  exact (TauCeti.harmonicAt_planarNewtonianKernel_sub hzx).2.self_of_nhds

/-- The outward normal derivative `(∂φ/∂n)(γ t)` of a scalar field `φ : ℂ → ℝ` along a
positively oriented parameterized curve `γ : ℝ → ℂ`, evaluated along the unit clockwise-rotated
tangent `‖γ'(t)‖⁻¹ • (-i γ'(t))`. At stationary points `γ'(t) = 0`, it evaluates to `0`. -/
def normalDerivParam (φ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  fderiv ℝ φ (γ t) (‖deriv γ t‖⁻¹ • (-(Complex.I * deriv γ t)))

/-- Definitional unfolding of `normalDerivParam`. -/
theorem normalDerivParam_def (φ : ℂ → ℝ) (γ : ℝ → ℂ) :
    normalDerivParam φ γ =
      fun t ↦ fderiv ℝ φ (γ t) (‖deriv γ t‖⁻¹ • (-(Complex.I * deriv γ t))) := by rfl

/-- Pointwise evaluation of `normalDerivParam`. -/
@[simp]
theorem normalDerivParam_apply (φ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivParam φ γ t =
      fderiv ℝ φ (γ t) (‖deriv γ t‖⁻¹ • (-(Complex.I * deriv γ t))) := by rfl

/-- Multiplying the parameterized normal derivative by the curve speed `‖γ'(t)‖` recovers the
unnormalized directional derivative along `-(i γ'(t))` unconditionally. -/
theorem normalDerivParam_mul_norm_deriv (φ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivParam φ γ t * ‖deriv γ t‖ =
      fderiv ℝ φ (γ t) (-(Complex.I * deriv γ t)) := by
  rw [normalDerivParam_apply, map_smul, smul_eq_mul]
  by_cases h0 : deriv γ t = 0
  · simp [h0]
  · have hnorm : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    calc ‖deriv γ t‖⁻¹ * fderiv ℝ φ (γ t) (-(Complex.I * deriv γ t)) * ‖deriv γ t‖
        = (‖deriv γ t‖⁻¹ * ‖deriv γ t‖) * fderiv ℝ φ (γ t) (-(Complex.I * deriv γ t)) := by ring
      _ = fderiv ℝ φ (γ t) (-(Complex.I * deriv γ t)) := by rw [inv_mul_cancel₀ hnorm, one_mul]

/-- The single-layer potential operator `𝒮^{G_x}|_γ[φ] = ∫_a^b G_x(γ(t)) φ(t) ‖γ'(t)‖ dt` for the
modified Helmholtz fundamental solution along `γ : [a, b] → ℂ`. -/
def mhSingleLayerOp (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, mhFundamental x (γ t) * φ t * ‖deriv γ t‖

/-- Definitional unfolding of `mhSingleLayerOp`. -/
theorem mhSingleLayerOp_def (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) :
    mhSingleLayerOp γ a b x =
      fun φ ↦ ∫ t in a..b, mhFundamental x (γ t) * φ t * ‖deriv γ t‖ := by rfl

/-- Pointwise evaluation of `mhSingleLayerOp`. -/
@[simp]
theorem mhSingleLayerOp_apply (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) :
    mhSingleLayerOp γ a b x φ = ∫ t in a..b, mhFundamental x (γ t) * φ t * ‖deriv γ t‖ := by rfl

/-- The double-layer potential operator `𝒟^{G_x}_n|_γ[φ] = ∫_a^b (∂G_x/∂n')(γ(t)) φ(t) ds'` for
the modified Helmholtz fundamental solution along `γ : [a, b] → ℂ`. -/
def mhDoubleLayerOp (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t

/-- Definitional unfolding of `mhDoubleLayerOp`. -/
theorem mhDoubleLayerOp_def (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) :
    mhDoubleLayerOp γ a b x =
      fun φ ↦
        ∫ t in a..b,
          fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t := by rfl

/-- Pointwise evaluation of `mhDoubleLayerOp`. -/
@[simp]
theorem mhDoubleLayerOp_apply (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) :
    mhDoubleLayerOp γ a b x φ =
      ∫ t in a..b,
        fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t := by rfl

/-- The single-layer potential operator `𝒮^{Φ_x}|_γ[φ] = ∫_a^b Φ_x(γ(t)) φ(t) ‖γ'(t)‖ dt` for the
Laplace fundamental solution along `γ : [a, b] → ℂ`. -/
def laplaceSingleLayerOp (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖

/-- Definitional unfolding of `laplaceSingleLayerOp`. -/
theorem laplaceSingleLayerOp_def (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) :
    laplaceSingleLayerOp γ a b x =
      fun φ ↦ ∫ t in a..b, laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖ := by rfl

/-- Pointwise evaluation of `laplaceSingleLayerOp`. -/
@[simp]
theorem laplaceSingleLayerOp_apply (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) :
    laplaceSingleLayerOp γ a b x φ =
      ∫ t in a..b, laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖ := by rfl

/-- The double-layer potential operator `𝒟^{Φ_x}_n|_γ[φ] = ∫_a^b (∂Φ_x/∂n')(γ(t)) φ(t) ds'` for
the Laplace fundamental solution along `γ : [a, b] → ℂ`. -/
def laplaceDoubleLayerOp (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t

/-- Definitional unfolding of `laplaceDoubleLayerOp`. -/
theorem laplaceDoubleLayerOp_def (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) :
    laplaceDoubleLayerOp γ a b x =
      fun φ ↦
        ∫ t in a..b,
          fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t := by
  rfl

/-- Pointwise evaluation of `laplaceDoubleLayerOp`. -/
@[simp]
theorem laplaceDoubleLayerOp_apply (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (φ : ℝ → ℝ) :
    laplaceDoubleLayerOp γ a b x φ =
      ∫ t in a..b,
        fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t := by rfl

/-! #### Linearity of Single- and Double-Layer Potential Operators -/

/-- Additivity of `mhSingleLayerOp` on integrable densities. -/
theorem mhSingleLayerOp_add {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun t ↦ mhFundamental x (γ t) * φ t * ‖deriv γ t‖) volume a b)
    (hψ : IntervalIntegrable (fun t ↦ mhFundamental x (γ t) * ψ t * ‖deriv γ t‖) volume a b) :
    mhSingleLayerOp γ a b x (fun t ↦ φ t + ψ t) =
      mhSingleLayerOp γ a b x φ + mhSingleLayerOp γ a b x ψ := by
  simp only [mhSingleLayerOp_apply]
  have hfun : (fun t ↦ mhFundamental x (γ t) * (φ t + ψ t) * ‖deriv γ t‖) =
      fun t ↦ mhFundamental x (γ t) * φ t * ‖deriv γ t‖ +
        mhFundamental x (γ t) * ψ t * ‖deriv γ t‖ := by ext t; ring
  rw [hfun, intervalIntegral.integral_add hφ hψ]

/-- Subtraction law for `mhSingleLayerOp` on integrable densities. -/
theorem mhSingleLayerOp_sub {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun t ↦ mhFundamental x (γ t) * φ t * ‖deriv γ t‖) volume a b)
    (hψ : IntervalIntegrable (fun t ↦ mhFundamental x (γ t) * ψ t * ‖deriv γ t‖) volume a b) :
    mhSingleLayerOp γ a b x (fun t ↦ φ t - ψ t) =
      mhSingleLayerOp γ a b x φ - mhSingleLayerOp γ a b x ψ := by
  simp only [mhSingleLayerOp_apply]
  have hfun : (fun t ↦ mhFundamental x (γ t) * (φ t - ψ t) * ‖deriv γ t‖) =
      fun t ↦ mhFundamental x (γ t) * φ t * ‖deriv γ t‖ -
        mhFundamental x (γ t) * ψ t * ‖deriv γ t‖ := by ext t; ring
  rw [hfun, intervalIntegral.integral_sub hφ hψ]

/-- Scalar homogeneity of `mhSingleLayerOp`. -/
theorem mhSingleLayerOp_const_mul (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) (φ : ℝ → ℝ) :
    mhSingleLayerOp γ a b x (fun t ↦ c * φ t) = c * mhSingleLayerOp γ a b x φ := by
  simp only [mhSingleLayerOp_apply]
  have hfun : (fun t ↦ mhFundamental x (γ t) * (c * φ t) * ‖deriv γ t‖) =
      fun t ↦ c * (mhFundamental x (γ t) * φ t * ‖deriv γ t‖) := by ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Constant-density evaluation of `mhSingleLayerOp`. -/
theorem mhSingleLayerOp_const (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) :
    mhSingleLayerOp γ a b x (fun _ ↦ c) = c * mhSingleLayerOp γ a b x (fun _ ↦ 1) := by
  simpa only [mul_one] using mhSingleLayerOp_const_mul γ a b x c (fun _ ↦ 1)

/-- Additivity of `mhDoubleLayerOp` on integrable densities. -/
theorem mhDoubleLayerOp_add {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable
      (fun t ↦ fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t)
      volume a b)
    (hψ : IntervalIntegrable
      (fun t ↦ fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * ψ t)
      volume a b) :
    mhDoubleLayerOp γ a b x (fun t ↦ φ t + ψ t) =
      mhDoubleLayerOp γ a b x φ + mhDoubleLayerOp γ a b x ψ := by
  simp only [mhDoubleLayerOp_apply]
  have hfun : (fun t ↦ fderiv ℝ (fun w ↦ mhFundamental x w) (γ t)
      (-(Complex.I * deriv γ t)) * (φ t + ψ t)) =
      fun t ↦ fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t +
        fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * ψ t := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_add hφ hψ]

/-- Scalar homogeneity of `mhDoubleLayerOp`. -/
theorem mhDoubleLayerOp_const_mul (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) (φ : ℝ → ℝ) :
    mhDoubleLayerOp γ a b x (fun t ↦ c * φ t) = c * mhDoubleLayerOp γ a b x φ := by
  simp only [mhDoubleLayerOp_apply]
  have hfun : (fun t ↦ fderiv ℝ (fun w ↦ mhFundamental x w) (γ t)
      (-(Complex.I * deriv γ t)) * (c * φ t)) =
      fun t ↦ c * (fderiv ℝ (fun w ↦ mhFundamental x w) (γ t)
        (-(Complex.I * deriv γ t)) * φ t) := by ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Constant-density evaluation of `mhDoubleLayerOp`. -/
theorem mhDoubleLayerOp_const (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) :
    mhDoubleLayerOp γ a b x (fun _ ↦ c) = c * mhDoubleLayerOp γ a b x (fun _ ↦ 1) := by
  simpa only [mul_one] using mhDoubleLayerOp_const_mul γ a b x c (fun _ ↦ 1)

/-- Additivity of `laplaceSingleLayerOp` on integrable densities. -/
theorem laplaceSingleLayerOp_add {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable
      (fun t ↦ laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖) volume a b)
    (hψ : IntervalIntegrable
      (fun t ↦ laplaceFundamental x (γ t) * ψ t * ‖deriv γ t‖) volume a b) :
    laplaceSingleLayerOp γ a b x (fun t ↦ φ t + ψ t) =
      laplaceSingleLayerOp γ a b x φ + laplaceSingleLayerOp γ a b x ψ := by
  simp only [laplaceSingleLayerOp_apply]
  have hfun : (fun t ↦ laplaceFundamental x (γ t) * (φ t + ψ t) * ‖deriv γ t‖) =
      fun t ↦ laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖ +
        laplaceFundamental x (γ t) * ψ t * ‖deriv γ t‖ := by ext t; ring
  rw [hfun, intervalIntegral.integral_add hφ hψ]

/-- Subtraction law for `laplaceSingleLayerOp` on integrable densities. -/
theorem laplaceSingleLayerOp_sub {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable
      (fun t ↦ laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖) volume a b)
    (hψ : IntervalIntegrable
      (fun t ↦ laplaceFundamental x (γ t) * ψ t * ‖deriv γ t‖) volume a b) :
    laplaceSingleLayerOp γ a b x (fun t ↦ φ t - ψ t) =
      laplaceSingleLayerOp γ a b x φ - laplaceSingleLayerOp γ a b x ψ := by
  simp only [laplaceSingleLayerOp_apply]
  have hfun : (fun t ↦ laplaceFundamental x (γ t) * (φ t - ψ t) * ‖deriv γ t‖) =
      fun t ↦ laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖ -
        laplaceFundamental x (γ t) * ψ t * ‖deriv γ t‖ := by ext t; ring
  rw [hfun, intervalIntegral.integral_sub hφ hψ]

/-- Scalar homogeneity of `laplaceSingleLayerOp`. -/
theorem laplaceSingleLayerOp_const_mul (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) (φ : ℝ → ℝ) :
    laplaceSingleLayerOp γ a b x (fun t ↦ c * φ t) = c * laplaceSingleLayerOp γ a b x φ := by
  simp only [laplaceSingleLayerOp_apply]
  have hfun : (fun t ↦ laplaceFundamental x (γ t) * (c * φ t) * ‖deriv γ t‖) =
      fun t ↦ c * (laplaceFundamental x (γ t) * φ t * ‖deriv γ t‖) := by ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Constant-density evaluation of `laplaceSingleLayerOp`. -/
theorem laplaceSingleLayerOp_const (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) :
    laplaceSingleLayerOp γ a b x (fun _ ↦ c) = c * laplaceSingleLayerOp γ a b x (fun _ ↦ 1) := by
  simpa only [mul_one] using laplaceSingleLayerOp_const_mul γ a b x c (fun _ ↦ 1)

/-- Additivity of `laplaceDoubleLayerOp` on integrable densities. -/
theorem laplaceDoubleLayerOp_add {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable
      (fun t ↦ fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t)
        (-(Complex.I * deriv γ t)) * φ t) volume a b)
    (hψ : IntervalIntegrable
      (fun t ↦ fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t)
        (-(Complex.I * deriv γ t)) * ψ t) volume a b) :
    laplaceDoubleLayerOp γ a b x (fun t ↦ φ t + ψ t) =
      laplaceDoubleLayerOp γ a b x φ + laplaceDoubleLayerOp γ a b x ψ := by
  simp only [laplaceDoubleLayerOp_apply]
  have hfun : (fun t ↦ fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t)
      (-(Complex.I * deriv γ t)) * (φ t + ψ t)) =
      fun t ↦ fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ t +
        fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * ψ t := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_add hφ hψ]

/-- Scalar homogeneity of `laplaceDoubleLayerOp`. -/
theorem laplaceDoubleLayerOp_const_mul (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) (φ : ℝ → ℝ) :
    laplaceDoubleLayerOp γ a b x (fun t ↦ c * φ t) = c * laplaceDoubleLayerOp γ a b x φ := by
  simp only [laplaceDoubleLayerOp_apply]
  have hfun : (fun t ↦ fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t)
      (-(Complex.I * deriv γ t)) * (c * φ t)) =
      fun t ↦ c * (fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t)
        (-(Complex.I * deriv γ t)) * φ t) := by ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Constant-density evaluation of `laplaceDoubleLayerOp`. -/
theorem laplaceDoubleLayerOp_const (γ : ℝ → ℂ) (a b : ℝ) (x : ℂ) (c : ℝ) :
    laplaceDoubleLayerOp γ a b x (fun _ ↦ c) = c * laplaceDoubleLayerOp γ a b x (fun _ ↦ 1) := by
  simpa only [mul_one] using laplaceDoubleLayerOp_const_mul γ a b x c (fun _ ↦ 1)

/-! #### Bridge Lemmas to `BoundaryElement` Flux Integrands -/

/-- Pointwise bridge between the modified Helmholtz single- and double-layer integrands and
`BoundaryElement.modifiedHelmholtzGreenBoundaryFlux`. -/
theorem mh_flux_eq_single_sub_double_integrand (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    BoundaryElement.modifiedHelmholtzGreenBoundaryFlux φ γ x t =
      mhFundamental x (γ t) * normalDerivParam φ γ t * ‖deriv γ t‖ -
        fderiv ℝ (fun w ↦ mhFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ (γ t) := by
  rw [BoundaryElement.modifiedHelmholtzGreenBoundaryFlux_eq_fderiv_neg_I_mul, neg_mul,
    ← normalDerivParam_mul_norm_deriv, mhFundamental_def]
  ring

/-- Pointwise bridge between the Laplace single- and double-layer integrands and
`BoundaryElement.greenBoundaryFlux`. -/
theorem laplace_flux_eq_single_sub_double_integrand (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    BoundaryElement.greenBoundaryFlux φ γ x t =
      laplaceFundamental x (γ t) * normalDerivParam φ γ t * ‖deriv γ t‖ -
        fderiv ℝ (fun w ↦ laplaceFundamental x w) (γ t) (-(Complex.I * deriv γ t)) * φ (γ t) := by
  rw [BoundaryElement.greenBoundaryFlux_eq_fderiv_neg_I_mul, neg_mul,
    ← normalDerivParam_mul_norm_deriv, laplaceFundamental_def]
  ring

private lemma intervalIntegrable_fderiv_neg_I_mul_of_ac {γ : ℝ → ℂ} {a b : ℝ} {W : Set ℂ}
    {f : ℂ → ℝ} {g : ℝ → ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hW : IsOpen W)
    (hγW : MapsTo γ (uIcc a b) W) (hf : ContDiffOn ℝ 2 f W) (hg : ContinuousOn g (uIcc a b)) :
    IntervalIntegrable
      (fun t ↦ fderiv ℝ f (γ t) (-(Complex.I * deriv γ t)) * g t) volume a b := by
  have heq : (fun t ↦ fderiv ℝ f (γ t) (-(Complex.I * deriv γ t)) * g t) =
      fun t ↦ (fderiv ℝ f (γ t) 1 * g t) * (deriv γ t).im -
        (fderiv ℝ f (γ t) Complex.I * g t) * (deriv γ t).re := by
    ext t
    have hvec : -(Complex.I * deriv γ t) =
        (deriv γ t).im • (1 : ℂ) - (deriv γ t).re • Complex.I := by
      apply Complex.ext <;> simp
    rw [hvec, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [heq]
  have hfd_cont : ContinuousOn (fderiv ℝ f) W :=
    hf.continuousOn_fderiv_of_isOpen hW (by norm_num)
  have h1 : ContinuousOn (fun t ↦ fderiv ℝ f (γ t) 1) (uIcc a b) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd_cont).comp
      hγ.continuousOn hγW
  have hI : ContinuousOn (fun t ↦ fderiv ℝ f (γ t) Complex.I) (uIcc a b) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd_cont).comp
      hγ.continuousOn hγW
  have hd_int : IntervalIntegrable (deriv γ) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have him_int : IntervalIntegrable (fun t ↦ (deriv γ t).im) volume a b :=
    ⟨hd_int.1.im, hd_int.2.im⟩
  have hre_int : IntervalIntegrable (fun t ↦ (deriv γ t).re) volume a b :=
    ⟨hd_int.1.re, hd_int.2.re⟩
  exact (him_int.continuousOn_mul (h1.mul hg)).sub (hre_int.continuousOn_mul (hI.mul hg))

private lemma intervalIntegrable_single_flux_of_ac {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    {φ K : ℂ → ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hU : IsOpen U)
    (hγU : MapsTo γ (uIcc a b) U) (hφ : ContDiffOn ℝ 2 φ U)
    (hK : ContinuousOn (fun t ↦ K (γ t)) (uIcc a b)) :
    IntervalIntegrable (fun t ↦ K (γ t) * normalDerivParam φ γ t * ‖deriv γ t‖) volume a b := by
  have heq : (fun t ↦ K (γ t) * normalDerivParam φ γ t * ‖deriv γ t‖) =
      fun t ↦ fderiv ℝ φ (γ t) (-(Complex.I * deriv γ t)) * K (γ t) := by
    ext t; rw [mul_assoc, normalDerivParam_mul_norm_deriv, mul_comm]
  rw [heq]
  exact intervalIntegrable_fderiv_neg_I_mul_of_ac hγ hU hγU hφ hK

/-- Integral bridge: for an absolutely continuous curve `γ` in an open set `U` where `φ` is `C²`
and `x ∉ γ([a, b])`, the modified Helmholtz Green boundary flux integral equals
`𝒮^{G_x}|_γ[∂φ/∂n] - 𝒟^{G_x}_n|_γ[φ]`. -/
theorem integral_mhGreenBoundaryFlux_eq_single_sub_double {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    {φ : ℂ → ℝ} {x : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hU : IsOpen U)
    (hγU : MapsTo γ (uIcc a b) U) (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    (∫ t in a..b, BoundaryElement.modifiedHelmholtzGreenBoundaryFlux φ γ x t) =
      mhSingleLayerOp γ a b x (normalDerivParam φ γ) -
        mhDoubleLayerOp γ a b x (φ ∘ γ) := by
  have hmaps : MapsTo γ (uIcc a b) ({x}ᶜ : Set ℂ) := fun t ht h ↦ hx ⟨t, ht, h⟩
  have hG_cd : ContDiffOn ℝ 2 (fun w ↦ mhFundamental x w) ({x}ᶜ : Set ℂ) := fun w hw ↦ by
    have hfun : (fun z ↦ mhFundamental x z) =
        fun z ↦ BoundaryElement.planarModifiedHelmholtzKernel (z - x) := by
      ext z; exact mhFundamental_comm x z
    rw [hfun]
    exact (BoundaryElement.contDiffAt_planarModifiedHelmholtzKernel_sub
      (Set.mem_compl_singleton_iff.mp hw)).contDiffWithinAt
  have h1 := intervalIntegrable_single_flux_of_ac hγ hU hγU hφ
    (hG_cd.continuousOn.comp hγ.continuousOn hmaps)
  have h2 := intervalIntegrable_fderiv_neg_I_mul_of_ac hγ isOpen_compl_singleton hmaps hG_cd
    (hφ.continuousOn.comp hγ.continuousOn hγU)
  rw [mhSingleLayerOp_apply, mhDoubleLayerOp_apply, ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun t _ ↦ mh_flux_eq_single_sub_double_integrand φ γ x t

/-- Integral bridge: for an absolutely continuous curve `γ` in an open set `U` where `φ` is `C²`
and `x ∉ γ([a, b])`, the Laplace Green boundary flux integral equals
`𝒮^{Φ_x}|_γ[∂φ/∂n] - 𝒟^{Φ_x}_n|_γ[φ]`. -/
theorem integral_laplaceGreenBoundaryFlux_eq_single_sub_double {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    {φ : ℂ → ℝ} {x : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hU : IsOpen U)
    (hγU : MapsTo γ (uIcc a b) U) (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    (∫ t in a..b, BoundaryElement.greenBoundaryFlux φ γ x t) =
      laplaceSingleLayerOp γ a b x (normalDerivParam φ γ) -
        laplaceDoubleLayerOp γ a b x (φ ∘ γ) := by
  have hmaps : MapsTo γ (uIcc a b) ({x}ᶜ : Set ℂ) := fun t ht h ↦ hx ⟨t, ht, h⟩
  have hΦ_cd : ContDiffOn ℝ 2 (fun w ↦ laplaceFundamental x w) ({x}ᶜ : Set ℂ) := fun w hw ↦ by
    have hfun : (fun z ↦ laplaceFundamental x z) =
        fun z ↦ TauCeti.planarNewtonianKernel (z - x) := by
      ext z; exact laplaceFundamental_comm x z
    rw [hfun]
    exact (TauCeti.contDiffAt_planarNewtonianKernel_sub
      (Set.mem_compl_singleton_iff.mp hw)).contDiffWithinAt
  have h1 := intervalIntegrable_single_flux_of_ac hγ hU hγU hφ
    (hΦ_cd.continuousOn.comp hγ.continuousOn hmaps)
  have h2 := intervalIntegrable_fderiv_neg_I_mul_of_ac hγ isOpen_compl_singleton hmaps hΦ_cd
    (hφ.continuousOn.comp hγ.continuousOn hγU)
  rw [laplaceSingleLayerOp_apply, laplaceDoubleLayerOp_apply, ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun t _ ↦
    laplace_flux_eq_single_sub_double_integrand φ γ x t

/-! ### Section 2: Annular Green's Representation Formulas for PDE Solutions -/

/-- **Annular Modified Helmholtz Green's Representation Formula**: for any `C²` solution `σ` of
`Δ σ = σ` on an annular domain `Ω` bounded by positively oriented nested simple closed AC curves
`γ_in` (`Γ₀`) and `γ_out` (`Γ`), every interior point `x_* ∈ Ω` satisfies
`(𝒟_n|_Γ[σ] - 𝒟_{n₀}|_{Γ₀}[σ]) - (𝒮|_Γ[∂σ/∂n] - 𝒮|_{Γ₀}[∂σ/∂n₀]) = -σ(x_*)`. -/
theorem mh_annulus_green_representation
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {σ : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hpos_out : TauCeti.Contour.jordanSign γ_out a_out b_out = 1)
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hpos_in : TauCeti.Contour.jordanSign γ_in a_in b_in = 1)
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hpde : ∀ z ∈ (TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out)) \
      TauCeti.filledHull (γ_in '' uIcc a_in b_in), Δ σ z = σ z)
    (hx : x ∈ (TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out)) \
      TauCeti.filledHull (γ_in '' uIcc a_in b_in)) :
    (mhDoubleLayerOp γ_out a_out b_out x (σ ∘ γ_out) -
      mhDoubleLayerOp γ_in a_in b_in x (σ ∘ γ_in)) -
    (mhSingleLayerOp γ_out a_out b_out x (normalDerivParam σ γ_out) -
      mhSingleLayerOp γ_in a_in b_in x (normalDerivParam σ γ_in)) = -σ x := by
  set C_out := γ_out '' uIcc a_out b_out
  set C_in := γ_in '' uIcc a_in b_in
  set Ω := (TauCeti.filledHull C_out \ C_out) \ TauCeti.filledHull C_in
  have hx_out : x ∉ C_out := hx.1.2
  have hx_in : x ∉ C_in := fun h ↦ hx.2 (TauCeti.subset_filledHull h)
  have hγout_U : MapsTo γ_out (uIcc a_out b_out) U := fun t ht ↦
    hregion ⟨TauCeti.subset_filledHull ⟨t, ht, rfl⟩, fun hDin ↦ (hnest hDin.1).2 ⟨t, ht, rfl⟩⟩
  have hγin_U : MapsTo γ_in (uIcc a_in b_in) U := fun t ht ↦ by
    have hmem : γ_in t ∈ C_in := ⟨t, ht, rfl⟩
    exact hregion ⟨(hnest (TauCeti.subset_filledHull hmem)).1, fun hDin ↦ hDin.2 hmem⟩
  have hid := (BoundaryElement.green_third_identity_modifiedHelmholtz_annulus
    hab_out hγ_out hclosed_out hinj_out hab_in hγ_in hclosed_in hinj_in
    hnest hU hregion hσ hx_out hx_in).2.2.2
  have hΩ_meas : MeasurableSet Ω :=
    ((isCompact_uIcc.image_of_continuousOn hγ_out.continuousOn).isClosed.isOpen_filledHull_sdiff
      |>.sdiff
      (isCompact_uIcc.image_of_continuousOn hγ_in.continuousOn).isClosed.isClosed_filledHull)
      |>.measurableSet
  have hzero : ∫ z in Ω, BoundaryElement.planarModifiedHelmholtzKernel (x - z) *
      (Δ σ z - σ z) = 0 := by
    rw [setIntegral_congr_fun hΩ_meas (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
      rw [hpde z hz, sub_self, mul_zero]]
    simp
  rw [hzero, Set.indicator_of_mem hx, hpos_out, hpos_in, Int.cast_one, one_mul, one_mul,
    integral_mhGreenBoundaryFlux_eq_single_sub_double hγ_out hU hγout_U hσ hx_out,
    integral_mhGreenBoundaryFlux_eq_single_sub_double hγ_in hU hγin_U hσ hx_in] at hid
  linarith

/-- **Annular Laplace Green's Representation Formula**: for any `C²` harmonic function `p`
(`Δ p = 0`) on an annular domain `Ω` bounded by positively oriented nested simple closed AC curves
`γ_in` (`Γ₀`) and `γ_out` (`Γ`), every interior point `x_* ∈ Ω` satisfies
`(𝒮|_Γ[∂p/∂n] - 𝒮|_{Γ₀}[∂p/∂n₀]) - (𝒟_n|_Γ[p] - 𝒟_{n₀}|_{Γ₀}[p]) = p(x_*)`. -/
theorem laplace_annulus_green_representation
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {p : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hpos_out : TauCeti.Contour.jordanSign γ_out a_out b_out = 1)
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hpos_in : TauCeti.Contour.jordanSign γ_in a_in b_in = 1)
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hp : ContDiffOn ℝ 2 p U)
    (hpde : ∀ z ∈ (TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out)) \
      TauCeti.filledHull (γ_in '' uIcc a_in b_in), Δ p z = 0)
    (hx : x ∈ (TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out)) \
      TauCeti.filledHull (γ_in '' uIcc a_in b_in)) :
    (laplaceSingleLayerOp γ_out a_out b_out x (normalDerivParam p γ_out) -
      laplaceSingleLayerOp γ_in a_in b_in x (normalDerivParam p γ_in)) -
    (laplaceDoubleLayerOp γ_out a_out b_out x (p ∘ γ_out) -
      laplaceDoubleLayerOp γ_in a_in b_in x (p ∘ γ_in)) = p x := by
  set C_out := γ_out '' uIcc a_out b_out
  set C_in := γ_in '' uIcc a_in b_in
  set Ω := (TauCeti.filledHull C_out \ C_out) \ TauCeti.filledHull C_in
  have hx_out : x ∉ C_out := hx.1.2
  have hx_in : x ∉ C_in := fun h ↦ hx.2 (TauCeti.subset_filledHull h)
  have hγout_U : MapsTo γ_out (uIcc a_out b_out) U := fun t ht ↦
    hregion ⟨TauCeti.subset_filledHull ⟨t, ht, rfl⟩, fun hDin ↦ (hnest hDin.1).2 ⟨t, ht, rfl⟩⟩
  have hγin_U : MapsTo γ_in (uIcc a_in b_in) U := fun t ht ↦ by
    have hmem : γ_in t ∈ C_in := ⟨t, ht, rfl⟩
    exact hregion ⟨(hnest (TauCeti.subset_filledHull hmem)).1, fun hDin ↦ hDin.2 hmem⟩
  have hid := BoundaryElement.green_third_identity_annulus
    hab_out hγ_out hclosed_out hinj_out hab_in hγ_in hclosed_in hinj_in
    hnest hU hregion hp hx_out hx_in
  dsimp only at hid
  have hΩ_meas : MeasurableSet Ω :=
    ((isCompact_uIcc.image_of_continuousOn hγ_out.continuousOn).isClosed.isOpen_filledHull_sdiff
      |>.sdiff
      (isCompact_uIcc.image_of_continuousOn hγ_in.continuousOn).isClosed.isClosed_filledHull)
      |>.measurableSet
  have hzero : ∫ z in Ω, TauCeti.planarNewtonianKernel (x - z) * Δ p z = 0 := by
    rw [setIntegral_congr_fun hΩ_meas (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
      rw [hpde z hz, mul_zero]]
    simp
  rw [hzero, Set.indicator_of_mem hx, hpos_out, hpos_in, Int.cast_one, one_mul, one_mul,
    integral_laplaceGreenBoundaryFlux_eq_single_sub_double hγ_out hU hγout_U hp hx_out,
    integral_laplaceGreenBoundaryFlux_eq_single_sub_double hγ_in hU hγin_U hp hx_in] at hid
  linarith

/-! ### Section 3: Jump-Limit Derivation of the 2×2 BIM Operator Systems -/

/-- Left-hand 2×2 block-operator application for the direct nutrient BIM system, evaluated at
collocation points `x₀ ∈ Γ₀` and `x ∈ Γ` on the unknown pair `(q₀, s) = (∂σ/∂n₀|_{Γ₀}, σ|_Γ)`. -/
def nutrientBimMatApply (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out β : ℝ)
    (x₀ x : ℂ) (q₀ s : ℝ → ℝ) (s_at_x : ℝ) : ℝ × ℝ :=
  (mhSingleLayerOp γ_in a_in b_in x₀ q₀ +
      (β * mhSingleLayerOp γ_out a_out b_out x₀ s + mhDoubleLayerOp γ_out a_out b_out x₀ s),
   mhSingleLayerOp γ_in a_in b_in x q₀ +
      (β * mhSingleLayerOp γ_out a_out b_out x s + mhDoubleLayerOp γ_out a_out b_out x s +
        (1 / 2 : ℝ) * s_at_x))

/-- Definitional unfolding of `nutrientBimMatApply`. -/
theorem nutrientBimMatApply_def (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out β : ℝ)
    (x₀ x : ℂ) (q₀ s : ℝ → ℝ) (s_at_x : ℝ) :
    nutrientBimMatApply γ_in γ_out a_in b_in a_out b_out β x₀ x q₀ s s_at_x =
      (mhSingleLayerOp γ_in a_in b_in x₀ q₀ +
          (β * mhSingleLayerOp γ_out a_out b_out x₀ s + mhDoubleLayerOp γ_out a_out b_out x₀ s),
       mhSingleLayerOp γ_in a_in b_in x q₀ +
          (β * mhSingleLayerOp γ_out a_out b_out x s + mhDoubleLayerOp γ_out a_out b_out x s +
            (1 / 2 : ℝ) * s_at_x)) := by rfl

/-- Pointwise evaluation of `nutrientBimMatApply`. -/
@[simp]
theorem nutrientBimMatApply_apply (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out β : ℝ)
    (x₀ x : ℂ) (q₀ s : ℝ → ℝ) (s_at_x : ℝ) :
    nutrientBimMatApply γ_in γ_out a_in b_in a_out b_out β x₀ x q₀ s s_at_x =
      (mhSingleLayerOp γ_in a_in b_in x₀ q₀ +
          (β * mhSingleLayerOp γ_out a_out b_out x₀ s + mhDoubleLayerOp γ_out a_out b_out x₀ s),
       mhSingleLayerOp γ_in a_in b_in x q₀ +
          (β * mhSingleLayerOp γ_out a_out b_out x s + mhDoubleLayerOp γ_out a_out b_out x s +
            (1 / 2 : ℝ) * s_at_x)) := by rfl

/-- Right-hand side vector for the direct nutrient BIM system at collocation points `x₀ ∈ Γ₀`
and `x ∈ Γ`. -/
def nutrientBimRhs (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out β σ_under : ℝ)
    (x₀ x : ℂ) : ℝ × ℝ :=
  (σ_under * (mhDoubleLayerOp γ_in a_in b_in x₀ (fun _ ↦ 1) - (1 / 2 : ℝ)) +
      β * mhSingleLayerOp γ_out a_out b_out x₀ (fun _ ↦ 1),
   σ_under * mhDoubleLayerOp γ_in a_in b_in x (fun _ ↦ 1) +
      β * mhSingleLayerOp γ_out a_out b_out x (fun _ ↦ 1))

/-- Definitional unfolding of `nutrientBimRhs`. -/
theorem nutrientBimRhs_def (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out β σ_under : ℝ)
    (x₀ x : ℂ) :
    nutrientBimRhs γ_in γ_out a_in b_in a_out b_out β σ_under x₀ x =
      (σ_under * (mhDoubleLayerOp γ_in a_in b_in x₀ (fun _ ↦ 1) - (1 / 2 : ℝ)) +
          β * mhSingleLayerOp γ_out a_out b_out x₀ (fun _ ↦ 1),
       σ_under * mhDoubleLayerOp γ_in a_in b_in x (fun _ ↦ 1) +
          β * mhSingleLayerOp γ_out a_out b_out x (fun _ ↦ 1)) := by rfl

/-- Pointwise evaluation of `nutrientBimRhs`. -/
@[simp]
theorem nutrientBimRhs_apply (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out β σ_under : ℝ)
    (x₀ x : ℂ) :
    nutrientBimRhs γ_in γ_out a_in b_in a_out b_out β σ_under x₀ x =
      (σ_under * (mhDoubleLayerOp γ_in a_in b_in x₀ (fun _ ↦ 1) - (1 / 2 : ℝ)) +
          β * mhSingleLayerOp γ_out a_out b_out x₀ (fun _ ↦ 1),
       σ_under * mhDoubleLayerOp γ_in a_in b_in x (fun _ ↦ 1) +
          β * mhSingleLayerOp γ_out a_out b_out x (fun _ ↦ 1)) := by rfl

/-- Left-hand 2×2 block-operator application for the direct Laplace pressure BIM system, evaluated
at collocation points `x₀ ∈ Γ₀` and `x ∈ Γ` on the unknown pair
`(p₀, q) = (p|_{Γ₀}, ∂p/∂n|_Γ)`. -/
def pressureBimMatApply (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out : ℝ)
    (x₀ x : ℂ) (p₀ q : ℝ → ℝ) (p_at_x₀ : ℝ) : ℝ × ℝ :=
  (-(1 / 2 : ℝ) * p_at_x₀ + laplaceDoubleLayerOp γ_in a_in b_in x₀ p₀ +
      laplaceSingleLayerOp γ_out a_out b_out x₀ q,
   laplaceDoubleLayerOp γ_in a_in b_in x p₀ +
      laplaceSingleLayerOp γ_out a_out b_out x q)

/-- Definitional unfolding of `pressureBimMatApply`. -/
theorem pressureBimMatApply_def (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out : ℝ)
    (x₀ x : ℂ) (p₀ q : ℝ → ℝ) (p_at_x₀ : ℝ) :
    pressureBimMatApply γ_in γ_out a_in b_in a_out b_out x₀ x p₀ q p_at_x₀ =
      (-(1 / 2 : ℝ) * p_at_x₀ + laplaceDoubleLayerOp γ_in a_in b_in x₀ p₀ +
          laplaceSingleLayerOp γ_out a_out b_out x₀ q,
       laplaceDoubleLayerOp γ_in a_in b_in x p₀ +
          laplaceSingleLayerOp γ_out a_out b_out x q) := by rfl

/-- Pointwise evaluation of `pressureBimMatApply`. -/
@[simp]
theorem pressureBimMatApply_apply (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out : ℝ)
    (x₀ x : ℂ) (p₀ q : ℝ → ℝ) (p_at_x₀ : ℝ) :
    pressureBimMatApply γ_in γ_out a_in b_in a_out b_out x₀ x p₀ q p_at_x₀ =
      (-(1 / 2 : ℝ) * p_at_x₀ + laplaceDoubleLayerOp γ_in a_in b_in x₀ p₀ +
          laplaceSingleLayerOp γ_out a_out b_out x₀ q,
       laplaceDoubleLayerOp γ_in a_in b_in x p₀ +
          laplaceSingleLayerOp γ_out a_out b_out x q) := by rfl

/-- Right-hand side vector for the direct Laplace pressure BIM system at collocation points
`x₀ ∈ Γ₀` and `x ∈ Γ`, given the prescribed boundary data `(q₀, p_out) = (∂p/∂n₀|_{Γ₀}, p|_Γ)`. -/
def pressureBimRhs (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out : ℝ)
    (x₀ x : ℂ) (q₀ p_out : ℝ → ℝ) (p_at_x : ℝ) : ℝ × ℝ :=
  (laplaceSingleLayerOp γ_in a_in b_in x₀ q₀ +
      laplaceDoubleLayerOp γ_out a_out b_out x₀ p_out,
   laplaceSingleLayerOp γ_in a_in b_in x q₀ +
      (laplaceDoubleLayerOp γ_out a_out b_out x p_out + (1 / 2 : ℝ) * p_at_x))

/-- Definitional unfolding of `pressureBimRhs`. -/
theorem pressureBimRhs_def (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out : ℝ)
    (x₀ x : ℂ) (q₀ p_out : ℝ → ℝ) (p_at_x : ℝ) :
    pressureBimRhs γ_in γ_out a_in b_in a_out b_out x₀ x q₀ p_out p_at_x =
      (laplaceSingleLayerOp γ_in a_in b_in x₀ q₀ +
          laplaceDoubleLayerOp γ_out a_out b_out x₀ p_out,
       laplaceSingleLayerOp γ_in a_in b_in x q₀ +
          (laplaceDoubleLayerOp γ_out a_out b_out x p_out + (1 / 2 : ℝ) * p_at_x)) := by rfl

/-- Pointwise evaluation of `pressureBimRhs`. -/
@[simp]
theorem pressureBimRhs_apply (γ_in γ_out : ℝ → ℂ) (a_in b_in a_out b_out : ℝ)
    (x₀ x : ℂ) (q₀ p_out : ℝ → ℝ) (p_at_x : ℝ) :
    pressureBimRhs γ_in γ_out a_in b_in a_out b_out x₀ x q₀ p_out p_at_x =
      (laplaceSingleLayerOp γ_in a_in b_in x₀ q₀ +
          laplaceDoubleLayerOp γ_out a_out b_out x₀ p_out,
       laplaceSingleLayerOp γ_in a_in b_in x q₀ +
          (laplaceDoubleLayerOp γ_out a_out b_out x p_out + (1 / 2 : ℝ) * p_at_x)) := by rfl

/-- **First Row of the Nutrient BIM System (`x₀ ∈ Γ₀`)**: taking the one-sided interior limit
`x₀ + h n₀ → x₀` (`h → 0⁺`) in the annular modified Helmholtz Green's representation formula,
applying the exterior double-layer jump `+1/2 I` on `Γ₀` together with the Dirichlet condition
`σ|_{Γ₀} = σ_under` and Robin condition `(∂σ/∂n)|_Γ = β (1 - σ|_Γ)`, yields the first nutrient
boundary integral equation. -/
theorem nutrient_bim_row1_from_jump_limit
    {γ_in γ_out : ℝ → ℂ} {a_in b_in a_out b_out β σ_under : ℝ}
    {σ : ℂ → ℝ} {x₀ n₀ : ℂ}
    (hrep : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (mhDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (σ ∘ γ_out) -
        mhDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (σ ∘ γ_in)) -
      (mhSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam σ γ_out) -
        mhSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam σ γ_in)) =
        -σ (x₀ + h • n₀))
    (hσ_lim : Tendsto (fun h : ℝ ↦ σ (x₀ + h • n₀)) (𝓝[>] 0) (𝓝 σ_under))
    (hD_in : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (σ ∘ γ_in))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_in a_in b_in x₀ (σ ∘ γ_in) + (1 / 2 : ℝ) * σ_under)))
    (hD_out : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (σ ∘ γ_out))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_out a_out b_out x₀ (σ ∘ γ_out))))
    (hS_in : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam σ γ_in))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_in a_in b_in x₀ (normalDerivParam σ γ_in))))
    (hS_out : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam σ γ_out))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_out a_out b_out x₀ (normalDerivParam σ γ_out))))
    (hbc_in : ∀ t ∈ uIcc a_in b_in, σ (γ_in t) = σ_under)
    (hbc_out : ∀ t ∈ uIcc a_out b_out,
      normalDerivParam σ γ_out t = β * (1 - σ (γ_out t)))
    (hint1 : IntervalIntegrable
      (fun t ↦ mhFundamental x₀ (γ_out t) * (1 : ℝ) * ‖deriv γ_out t‖) volume a_out b_out)
    (hintσ : IntervalIntegrable
      (fun t ↦ mhFundamental x₀ (γ_out t) * σ (γ_out t) * ‖deriv γ_out t‖) volume a_out b_out) :
    mhSingleLayerOp γ_in a_in b_in x₀ (normalDerivParam σ γ_in) +
      (β * mhSingleLayerOp γ_out a_out b_out x₀ (σ ∘ γ_out) +
        mhDoubleLayerOp γ_out a_out b_out x₀ (σ ∘ γ_out)) =
      σ_under * (mhDoubleLayerOp γ_in a_in b_in x₀ (fun _ ↦ 1) - (1 / 2 : ℝ)) +
        β * mhSingleLayerOp γ_out a_out b_out x₀ (fun _ ↦ 1) := by
  have heq := tendsto_nhds_unique (((hD_out.sub hD_in).sub (hS_out.sub hS_in)).congr' hrep)
    hσ_lim.neg
  have hD_in_eq : mhDoubleLayerOp γ_in a_in b_in x₀ (σ ∘ γ_in) =
      σ_under * mhDoubleLayerOp γ_in a_in b_in x₀ (fun _ ↦ 1) := by
    rw [← mhDoubleLayerOp_const, mhDoubleLayerOp_apply, mhDoubleLayerOp_apply]
    exact intervalIntegral.integral_congr fun t ht ↦ by simp [hbc_in t ht]
  have hS_out_eq : mhSingleLayerOp γ_out a_out b_out x₀ (normalDerivParam σ γ_out) =
      β * (mhSingleLayerOp γ_out a_out b_out x₀ (fun _ ↦ 1) -
        mhSingleLayerOp γ_out a_out b_out x₀ (σ ∘ γ_out)) := by
    have hsub : mhSingleLayerOp γ_out a_out b_out x₀ (fun t ↦ 1 - σ (γ_out t)) =
        mhSingleLayerOp γ_out a_out b_out x₀ (fun _ ↦ 1) -
          mhSingleLayerOp γ_out a_out b_out x₀ (σ ∘ γ_out) :=
      mhSingleLayerOp_sub (φ := fun _ ↦ 1) (ψ := σ ∘ γ_out) hint1 hintσ
    rw [← hsub, ← mhSingleLayerOp_const_mul, mhSingleLayerOp_apply, mhSingleLayerOp_apply]
    exact intervalIntegral.integral_congr fun t ht ↦ by rw [hbc_out t ht]
  rw [hD_in_eq, hS_out_eq] at heq
  linarith

/-- **Second Row of the Nutrient BIM System (`x ∈ Γ`)**: taking the one-sided interior limit
`x - h n → x` (`h → 0⁺`) in the annular modified Helmholtz Green's representation formula,
applying the interior double-layer jump `-1/2 I` on `Γ` together with the Dirichlet and Robin
boundary conditions, yields the second nutrient boundary integral equation. -/
theorem nutrient_bim_row2_from_jump_limit
    {γ_in γ_out : ℝ → ℂ} {a_in b_in a_out b_out β σ_under : ℝ}
    {σ : ℂ → ℝ} {x n : ℂ}
    (hrep : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (mhDoubleLayerOp γ_out a_out b_out (x - h • n) (σ ∘ γ_out) -
        mhDoubleLayerOp γ_in a_in b_in (x - h • n) (σ ∘ γ_in)) -
      (mhSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam σ γ_out) -
        mhSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam σ γ_in)) =
        -σ (x - h • n))
    (hσ_lim : Tendsto (fun h : ℝ ↦ σ (x - h • n)) (𝓝[>] 0) (𝓝 (σ x)))
    (hD_in : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_in a_in b_in (x - h • n) (σ ∘ γ_in))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_in a_in b_in x (σ ∘ γ_in))))
    (hD_out : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_out a_out b_out (x - h • n) (σ ∘ γ_out))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_out a_out b_out x (σ ∘ γ_out) - (1 / 2 : ℝ) * σ x)))
    (hS_in : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam σ γ_in))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_in a_in b_in x (normalDerivParam σ γ_in))))
    (hS_out : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam σ γ_out))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_out a_out b_out x (normalDerivParam σ γ_out))))
    (hbc_in : ∀ t ∈ uIcc a_in b_in, σ (γ_in t) = σ_under)
    (hbc_out : ∀ t ∈ uIcc a_out b_out,
      normalDerivParam σ γ_out t = β * (1 - σ (γ_out t)))
    (hint1 : IntervalIntegrable
      (fun t ↦ mhFundamental x (γ_out t) * (1 : ℝ) * ‖deriv γ_out t‖) volume a_out b_out)
    (hintσ : IntervalIntegrable
      (fun t ↦ mhFundamental x (γ_out t) * σ (γ_out t) * ‖deriv γ_out t‖) volume a_out b_out) :
    mhSingleLayerOp γ_in a_in b_in x (normalDerivParam σ γ_in) +
      (β * mhSingleLayerOp γ_out a_out b_out x (σ ∘ γ_out) +
        mhDoubleLayerOp γ_out a_out b_out x (σ ∘ γ_out) + (1 / 2 : ℝ) * σ x) =
      σ_under * mhDoubleLayerOp γ_in a_in b_in x (fun _ ↦ 1) +
        β * mhSingleLayerOp γ_out a_out b_out x (fun _ ↦ 1) := by
  have heq := tendsto_nhds_unique (((hD_out.sub hD_in).sub (hS_out.sub hS_in)).congr' hrep)
    hσ_lim.neg
  have hD_in_eq : mhDoubleLayerOp γ_in a_in b_in x (σ ∘ γ_in) =
      σ_under * mhDoubleLayerOp γ_in a_in b_in x (fun _ ↦ 1) := by
    rw [← mhDoubleLayerOp_const, mhDoubleLayerOp_apply, mhDoubleLayerOp_apply]
    exact intervalIntegral.integral_congr fun t ht ↦ by simp [hbc_in t ht]
  have hS_out_eq : mhSingleLayerOp γ_out a_out b_out x (normalDerivParam σ γ_out) =
      β * (mhSingleLayerOp γ_out a_out b_out x (fun _ ↦ 1) -
        mhSingleLayerOp γ_out a_out b_out x (σ ∘ γ_out)) := by
    have hsub : mhSingleLayerOp γ_out a_out b_out x (fun t ↦ 1 - σ (γ_out t)) =
        mhSingleLayerOp γ_out a_out b_out x (fun _ ↦ 1) -
          mhSingleLayerOp γ_out a_out b_out x (σ ∘ γ_out) :=
      mhSingleLayerOp_sub (φ := fun _ ↦ 1) (ψ := σ ∘ γ_out) hint1 hintσ
    rw [← hsub, ← mhSingleLayerOp_const_mul, mhSingleLayerOp_apply, mhSingleLayerOp_apply]
    exact intervalIntegral.integral_congr fun t ht ↦ by rw [hbc_out t ht]
  rw [hD_in_eq, hS_out_eq] at heq
  linarith

/-- **Coupled 2×2 Direct Nutrient BIM System**: combining both boundary jump limits recovers the
2×2 block-operator linear system for `(∂σ/∂n₀|_{Γ₀}, σ|_Γ)`. -/
theorem nutrient_bim_system_from_jump_limits
    {γ_in γ_out : ℝ → ℂ} {a_in b_in a_out b_out β σ_under : ℝ}
    {σ : ℂ → ℝ} {x₀ n₀ x n : ℂ}
    (hrep₀ : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (mhDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (σ ∘ γ_out) -
        mhDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (σ ∘ γ_in)) -
      (mhSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam σ γ_out) -
        mhSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam σ γ_in)) =
        -σ (x₀ + h • n₀))
    (hrep : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (mhDoubleLayerOp γ_out a_out b_out (x - h • n) (σ ∘ γ_out) -
        mhDoubleLayerOp γ_in a_in b_in (x - h • n) (σ ∘ γ_in)) -
      (mhSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam σ γ_out) -
        mhSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam σ γ_in)) =
        -σ (x - h • n))
    (hσ_lim₀ : Tendsto (fun h : ℝ ↦ σ (x₀ + h • n₀)) (𝓝[>] 0) (𝓝 σ_under))
    (hσ_lim : Tendsto (fun h : ℝ ↦ σ (x - h • n)) (𝓝[>] 0) (𝓝 (σ x)))
    (hD_in₀ : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (σ ∘ γ_in))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_in a_in b_in x₀ (σ ∘ γ_in) + (1 / 2 : ℝ) * σ_under)))
    (hD_out₀ : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (σ ∘ γ_out))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_out a_out b_out x₀ (σ ∘ γ_out))))
    (hS_in₀ : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam σ γ_in))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_in a_in b_in x₀ (normalDerivParam σ γ_in))))
    (hS_out₀ : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam σ γ_out))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_out a_out b_out x₀ (normalDerivParam σ γ_out))))
    (hD_in : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_in a_in b_in (x - h • n) (σ ∘ γ_in))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_in a_in b_in x (σ ∘ γ_in))))
    (hD_out : Tendsto
      (fun h : ℝ ↦ mhDoubleLayerOp γ_out a_out b_out (x - h • n) (σ ∘ γ_out))
      (𝓝[>] 0) (𝓝 (mhDoubleLayerOp γ_out a_out b_out x (σ ∘ γ_out) - (1 / 2 : ℝ) * σ x)))
    (hS_in : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam σ γ_in))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_in a_in b_in x (normalDerivParam σ γ_in))))
    (hS_out : Tendsto
      (fun h : ℝ ↦ mhSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam σ γ_out))
      (𝓝[>] 0) (𝓝 (mhSingleLayerOp γ_out a_out b_out x (normalDerivParam σ γ_out))))
    (hbc_in : ∀ t ∈ uIcc a_in b_in, σ (γ_in t) = σ_under)
    (hbc_out : ∀ t ∈ uIcc a_out b_out,
      normalDerivParam σ γ_out t = β * (1 - σ (γ_out t)))
    (hint1₀ : IntervalIntegrable
      (fun t ↦ mhFundamental x₀ (γ_out t) * (1 : ℝ) * ‖deriv γ_out t‖) volume a_out b_out)
    (hintσ₀ : IntervalIntegrable
      (fun t ↦ mhFundamental x₀ (γ_out t) * σ (γ_out t) * ‖deriv γ_out t‖) volume a_out b_out)
    (hint1 : IntervalIntegrable
      (fun t ↦ mhFundamental x (γ_out t) * (1 : ℝ) * ‖deriv γ_out t‖) volume a_out b_out)
    (hintσ : IntervalIntegrable
      (fun t ↦ mhFundamental x (γ_out t) * σ (γ_out t) * ‖deriv γ_out t‖) volume a_out b_out) :
    nutrientBimMatApply γ_in γ_out a_in b_in a_out b_out β x₀ x
        (normalDerivParam σ γ_in) (σ ∘ γ_out) (σ x) =
      nutrientBimRhs γ_in γ_out a_in b_in a_out b_out β σ_under x₀ x := by
  ext
  · exact nutrient_bim_row1_from_jump_limit hrep₀ hσ_lim₀ hD_in₀ hD_out₀ hS_in₀ hS_out₀
      hbc_in hbc_out hint1₀ hintσ₀
  · exact nutrient_bim_row2_from_jump_limit hrep hσ_lim hD_in hD_out hS_in hS_out
      hbc_in hbc_out hint1 hintσ

/-- **First Row of the Laplace Pressure BIM System (`x₀ ∈ Γ₀`)**: taking the one-sided interior
limit `x₀ + h n₀ → x₀` (`h → 0⁺`) in the annular Laplace Green's representation formula and
applying the exterior double-layer jump `+1/2 I` on `Γ₀` yields the first pressure boundary
integral equation. -/
theorem pressure_bim_row1_from_jump_limit
    {γ_in γ_out : ℝ → ℂ} {a_in b_in a_out b_out : ℝ}
    {p : ℂ → ℝ} {x₀ n₀ : ℂ}
    (hrep : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (laplaceSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam p γ_out) -
        laplaceSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam p γ_in)) -
      (laplaceDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (p ∘ γ_out) -
        laplaceDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (p ∘ γ_in)) =
        p (x₀ + h • n₀))
    (hp_lim : Tendsto (fun h : ℝ ↦ p (x₀ + h • n₀)) (𝓝[>] 0) (𝓝 (p x₀)))
    (hD_in : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (p ∘ γ_in))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_in a_in b_in x₀ (p ∘ γ_in) + (1 / 2 : ℝ) * p x₀)))
    (hD_out : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (p ∘ γ_out))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_out a_out b_out x₀ (p ∘ γ_out))))
    (hS_in : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam p γ_in))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_in a_in b_in x₀ (normalDerivParam p γ_in))))
    (hS_out : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam p γ_out))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_out a_out b_out x₀ (normalDerivParam p γ_out)))) :
    -(1 / 2 : ℝ) * p x₀ + laplaceDoubleLayerOp γ_in a_in b_in x₀ (p ∘ γ_in) +
      laplaceSingleLayerOp γ_out a_out b_out x₀ (normalDerivParam p γ_out) =
      laplaceSingleLayerOp γ_in a_in b_in x₀ (normalDerivParam p γ_in) +
        laplaceDoubleLayerOp γ_out a_out b_out x₀ (p ∘ γ_out) := by
  have heq := tendsto_nhds_unique (((hS_out.sub hS_in).sub (hD_out.sub hD_in)).congr' hrep) hp_lim
  linarith

/-- **Second Row of the Laplace Pressure BIM System (`x ∈ Γ`)**: taking the one-sided interior
limit `x - h n → x` (`h → 0⁺`) in the annular Laplace Green's representation formula and applying
the interior double-layer jump `-1/2 I` on `Γ` yields the second pressure boundary integral
equation. -/
theorem pressure_bim_row2_from_jump_limit
    {γ_in γ_out : ℝ → ℂ} {a_in b_in a_out b_out : ℝ}
    {p : ℂ → ℝ} {x n : ℂ}
    (hrep : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (laplaceSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam p γ_out) -
        laplaceSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam p γ_in)) -
      (laplaceDoubleLayerOp γ_out a_out b_out (x - h • n) (p ∘ γ_out) -
        laplaceDoubleLayerOp γ_in a_in b_in (x - h • n) (p ∘ γ_in)) =
        p (x - h • n))
    (hp_lim : Tendsto (fun h : ℝ ↦ p (x - h • n)) (𝓝[>] 0) (𝓝 (p x)))
    (hD_in : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_in a_in b_in (x - h • n) (p ∘ γ_in))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_in a_in b_in x (p ∘ γ_in))))
    (hD_out : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_out a_out b_out (x - h • n) (p ∘ γ_out))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_out a_out b_out x (p ∘ γ_out) - (1 / 2 : ℝ) * p x)))
    (hS_in : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam p γ_in))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_in a_in b_in x (normalDerivParam p γ_in))))
    (hS_out : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam p γ_out))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_out a_out b_out x (normalDerivParam p γ_out)))) :
    laplaceDoubleLayerOp γ_in a_in b_in x (p ∘ γ_in) +
      laplaceSingleLayerOp γ_out a_out b_out x (normalDerivParam p γ_out) =
      laplaceSingleLayerOp γ_in a_in b_in x (normalDerivParam p γ_in) +
        (laplaceDoubleLayerOp γ_out a_out b_out x (p ∘ γ_out) + (1 / 2 : ℝ) * p x) := by
  have heq := tendsto_nhds_unique (((hS_out.sub hS_in).sub (hD_out.sub hD_in)).congr' hrep) hp_lim
  linarith

/-- **Coupled 2×2 Direct Laplace Pressure BIM System**: combining both boundary jump limits
recovers the 2×2 block-operator linear system for `(p|_{Γ₀}, ∂p/∂n|_Γ)`. -/
theorem pressure_bim_system_from_jump_limits
    {γ_in γ_out : ℝ → ℂ} {a_in b_in a_out b_out : ℝ}
    {p : ℂ → ℝ} {x₀ n₀ x n : ℂ}
    (hrep₀ : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (laplaceSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam p γ_out) -
        laplaceSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam p γ_in)) -
      (laplaceDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (p ∘ γ_out) -
        laplaceDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (p ∘ γ_in)) =
        p (x₀ + h • n₀))
    (hrep : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (laplaceSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam p γ_out) -
        laplaceSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam p γ_in)) -
      (laplaceDoubleLayerOp γ_out a_out b_out (x - h • n) (p ∘ γ_out) -
        laplaceDoubleLayerOp γ_in a_in b_in (x - h • n) (p ∘ γ_in)) =
        p (x - h • n))
    (hp_lim₀ : Tendsto (fun h : ℝ ↦ p (x₀ + h • n₀)) (𝓝[>] 0) (𝓝 (p x₀)))
    (hp_lim : Tendsto (fun h : ℝ ↦ p (x - h • n)) (𝓝[>] 0) (𝓝 (p x)))
    (hD_in₀ : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_in a_in b_in (x₀ + h • n₀) (p ∘ γ_in))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_in a_in b_in x₀ (p ∘ γ_in) + (1 / 2 : ℝ) * p x₀)))
    (hD_out₀ : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_out a_out b_out (x₀ + h • n₀) (p ∘ γ_out))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_out a_out b_out x₀ (p ∘ γ_out))))
    (hS_in₀ : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_in a_in b_in (x₀ + h • n₀) (normalDerivParam p γ_in))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_in a_in b_in x₀ (normalDerivParam p γ_in))))
    (hS_out₀ : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_out a_out b_out (x₀ + h • n₀) (normalDerivParam p γ_out))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_out a_out b_out x₀ (normalDerivParam p γ_out))))
    (hD_in : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_in a_in b_in (x - h • n) (p ∘ γ_in))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_in a_in b_in x (p ∘ γ_in))))
    (hD_out : Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp γ_out a_out b_out (x - h • n) (p ∘ γ_out))
      (𝓝[>] 0) (𝓝 (laplaceDoubleLayerOp γ_out a_out b_out x (p ∘ γ_out) - (1 / 2 : ℝ) * p x)))
    (hS_in : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_in a_in b_in (x - h • n) (normalDerivParam p γ_in))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_in a_in b_in x (normalDerivParam p γ_in))))
    (hS_out : Tendsto
      (fun h : ℝ ↦ laplaceSingleLayerOp γ_out a_out b_out (x - h • n) (normalDerivParam p γ_out))
      (𝓝[>] 0) (𝓝 (laplaceSingleLayerOp γ_out a_out b_out x (normalDerivParam p γ_out)))) :
    pressureBimMatApply γ_in γ_out a_in b_in a_out b_out x₀ x
        (p ∘ γ_in) (normalDerivParam p γ_out) (p x₀) =
      pressureBimRhs γ_in γ_out a_in b_in a_out b_out x₀ x
        (normalDerivParam p γ_in) (p ∘ γ_out) (p x) := by
  ext
  · exact pressure_bim_row1_from_jump_limit hrep₀ hp_lim₀ hD_in₀ hD_out₀ hS_in₀ hS_out₀
  · exact pressure_bim_row2_from_jump_limit hrep hp_lim hD_in hD_out hS_in hS_out

/-! ### Section 4: Unconditional Circle & Concentric-Annulus Verifications -/

private lemma image_circleMap_uIcc_eq_sphere {r : ℝ} (hr : 0 ≤ r) :
    circleMap (0 : ℂ) r '' uIcc 0 (2 * Real.pi) = sphere (0 : ℂ) r := by
  ext z
  simp only [mem_image, uIcc_of_le Real.two_pi_pos.le, mem_Icc, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨θ, -, rfl⟩
    rw [norm_circleMap_zero, abs_of_nonneg hr]
  · intro hz
    by_cases hr0 : r = 0
    · refine ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
      subst hr0; simp [circleMap, norm_eq_zero.mp hz]
    · by_cases hneg : 0 ≤ z.arg
      · refine ⟨z.arg, ⟨hneg, z.arg_le_pi.trans (by linarith [Real.pi_pos])⟩, ?_⟩
        simp only [circleMap, zero_add, ← hz]
        exact Complex.norm_mul_exp_arg_mul_I z
      · push Not at hneg
        refine ⟨z.arg + 2 * Real.pi,
          ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
        simp only [circleMap, zero_add, ← hz]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact Complex.norm_mul_exp_arg_mul_I z

private lemma injOn_circleMap_Ico {r : ℝ} (hr : r ≠ 0) :
    InjOn (circleMap (0 : ℂ) r) (Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  simp only [circleMap, zero_add] at heq
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk' : (θ₁ : ℂ) = (θ₂ : ℂ) + k * (2 * Real.pi) :=
    mul_right_cancel₀ Complex.I_ne_zero (by simpa [add_mul, mul_assoc] using hk)
  have hreal : θ₁ = θ₂ + k * (2 * Real.pi) := by exact_mod_cast hk'
  have hk_zero : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : θ₁ < 0 := by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, Real.two_pi_pos]
      linarith [h₁.1]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      have : 2 * Real.pi ≤ θ₁ := by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, Real.two_pi_pos]
      linarith [h₁.2]
  subst hk_zero
  simpa using hreal

private lemma neg_I_mul_deriv_circleMap (r θ : ℝ) :
    -(Complex.I * deriv (circleMap (0 : ℂ) r) θ) = circleMap 0 r θ := by
  rw [deriv_circleMap]
  calc -(Complex.I * (circleMap 0 r θ * Complex.I))
      = -(circleMap 0 r θ * (Complex.I * Complex.I)) := by ring
    _ = circleMap 0 r θ := by rw [Complex.I_mul_I]; ring

private lemma norm_deriv_circleMap_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖deriv (circleMap (0 : ℂ) r) θ‖ = r := by
  rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hr]

private lemma laplaceDoubleLayerOp_circleMap_const_one_off_sphere {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : ‖x‖ ≠ r) :
    laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) =
      -(ball (0 : ℂ) r).indicator (fun _ : ℂ ↦ (1 : ℝ)) x := by
  have hC : circleMap (0 : ℂ) r '' uIcc 0 (2 * Real.pi) = sphere 0 r :=
    image_circleMap_uIcc_eq_sphere hr.le
  have hD : TauCeti.filledHull (circleMap (0 : ℂ) r '' uIcc 0 (2 * Real.pi)) \
      (circleMap (0 : ℂ) r '' uIcc 0 (2 * Real.pi)) = ball 0 r := by
    rw [hC, TauCeti.filledHull_sphere 0 hr.le, Metric.closedBall_sdiff_sphere]
  have hxC : x ∉ circleMap (0 : ℂ) r '' uIcc 0 (2 * Real.pi) := by
    rw [hC, mem_sphere_zero_iff_norm]; exact hx
  have hid := BoundaryElement.green_third_identity_jordan Real.two_pi_pos
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi))
    (by simp [circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico hr.ne')
    isOpen_univ (subset_univ _) (contDiff_const (c := (1 : ℝ))).contDiffOn hxC
  rw [hD, TauCeti.Contour.jordanSign_circleMap 0 hr.ne', Int.cast_one, one_mul,
    integral_laplaceGreenBoundaryFlux_eq_single_sub_double
      (TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi))
      isOpen_univ (mapsTo_univ _ _) (contDiff_const (c := (1 : ℝ))).contDiffOn hxC] at hid
  have hzero_dom : (∫ z in ball (0 : ℂ) r,
      TauCeti.planarNewtonianKernel (x - z) * Δ (fun _ : ℂ ↦ (1 : ℝ)) z) = 0 := by
    simp [InnerProductSpace.laplacian_const]
  have hzero_S : laplaceSingleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x
      (normalDerivParam (fun _ : ℂ ↦ (1 : ℝ)) (circleMap 0 r)) = 0 := by
    simp [laplaceSingleLayerOp_apply, normalDerivParam_apply]
  rw [hzero_dom, hzero_S, zero_sub] at hid
  have hcomp : ((fun _ : ℂ ↦ (1 : ℝ)) ∘ circleMap 0 r) = fun _ ↦ 1 := rfl
  rw [hcomp] at hid
  linarith

/-- Unconditional evaluation of the Laplace double-layer potential of the constant density `1` on
a circle of radius `r > 0` at every interior point `‖x‖ < r`: `𝒟^{Φ_x}_n|_{S_r}[1] = -1`. -/
theorem laplaceDoubleLayerOp_circleMap_const_one_interior {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : ‖x‖ < r) :
    laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) = -1 := by
  rw [laplaceDoubleLayerOp_circleMap_const_one_off_sphere hr hx.ne,
    Set.indicator_of_mem (mem_ball_zero_iff.mpr hx)]

/-- Unconditional evaluation of the Laplace double-layer potential of the constant density `1` on
a circle of radius `r > 0` at every exterior point `r < ‖x‖`: `𝒟^{Φ_x}_n|_{S_r}[1] = 0`. -/
theorem laplaceDoubleLayerOp_circleMap_const_one_exterior {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : r < ‖x‖) :
    laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) = 0 := by
  have hxD : x ∉ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; exact not_lt.mpr hx.le
  rw [laplaceDoubleLayerOp_circleMap_const_one_off_sphere hr hx.ne',
    Set.indicator_of_notMem hxD, neg_zero]

/-- Unconditional evaluation of the Laplace double-layer potential of the constant density `1` on
a circle of radius `r > 0` at every boundary point `‖x‖ = r`: `𝒟^{Φ_x}_n|_{S_r}[1] = -1/2`. -/
theorem laplaceDoubleLayerOp_circleMap_const_one_on_sphere {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : ‖x‖ = r) :
    laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) = -(1 / 2 : ℝ) := by
  rw [laplaceDoubleLayerOp_apply]
  have hfun : (fun w : ℂ ↦ laplaceFundamental x w) =
      fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - x) := by
    ext w; exact laplaceFundamental_comm x w
  have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      fderiv ℝ (fun w ↦ laplaceFundamental x w) (circleMap 0 r θ)
        (-(Complex.I * deriv (circleMap 0 r) θ)) * 1 = -(4 * Real.pi)⁻¹ := by
    have hfin : ({θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 r θ = x}).Finite := by
      have hsub : {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 r θ = x} ⊆
          ({2 * Real.pi} ∪
            (Ico (0 : ℝ) (2 * Real.pi) ∩ circleMap (0 : ℂ) r ⁻¹' {x})) := by
        intro θ hθ
        rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hθ.1.1.le, hlt⟩, hθ.2⟩
      refine (Set.finite_singleton (2 * Real.pi) |>.union ?_).subset hsub
      have hsubsingle : (Ico (0 : ℝ) (2 * Real.pi) ∩ circleMap (0 : ℂ) r ⁻¹' {x}).Subsingleton :=
        fun θ₁ h₁ θ₂ h₂ ↦ injOn_circleMap_Ico hr.ne' h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
      exact hsubsingle.finite
    have hnull : volume {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 r θ = x} = 0 :=
      hfin.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ hmem
    rw [uIoc_of_le Real.two_pi_pos.le] at hmem
    have hne : circleMap 0 r θ ≠ x := fun h ↦ hθ ⟨hmem, h⟩
    have hsub_ne : ‖circleMap 0 r θ - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [hfun, neg_I_mul_deriv_circleMap, mul_one,
      TauCeti.fderiv_planarNewtonianKernel_sub_apply]
    have hnorm_w : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hinner : ⟪circleMap 0 r θ - x, circleMap 0 r θ⟫_ℝ = ‖circleMap 0 r θ - x‖ ^ 2 / 2 := by
      have hsq : ‖circleMap 0 r θ - x‖ ^ 2 =
          ‖circleMap 0 r θ‖ ^ 2 - 2 * ⟪circleMap 0 r θ, x⟫_ℝ + ‖x‖ ^ 2 :=
        norm_sub_sq_real (circleMap 0 r θ) x
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (circleMap 0 r θ) x,
        hnorm_w]
      rw [hnorm_w, hx] at hsq
      linarith
    rw [hinner]
    field_simp [Real.pi_ne_zero, hsub_ne]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Unconditional Exterior Double-Layer Jump Relation on a Circle**: for `r > 0`, `‖x‖ = r`,
and outward unit normal `n = r⁻¹ • x`,
`lim_{h → 0⁺} 𝒟^{Φ_{x + h n}}_n|_{S_r}[1] = 𝒟^{Φ_x}_n|_{S_r}[1] + 1/2`. -/
theorem tendsto_laplaceDoubleLayerOp_circleMap_const_one_exterior {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : ‖x‖ = r) :
    Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi)
        (x + h • (r⁻¹ • x)) (fun _ ↦ 1))
      (𝓝[>] 0)
      (𝓝 (laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) +
        (1 / 2 : ℝ) * 1)) := by
  rw [laplaceDoubleLayerOp_circleMap_const_one_on_sphere hr hx]
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) (x + h • (r⁻¹ • x)) (fun _ ↦ 1) =
        -(1 / 2 : ℝ) + (1 / 2 : ℝ) * 1 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hnorm : r < ‖x + h • (r⁻¹ • x)‖ := by
      have hfac : x + h • (r⁻¹ • x) = (1 + h * r⁻¹) • x := by
        rw [smul_smul, add_smul, one_smul]
      rw [hfac, norm_smul, Real.norm_of_nonneg (by positivity), hx]
      have hhr : 0 < h * r⁻¹ * r := by positivity
      linarith
    rw [laplaceDoubleLayerOp_circleMap_const_one_exterior hr hnorm]
    ring
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Unconditional Interior Double-Layer Jump Relation on a Circle**: for `r > 0`, `‖x‖ = r`,
and outward unit normal `n = r⁻¹ • x`,
`lim_{h → 0⁺} 𝒟^{Φ_{x - h n}}_n|_{S_r}[1] = 𝒟^{Φ_x}_n|_{S_r}[1] - 1/2`. -/
theorem tendsto_laplaceDoubleLayerOp_circleMap_const_one_interior {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : ‖x‖ = r) :
    Tendsto
      (fun h : ℝ ↦ laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi)
        (x - h • (r⁻¹ • x)) (fun _ ↦ 1))
      (𝓝[>] 0)
      (𝓝 (laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) -
        (1 / 2 : ℝ) * 1)) := by
  rw [laplaceDoubleLayerOp_circleMap_const_one_on_sphere hr hx]
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      laplaceDoubleLayerOp (circleMap 0 r) 0 (2 * Real.pi) (x - h • (r⁻¹ • x)) (fun _ ↦ 1) =
        -(1 / 2 : ℝ) - (1 / 2 : ℝ) * 1 := by
    have hmem : Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hr)
    filter_upwards [hmem] with h hh
    have hnorm : ‖x - h • (r⁻¹ • x)‖ < r := by
      have hfac : x - h • (r⁻¹ • x) = (1 - h * r⁻¹) • x := by
        rw [smul_smul, sub_smul, one_smul]
      have hpos : 0 ≤ 1 - h * r⁻¹ := by
        have hle : h * r⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hr, one_mul]; exact hh.2.le
        linarith
      rw [hfac, norm_smul, Real.norm_of_nonneg hpos, hx]
      have hmul : (1 - h * r⁻¹) * r = r - h := by field_simp [hr.ne']
      linarith [hh.1]
    rw [laplaceDoubleLayerOp_circleMap_const_one_interior hr hnorm]
    ring
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma laplaceSingleLayerOp_circleMap_const_one_eq_circleAverage {r : ℝ} (hr : 0 < r)
    (x : ℂ) :
    laplaceSingleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) =
      -r * Real.circleAverage (fun w ↦ Real.log ‖w - x‖) 0 r := by
  rw [laplaceSingleLayerOp_apply, Real.circleAverage_def, smul_eq_mul]
  have heq : (fun θ : ℝ ↦ laplaceFundamental x (circleMap 0 r θ) * 1 *
      ‖deriv (circleMap 0 r) θ‖) =
      fun θ : ℝ ↦ (-r) * ((2 * Real.pi)⁻¹ * Real.log ‖circleMap 0 r θ - x‖) := by
    ext θ
    rw [laplaceFundamental_comm, laplaceFundamental_apply, TauCeti.planarNewtonianKernel_def,
      norm_deriv_circleMap_of_pos hr]
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Unconditional evaluation of the Laplace single-layer potential of the constant density `1` on
a circle of radius `r > 0` for `‖x‖ ≤ r`: `𝒮^{Φ_x}|_{S_r}[1] = -r ln r`. -/
theorem laplaceSingleLayerOp_circleMap_const_one_le {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : ‖x‖ ≤ r) :
    laplaceSingleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) = -r * Real.log r := by
  rw [laplaceSingleLayerOp_circleMap_const_one_eq_circleAverage hr]
  have hmem : x ∈ closedBall (0 : ℂ) |r| := by
    rw [mem_closedBall_zero_iff, abs_of_pos hr]; exact hx
  rw [circleAverage_log_norm_sub_const_of_mem_closedBall hmem]

/-- Unconditional evaluation of the Laplace single-layer potential of the constant density `1` on
a circle of radius `r > 0` for `r ≤ ‖x‖`: `𝒮^{Φ_x}|_{S_r}[1] = -r ln ‖x‖`. -/
theorem laplaceSingleLayerOp_circleMap_const_one_ge {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : r ≤ ‖x‖) :
    laplaceSingleLayerOp (circleMap 0 r) 0 (2 * Real.pi) x (fun _ ↦ 1) = -r * Real.log ‖x‖ := by
  rw [laplaceSingleLayerOp_circleMap_const_one_eq_circleAverage hr]
  have hca := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (c := (0 : ℂ))
    (a := x) hr.ne'
  rw [zero_sub, norm_neg] at hca
  have hge1 : 1 ≤ |r⁻¹ * ‖x‖| := by
    rw [abs_of_nonneg (by positivity), ← div_eq_inv_mul, one_le_div hr]; exact hx
  rw [Real.posLog_eq_log hge1, Real.log_mul (inv_ne_zero hr.ne') (by linarith),
    Real.log_inv] at hca
  rw [hca]
  ring

/-- **Unconditional Concentric-Annulus Verification of the 2×2 Laplace Pressure BIM System**:
for any concentric radii `0 < R₀ < R`, any constants `C₁, C₂ : ℝ`, and any collocation points
`x₀ ∈ sphere 0 R₀` and `x ∈ sphere 0 R`, the radial harmonic modified-pressure field
`p(z) = C₁ + C₂ ln ‖z‖` satisfies `Δ p = 0` on `ℂ \ {0}` and BOTH rows of the 2×2 Laplace BIM
linear system `pressureBimMatApply = pressureBimRhs` unconditionally (zero jump hypotheses). -/
theorem radial_harmonic_pressure_satisfies_laplace_bim_system {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR₀R : R₀ < R) (C₁ C₂ : ℝ) {x₀ x : ℂ}
    (hx₀ : ‖x₀‖ = R₀) (hx : ‖x‖ = R) :
    let p : ℂ → ℝ := fun z ↦ C₁ + C₂ * Real.log ‖z‖
    let γ_in := circleMap (0 : ℂ) R₀
    let γ_out := circleMap (0 : ℂ) R
    (∀ z : ℂ, z ≠ 0 → Δ p z = 0) ∧
    pressureBimMatApply γ_in γ_out 0 (2 * Real.pi) 0 (2 * Real.pi) x₀ x
        (p ∘ γ_in) (normalDerivParam p γ_out) (p x₀) =
      pressureBimRhs γ_in γ_out 0 (2 * Real.pi) 0 (2 * Real.pi) x₀ x
        (normalDerivParam p γ_in) (p ∘ γ_out) (p x) := by
  intro p γ_in γ_out
  have hR : 0 < R := lt_trans hR₀ hR₀R
  have hlog_eq : ∀ z : ℂ, Real.log ‖z‖ = -(2 * Real.pi) * TauCeti.planarNewtonianKernel z := by
    intro z; rw [TauCeti.planarNewtonianKernel_def]; field_simp [Real.pi_ne_zero]
  have hp_eq : p = fun z : ℂ ↦ C₁ + (-(2 * Real.pi) * C₂) * TauCeti.planarNewtonianKernel z := by
    ext z; simp only [p, hlog_eq]; ring
  have hlap : ∀ z : ℂ, z ≠ 0 → Δ p z = 0 := by
    intro z hz
    have hcdK : ContDiffAt ℝ 2 TauCeti.planarNewtonianKernel z :=
      TauCeti.contDiffAt_planarNewtonianKernel hz
    have hcdKs : ContDiffAt ℝ 2 ((-(2 * Real.pi) * C₂) • TauCeti.planarNewtonianKernel) z :=
      hcdK.const_smul (-(2 * Real.pi) * C₂)
    have hfun : p = (fun _ : ℂ ↦ C₁) +
        ((-(2 * Real.pi) * C₂) • TauCeti.planarNewtonianKernel) := by
      ext w; simp [hp_eq]
    rw [hfun, contDiffAt_const.laplacian_add hcdKs,
      InnerProductSpace.laplacian_const, InnerProductSpace.laplacian_smul _ hcdK,
      TauCeti.laplacian_planarNewtonianKernel]
    simp
  have hnd : ∀ {r : ℝ} (hr : 0 < r) (θ : ℝ),
      normalDerivParam p (circleMap 0 r) θ = C₂ / r := by
    intro r hr θ
    set w := circleMap (0 : ℂ) r θ
    have hw_norm : ‖w‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ hr.ne')
    rw [normalDerivParam_apply, neg_I_mul_deriv_circleMap, norm_deriv_circleMap_of_pos hr]
    have hfd_K : HasFDerivAt TauCeti.planarNewtonianKernel
        ((-(2 * Real.pi)⁻¹ * (‖w‖ ^ 2)⁻¹) • innerSL ℝ w) w :=
      TauCeti.hasFDerivAt_planarNewtonianKernel hw_ne
    have hfd_p : HasFDerivAt p
        ((-(2 * Real.pi) * C₂) • ((-(2 * Real.pi)⁻¹ * (‖w‖ ^ 2)⁻¹) • innerSL ℝ w)) w := by
      rw [hp_eq]
      exact (hfd_K.const_mul (-(2 * Real.pi) * C₂)).const_add C₁
    rw [hfd_p.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right]
    change (-(2 * Real.pi) * C₂) * ((-(2 * Real.pi)⁻¹ * (‖w‖ ^ 2)⁻¹) * (r⁻¹ * ⟪w, w⟫_ℝ)) = C₂ / r
    rw [real_inner_self_eq_norm_sq, hw_norm]
    field_simp [Real.pi_ne_zero, hr.ne']
  have hp_in : p ∘ γ_in = fun _ ↦ C₁ + C₂ * Real.log R₀ := by
    ext θ; simp [p, γ_in, norm_circleMap_zero, abs_of_pos hR₀]
  have hp_out : p ∘ γ_out = fun _ ↦ C₁ + C₂ * Real.log R := by
    ext θ; simp [p, γ_out, norm_circleMap_zero, abs_of_pos hR]
  have hnd_in : normalDerivParam p γ_in = fun _ ↦ C₂ / R₀ := funext (hnd hR₀)
  have hnd_out : normalDerivParam p γ_out = fun _ ↦ C₂ / R := funext (hnd hR)
  refine ⟨hlap, ?_⟩
  have hD_in_x₀ := laplaceDoubleLayerOp_circleMap_const_one_on_sphere hR₀ hx₀
  have hD_out_x₀ := laplaceDoubleLayerOp_circleMap_const_one_interior hR (hx₀.symm ▸ hR₀R)
  have hD_in_x := laplaceDoubleLayerOp_circleMap_const_one_exterior hR₀ (hx.symm ▸ hR₀R)
  have hD_out_x := laplaceDoubleLayerOp_circleMap_const_one_on_sphere hR hx
  have hS_in_x₀ := laplaceSingleLayerOp_circleMap_const_one_le hR₀ hx₀.le
  have hS_out_x₀ := laplaceSingleLayerOp_circleMap_const_one_le hR (hx₀.symm ▸ hR₀R.le)
  have hS_in_x := laplaceSingleLayerOp_circleMap_const_one_ge hR₀ (hx.symm ▸ hR₀R.le)
  have hS_out_x := laplaceSingleLayerOp_circleMap_const_one_le hR hx.le
  rw [pressureBimMatApply_apply, pressureBimRhs_apply, hp_in, hp_out, hnd_in, hnd_out]
  simp only [laplaceDoubleLayerOp_const, laplaceSingleLayerOp_const, γ_in, γ_out,
    hD_in_x₀, hD_out_x₀, hD_in_x, hD_out_x, hS_in_x₀, hS_out_x₀, hS_in_x, hS_out_x,
    p, hx₀, hx]
  ext <;> field_simp [hR₀.ne', hR.ne'] <;> ring

private lemma contDiffAt_besselI_zero (r : ℝ) : ContDiffAt ℝ 2 (Real.besselI 0) r := by
  have h : ContDiffAt ℝ 2 (Real.besselI ((0 : ℤ) : ℝ)) r :=
    ((Real.contDiff_besselI_int 0).contDiffAt (x := r)).of_le (by simp)
  simpa only [Int.cast_zero] using h

private lemma laplacian_besselI_zero_norm {z : ℂ} (hz : z ≠ 0) :
    Δ (fun w : ℂ ↦ Real.besselI 0 ‖w‖) z = Real.besselI 0 ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [(contDiffAt_besselI_zero ‖z‖).laplacian_comp_norm hz, Complex.finrank_real_complex]
  have hode := Real.sq_mul_deriv_deriv_besselI_int_sub 0 ‖z‖
  simp only [Int.cast_zero, zero_pow two_ne_zero, add_zero, sub_eq_zero] at hode
  have hfin : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hfin, one_mul]
  field_simp [hr.ne']
  apply mul_left_cancel₀ hr.ne'
  linarith

/-- **Unconditional Concentric-Annulus Verification of the Modified Helmholtz Annular Green's
Representation Formula**: for any concentric radii `0 < R₀ < R`, any constants `A₁, A₂ : ℝ`,
and any interior point `x` with `R₀ < ‖x‖ < R`, the radial nutrient field
`σ(z) = A₁ I₀(‖z‖) + A₂ K₀(‖z‖)` satisfies `Δ σ = σ` on `ℂ \ {0}` and the exact annular modified
Helmholtz Green's representation formula unconditionally. -/
theorem radial_nutrient_satisfies_mh_annulus_representation {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR₀R : R₀ < R) (A₁ A₂ : ℝ) {x : ℂ}
    (hx_lo : R₀ < ‖x‖) (hx_hi : ‖x‖ < R) :
    let σ : ℂ → ℝ := fun z ↦ A₁ * Real.besselI 0 ‖z‖ + A₂ * Real.besselK 0 ‖z‖
    let γ_in := circleMap (0 : ℂ) R₀
    let γ_out := circleMap (0 : ℂ) R
    (∀ z : ℂ, z ≠ 0 → Δ σ z = σ z) ∧
    (mhDoubleLayerOp γ_out 0 (2 * Real.pi) x (σ ∘ γ_out) -
      mhDoubleLayerOp γ_in 0 (2 * Real.pi) x (σ ∘ γ_in)) -
    (mhSingleLayerOp γ_out 0 (2 * Real.pi) x (normalDerivParam σ γ_out) -
      mhSingleLayerOp γ_in 0 (2 * Real.pi) x (normalDerivParam σ γ_in)) = -σ x := by
  intro σ γ_in γ_out
  have hR : 0 < R := lt_trans hR₀ hR₀R
  have hσ_eq : σ = fun z : ℂ ↦ A₁ * Real.besselI 0 ‖z‖ +
      (2 * Real.pi * A₂) * BoundaryElement.planarModifiedHelmholtzKernel z := by
    ext z
    simp only [σ, BoundaryElement.planarModifiedHelmholtzKernel_def]
    field_simp [Real.pi_ne_zero]
  have hcd_I : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.besselI 0 ‖w‖) z := fun z hz ↦
    (contDiffAt_besselI_zero ‖z‖).comp z (contDiffAt_id.norm ℝ hz)
  have hcd_σ : ContDiffOn ℝ 2 σ ({0}ᶜ : Set ℂ) := by
    intro z hz
    have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    rw [hσ_eq]
    exact ((contDiffAt_const.mul (hcd_I z hz0)).add
      (contDiffAt_const.mul
        (BoundaryElement.contDiffAt_planarModifiedHelmholtzKernel hz0))).contDiffWithinAt
  have hpde : ∀ z : ℂ, z ≠ 0 → Δ σ z = σ z := by
    intro z hz
    have h1 := hcd_I z hz
    have h2 : ContDiffAt ℝ 2 BoundaryElement.planarModifiedHelmholtzKernel z :=
      BoundaryElement.contDiffAt_planarModifiedHelmholtzKernel hz
    have h1s : ContDiffAt ℝ 2 (A₁ • fun w : ℂ ↦ Real.besselI 0 ‖w‖) z := h1.const_smul A₁
    have h2s : ContDiffAt ℝ 2
        ((2 * Real.pi * A₂) • BoundaryElement.planarModifiedHelmholtzKernel) z :=
      h2.const_smul (2 * Real.pi * A₂)
    have hfun : σ = (A₁ • fun w : ℂ ↦ Real.besselI 0 ‖w‖) +
        ((2 * Real.pi * A₂) • BoundaryElement.planarModifiedHelmholtzKernel) := by
      ext w; simp [hσ_eq]
    rw [hfun, h1s.laplacian_add h2s,
      InnerProductSpace.laplacian_smul A₁ h1,
      InnerProductSpace.laplacian_smul (2 * Real.pi * A₂) h2,
      laplacian_besselI_zero_norm hz,
      BoundaryElement.laplacian_planarModifiedHelmholtzKernel hz]
    simp
  refine ⟨hpde, ?_⟩
  have hC_out : γ_out '' uIcc 0 (2 * Real.pi) = sphere 0 R :=
    image_circleMap_uIcc_eq_sphere hR.le
  have hC_in : γ_in '' uIcc 0 (2 * Real.pi) = sphere 0 R₀ :=
    image_circleMap_uIcc_eq_sphere hR₀.le
  have hF_out : TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) = closedBall 0 R := by
    rw [hC_out, TauCeti.filledHull_sphere 0 hR.le]
  have hF_in : TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) = closedBall 0 R₀ := by
    rw [hC_in, TauCeti.filledHull_sphere 0 hR₀.le]
  have hD_out : TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \
      (γ_out '' uIcc 0 (2 * Real.pi)) = ball 0 R := by
    rw [hF_out, hC_out, Metric.closedBall_sdiff_sphere]
  have hD_in : TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) \
      (γ_in '' uIcc 0 (2 * Real.pi)) = ball 0 R₀ := by
    rw [hF_in, hC_in, Metric.closedBall_sdiff_sphere]
  have hnest : TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) ⊆
      TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \ (γ_out '' uIcc 0 (2 * Real.pi)) := by
    rw [hF_in, hD_out]; exact Metric.closedBall_subset_ball hR₀R
  have hreg : TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \
      (TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) \ (γ_in '' uIcc 0 (2 * Real.pi))) ⊆
      ({0}ᶜ : Set ℂ) := by
    rw [hD_in]; intro z hz h0; subst h0; exact hz.2 (Metric.mem_ball_self hR₀)
  have hxΩ : x ∈ (TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \
      (γ_out '' uIcc 0 (2 * Real.pi))) \ TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) := by
    rw [hD_out, hF_in]
    exact ⟨mem_ball_zero_iff.mpr hx_hi,
      fun h ↦ not_le.mpr hx_lo (mem_closedBall_zero_iff.mp h)⟩
  exact mh_annulus_green_representation
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi))
    (by simp [γ_out, circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico hR.ne')
    (TauCeti.Contour.jordanSign_circleMap 0 hR.ne')
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap 0 R₀ 0 (2 * Real.pi))
    (by simp [γ_in, circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico hR₀.ne')
    (TauCeti.Contour.jordanSign_circleMap 0 hR₀.ne')
    hnest isOpen_compl_singleton hreg hcd_σ
    (fun z hz ↦ hpde z (by
      rw [hD_out, hF_in] at hz
      intro h0; subst h0; exact hz.2 (Metric.mem_closedBall_self hR₀.le)))
    hxΩ

end Papers.arxiv_2107_11701

end

end
