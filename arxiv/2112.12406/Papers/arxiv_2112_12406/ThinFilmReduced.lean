module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Ghosh, Barbara Niethammer, Juan J.
   L. Velazquez, "Revisiting Shikhmurzaev's approach to the contact line problem",
   arXiv:2112.12406 (v4), https://arxiv.org/abs/2112.12406. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Thin-Film Lubrication Reduction and Large-Slip Asymptotics for Moving Contact Lines

This module formalizes the two-dimensional thin-film lubrication reduction and the large-slip
asymptotic regime for Shikhmurzaev's interface-formation moving contact line equations under
standard Lean axioms.

Starting from the nondimensional leading-order lubrication equations for bulk velocity and
pressure $(u, v, p)$ in the droplet domain $(\Lambda_1(t), \Lambda_2(t)) \times (0, h(x, t))$,
coupled to interface-formation boundary conditions for $(u^s_1, v^s_1, \zeta_1)$ on the free
surface $y = h(x, t)$, $(u^s_2, v^s_2, \zeta_2)$ on the solid substrate $y = 0$, and mass,
generalized Young, and surface-energy continuity conditions at the triple junctions
$x = \Lambda_i(t)$, we derive:

1. Vertical constancy of the capillary pressure $p(x, y, t) = -\partial_x^2 h(x, t)$ and both
   existence and uniqueness of the quadratic Poiseuille--Marangoni horizontal velocity
   $u(x, y, t)$ across $[0, h(x, t)]$.
2. Exact vertical integration of $u(x, y, t)$ to obtain the thin-film depth flux, together with a
   one-dimensional Leibniz differentiation theorem yielding the depth-averaged free-surface
   conservation law $\partial_t h = -\partial_x \int_0^h u \, \mathrm{d}y$.
3. Elimination of the interfacial velocities $u^s_1, u^s_2$ and derivation of the coupled
   fourth-order interior PDE system for $(h, \zeta_1, \zeta_2)$, the triple-junction mass-balance
   relation, the kinematic contact-point speed formula, and the four contact-point boundary
   conditions (both in general jet form for $\lim (h \partial_x^3 h)$ and for smooth functions).
4. Small-slip asymptotics ($\beta \to +\infty$) recovering the Marangoni-coupled no-slip thin-film
   flux and classical no-slip thin-film equation when $\partial_x \zeta_1 = 0$.
5. Time and relaxation rescaling ($t = \beta \tilde{t}$, $\lambda_1 = \beta \tilde{\lambda}_1$) in
   the large-slip limit ($\beta \to 0^+$), proving convergence of the PDE and contact-point
   residuals to the large-slip thin-film equations and recovering the classical slip thin-film
   equation $\partial_t h + \partial_x (h^2 \partial_x^3 h) = 0$ when
   $\partial_x \zeta_1 = \partial_x \zeta_2 = 0$.
6. Explicit smooth curved parabolic droplets on $[-1, 1]$ with positive physical parameters
   demonstrating joint non-vacuity of the reduced lubrication hypotheses and the small-slip and
   large-slip contact-point boundary conditions.

## Main declarations

* `Papers.arxiv_2112_12406.IsReducedBulkLubrication`,
  `Papers.arxiv_2112_12406.IsReducedFreeSurfaceBC`,
  `Papers.arxiv_2112_12406.IsReducedSolidSurfaceBC`,
  `Papers.arxiv_2112_12406.IsReducedTripleJunctionBC`,
  `Papers.arxiv_2112_12406.IsReducedLubricationFlow`: leading-order 2D lubrication equations.
* `Papers.arxiv_2112_12406.thinFilmB1`, `Papers.arxiv_2112_12406.thinFilmC1`,
  `Papers.arxiv_2112_12406.thinFilmC2`: effective thin-film coupling coefficients and their
  nondimensional identities.
* `Papers.arxiv_2112_12406.poiseuilleMarangoniVel`,
  `Papers.arxiv_2112_12406.eq_poiseuilleMarangoniVel`,
  `Papers.arxiv_2112_12406.thinFilmDepthFlux`,
  `Papers.arxiv_2112_12406.integral_poiseuilleMarangoniVel`: quadratic horizontal velocity
  formula, vertical ODE boundary-value uniqueness, and exact depth integral.
* `Papers.arxiv_2112_12406.depthIntegrated_conservation`: Leibniz derivation of
  $\partial_t h = -\partial_x \int_0^h u \, \mathrm{d}y$.
* `Papers.arxiv_2112_12406.IsSmallSlipThinFilmPDE`,
  `Papers.arxiv_2112_12406.IsSmallSlipContactBC`,
  `Papers.arxiv_2112_12406.reducedLubrication_to_smallSlipThinFilm`: coupled small-slip
  thin-film PDE, contact-point boundary conditions, and headline reduction theorem.
* `Papers.arxiv_2112_12406.IsLargeSlipThinFilmPDE`,
  `Papers.arxiv_2112_12406.IsLargeSlipContactBC`,
  `Papers.arxiv_2112_12406.tendsto_smallSlip_to_largeSlip`: large-slip thin-film equations and
  $\beta \to 0^+$ rescaled residual convergence.

## Source correspondence

* Section 3.1.1, equations `(3.1)`--`(3.4)`:
  `IsReducedBulkLubrication`, `IsReducedFreeSurfaceBC`, `IsReducedSolidSurfaceBC`,
  `IsReducedTripleJunctionBC`, `IsReducedLubricationFlow`.
* Section 3.1.2, equations `(3.15)`--`(3.16)`:
  `thinFilmB1`, `thinFilmC1`, `thinFilmC2`, `IsSmallSlipThinFilmPDE`, `IsSmallSlipContactBC`.
* Section 3.1.2, equations `(3.17)`--`(3.20)` and contact-point speed formula:
  `pressure_eq_neg_dx2`, `poiseuilleMarangoniVel`,
  `eq_poiseuilleMarangoniVel`, `integral_poiseuilleMarangoniVel`, `depthIntegrated_conservation`,
  `tripleJunction_jet_mass_balance_iff`, `contactPoint_deriv_eq_of_jet`, `contactPoint_deriv_eq`,
  `jet_contact_bc_of_mass_balance_and_speed`, `reducedLubrication_to_smallSlipThinFilm`.
* Section 3.1.2, Remark 1: `noSlipDepthFlux`, `tendsto_thinFilmDepthFlux_atTop`,
  `tendsto_thinFilmDepthFlux_atTop_zero_marangoni`, `tendsto_smallSlipFilmResidual_atTop`,
  `noSlip_classical_thinFilm_of_zero_marangoni`.
* Section 3.2 and Remark 2: `largeSlipDepthFlux`, `IsLargeSlipThinFilmPDE`,
  `IsLargeSlipContactBC`, `timeRescale`, `tendsto_smallSlip_to_largeSlip`,
  `isLargeSlipThinFilmPDE_classical_slip`.
-/

public section

namespace Papers.arxiv_2112_12406

/-! ### Partial derivative operators on 2D bulk and 1D interface fields -/

/-- Horizontal partial derivative $\partial_x F(x, y, t)$ of a bulk field $F(x, y, t)$. -/
noncomputable def bx1 (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun x' ↦ F x' y t) x

theorem bx1_def (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bx1 F x y t = deriv (fun x' ↦ F x' y t) x := by rfl

@[simp, grind =]
theorem bx1_apply (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bx1 F x y t = deriv (fun x' ↦ F x' y t) x := by rfl

/-- Vertical partial derivative $\partial_y F(x, y, t)$ of a bulk field $F(x, y, t)$. -/
noncomputable def by1 (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun y' ↦ F x y' t) y

theorem by1_def (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    by1 F x y t = deriv (fun y' ↦ F x y' t) y := by rfl

@[simp, grind =]
theorem by1_apply (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    by1 F x y t = deriv (fun y' ↦ F x y' t) y := by rfl

/-- Second vertical partial derivative $\partial_y^2 F(x, y, t)$ of a bulk field $F(x, y, t)$. -/
noncomputable def by2 (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (deriv (fun y' ↦ F x y' t)) y

theorem by2_def (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    by2 F x y t = deriv (deriv (fun y' ↦ F x y' t)) y := by rfl

@[simp, grind =]
theorem by2_apply (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    by2 F x y t = deriv (deriv (fun y' ↦ F x y' t)) y := by rfl

/-- First spatial partial derivative $\partial_x f(x, t)$ of a 1D interface field $f(x, t)$. -/
noncomputable def dx1 (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun x' ↦ f x' t) x

theorem dx1_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dx1 f x t = deriv (fun x' ↦ f x' t) x := by rfl

@[simp, grind =]
theorem dx1_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) : dx1 f x t = deriv (fun x' ↦ f x' t) x := by rfl

/-- Second spatial partial derivative $\partial_x^2 f(x, t)$ of a 1D interface field $f(x, t)$. -/
noncomputable def dx2 (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (deriv (fun x' ↦ f x' t)) x

theorem dx2_def (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx2 f x t = deriv (deriv (fun x' ↦ f x' t)) x := by rfl

@[simp, grind =]
theorem dx2_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx2 f x t = deriv (deriv (fun x' ↦ f x' t)) x := by rfl

/-- Third spatial partial derivative $\partial_x^3 f(x, t)$ of a 1D interface field $f(x, t)$. -/
noncomputable def dx3 (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (deriv (deriv (fun x' ↦ f x' t))) x

theorem dx3_def (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx3 f x t = deriv (deriv (deriv (fun x' ↦ f x' t))) x := by rfl

@[simp, grind =]
theorem dx3_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx3 f x t = deriv (deriv (deriv (fun x' ↦ f x' t))) x := by rfl

/-- First temporal partial derivative $\partial_t f(x, t)$ of a 1D interface field $f(x, t)$. -/
noncomputable def dt1 (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun t' ↦ f x t') t

theorem dt1_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dt1 f x t = deriv (fun t' ↦ f x t') t := by rfl

@[simp, grind =]
theorem dt1_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) : dt1 f x t = deriv (fun t' ↦ f x t') t := by rfl

/-! ### Leading-order reduced 2D lubrication equations -/

/-- Leading-order bulk lubrication equations $\partial_x u + \partial_y v = 0$,
$\partial_y^2 u = \partial_x p$, and $\partial_y p = 0$ at $(x, y, t)$. -/
def IsReducedBulkLubrication (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  bx1 u x y t + by1 v x y t = 0 ∧ by2 u x y t = bx1 p x y t ∧ by1 p x y t = 0

theorem IsReducedBulkLubrication_def (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsReducedBulkLubrication u v p x y t =
      (bx1 u x y t + by1 v x y t = 0 ∧ by2 u x y t = bx1 p x y t ∧ by1 p x y t = 0) := by rfl

@[simp, grind =]
theorem IsReducedBulkLubrication_iff (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsReducedBulkLubrication u v p x y t ↔
      deriv (fun x' ↦ u x' y t) x + deriv (fun y' ↦ v x y' t) y = 0 ∧
        deriv (deriv (fun y' ↦ u x y' t)) y = deriv (fun x' ↦ p x' y t) x ∧
        deriv (fun y' ↦ p x y' t) y = 0 := by rfl

/-- Leading-order liquid-gas free-surface boundary conditions on $y = h(x, t)$, coupling the
kinematic condition, surface mass relaxation, normal mass transfer, Laplace capillary pressure,
Marangoni shear stress, and interfacial slip. -/
def IsReducedFreeSurfaceBC (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (us1 vs1 ζ1 : ℝ → ℝ → ℝ) (lam1 d1 x t : ℝ) : Prop :=
  dt1 h x t + us1 x t * dx1 h x t = vs1 x t ∧
    dx1 us1 x t = -(1 / lam1) * ζ1 x t ∧
    us1 x t * dx1 h x t - vs1 x t = u x (h x t) t * dx1 h x t - v x (h x t) t ∧
    p x (h x t) t = -dx2 h x t ∧
    by1 u x (h x t) t = -dx1 ζ1 x t ∧
    us1 x t - u x (h x t) t = -d1 * dx1 ζ1 x t

theorem IsReducedFreeSurfaceBC_def (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (us1 vs1 ζ1 : ℝ → ℝ → ℝ) (lam1 d1 x t : ℝ) :
    IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t =
      (dt1 h x t + us1 x t * dx1 h x t = vs1 x t ∧
        dx1 us1 x t = -(1 / lam1) * ζ1 x t ∧
        us1 x t * dx1 h x t - vs1 x t = u x (h x t) t * dx1 h x t - v x (h x t) t ∧
        p x (h x t) t = -dx2 h x t ∧
        by1 u x (h x t) t = -dx1 ζ1 x t ∧
        us1 x t - u x (h x t) t = -d1 * dx1 ζ1 x t) := by rfl

@[simp, grind =]
theorem IsReducedFreeSurfaceBC_iff (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (us1 vs1 ζ1 : ℝ → ℝ → ℝ) (lam1 d1 x t : ℝ) :
    IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t ↔
      deriv (fun t' ↦ h x t') t + us1 x t * deriv (fun x' ↦ h x' t) x = vs1 x t ∧
        deriv (fun x' ↦ us1 x' t) x = -(1 / lam1) * ζ1 x t ∧
        us1 x t * deriv (fun x' ↦ h x' t) x - vs1 x t =
          u x (h x t) t * deriv (fun x' ↦ h x' t) x - v x (h x t) t ∧
        p x (h x t) t = -deriv (deriv (fun x' ↦ h x' t)) x ∧
        deriv (fun y' ↦ u x y' t) (h x t) = -deriv (fun x' ↦ ζ1 x' t) x ∧
        us1 x t - u x (h x t) t = -d1 * deriv (fun x' ↦ ζ1 x' t) x := by rfl

/-- Leading-order liquid-solid boundary conditions on $y = 0$ for a stationary substrate, coupling
surface mass relaxation, impermeability, generalized Navier--Marangoni slip, and tangential
interfacial velocity. -/
def IsReducedSolidSurfaceBC (u v : ℝ → ℝ → ℝ → ℝ) (us2 vs2 ζ2 : ℝ → ℝ → ℝ)
    (lam2 a β d2 x t : ℝ) : Prop :=
  dx1 us2 x t = -(1 / lam2) * ζ2 x t ∧
    v x 0 t = vs2 x t ∧
    by1 u x 0 t = (1 / 2) * a * dx1 ζ2 x t + β * u x 0 t ∧
    vs2 x t = 0 ∧
    us2 x t = (1 / 2) * u x 0 t - d2 * dx1 ζ2 x t

theorem IsReducedSolidSurfaceBC_def (u v : ℝ → ℝ → ℝ → ℝ) (us2 vs2 ζ2 : ℝ → ℝ → ℝ)
    (lam2 a β d2 x t : ℝ) :
    IsReducedSolidSurfaceBC u v us2 vs2 ζ2 lam2 a β d2 x t =
      (dx1 us2 x t = -(1 / lam2) * ζ2 x t ∧
        v x 0 t = vs2 x t ∧
        by1 u x 0 t = (1 / 2) * a * dx1 ζ2 x t + β * u x 0 t ∧
        vs2 x t = 0 ∧
        us2 x t = (1 / 2) * u x 0 t - d2 * dx1 ζ2 x t) := by rfl

@[simp, grind =]
theorem IsReducedSolidSurfaceBC_iff (u v : ℝ → ℝ → ℝ → ℝ) (us2 vs2 ζ2 : ℝ → ℝ → ℝ)
    (lam2 a β d2 x t : ℝ) :
    IsReducedSolidSurfaceBC u v us2 vs2 ζ2 lam2 a β d2 x t ↔
      deriv (fun x' ↦ us2 x' t) x = -(1 / lam2) * ζ2 x t ∧
        v x 0 t = vs2 x t ∧
        deriv (fun y' ↦ u x y' t) 0 =
          (1 / 2) * a * deriv (fun x' ↦ ζ2 x' t) x + β * u x 0 t ∧
        vs2 x t = 0 ∧
        us2 x t = (1 / 2) * u x 0 t - d2 * deriv (fun x' ↦ ζ2 x' t) x := by rfl

/-- Leading-order triple-junction boundary conditions at a moving contact point $x = \Lambda(t)$,
expressing interfacial mass conservation, small-angle dynamic Young balance, and proportional
surface-density deviation. -/
def IsReducedTripleJunctionBC (h us1 us2 ζ1 ζ2 : ℝ → ℝ → ℝ)
    (ρ1e ρ2e a b m : ℝ) (Λ : ℝ → ℝ) (t : ℝ) : Prop :=
  ρ1e * (us1 (Λ t) t - deriv Λ t) + ρ2e * (us2 (Λ t) t - deriv Λ t) = 0 ∧
    ζ1 (Λ t) t + a * ζ2 (Λ t) t + (1 / 2) * (dx1 h (Λ t) t) ^ 2 = b ∧
    m * ζ1 (Λ t) t = ζ2 (Λ t) t

theorem IsReducedTripleJunctionBC_def (h us1 us2 ζ1 ζ2 : ℝ → ℝ → ℝ)
    (ρ1e ρ2e a b m : ℝ) (Λ : ℝ → ℝ) (t : ℝ) :
    IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ t =
      (ρ1e * (us1 (Λ t) t - deriv Λ t) + ρ2e * (us2 (Λ t) t - deriv Λ t) = 0 ∧
        ζ1 (Λ t) t + a * ζ2 (Λ t) t + (1 / 2) * (dx1 h (Λ t) t) ^ 2 = b ∧
        m * ζ1 (Λ t) t = ζ2 (Λ t) t) := by rfl

@[simp, grind =]
theorem IsReducedTripleJunctionBC_iff (h us1 us2 ζ1 ζ2 : ℝ → ℝ → ℝ)
    (ρ1e ρ2e a b m : ℝ) (Λ : ℝ → ℝ) (t : ℝ) :
    IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ t ↔
      ρ1e * (us1 (Λ t) t - deriv Λ t) + ρ2e * (us2 (Λ t) t - deriv Λ t) = 0 ∧
        ζ1 (Λ t) t + a * ζ2 (Λ t) t + (1 / 2) * (deriv (fun x' ↦ h x' t) (Λ t)) ^ 2 = b ∧
        m * ζ1 (Λ t) t = ζ2 (Λ t) t := by rfl

/-- Complete reduced 2D lubrication flow at time $t$ on a droplet $(\Lambda_1(t), \Lambda_2(t))$
with free surface $y = h(x, t)$ vanishing at both contact points. -/
def IsReducedLubricationFlow (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (us1 vs1 us2 vs2 ζ1 ζ2 : ℝ → ℝ → ℝ) (Λ1 Λ2 : ℝ → ℝ)
    (lam1 lam2 d1 d2 a b m β ρ1e ρ2e t : ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Ioo 0 (h x t),
    IsReducedBulkLubrication u v p x y t) ∧
    (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t) ∧
    (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), IsReducedSolidSurfaceBC u v us2 vs2 ζ2 lam2 a β d2 x t) ∧
    IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ1 t ∧
    IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ2 t ∧
    h (Λ1 t) t = 0 ∧ h (Λ2 t) t = 0

theorem IsReducedLubricationFlow_def (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (us1 vs1 us2 vs2 ζ1 ζ2 : ℝ → ℝ → ℝ) (Λ1 Λ2 : ℝ → ℝ)
    (lam1 lam2 d1 d2 a b m β ρ1e ρ2e t : ℝ) :
    IsReducedLubricationFlow h u v p us1 vs1 us2 vs2 ζ1 ζ2 Λ1 Λ2
      lam1 lam2 d1 d2 a b m β ρ1e ρ2e t =
      ((∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Ioo 0 (h x t),
          IsReducedBulkLubrication u v p x y t) ∧
        (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
          IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t) ∧
        (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
          IsReducedSolidSurfaceBC u v us2 vs2 ζ2 lam2 a β d2 x t) ∧
        IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ1 t ∧
        IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ2 t ∧
        h (Λ1 t) t = 0 ∧ h (Λ2 t) t = 0) := by rfl

@[simp, grind =]
theorem IsReducedLubricationFlow_iff (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (us1 vs1 us2 vs2 ζ1 ζ2 : ℝ → ℝ → ℝ) (Λ1 Λ2 : ℝ → ℝ)
    (lam1 lam2 d1 d2 a b m β ρ1e ρ2e t : ℝ) :
    IsReducedLubricationFlow h u v p us1 vs1 us2 vs2 ζ1 ζ2 Λ1 Λ2
      lam1 lam2 d1 d2 a b m β ρ1e ρ2e t ↔
      (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Ioo 0 (h x t),
        IsReducedBulkLubrication u v p x y t) ∧
        (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
          IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t) ∧
        (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
          IsReducedSolidSurfaceBC u v us2 vs2 ζ2 lam2 a β d2 x t) ∧
        IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ1 t ∧
        IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ2 t ∧
        h (Λ1 t) t = 0 ∧ h (Λ2 t) t = 0 := by rfl

/-- Eliminating $u^s_1$ and $v^s_1$ between the kinematic and normal-mass-transfer free-surface
conditions expresses $\partial_t h$ directly in terms of the bulk velocity at $y = h(x, t)$. -/
theorem dt1_eq_of_isReducedFreeSurfaceBC {h : ℝ → ℝ → ℝ} {u v p : ℝ → ℝ → ℝ → ℝ}
    {us1 vs1 ζ1 : ℝ → ℝ → ℝ} {lam1 d1 x t : ℝ}
    (hbc : IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t) :
    dt1 h x t = v x (h x t) t - u x (h x t) t * dx1 h x t := by
  rcases hbc with ⟨hkin, -, htrans, -, -, -⟩; linarith

/-- Combining the solid-surface normal-velocity continuity and substrate impermeability conditions
gives $v(x, 0, t) = 0$. -/
theorem v_zero_eq_zero_of_isReducedSolidSurfaceBC {u v : ℝ → ℝ → ℝ → ℝ}
    {us2 vs2 ζ2 : ℝ → ℝ → ℝ} {lam2 a β d2 x t : ℝ}
    (hbc : IsReducedSolidSurfaceBC u v us2 vs2 ζ2 lam2 a β d2 x t) :
    v x 0 t = 0 := by
  rcases hbc with ⟨-, hv, -, hvs2, -⟩; linarith

/-! ### Effective thin-film parameter coefficients and nondimensional identities -/

/-- Effective liquid-solid density-diffusion coefficient $b_1 = a / 4 + \beta d_2$. -/
noncomputable def thinFilmB1 (a β d2 : ℝ) : ℝ := a / 4 + β * d2

theorem thinFilmB1_def (a β d2 : ℝ) : thinFilmB1 a β d2 = a / 4 + β * d2 := by rfl

@[simp, grind =]
theorem thinFilmB1_apply (a β d2 : ℝ) : thinFilmB1 a β d2 = a / 4 + β * d2 := by rfl

/-- First contact-point Marangoni coupling coefficient $c_1 = 1 - 2 \beta d_1 q$. -/
noncomputable def thinFilmC1 (β d1 q : ℝ) : ℝ := 1 - 2 * β * d1 * q

theorem thinFilmC1_def (β d1 q : ℝ) : thinFilmC1 β d1 q = 1 - 2 * β * d1 * q := by rfl

@[simp, grind =]
theorem thinFilmC1_apply (β d1 q : ℝ) : thinFilmC1 β d1 q = 1 - 2 * β * d1 * q := by rfl

/-- Second contact-point Marangoni coupling coefficient $c_2 = 2 (a / 4 - \beta d_2)$. -/
noncomputable def thinFilmC2 (a β d2 : ℝ) : ℝ := 2 * (a / 4 - β * d2)

theorem thinFilmC2_def (a β d2 : ℝ) : thinFilmC2 a β d2 = 2 * (a / 4 - β * d2) := by rfl

@[simp, grind =]
theorem thinFilmC2_apply (a β d2 : ℝ) : thinFilmC2 a β d2 = 2 * (a / 4 - β * d2) := by rfl

/-- Under the nondimensional definitions $\beta = \varepsilon \beta_2 L / \mu$ and
$d_2 = \alpha_2 a \mu / (\varepsilon L)$, the effective coefficient $b_1$ simplifies to
$a (1 / 4 + \alpha_2 \beta_2)$. -/
theorem thinFilmB1_eq_nondim {a β d2 α2 β2 ε L μ : ℝ}
    (hβ : β = ε * β2 * L / μ) (hd2 : d2 = α2 * a * μ / (ε * L))
    (hε : ε ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) :
    thinFilmB1 a β d2 = a * (1 / 4 + α2 * β2) := by
  rw [thinFilmB1_def, hβ, hd2]; field_simp

/-- Under the nondimensional definitions $\beta = \varepsilon \beta_2 L / \mu$ and
$d_2 = \alpha_2 a \mu / (\varepsilon L)$, the contact-point coefficient $c_2$ simplifies to
$2 a (1 / 4 - \alpha_2 \beta_2)$. -/
theorem thinFilmC2_eq_nondim {a β d2 α2 β2 ε L μ : ℝ}
    (hβ : β = ε * β2 * L / μ) (hd2 : d2 = α2 * a * μ / (ε * L))
    (hε : ε ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) :
    thinFilmC2 a β d2 = 2 * a * (1 / 4 - α2 * β2) := by
  rw [thinFilmC2_def, hβ, hd2]; field_simp

/-- Nondimensional identity $g \lambda_1 = \lambda_2$ relating the two interfacial relaxation
parameters via $g = (\varrho^s_{2e} \tau_2) / (\varrho^s_{1e} \tau_1)$. -/
theorem relaxationRatio_mul_lambda1 {lam1 lam2 g ε ρ1e ρ2e γ1 τ1 τ2 L μ : ℝ}
    (hlam1 : lam1 = ε * ρ1e * γ1 * τ1 / (L * μ))
    (hlam2 : lam2 = ε * ρ2e * γ1 * τ2 / (L * μ))
    (hg : g = (ρ2e * τ2) / (ρ1e * τ1)) (hρ1e : ρ1e ≠ 0) (hτ1 : τ1 ≠ 0) :
    g * lam1 = lam2 := by
  rw [hg, hlam1, hlam2]
  by_cases hLM : L * μ = 0
  · simp [hLM]
  · field_simp [hρ1e, hτ1, hLM]

/-! ### Vertical pressure constancy and Poiseuille--Marangoni horizontal velocity -/

private theorem eq_of_continuousOn_hasDerivAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt f 0 y) :
    ∀ y ∈ Set.Icc a b, f y = f a := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hay
  · rfl
  · have hcont' := hcont.mono (Set.Icc_subset_Icc_right hy.2)
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo a y) := fun z hz ↦
      (hderiv z ⟨hz.1, lt_of_lt_of_le hz.2 hy.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hay hcont' hdiff'
    have hc0 : deriv f c = 0 := (hderiv c ⟨hc.1, lt_of_lt_of_le hc.2 hy.2⟩).deriv
    rw [hc0] at hslope
    have hsub : f y - f a = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_ne_zero.mpr (ne_of_gt hay))
    linarith

/-- Vertical constancy of pressure across the film when $\partial_y p = 0$ on the open vertical
interval between $0$ and $h(x, t)$ and $p$ is continuous up to the endpoints. -/
theorem pressure_eq_neg_dx2_of_uIoo {h : ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (hcont : ContinuousOn (fun y ↦ p x y t) (Set.uIcc 0 (h x t)))
    (hdiff : ∀ y ∈ Set.Ioo (min 0 (h x t)) (max 0 (h x t)),
      DifferentiableAt ℝ (fun y' ↦ p x y' t) y)
    (hpy : ∀ y ∈ Set.Ioo (min 0 (h x t)) (max 0 (h x t)), by1 p x y t = 0)
    (htop : p x (h x t) t = -dx2 h x t) :
    ∀ y ∈ Set.uIcc 0 (h x t), p x y t = -dx2 h x t := by
  have hconst : ∀ y ∈ Set.Icc (min 0 (h x t)) (max 0 (h x t)),
      p x y t = p x (min 0 (h x t)) t := by
    apply eq_of_continuousOn_hasDerivAt_zero (by simpa [Set.uIcc] using hcont)
    intro y hy
    have hd := (hdiff y hy).hasDerivAt
    rw [← by1_def, hpy y hy] at hd; exact hd
  have hmin_eq : p x (min 0 (h x t)) t = -dx2 h x t := by
    linarith [hconst (h x t) ⟨min_le_right 0 (h x t), le_max_right 0 (h x t)⟩, htop]
  intro y hy
  rw [hconst y (by simpa [Set.uIcc] using hy), hmin_eq]

/-- Vertical constancy of pressure: if $y \mapsto p(x, y, t)$ is differentiable on the closed
interval between $0$ and $h(x, t)$ with $\partial_y p = 0$ and free-surface Laplace condition
$p(x, h(x, t), t) = -\partial_x^2 h(x, t)$, then $p(x, y, t) = -\partial_x^2 h(x, t)$ across the
entire interval. -/
theorem pressure_eq_neg_dx2 {h : ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (hdiff : ∀ y ∈ Set.uIcc 0 (h x t), DifferentiableAt ℝ (fun y' ↦ p x y' t) y)
    (hpy : ∀ y ∈ Set.uIcc 0 (h x t), by1 p x y t = 0)
    (htop : p x (h x t) t = -dx2 h x t) :
    ∀ y ∈ Set.uIcc 0 (h x t), p x y t = -dx2 h x t :=
  pressure_eq_neg_dx2_of_uIoo (fun y hy ↦ (hdiff y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hdiff y (Set.Ioo_subset_Icc_self hy))
    (fun y hy ↦ hpy y (Set.Ioo_subset_Icc_self hy)) htop

/-- Horizontal pressure gradient $\partial_x p(x, y, t) = -\partial_x^3 h(x, t)$ at any interior
point $(x, y) \in (\Lambda_1(t), \Lambda_2(t)) \times (0, h(x, t))$ when $h(\cdot, t)$ is
continuous at $x$ and $p(x', y', t) = -\partial_x^2 h(x', t)$ on $[0, h(x', t)]$. -/
theorem bx1_pressure_eq_neg_dx3 {h : ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ}
    {Λ1 Λ2 : ℝ → ℝ} {x y t : ℝ}
    (hx : x ∈ Set.Ioo (Λ1 t) (Λ2 t)) (hy : y ∈ Set.Ioo 0 (h x t))
    (hcont : ContinuousAt (fun x' ↦ h x' t) x)
    (hp : ∀ x' ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y' ∈ Set.Icc 0 (h x' t),
      p x' y' t = -dx2 h x' t) :
    bx1 p x y t = -dx3 h x t := by
  have hev : (fun x' ↦ p x' y t) =ᶠ[nhds x] (fun x' ↦ -dx2 h x' t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,
      hcont.eventually (isOpen_Ioi.mem_nhds hy.2)] with x' hx' hy'
    exact hp x' hx' y ⟨le_of_lt hy.1, le_of_lt hy'⟩
  rw [bx1_def, hev.deriv_eq]
  change deriv (-(fun x' ↦ dx2 h x' t)) x = -dx3 h x t
  rw [deriv.neg]; rfl

/-- Quadratic Poiseuille--Marangoni horizontal velocity across a thin liquid film of height
$\mathrm{hval}$ driven by third-derivative capillary gradient $\mathrm{hxxx}$ and interfacial
density gradients $\zeta_{1x}, \zeta_{2x}$. -/
noncomputable def poiseuilleMarangoniVel (hval hxxx ζ1x ζ2x a β y : ℝ) : ℝ :=
  (1 / 2) * hxxx * (2 * hval - y) * y - ζ1x * y -
    (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x)

theorem poiseuilleMarangoniVel_def (hval hxxx ζ1x ζ2x a β y : ℝ) :
    poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y =
      (1 / 2) * hxxx * (2 * hval - y) * y - ζ1x * y -
        (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x) := by rfl

@[simp, grind =]
theorem poiseuilleMarangoniVel_apply (hval hxxx ζ1x ζ2x a β y : ℝ) :
    poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y =
      (1 / 2) * hxxx * (2 * hval - y) * y - ζ1x * y -
        (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x) := by rfl

/-- Exact vertical derivative of the Poiseuille--Marangoni horizontal velocity. -/
theorem hasDerivAt_poiseuilleMarangoniVel (hval hxxx ζ1x ζ2x a β y : ℝ) :
    HasDerivAt (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β) (hxxx * (hval - y) - ζ1x) y := by
  have hpoly : poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β =
      fun y' ↦ hxxx * hval * y' - (1 / 2) * hxxx * y' ^ 2 - ζ1x * y' -
        (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x) := by
    ext y'; rw [poiseuilleMarangoniVel_def]; ring
  rw [hpoly]
  have h1 : HasDerivAt (fun y' : ℝ ↦ hxxx * hval * y') (hxxx * hval * 1) y :=
    (hasDerivAt_id y).const_mul (hxxx * hval)
  have h2 : HasDerivAt (fun y' : ℝ ↦ (1 / 2) * hxxx * y' ^ 2)
      ((1 / 2) * hxxx * (2 * y ^ 1)) y :=
    (hasDerivAt_pow 2 y).const_mul ((1 / 2) * hxxx)
  have h3 : HasDerivAt (fun y' : ℝ ↦ ζ1x * y') (ζ1x * 1) y :=
    (hasDerivAt_id y).const_mul ζ1x
  have h4 : HasDerivAt (fun _ : ℝ ↦ (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x)) 0 y :=
    hasDerivAt_const y _
  convert ((h1.sub h2).sub h3).sub h4 using 1; ring

/-- First vertical derivative formula $\partial_y u(y) = \mathrm{hxxx} (\mathrm{hval} - y) -
\zeta_{1x}$ for the Poiseuille--Marangoni velocity. -/
theorem deriv_poiseuilleMarangoniVel (hval hxxx ζ1x ζ2x a β y : ℝ) :
    deriv (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β) y = hxxx * (hval - y) - ζ1x :=
  (hasDerivAt_poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y).deriv

/-- Second vertical derivative formula $\partial_y^2 u(y) = -\mathrm{hxxx}$ for the
Poiseuille--Marangoni velocity. -/
theorem deriv2_poiseuilleMarangoniVel (hval hxxx ζ1x ζ2x a β y : ℝ) :
    deriv (deriv (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β)) y = -hxxx := by
  have hd : deriv (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β) =
      fun y' ↦ -hxxx * y' + (hxxx * hval - ζ1x) := by
    ext y'; rw [deriv_poiseuilleMarangoniVel]; ring
  rw [hd]
  have h1 : HasDerivAt (fun y' : ℝ ↦ -hxxx * y') (-hxxx * 1) y :=
    (hasDerivAt_id y).const_mul (-hxxx)
  have h2 : HasDerivAt (fun _ : ℝ ↦ hxxx * hval - ζ1x) 0 y := hasDerivAt_const y _
  have hlin : HasDerivAt (fun y' : ℝ ↦ -hxxx * y' + (hxxx * hval - ζ1x)) (-hxxx) y := by
    convert h1.add h2 using 1; ring
  exact hlin.deriv

/-- Free-surface shear boundary check $\partial_y u(\mathrm{hval}) = -\zeta_{1x}$ for the
Poiseuille--Marangoni velocity. -/
theorem deriv_poiseuilleMarangoniVel_top (hval hxxx ζ1x ζ2x a β : ℝ) :
    deriv (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β) hval = -ζ1x := by
  rw [deriv_poiseuilleMarangoniVel]; ring

/-- Solid-substrate Navier--Marangoni slip boundary check
$\partial_y u(0) = (a / 2) \zeta_{2x} + \beta u(0)$ for $\beta \neq 0$. -/
theorem deriv_poiseuilleMarangoniVel_zero {hval hxxx ζ1x ζ2x a β : ℝ} (hβ : β ≠ 0) :
    deriv (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β) 0 =
      (a / 2) * ζ2x + β * poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β 0 := by
  rw [deriv_poiseuilleMarangoniVel, poiseuilleMarangoniVel_def]
  field_simp [hβ]; ring

/-- Uniqueness of the Poiseuille--Marangoni horizontal velocity on $[0, \mathrm{hval}]$ under
continuity on $[0, \mathrm{hval}]$ and the vertical ODE $\partial_y^2 U = -\mathrm{hxxx}$ on the
open interval $(0, \mathrm{hval})$. -/
theorem eq_poiseuilleMarangoniVel_of_hasDerivAt_Ioo {hval hxxx ζ1x ζ2x a β : ℝ}
    {U U' : ℝ → ℝ} (hβ : β ≠ 0) (hh : 0 ≤ hval)
    (hUcont : ContinuousOn U (Set.Icc 0 hval)) (hU'cont : ContinuousOn U' (Set.Icc 0 hval))
    (hU : ∀ y ∈ Set.Ioo 0 hval, HasDerivAt U (U' y) y)
    (hU' : ∀ y ∈ Set.Ioo 0 hval, HasDerivAt U' (-hxxx) y)
    (htop : U' hval = -ζ1x) (hbot : U' 0 = (a / 2) * ζ2x + β * U 0) :
    ∀ y ∈ Set.Icc 0 hval, U y = poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y := by
  let W := poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β
  let W' : ℝ → ℝ := fun y ↦ hxxx * (hval - y) - ζ1x
  have hW'deriv : ∀ y : ℝ, HasDerivAt W' (-hxxx) y := by
    intro y
    have hlin : W' = fun y' ↦ -hxxx * y' + (hxxx * hval - ζ1x) := by ext y'; dsimp [W']; ring
    rw [hlin]
    have h1 : HasDerivAt (fun y' : ℝ ↦ -hxxx * y') (-hxxx * 1) y :=
      (hasDerivAt_id y).const_mul (-hxxx)
    have h2 : HasDerivAt (fun _ : ℝ ↦ hxxx * hval - ζ1x) 0 y := hasDerivAt_const y _
    convert h1.add h2 using 1; ring
  have hdiff_deriv_const : ∀ y ∈ Set.Icc 0 hval,
      (fun z ↦ U' z - W' z) y = (fun z ↦ U' z - W' z) 0 := by
    apply eq_of_continuousOn_hasDerivAt_zero
    · exact hU'cont.sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).sub
          continuous_const).continuousOn
    · intro y hy; convert (hU' y hy).sub (hW'deriv y) using 1; ring
  have hW'top : W' hval = -ζ1x := by dsimp [W']; ring
  have hU'_eq_W' : ∀ y ∈ Set.Icc 0 hval, U' y = W' y := by
    intro y hy
    have htop_eq := hdiff_deriv_const hval ⟨hh, le_rfl⟩
    have hy_eq := hdiff_deriv_const y hy
    linarith
  have hWbot : W' 0 = (a / 2) * ζ2x + β * W 0 := by
    have := deriv_poiseuilleMarangoniVel_zero (hval := hval) (hxxx := hxxx)
      (ζ1x := ζ1x) (ζ2x := ζ2x) (a := a) hβ
    rwa [deriv_poiseuilleMarangoniVel] at this
  have hU0_eq_W0 : U 0 = W 0 := by
    have hslope0 := hU'_eq_W' 0 ⟨le_rfl, hh⟩
    have hmul : β * (U 0 - W 0) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left hβ
    linarith
  have hU_sub_W : ∀ y ∈ Set.Icc 0 hval, (fun z ↦ U z - W z) y = (fun z ↦ U z - W z) 0 := by
    apply eq_of_continuousOn_hasDerivAt_zero
    · exact hUcont.sub (fun y _ ↦
        (hasDerivAt_poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y).continuousAt.continuousWithinAt)
    · intro y hy
      have hd := (hU y hy).sub (hasDerivAt_poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y)
      rw [hU'_eq_W' y (Set.Ioo_subset_Icc_self hy), sub_self] at hd; exact hd
  intro y hy
  have hy_eq := hU_sub_W y hy
  linarith

/-- Uniqueness of the Poiseuille--Marangoni horizontal velocity on $[0, \mathrm{hval}]$ for any
twice-differentiable vertical velocity $U$ satisfying $\partial_y^2 U = -\mathrm{hxxx}$,
$U'(\mathrm{hval}) = -\zeta_{1x}$, and $U'(0) = (a / 2) \zeta_{2x} + \beta U(0)$ with
$\beta \neq 0$ and $0 \le \mathrm{hval}$. -/
theorem eq_poiseuilleMarangoniVel {hval hxxx ζ1x ζ2x a β : ℝ}
    {U U' : ℝ → ℝ} (hβ : β ≠ 0) (hh : 0 ≤ hval)
    (hU : ∀ y ∈ Set.Icc 0 hval, HasDerivAt U (U' y) y)
    (hU' : ∀ y ∈ Set.Icc 0 hval, HasDerivAt U' (-hxxx) y)
    (htop : U' hval = -ζ1x) (hbot : U' 0 = (a / 2) * ζ2x + β * U 0) :
    ∀ y ∈ Set.Icc 0 hval, U y = poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y :=
  eq_poiseuilleMarangoniVel_of_hasDerivAt_Ioo hβ hh
    (fun y hy ↦ (hU y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hU' y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hU y (Set.Ioo_subset_Icc_self hy))
    (fun y hy ↦ hU' y (Set.Ioo_subset_Icc_self hy)) htop hbot

/-! ### Exact depth-integrated fluxes and free-surface conservation law -/

/-- Exact vertical depth integral flux for the small-slip thin-film equation:
$(h / 3 + 1 / \beta) h^2 \partial_x^3 h - \frac{1}{2} \partial_x \zeta_1 h^2 -
\frac{1}{\beta} (\partial_x \zeta_1 + \frac{a}{2} \partial_x \zeta_2) h$. -/
noncomputable def thinFilmDepthFlux (hval hxxx ζ1x ζ2x a β : ℝ) : ℝ :=
  (hval / 3 + 1 / β) * hval ^ 2 * hxxx - (1 / 2) * ζ1x * hval ^ 2 -
    (1 / β) * (ζ1x + (a / 2) * ζ2x) * hval

theorem thinFilmDepthFlux_def (hval hxxx ζ1x ζ2x a β : ℝ) :
    thinFilmDepthFlux hval hxxx ζ1x ζ2x a β =
      (hval / 3 + 1 / β) * hval ^ 2 * hxxx - (1 / 2) * ζ1x * hval ^ 2 -
        (1 / β) * (ζ1x + (a / 2) * ζ2x) * hval := by rfl

@[simp, grind =]
theorem thinFilmDepthFlux_apply (hval hxxx ζ1x ζ2x a β : ℝ) :
    thinFilmDepthFlux hval hxxx ζ1x ζ2x a β =
      (hval / 3 + 1 / β) * hval ^ 2 * hxxx - (1 / 2) * ζ1x * hval ^ 2 -
        (1 / β) * (ζ1x + (a / 2) * ζ2x) * hval := by rfl

/-- No-slip Marangoni thin-film depth flux $\frac{1}{3} h^3 \partial_x^3 h -
\frac{1}{2} \partial_x \zeta_1 h^2$ obtained in the limit $\beta \to +\infty$. -/
noncomputable def noSlipDepthFlux (hval hxxx ζ1x : ℝ) : ℝ :=
  (1 / 3) * hval ^ 3 * hxxx - (1 / 2) * ζ1x * hval ^ 2

theorem noSlipDepthFlux_def (hval hxxx ζ1x : ℝ) :
    noSlipDepthFlux hval hxxx ζ1x = (1 / 3) * hval ^ 3 * hxxx - (1 / 2) * ζ1x * hval ^ 2 := by rfl

@[simp, grind =]
theorem noSlipDepthFlux_apply (hval hxxx ζ1x : ℝ) :
    noSlipDepthFlux hval hxxx ζ1x = (1 / 3) * hval ^ 3 * hxxx - (1 / 2) * ζ1x * hval ^ 2 := by rfl

/-- Large-slip Marangoni thin-film depth flux $h^2 \partial_x^3 h -
(\partial_x \zeta_1 + \frac{a}{2} \partial_x \zeta_2) h$. -/
noncomputable def largeSlipDepthFlux (hval hxxx ζ1x ζ2x a : ℝ) : ℝ :=
  hval ^ 2 * hxxx - (ζ1x + (a / 2) * ζ2x) * hval

theorem largeSlipDepthFlux_def (hval hxxx ζ1x ζ2x a : ℝ) :
    largeSlipDepthFlux hval hxxx ζ1x ζ2x a =
      hval ^ 2 * hxxx - (ζ1x + (a / 2) * ζ2x) * hval := by rfl

@[simp, grind =]
theorem largeSlipDepthFlux_apply (hval hxxx ζ1x ζ2x a : ℝ) :
    largeSlipDepthFlux hval hxxx ζ1x ζ2x a =
      hval ^ 2 * hxxx - (ζ1x + (a / 2) * ζ2x) * hval := by rfl

/-- Exact decomposition of `thinFilmDepthFlux` into the no-slip flux plus $1 / \beta$ times the
large-slip flux. -/
theorem thinFilmDepthFlux_eq_noSlip_add_largeSlip (hval hxxx ζ1x ζ2x a β : ℝ) :
    thinFilmDepthFlux hval hxxx ζ1x ζ2x a β =
      noSlipDepthFlux hval hxxx ζ1x + (1 / β) * largeSlipDepthFlux hval hxxx ζ1x ζ2x a := by
  rw [thinFilmDepthFlux_def, noSlipDepthFlux_def, largeSlipDepthFlux_def]; ring

/-- Exact vertical integration of `poiseuilleMarangoniVel` from $y = 0$ to $y = \mathrm{hval}$
yields `thinFilmDepthFlux`. -/
theorem integral_poiseuilleMarangoniVel (hval hxxx ζ1x ζ2x a β : ℝ) :
    (∫ y in (0 : ℝ)..hval, poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y) =
      thinFilmDepthFlux hval hxxx ζ1x ζ2x a β := by
  let prim : ℝ → ℝ := fun y ↦
    (1 / 2) * hxxx * hval * y ^ 2 - (1 / 6) * hxxx * y ^ 3 - (1 / 2) * ζ1x * y ^ 2 -
      (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x) * y
  have hprim : ∀ y ∈ Set.uIcc (0 : ℝ) hval,
      HasDerivAt prim (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β y) y := by
    intro y _
    have h1 : HasDerivAt (fun y' : ℝ ↦ (1 / 2) * hxxx * hval * y' ^ 2)
        ((1 / 2) * hxxx * hval * (2 * y ^ 1)) y :=
      (hasDerivAt_pow 2 y).const_mul ((1 / 2) * hxxx * hval)
    have h2 : HasDerivAt (fun y' : ℝ ↦ (1 / 6) * hxxx * y' ^ 3)
        ((1 / 6) * hxxx * (3 * y ^ 2)) y :=
      (hasDerivAt_pow 3 y).const_mul ((1 / 6) * hxxx)
    have h3 : HasDerivAt (fun y' : ℝ ↦ (1 / 2) * ζ1x * y' ^ 2)
        ((1 / 2) * ζ1x * (2 * y ^ 1)) y :=
      (hasDerivAt_pow 2 y).const_mul ((1 / 2) * ζ1x)
    have h4 : HasDerivAt
        (fun y' : ℝ ↦ (1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x) * y')
        ((1 / β) * (ζ1x - hval * hxxx + (a / 2) * ζ2x) * 1) y :=
      (hasDerivAt_id y).const_mul _
    convert ((h1.sub h2).sub h3).sub h4 using 1
    rw [poiseuilleMarangoniVel_def]; ring
  have hint : IntervalIntegrable (poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β)
      MeasureTheory.volume 0 hval := by
    apply Continuous.intervalIntegrable; unfold poiseuilleMarangoniVel; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  dsimp [prim]; rw [thinFilmDepthFlux_def]; ring

private theorem hasDerivAt_intervalIntegral_zero_upper_of_open {F Fx : ℝ → ℝ → ℝ}
    {H : ℝ → ℝ} {S : Set (ℝ × ℝ)} {x H' : ℝ}
    (hSopen : IsOpen S) (hSmem : ({x} : Set ℝ) ×ˢ Set.uIcc 0 (H x) ⊆ S)
    (hFcont : ContinuousOn (Function.uncurry F) S)
    (hFxcont : ContinuousOn (Function.uncurry Fx) S)
    (hFderiv : ∀ p ∈ S, HasDerivAt (fun x' ↦ F x' p.2) (Fx p.1 p.2) p.1)
    (hH : HasDerivAt H H' x) :
    HasDerivAt (fun x' ↦ ∫ y in (0 : ℝ)..H x', F x' y)
      ((∫ y in (0 : ℝ)..H x, Fx x y) + H' * F x (H x)) x := by
  have hrad : ∀ y : ℝ, ∃ r > 0, y ∈ Set.uIcc 0 (H x) → Metric.ball (x, y) (2 * r) ⊆ S := by
    intro y
    by_cases hy : y ∈ Set.uIcc 0 (H x)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen (x, y) (hSmem ⟨rfl, hy⟩)
      exact ⟨ε / 2, half_pos hε, fun _ ↦ by ring_nf; exact hball⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hy⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨tset, htset_sub, htset_fin, htset_cov⟩ := isCompact_uIcc.elim_finite_subcover_image
    (b := Set.uIcc (0 : ℝ) (H x)) (c := fun y ↦ Metric.ball y (rad y))
    (fun y _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (hrad_pos y)))
  let tfin : Finset ℝ := htset_fin.toFinset
  have ht_ne : tfin.Nonempty := by
    rcases Set.mem_iUnion₂.mp (htset_cov (Set.left_mem_uIcc (a := (0 : ℝ)) (b := H x))) with
      ⟨y, hy, _⟩
    exact ⟨y, htset_fin.mem_toFinset.mpr hy⟩
  let δ0 := tfin.inf' ht_ne rad
  have hδ0_pos : 0 < δ0 := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hrad_pos y
  obtain ⟨rH, hrH_pos, hrH_ball⟩ :=
    Metric.isOpen_iff.mp hSopen (x, H x) (hSmem ⟨Set.mem_singleton x, Set.right_mem_uIcc⟩)
  let δ := min (δ0 / 2) (rH / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ0_pos) (half_pos hrH_pos)
  have hRect : Metric.closedBall x δ ×ˢ Set.uIcc 0 (H x) ⊆ S := by
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    rcases Set.mem_iUnion₂.mp (htset_cov hy') with ⟨y0, hy0_t, hy0_ball⟩
    apply hrad_sub y0 (htset_sub hy0_t)
    rw [Metric.mem_ball, Prod.dist_eq]
    apply max_lt
    · calc dist x' x ≤ δ := Metric.mem_closedBall.mp hx'
        _ ≤ δ0 / 2 := min_le_left _ _
        _ ≤ rad y0 / 2 := div_le_div_of_nonneg_right
            (Finset.inf'_le rad (htset_fin.mem_toFinset.mpr hy0_t)) (by norm_num)
        _ < 2 * rad y0 := by linarith [hrad_pos y0]
    · calc dist y' y0 < rad y0 := Metric.mem_ball.mp hy0_ball
        _ < 2 * rad y0 := by linarith [hrad_pos y0]
  have hBox : Metric.closedBall x δ ×ˢ Metric.closedBall (H x) δ ⊆ S := by
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    apply hrH_ball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hx')
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrH_pos)))
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hy')
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrH_pos)))
  have hFx_uc : UniformContinuousOn (Function.uncurry Fx)
      (Metric.closedBall x δ ×ˢ Set.uIcc 0 (H x)) :=
    ((isCompact_closedBall x δ).prod isCompact_uIcc).uniformContinuousOn_of_continuous
      (hFxcont.mono hRect)
  have hFx_int : IntervalIntegrable (fun y ↦ Fx x y) MeasureTheory.volume 0 (H x) :=
    ContinuousOn.intervalIntegrable (hFxcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ hRect ⟨Metric.mem_closedBall_self (le_of_lt hδ_pos), hy⟩)
  have hF_int_base : ∀ x' ∈ Metric.closedBall x δ,
      IntervalIntegrable (fun y ↦ F x' y) MeasureTheory.volume 0 (H x) := fun x' hx' ↦
    ContinuousOn.intervalIntegrable (hFcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ hRect ⟨hx', hy⟩)
  have hF_int_tip : ∀ x' ∈ Metric.closedBall x δ, H x' ∈ Metric.closedBall (H x) δ →
      IntervalIntegrable (fun y ↦ F x' y) MeasureTheory.volume (H x) (H x') := by
    intro x' hx' hHx'
    apply ContinuousOn.intervalIntegrable
    apply hFcont.comp (continuousOn_const.prodMk continuousOn_id)
    intro y hy
    apply hBox ⟨hx', ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq] at hHx' ⊢
    change |y - H x| ≤ δ
    rcases Set.mem_uIcc.mp hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      · rw [abs_le] at hHx' ⊢; constructor <;> linarith
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  let M1 : ℝ := |H x| + 1
  let M2 : ℝ := |H'| + 2
  let M3 : ℝ := |F x (H x)| + 1
  have hM1_pos : 0 < M1 := by positivity
  have hM2_pos : 0 < M2 := by positivity
  have hM3_pos : 0 < M3 := by positivity
  obtain ⟨η1, hη1_pos, hη1⟩ := Metric.uniformContinuousOn_iff.mp hFx_uc
    (ε / (3 * M1)) (div_pos hε (by positivity))
  have hSmem_top : (x, H x) ∈ S := hSmem ⟨Set.mem_singleton x, Set.right_mem_uIcc⟩
  obtain ⟨η2, hη2_pos, hη2⟩ := Metric.continuousAt_iff.mp
    (hFcont.continuousAt (hSopen.mem_nhds hSmem_top))
    (ε / (3 * M2)) (div_pos hε (by positivity))
  have hH_near := hH.continuousAt.tendsto.eventually
    (Metric.ball_mem_nhds (H x) (lt_min hδ_pos hη2_pos))
  have hH_deriv_ev : ∀ᶠ x' in nhds x,
      ‖x' - x‖⁻¹ * ‖H x' - H x - (x' - x) • H'‖ < min 1 (ε / (3 * M3)) := by
    exact (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hH) (min 1 (ε / (3 * M3)))
      (lt_min one_pos (div_pos hε (by positivity)))).mono fun x' hx' ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (norm_nonneg _))] using hx'
  filter_upwards [Metric.ball_mem_nhds x (lt_min hδ_pos (lt_min hη1_pos hη2_pos)),
    hH_near, hH_deriv_ev] with x' hx' hHx' hHd'
  by_cases hxx' : x' = x
  · subst hxx'; simpa using hε
  · have hnorm_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx')
    have hx'_cb : x' ∈ Metric.closedBall x δ :=
      Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hx' (min_le_left _ _)))
    have hHx'_cb : H x' ∈ Metric.closedBall (H x) δ :=
      Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hHx' (min_le_left _ _)))
    have hsplit : (∫ y in (0 : ℝ)..H x', F x' y) - (∫ y in (0 : ℝ)..H x, F x y) -
        (x' - x) • ((∫ y in (0 : ℝ)..H x, Fx x y) + H' * F x (H x)) =
        (∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y)) +
        (∫ y in H x..H x', (F x' y - F x (H x))) +
        (H x' - H x - (x' - x) * H') * F x (H x) := by
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (hF_int_base x' hx'_cb) (hF_int_tip x' hx'_cb hHx'_cb)).symm
      have h12 := intervalIntegral.integral_sub (hF_int_base x' hx'_cb)
        (hF_int_base x (Metric.mem_closedBall_self (le_of_lt hδ_pos)))
      have hsub1 : (∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y)) =
          (∫ y in (0 : ℝ)..H x, F x' y) - (∫ y in (0 : ℝ)..H x, F x y) -
          (x' - x) * (∫ y in (0 : ℝ)..H x, Fx x y) := by
        rw [intervalIntegral.integral_sub ((hF_int_base x' hx'_cb).sub
          (hF_int_base x (Metric.mem_closedBall_self (le_of_lt hδ_pos))))
          (hFx_int.const_mul (x' - x)), h12, intervalIntegral.integral_const_mul]
      have hsub2 : (∫ y in H x..H x', (F x' y - F x (H x))) =
          (∫ y in H x..H x', F x' y) - (H x' - H x) * F x (H x) := by
        rw [intervalIntegral.integral_sub (hF_int_tip x' hx'_cb hHx'_cb)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      rw [hadj, hsub1, hsub2, smul_eq_mul]; ring
    have hb1 : ‖∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y)‖ ≤
        (ε / (3 * M1)) * ‖x' - x‖ * |H x - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      have hy_u : y ∈ Set.uIcc 0 (H x) := Set.Ioc_subset_Icc_self hy
      have hseg_sub : Set.Icc (min x x') (max x x') ⊆ Metric.closedBall x δ := by
        intro z hz; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have hx'd : |x' - x| ≤ δ := Metric.mem_closedBall.mp hx'_cb
        rw [abs_le] at hx'd
        rcases min_cases x x' with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
        · rw [hmin, max_eq_right (le_of_lt (lt_of_le_of_ne hmax (Ne.symm hxx')))] at hz
          constructor <;> linarith [hz.1, hz.2]
        · rw [hmin, max_eq_left (le_of_lt hmax)] at hz
          constructor <;> linarith [hz.1, hz.2]
      have hg_deriv : ∀ z ∈ Set.Icc (min x x') (max x x'),
          HasDerivAt (fun s ↦ F s y) (Fx z y) z := fun z hz ↦
        hFderiv (z, y) (hRect ⟨hseg_sub hz, hy_u⟩)
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s ↦ F s y)
        (min_lt_max.mpr (Ne.symm hxx'))
        (fun z hz ↦ (hg_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦
          (hg_deriv z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c (Set.Ioo_subset_Icc_self hc)).deriv] at hslope
      have hf_diff : F x' y - F x y = (x' - x) * Fx c y := by
        rcases lt_or_gt_of_ne (Ne.symm hxx') with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hslope
          have hne : x' - x ≠ 0 := sub_ne_zero.mpr hxx'
          field_simp [hne] at hslope ⊢; linarith
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hslope
          have hne : x - x' ≠ 0 := sub_ne_zero.mpr (Ne.symm hxx')
          field_simp [hne] at hslope ⊢; linarith
      have hc_dist : dist (c, y) (x, y) < η1 := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have hx'η1 : |x' - x| < η1 :=
          lt_of_lt_of_le hx' (le_trans (min_le_right _ _) (min_le_left _ _))
        rcases lt_or_gt_of_ne (Ne.symm hxx') with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hc
          rw [abs_lt] at hx'η1 ⊢; constructor <;> linarith [hc.1, hc.2]
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hc
          rw [abs_lt] at hx'η1 ⊢; constructor <;> linarith [hc.1, hc.2]
      have hFx_diff : ‖Fx c y - Fx x y‖ ≤ ε / (3 * M1) := le_of_lt (by
        simpa [Real.dist_eq] using hη1 (c, y) ⟨hseg_sub (Set.Ioo_subset_Icc_self hc), hy_u⟩
          (x, y) ⟨Metric.mem_closedBall_self (le_of_lt hδ_pos), hy_u⟩ hc_dist)
      calc ‖F x' y - F x y - (x' - x) * Fx x y‖
          = ‖(x' - x) * (Fx c y - Fx x y)‖ := by rw [hf_diff]; ring_nf
        _ = ‖x' - x‖ * ‖Fx c y - Fx x y‖ := norm_mul _ _
        _ ≤ ‖x' - x‖ * (ε / (3 * M1)) := mul_le_mul_of_nonneg_left hFx_diff (norm_nonneg _)
        _ = (ε / (3 * M1)) * ‖x' - x‖ := mul_comm _ _
    have hb2 : ‖∫ y in H x..H x', (F x' y - F x (H x))‖ ≤
        (ε / (3 * M2)) * |H x' - H x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      have hdist_xy : dist (x', y) (x, H x) < η2 := by
        rw [Prod.dist_eq]
        apply max_lt (lt_of_lt_of_le hx' (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hHη2 : |H x' - H x| < η2 := lt_of_lt_of_le hHx' (min_le_right _ _)
        rw [Real.dist_eq]
        rcases Set.mem_uIcc.mp (Set.Ioc_subset_Icc_self hy) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
          · rw [abs_lt] at hHη2 ⊢; constructor <;> linarith
      exact le_of_lt (by simpa [Real.dist_eq] using hη2 hdist_xy)
    have hH_lip : |H x' - H x| < M2 * ‖x' - x‖ := by
      have hlt := mul_lt_mul_of_pos_left (lt_of_lt_of_le hHd' (min_le_left _ _)) hnorm_pos
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_mul, mul_one,
        smul_eq_mul] at hlt
      have h3 := norm_add_le (H x' - H x - (x' - x) * H') ((x' - x) * H')
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs H'] at h3
      have hsub : H x' - H x - (x' - x) * H' + (x' - x) * H' = H x' - H x := by ring
      rw [hsub] at h3
      calc |H x' - H x| < ‖x' - x‖ * (|H'| + 1) := by linarith
        _ < ‖x' - x‖ * (|H'| + 2) := by nlinarith
        _ = M2 * ‖x' - x‖ := mul_comm _ _
    have hterm1 : ‖∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y)‖ <
        (ε / 3) * ‖x' - x‖ := by
      have hHx_lt : |H x - 0| < M1 := by dsimp [M1]; rw [sub_zero]; linarith
      calc ‖∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y)‖
          ≤ (ε / (3 * M1)) * ‖x' - x‖ * |H x - 0| := hb1
        _ < (ε / (3 * M1)) * ‖x' - x‖ * M1 :=
            mul_lt_mul_of_pos_left hHx_lt (mul_pos (div_pos hε (by positivity)) hnorm_pos)
        _ = (ε / 3) * ‖x' - x‖ := by field_simp [ne_of_gt hM1_pos]
    have hterm2 : ‖∫ y in H x..H x', (F x' y - F x (H x))‖ < (ε / 3) * ‖x' - x‖ := by
      calc ‖∫ y in H x..H x', (F x' y - F x (H x))‖
          ≤ (ε / (3 * M2)) * |H x' - H x| := hb2
        _ < (ε / (3 * M2)) * (M2 * ‖x' - x‖) :=
            mul_lt_mul_of_pos_left hH_lip (div_pos hε (by positivity))
        _ = (ε / 3) * ‖x' - x‖ := by field_simp [ne_of_gt hM2_pos]
    have hterm3 : ‖(H x' - H x - (x' - x) * H') * F x (H x)‖ < (ε / 3) * ‖x' - x‖ := by
      have h2 : ‖H x' - H x - (x' - x) * H'‖ < (ε / (3 * M3)) * ‖x' - x‖ := by
        have hlt := mul_lt_mul_of_pos_left (lt_of_lt_of_le hHd' (min_le_right _ _)) hnorm_pos
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_mul, smul_eq_mul] at hlt
        linarith [show ‖x' - x‖ * (ε / (3 * M3)) = (ε / (3 * M3)) * ‖x' - x‖ by ring]
      have hF_le : ‖F x (H x)‖ ≤ M3 := by dsimp [M3]; linarith [Real.norm_eq_abs (F x (H x))]
      calc ‖(H x' - H x - (x' - x) * H') * F x (H x)‖
          = ‖H x' - H x - (x' - x) * H'‖ * ‖F x (H x)‖ := norm_mul _ _
        _ ≤ ‖H x' - H x - (x' - x) * H'‖ * M3 := mul_le_mul_of_nonneg_left hF_le (norm_nonneg _)
        _ < ((ε / (3 * M3)) * ‖x' - x‖) * M3 := mul_lt_mul_of_pos_right h2 hM3_pos
        _ = (ε / 3) * ‖x' - x‖ := by field_simp [ne_of_gt hM3_pos]
    have hsum_norm : ‖(∫ y in (0 : ℝ)..H x', F x' y) - (∫ y in (0 : ℝ)..H x, F x y) -
        (x' - x) • ((∫ y in (0 : ℝ)..H x, Fx x y) + H' * F x (H x))‖ < ε * ‖x' - x‖ := by
      rw [hsplit]
      have htri1 := norm_add_le
        ((∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y)) +
          (∫ y in H x..H x', (F x' y - F x (H x))))
        ((H x' - H x - (x' - x) * H') * F x (H x))
      have htri2 := norm_add_le
        (∫ y in (0 : ℝ)..H x, (F x' y - F x y - (x' - x) * Fx x y))
        (∫ y in H x..H x', (F x' y - F x (H x)))
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _))]
    have hlt := mul_lt_mul_of_pos_left hsum_norm (inv_pos.mpr hnorm_pos)
    rw [mul_comm ε ‖x' - x‖, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnorm_pos), one_mul] at hlt
    exact hlt

/-- Leibniz rule for a variable-upper-limit integral $x' \mapsto \int_0^{H(x')} F(x', y) \,
\mathrm{d}y$ when $(x', y) \mapsto F(x', y)$ is $C^1$ at every point of $\{x\} \times [0, H(x)]$
and $H$ has derivative $H'$ at $x$. -/
theorem hasDerivAt_intervalIntegral_zero_upper {F : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {x H' : ℝ}
    (hF : ∀ y ∈ Set.uIcc 0 (H x), ContDiffAt ℝ 1 (Function.uncurry F) (x, y))
    (hH : HasDerivAt H H' x) :
    HasDerivAt (fun x' ↦ ∫ y in (0 : ℝ)..H x', F x' y)
      ((∫ y in (0 : ℝ)..H x, deriv (fun x' ↦ F x' y) x) + H' * F x (H x)) x := by
  let S : Set (ℝ × ℝ) := interior {q : ℝ × ℝ | ContDiffAt ℝ 1 (Function.uncurry F) q}
  let Fx : ℝ → ℝ → ℝ := fun x' y' ↦ fderiv ℝ (Function.uncurry F) (x', y') (1, 0)
  have hSsub : ∀ {q : ℝ × ℝ}, q ∈ S → ContDiffAt ℝ 1 (Function.uncurry F) q :=
    fun hq ↦ interior_subset hq
  have hSmem : ({x} : Set ℝ) ×ˢ Set.uIcc 0 (H x) ⊆ S := by
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    have hx'eq : x' = x := by simpa using hx'
    subst hx'eq
    rw [mem_interior_iff_mem_nhds]
    exact (hF y' hy').eventually (by simp)
  have hFderiv : ∀ p ∈ S, HasDerivAt (fun x' ↦ F x' p.2) (Fx p.1 p.2) p.1 := by
    intro p hp
    have hd : DifferentiableAt ℝ (Function.uncurry F) p :=
      (hSsub hp).differentiableAt one_ne_zero
    have hf : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) p) (p.1, p.2) :=
      hd.hasFDerivAt
    simpa [Function.comp_def] using
      hf.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hFx_eq : ∀ y ∈ Set.uIcc 0 (H x), deriv (fun x' ↦ F x' y) x = Fx x y := fun y hy ↦
    (hFderiv (x, y) (hSmem ⟨Set.mem_singleton x, hy⟩)).deriv
  rw [intervalIntegral.integral_congr hFx_eq]
  apply hasDerivAt_intervalIntegral_zero_upper_of_open isOpen_interior hSmem _ _ hFderiv hH
  · exact fun p hp ↦ (hSsub hp).continuousAt.continuousWithinAt
  · intro p hp
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp
      ((hSsub hp).continuousAt_fderiv one_ne_zero)).continuousWithinAt

/-- Depth-averaged free-surface conservation law
$\partial_t h(x, t) = -\partial_x \int_0^{h(x, t)} u(x, y, t) \, \mathrm{d}y$ derived via Leibniz
differentiation from bulk incompressibility $\partial_x u + \partial_y v = 0$, substrate
impermeability $v(x, 0, t) = 0$, and the free-surface kinematic and mass-transfer conditions. -/
theorem depthIntegrated_conservation {h : ℝ → ℝ → ℝ} {u v p : ℝ → ℝ → ℝ → ℝ}
    {us1 vs1 ζ1 : ℝ → ℝ → ℝ} {lam1 d1 x t : ℝ} (hh : 0 ≤ h x t)
    (hu_c1 : ∀ y ∈ Set.uIcc 0 (h x t), ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y))
    (hv_cont : ContinuousOn (fun y ↦ v x y t) (Set.Icc 0 (h x t)))
    (hv_diff : ∀ y ∈ Set.Ioo 0 (h x t), DifferentiableAt ℝ (fun y' ↦ v x y' t) y)
    (hdiv : ∀ y ∈ Set.Ioo 0 (h x t), bx1 u x y t + by1 v x y t = 0)
    (hv0 : v x 0 t = 0) (hh_diff : DifferentiableAt ℝ (fun x' ↦ h x' t) x)
    (hfree : IsReducedFreeSurfaceBC h u v p us1 vs1 ζ1 lam1 d1 x t) :
    dt1 h x t = -deriv (fun x' ↦ ∫ y in (0 : ℝ)..h x' t, u x' y t) x := by
  have hleib := hasDerivAt_intervalIntegral_zero_upper (F := fun x' y ↦ u x' y t)
    (H := fun x' ↦ h x' t) hu_c1 hh_diff.hasDerivAt
  have hbx_cont : ContinuousOn (fun y ↦ bx1 u x y t) (Set.Icc 0 (h x t)) := by
    intro y hy
    have hy_u : y ∈ Set.uIcc 0 (h x t) := by rwa [Set.uIcc_of_le hh]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp
      ((hu_c1 y hy_u).continuousAt_fderiv one_ne_zero)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hproj_nhd := (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      ((hu_c1 y hy_u).eventually (by simp))
    have heq : (fun y' ↦ bx1 u x y' t) =ᶠ[nhds y]
        fun y' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y') (1, 0) := by
      filter_upwards [hproj_nhd] with y' hy'
      have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y') :=
        hy'.differentiableAt one_ne_zero
      have hderiv : HasDerivAt (fun x' ↦ u x' y' t)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y') (1, 0)) x := by
        simpa [Function.comp_def] using
          hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y'))
      exact hderiv.deriv
    exact (hcomp.congr heq.symm).continuousWithinAt
  have hv_top : v x (h x t) t = -∫ y in (0 : ℝ)..h x t, bx1 u x y t := by
    rcases eq_or_lt_of_le hh with hh0 | hhpos
    · rw [← hh0]; simp [hv0]
    · have hint : (∫ y in (0 : ℝ)..h x t, -bx1 u x y t) = v x (h x t) t - v x 0 t := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := h x t) hhpos
        · intro y hy
          have hd := (hv_diff y hy).hasDerivAt
          have heq := hdiv y hy
          rw [← by1_def] at hd
          have hby : by1 v x y t = -bx1 u x y t := by linarith
          rwa [← hby]
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
            (hbx_cont.neg.integrableOn_Icc)
        · have h0 := (hv_cont.continuousWithinAt (Set.left_mem_Icc.mpr hh)).tendsto
          rw [nhdsWithin_Icc_eq_nhdsGE hhpos] at h0
          exact h0.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        · have hb := (hv_cont.continuousWithinAt (Set.right_mem_Icc.mpr hh)).tendsto
          rw [nhdsWithin_Icc_eq_nhdsLE hhpos] at hb
          exact hb.mono_left (nhdsWithin_mono (h x t) Set.Iio_subset_Iic_self)
      rw [intervalIntegral.integral_neg, hv0, sub_zero] at hint; linarith
  have hdt := dt1_eq_of_isReducedFreeSurfaceBC hfree
  have hleib_deriv : deriv (fun x' ↦ ∫ y in (0 : ℝ)..h x' t, u x' y t) x =
      (∫ y in (0 : ℝ)..h x t, bx1 u x y t) + dx1 h x t * u x (h x t) t := by
    simpa [bx1_def, dx1_def] using hleib.deriv
  linarith

end Papers.arxiv_2112_12406

end
