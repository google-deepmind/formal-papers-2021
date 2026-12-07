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

public import Papers.arxiv_2112_12406.ThinFilmReduced

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Thin-Film PDE Reduction, Contact-Point Boundary Conditions, and Small/Large-Slip Limits

This module continues the formalization of the two-dimensional thin-film lubrication reduction
from `Papers.arxiv_2112_12406.ThinFilmReduced` under standard Lean axioms.

Building on the vertical capillary pressure law $p(x, y, t) = -\partial_x^2 h(x, t)$, the
Poiseuille--Marangoni velocity profile $u(x, y, t)$, the exact depth flux `thinFilmDepthFlux`,
and the Leibniz conservation identity $\partial_t h = -\partial_x \int_0^h u \, \mathrm{d}y$,
we formalize:

1. Elimination of the free-surface and solid-substrate interfacial velocities $u^s_1, u^s_2$ to
   derive the coupled fourth-order small-slip thin-film PDE system `IsSmallSlipThinFilmPDE` for
   $(h, \zeta_1, \zeta_2)$.
2. Triple-junction mass-balance simplification, the kinematic contact-point speed formula
   $\partial_t \Lambda_i = \frac{1}{\beta}(H_3 - \partial_x \zeta_1 - \frac{a}{2} \partial_x
   \zeta_2)$, and the contact-point boundary conditions `IsSmallSlipJetContactBC` and
   `IsSmallSlipContactBC`.
3. The headline reduction theorem `reducedLubrication_to_smallSlipThinFilm` mapping solutions of
   `IsReducedLubricationFlow` to solutions of `IsSmallSlipThinFilmPDE` and
   `IsSmallSlipContactBC`, deriving the endpoint interfacial velocities and contact-point speed
   relations from $C^4/C^2$ regularity up to the contact points.
4. Small-slip asymptotics ($\beta \to +\infty$) recovering the Marangoni-coupled no-slip thin-film
   flux and classical no-slip thin-film equation when $\partial_x \zeta_1 = 0$.
5. Large-slip time and relaxation rescaling ($t = \beta \tilde{t}$, $\lambda_1 = \beta
   \tilde{\lambda}_1$) in the limit $\beta \to 0^+$, proving convergence of the PDE and
   contact-point residuals to `IsLargeSlipThinFilmPDE` and `IsLargeSlipContactBC`, and recovering
   the classical slip thin-film equation $\partial_t h + \partial_x (h^2 \partial_x^3 h) = 0$
   when $\partial_x \zeta_1 = \partial_x \zeta_2 = 0$.
6. Explicit smooth curved parabolic droplet witnesses on $[-1, 1]$ with positive physical
   parameters establishing joint non-vacuity of `IsReducedLubricationFlow`,
   `IsSmallSlipContactBC`, and `IsLargeSlipContactBC`.

## Main declarations

* `Papers.arxiv_2112_12406.IsSmallSlipThinFilmPDE`,
  `Papers.arxiv_2112_12406.IsSmallSlipJetContactBC`,
  `Papers.arxiv_2112_12406.IsSmallSlipContactBC`: coupled small-slip thin-film PDE and
  contact-point boundary conditions.
* `Papers.arxiv_2112_12406.tripleJunction_jet_mass_balance_iff`,
  `Papers.arxiv_2112_12406.contactPoint_deriv_eq_of_jet`,
  `Papers.arxiv_2112_12406.jet_contact_bc_of_mass_balance_and_speed`,
  `Papers.arxiv_2112_12406.reducedLubrication_to_smallSlipThinFilm`: derivation of the
  coupled thin-film PDE and contact-point boundary conditions from reduced lubrication flow.
* `Papers.arxiv_2112_12406.tendsto_thinFilmDepthFlux_atTop`,
  `Papers.arxiv_2112_12406.tendsto_smallSlipFilmResidual_atTop`,
  `Papers.arxiv_2112_12406.noSlip_classical_thinFilm_of_zero_marangoni`: $\beta \to +\infty$
  no-slip asymptotics.
* `Papers.arxiv_2112_12406.IsLargeSlipThinFilmPDE`,
  `Papers.arxiv_2112_12406.IsLargeSlipContactBC`,
  `Papers.arxiv_2112_12406.timeRescale`,
  `Papers.arxiv_2112_12406.tendsto_smallSlip_to_largeSlip`,
  `Papers.arxiv_2112_12406.isLargeSlipThinFilmPDE_classical_slip`: large-slip thin-film
  equations and $\beta \to 0^+$ residual convergence.
* `Papers.arxiv_2112_12406.exists_nonvacuous_curved_droplet_contactBC`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_reducedLubricationFlow`: joint non-vacuity
  witnesses on a curved parabolic droplet.

## Source correspondence

* Section 3.1.2 (`Revision_new.tex`), equations `(3.15)`--`(3.16)`:
  `IsSmallSlipThinFilmPDE`, `IsSmallSlipJetContactBC`, `IsSmallSlipContactBC`.
* Section 3.1.2 (`Revision_new.tex`), equations `(3.19)`--`(3.20)` and contact-point speed
  formula (lines 1312--1315): `tripleJunction_jet_mass_balance_iff`,
  `tripleJunction_mass_balance_of_h_zero`, `contactPoint_deriv_eq_of_jet`,
  `contactPoint_deriv_eq`, `jet_contact_bc_of_mass_balance_and_speed`,
  `reducedLubrication_to_smallSlipThinFilm`.
* Section 3.1.2, Remark 1: `tendsto_thinFilmDepthFlux_atTop`,
  `tendsto_thinFilmDepthFlux_atTop_zero_marangoni`, `tendsto_smallSlipFilmResidual_atTop`,
  `noSlip_classical_thinFilm_of_zero_marangoni`.
* Section 3.2 and Remark 2: `IsLargeSlipThinFilmPDE`, `IsLargeSlipContactBC`,
  `timeRescale`, `dt1_timeRescale`, `tendsto_smallSlip_to_largeSlip`,
  `isLargeSlipThinFilmPDE_classical_slip`.
-/

public section

namespace Papers.arxiv_2112_12406

/-! ### Small-slip coupled thin-film PDE and contact-point boundary conditions -/

/-- Coupled fourth-order small-slip thin-film interior PDE system for $(h, \zeta_1, \zeta_2)$ at
$(x, t)$: mass conservation with `thinFilmDepthFlux`, free-surface density diffusion/relaxation,
and solid-surface density diffusion/relaxation. -/
def IsSmallSlipThinFilmPDE (h ζ1 ζ2 : ℝ → ℝ → ℝ) (lam1 g a β d1 b1 x t : ℝ) : Prop :=
  dt1 h x t + deriv (fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t)
      (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) x = 0 ∧
    lam1 * deriv (fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
      (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) x =
      ζ1 x t ∧
    (g * lam1 / β) * deriv (fun x' ↦ b1 * dx1 ζ2 x' t +
      (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t

theorem IsSmallSlipThinFilmPDE_def (h ζ1 ζ2 : ℝ → ℝ → ℝ) (lam1 g a β d1 b1 x t : ℝ) :
    IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 b1 x t =
      (dt1 h x t + deriv (fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t)
          (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) x = 0 ∧
        lam1 * deriv (fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
          (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) x =
          ζ1 x t ∧
        (g * lam1 / β) * deriv (fun x' ↦ b1 * dx1 ζ2 x' t +
          (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t) := by rfl

@[simp, grind =]
theorem IsSmallSlipThinFilmPDE_iff (h ζ1 ζ2 : ℝ → ℝ → ℝ) (lam1 g a β d1 b1 x t : ℝ) :
    IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 b1 x t ↔
      dt1 h x t + deriv (fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t)
          (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) x = 0 ∧
        lam1 * deriv (fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
          (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) x =
          ζ1 x t ∧
        (g * lam1 / β) * deriv (fun x' ↦ b1 * dx1 ζ2 x' t +
          (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t := by rfl

/-- Small-slip contact-point boundary conditions at $x = \Lambda_i(t)$, parameterized by the
limiting capillary torque jet $H_3$ representing $\lim_{x \to \Lambda_i(t)} (h \partial_x^3 h)$. -/
def IsSmallSlipJetContactBC (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 H3 x t : ℝ) : Prop :=
  -H3 + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
    ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
    m * ζ1 x t = ζ2 x t ∧
    h x t = 0

theorem IsSmallSlipJetContactBC_def (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 H3 x t : ℝ) :
    IsSmallSlipJetContactBC h ζ1 ζ2 a b m c1 c2 H3 x t =
      (-H3 + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧ h x t = 0) := by rfl

@[simp, grind =]
theorem IsSmallSlipJetContactBC_iff (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 H3 x t : ℝ) :
    IsSmallSlipJetContactBC h ζ1 ζ2 a b m c1 c2 H3 x t ↔
      -H3 + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧ h x t = 0 := by rfl

/-- Small-slip contact-point boundary conditions at $x = \Lambda_i(t)$ in literal pointwise
derivative form (matching $H_3 = h \partial_x^3 h$). -/
def IsSmallSlipContactBC (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 x t : ℝ) : Prop :=
  -h x t * dx3 h x t + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
    ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
    m * ζ1 x t = ζ2 x t ∧
    h x t = 0

theorem IsSmallSlipContactBC_def (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 x t : ℝ) :
    IsSmallSlipContactBC h ζ1 ζ2 a b m c1 c2 x t =
      (-h x t * dx3 h x t + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧ h x t = 0) := by rfl

@[simp, grind =]
theorem IsSmallSlipContactBC_iff (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 x t : ℝ) :
    IsSmallSlipContactBC h ζ1 ζ2 a b m c1 c2 x t ↔
      -h x t * dx3 h x t + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧ h x t = 0 := by rfl

theorem isSmallSlipContactBC_iff_jet (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 x t : ℝ) :
    IsSmallSlipContactBC h ζ1 ζ2 a b m c1 c2 x t ↔
      IsSmallSlipJetContactBC h ζ1 ζ2 a b m c1 c2 (h x t * dx3 h x t) x t := by
  simp [IsSmallSlipContactBC, IsSmallSlipJetContactBC, neg_mul]

/-- Evaluating the Poiseuille--Marangoni velocity at the free surface $y = h$ and eliminating
$u^s_1 = u(x, h, t) - d_1 \partial_x \zeta_1$ expresses the free-surface tangential velocity
$u^s_1$ in terms of $(h, \partial_x^3 h, \partial_x \zeta_1, \partial_x \zeta_2)$. -/
theorem us1_eq_of_poiseuilleMarangoniVel {hval hxxx ζ1x ζ2x a β d1 us1_val : ℝ}
    (hus1 : us1_val - poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β hval = -d1 * ζ1x) :
    us1_val = -((hval + 1 / β + d1) * ζ1x + (a / (2 * β)) * ζ2x -
      (hval / 2 + 1 / β) * hval * hxxx) := by
  rw [poiseuilleMarangoniVel_def] at hus1
  have hpow : (1 / 2 : ℝ) * hxxx * (2 * hval - hval) * hval - ζ1x * hval -
      1 / β * (ζ1x - hval * hxxx + a / 2 * ζ2x) =
      -((hval + 1 / β) * ζ1x + (a / (2 * β)) * ζ2x -
        (hval / 2 + 1 / β) * hval * hxxx) := by ring
  linarith

/-- Evaluating the Poiseuille--Marangoni velocity at the substrate $y = 0$ and eliminating
$u^s_2 = \frac{1}{2} u(x, 0, t) - d_2 \partial_x \zeta_2$ expresses the solid-interface
tangential velocity $u^s_2$ in terms of $(h, \partial_x^3 h, \partial_x \zeta_1,
\partial_x \zeta_2)$ and $b_1 = a / 4 + \beta d_2$. -/
theorem us2_eq_of_poiseuilleMarangoniVel {hval hxxx ζ1x ζ2x a β d2 us2_val : ℝ}
    (hβ : β ≠ 0)
    (hus2 : us2_val = (1 / 2) * poiseuilleMarangoniVel hval hxxx ζ1x ζ2x a β 0 - d2 * ζ2x) :
    us2_val = -(1 / β) * (thinFilmB1 a β d2 * ζ2x + (1 / 2) * (ζ1x - hval * hxxx)) := by
  rw [hus2, poiseuilleMarangoniVel_def, thinFilmB1_def]; field_simp [hβ]; ring

/-- Interior equivalence between `us1` relaxation and the second PDE of `IsSmallSlipThinFilmPDE`
once `us1` is expressed via `poiseuilleMarangoniVel` at $y = h$. -/
theorem pde2_of_freeSurface_relaxation {h us1 ζ1 ζ2 : ℝ → ℝ → ℝ}
    {lam1 d1 a β : ℝ} {x t : ℝ} (hlam1 : lam1 ≠ 0)
    (hrel : dx1 us1 x t = -(1 / lam1) * ζ1 x t)
    (hus1_eq : ∀ᶠ x' in nhds x,
      us1 x' t - poiseuilleMarangoniVel (h x' t) (dx3 h x' t)
        (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β (h x' t) = -d1 * dx1 ζ1 x' t) :
    lam1 * deriv (fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
      (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) x =
      ζ1 x t := by
  have hus1_ev : (fun x' ↦ us1 x' t) =ᶠ[nhds x] fun x' ↦
      -((h x' t + 1 / β + d1) * dx1 ζ1 x' t + (a / (2 * β)) * dx1 ζ2 x' t -
        (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) := by
    filter_upwards [hus1_eq] with x' hx'; exact us1_eq_of_poiseuilleMarangoniVel hx'
  have hdx : dx1 us1 x t = -deriv (fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
      (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) x := by
    rw [dx1_def, hus1_ev.deriv_eq]
    change deriv (-(fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
      (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t)) x = _
    rw [deriv.neg]
  have h1 : deriv (fun x' ↦ (h x' t + 1 / β + d1) * dx1 ζ1 x' t +
      (a / (2 * β)) * dx1 ζ2 x' t - (h x' t / 2 + 1 / β) * h x' t * dx3 h x' t) x =
      (1 / lam1) * ζ1 x t := by linarith
  rw [h1]; field_simp [hlam1]

/-- Interior equivalence between `us2` relaxation and the third PDE of `IsSmallSlipThinFilmPDE`
once `us2` is expressed via `poiseuilleMarangoniVel` at $y = 0$. -/
theorem pde3_of_solidSurface_relaxation {h us2 ζ1 ζ2 : ℝ → ℝ → ℝ}
    {lam1 lam2 g a β d2 : ℝ} {x t : ℝ} (hlam1 : lam1 ≠ 0) (hg : g ≠ 0) (hβ : β ≠ 0)
    (hrel : dx1 us2 x t = -(1 / lam2) * ζ2 x t) (hlam2 : lam2 = g * lam1)
    (hus2_eq : ∀ᶠ x' in nhds x,
      us2 x' t = (1 / 2) * poiseuilleMarangoniVel (h x' t) (dx3 h x' t)
        (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β 0 - d2 * dx1 ζ2 x' t) :
    (g * lam1 / β) * deriv (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' t +
      (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t := by
  have hus2_ev : (fun x' ↦ us2 x' t) =ᶠ[nhds x] fun x' ↦
      -(1 / β) * (thinFilmB1 a β d2 * dx1 ζ2 x' t +
        (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) := by
    filter_upwards [hus2_eq] with x' hx'; exact us2_eq_of_poiseuilleMarangoniVel hβ hx'
  have hdx : dx1 us2 x t = -(1 / β) * deriv (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' t +
      (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x := by
    rw [dx1_def, hus2_ev.deriv_eq]
    have hmul : (fun x' ↦ -(1 / β) * (thinFilmB1 a β d2 * dx1 ζ2 x' t +
        (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t))) =
        fun x' ↦ -(1 / β) * ((fun s ↦ thinFilmB1 a β d2 * dx1 ζ2 s t +
          (1 / 2) * (dx1 ζ1 s t - h s t * dx3 h s t)) x') := rfl
    rw [hmul, deriv_const_mul_field]
  rw [hlam2] at hrel
  have h1 : deriv (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' t +
      (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = (β / (g * lam1)) * ζ2 x t := by
    have heq : -(1 / β) * deriv (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' t +
        (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = -(1 / (g * lam1)) * ζ2 x t := by
      linarith
    have hmul2 : deriv (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' t +
        (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x =
        -β * (-(1 / β) * deriv (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' t +
          (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x) := by
      have h1 : -β * -(1 / β) = 1 := by field_simp [hβ]
      rw [← mul_assoc, h1, one_mul]
    rw [hmul2, heq]
    field_simp [hβ, hg, hlam1]
  rw [h1]; field_simp [hβ, hg, hlam1]

/-- Jet-form triple-junction mass-balance equation at a contact point $x = \Lambda_i(t)$,
expressing $\varrho^s_{1e} (u^s_1 - \partial_t \Lambda_i) +
\varrho^s_{2e} (u^s_2 - \partial_t \Lambda_i) = 0$ in terms of the limiting capillary jet $H_3$,
the interfacial density slopes $\zeta_{1x}, \zeta_{2x}$, and the density ratio
$q = \varrho^s_{1e} / \varrho^s_{2e}$. -/
theorem tripleJunction_jet_mass_balance_iff
    {H3 ζ1x ζ2x ρ1e ρ2e a β d1 d2 lam_dot q : ℝ}
    (hρ2e : ρ2e ≠ 0) (hβ : β ≠ 0) (hq : q = ρ1e / ρ2e) :
    ρ1e * (-((0 + 1 / β + d1) * ζ1x + (a / (2 * β)) * ζ2x - (1 / β) * H3) - lam_dot) +
        ρ2e * (-(1 / β) * ((a / 4 + β * d2) * ζ2x + (1 / 2) * (ζ1x - H3)) - lam_dot) = 0 ↔
      -(1 + q) * β * lam_dot + q * (H3 - (1 + β * d1) * ζ1x - (a / 2) * ζ2x) =
        (1 / 2) * (ζ1x - H3) + (a / 4 + β * d2) * ζ2x := by
  rw [hq]
  have hid : ρ1e * (-((0 + 1 / β + d1) * ζ1x + (a / (2 * β)) * ζ2x - (1 / β) * H3) - lam_dot) +
      ρ2e * (-(1 / β) * ((a / 4 + β * d2) * ζ2x + (1 / 2) * (ζ1x - H3)) - lam_dot) =
      (ρ2e / β) * (-(1 + ρ1e / ρ2e) * β * lam_dot +
        (ρ1e / ρ2e) * (H3 - (1 + β * d1) * ζ1x - (a / 2) * ζ2x) -
        ((1 / 2) * (ζ1x - H3) + (a / 4 + β * d2) * ζ2x)) := by
    field_simp [hρ2e, hβ]; ring
  rw [hid, mul_eq_zero, or_iff_right (div_ne_zero hρ2e hβ), sub_eq_zero]

/-- Pointwise evaluation of the triple-junction mass balance equation at $x = \Lambda(t)$ when
$h(\Lambda(t), t) = 0$, expressing the velocity-substituted mass balance in terms of
$h \partial_x^3 h$ and $q = \varrho^s_{1e} / \varrho^s_{2e}$. -/
theorem tripleJunction_mass_balance_of_h_zero
    {h us1 us2 ζ1 ζ2 : ℝ → ℝ → ℝ} {ρ1e ρ2e a b m β d1 d2 q : ℝ}
    {Λ : ℝ → ℝ} {t : ℝ} (hρ2e : ρ2e ≠ 0) (hβ : β ≠ 0) (hq : q = ρ1e / ρ2e)
    (hh0 : h (Λ t) t = 0) (htj : IsReducedTripleJunctionBC h us1 us2 ζ1 ζ2 ρ1e ρ2e a b m Λ t)
    (hus1 : us1 (Λ t) t - poiseuilleMarangoniVel (h (Λ t) t) (dx3 h (Λ t) t)
      (dx1 ζ1 (Λ t) t) (dx1 ζ2 (Λ t) t) a β (h (Λ t) t) = -d1 * dx1 ζ1 (Λ t) t)
    (hus2 : us2 (Λ t) t = (1 / 2) * poiseuilleMarangoniVel (h (Λ t) t) (dx3 h (Λ t) t)
      (dx1 ζ1 (Λ t) t) (dx1 ζ2 (Λ t) t) a β 0 - d2 * dx1 ζ2 (Λ t) t) :
    -(1 + q) * β * deriv Λ t +
        q * (h (Λ t) t * dx3 h (Λ t) t - (1 + β * d1) * dx1 ζ1 (Λ t) t -
          (a / 2) * dx1 ζ2 (Λ t) t) =
      (1 / 2) * (dx1 ζ1 (Λ t) t - h (Λ t) t * dx3 h (Λ t) t) +
        (a / 4 + β * d2) * dx1 ζ2 (Λ t) t := by
  have hus1' := us1_eq_of_poiseuilleMarangoniVel hus1
  have hus2' := us2_eq_of_poiseuilleMarangoniVel hβ hus2
  rw [hh0] at hus1' hus2'
  rw [thinFilmB1_def] at hus2'
  simp only [hh0, zero_mul, zero_div, zero_add] at hus1' hus2' ⊢
  rw [← tripleJunction_jet_mass_balance_iff (H3 := 0) (ζ1x := dx1 ζ1 (Λ t) t)
    (ζ2x := dx1 ζ2 (Λ t) t) (ρ1e := ρ1e) (ρ2e := ρ2e) (a := a) (β := β)
    (d1 := d1) (d2 := d2) (lam_dot := deriv Λ t) (q := q) hρ2e hβ hq]
  rw [IsReducedTripleJunctionBC_def] at htj
  rcases htj with ⟨hmass, -, -⟩
  rw [hus1', hus2'] at hmass
  convert hmass using 2; ring

/-- Contact-point speed formula
$\partial_t \Lambda_i = \frac{1}{\beta} (H_3 - \partial_x \zeta_1 - \frac{a}{2} \partial_x \zeta_2)$
derived from differentiating $h(\Lambda_i(t), t) = 0$ along the moving contact line when the
asymptotic flux limit yields $\partial_t h / \partial_x h$ equal to the slip velocity ratio at
the contact point ($\partial_x h(\Lambda_i(t), t) \neq 0$). -/
theorem contactPoint_deriv_eq_of_jet {h : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ} {H3 ζ1x ζ2x a β t : ℝ}
    (hh_zero : ∀ᶠ t' in nhds t, h (Λ t') t' = 0)
    (hdiff : HasFDerivAt (Function.uncurry h)
      (dx1 h (Λ t) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dt1 h (Λ t) t • ContinuousLinearMap.snd ℝ ℝ ℝ) (Λ t, t))
    (hΛ : DifferentiableAt ℝ Λ t) (hslope : dx1 h (Λ t) t ≠ 0)
    (hdt : dt1 h (Λ t) t = -((1 / β) * (H3 - ζ1x - (a / 2) * ζ2x) * dx1 h (Λ t) t)) :
    deriv Λ t = (1 / β) * (H3 - ζ1x - (a / 2) * ζ2x) := by
  have hcomp : HasDerivAt (fun t' ↦ h (Λ t') t')
      (dx1 h (Λ t) t * deriv Λ t + dt1 h (Λ t) t * 1) t := by
    have hprod : HasDerivAt (fun t' ↦ (Λ t', t')) (deriv Λ t, 1) t :=
      hΛ.hasDerivAt.prodMk (hasDerivAt_id t)
    have hc : HasDerivAt (Function.uncurry h ∘ fun t' ↦ (Λ t', t'))
        ((dx1 h (Λ t) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
          dt1 h (Λ t) t • ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv Λ t, 1)) t :=
      HasFDerivAt.comp_hasDerivAt t hdiff hprod
    simpa [Function.comp_def, smul_eq_mul] using hc
  have hzero : deriv (fun t' ↦ h (Λ t') t') t = 0 := by
    have hev : (fun t' ↦ h (Λ t') t') =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := hh_zero
    rw [hev.deriv_eq, deriv_const]
  have hchain : dx1 h (Λ t) t * deriv Λ t + dt1 h (Λ t) t = 0 := by
    have := hcomp.deriv; linarith
  exact mul_left_cancel₀ hslope (by linarith)

/-- Smooth-profile specialization of `contactPoint_deriv_eq_of_jet` where $h(\Lambda(t), t) = 0$
and $H_3 = h(\Lambda(t), t) \partial_x^3 h(\Lambda(t), t) = 0$. -/
theorem contactPoint_deriv_eq {h : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ} {ζ1x ζ2x a β t : ℝ}
    (hh_zero : ∀ᶠ t' in nhds t, h (Λ t') t' = 0)
    (hdiff : HasFDerivAt (Function.uncurry h)
      (dx1 h (Λ t) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dt1 h (Λ t) t • ContinuousLinearMap.snd ℝ ℝ ℝ) (Λ t, t))
    (hΛ : DifferentiableAt ℝ Λ t) (hslope : dx1 h (Λ t) t ≠ 0)
    (hdt : dt1 h (Λ t) t =
      -((1 / β) * (h (Λ t) t * dx3 h (Λ t) t - ζ1x - (a / 2) * ζ2x) * dx1 h (Λ t) t)) :
    deriv Λ t = (1 / β) * (h (Λ t) t * dx3 h (Λ t) t - ζ1x - (a / 2) * ζ2x) :=
  contactPoint_deriv_eq_of_jet hh_zero hdiff hΛ hslope hdt

/-- Simplifying the triple-junction mass balance with the contact-point speed formula
$\partial_t \Lambda_i = \frac{1}{\beta} (H_3 - \partial_x \zeta_1 - \frac{a}{2} \partial_x \zeta_2)$
yields the first contact-point boundary condition $-H_3 + c_1 \partial_x \zeta_1 +
c_2 \partial_x \zeta_2 = 0$. -/
theorem jet_contact_bc_of_mass_balance_and_speed {H3 ζ1x ζ2x a β d1 d2 q lam_dot : ℝ}
    (hmass : -(1 + q) * β * lam_dot + q * (H3 - (1 + β * d1) * ζ1x - (a / 2) * ζ2x) =
      (1 / 2) * (ζ1x - H3) + (a / 4 + β * d2) * ζ2x)
    (hspeed : lam_dot = (1 / β) * (H3 - ζ1x - (a / 2) * ζ2x)) (hβ : β ≠ 0) :
    -H3 + thinFilmC1 β d1 q * ζ1x + thinFilmC2 a β d2 * ζ2x = 0 := by
  rw [hspeed] at hmass
  have hsimp : -(1 + q) * β * ((1 / β) * (H3 - ζ1x - (a / 2) * ζ2x)) =
      -(1 + q) * (H3 - ζ1x - (a / 2) * ζ2x) := by field_simp [hβ]
  rw [hsimp] at hmass
  rw [thinFilmC1_def, thinFilmC2_def]; linarith

private lemma contDiffAt_deriv_succ_tf {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ n (deriv f) x := by
  have heq : deriv f = fun ξ ↦ fderiv ℝ f ξ (1 : ℝ) := by funext ξ; rfl
  rw [heq]
  exact (hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

private lemma eq_of_continuousOn_Ioo_tf {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (heq : ∀ x ∈ Set.Ioo a b, f x = g x) : ∀ x ∈ Set.Icc a b, f x = g x := by
  intro x hx
  have hcl : x ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
  have : Filter.NeBot (nhdsWithin x (Set.Ioo a b)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have ht1 : Filter.Tendsto f (nhdsWithin x (Set.Ioo a b)) (nhds (f x)) :=
    (hf x hx).tendsto.mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)
  have ht2 : Filter.Tendsto g (nhdsWithin x (Set.Ioo a b)) (nhds (g x)) :=
    (hg x hx).tendsto.mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)
  exact tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall heq)) ht2

private lemma hasFDerivAt_uncurry_of_differentiableAt_tf {h : ℝ → ℝ → ℝ} {x t : ℝ}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x, t)) :
    HasFDerivAt (Function.uncurry h)
      (dx1 h x t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dt1 h x t • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
  let L := fderiv ℝ (Function.uncurry h) (x, t)
  have hL : HasFDerivAt (Function.uncurry h) L (x, t) := hh.hasFDerivAt
  have hx : dx1 h x t = L (1, 0) := by
    have hc : HasDerivAt (fun x' : ℝ ↦ (x', t)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    rw [dx1_def]
    exact (hL.comp_hasDerivAt x hc).deriv
  have ht : dt1 h x t = L (0, 1) := by
    have hc : HasDerivAt (fun t' : ℝ ↦ (x, t')) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    rw [dt1_def]
    exact (hL.comp_hasDerivAt t hc).deriv
  have hL_eq : L = dx1 h x t • ContinuousLinearMap.fst ℝ ℝ ℝ +
      dt1 h x t • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [L.map_add, L.map_smul, L.map_smul, ← hx, ← ht]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change p.1 * dx1 h x t + p.2 * dt1 h x t = dx1 h x t * p.1 + dt1 h x t * p.2
    ring
  rwa [← hL_eq]

/-- Headline reduction theorem: any sufficiently smooth solution of the reduced 2D lubrication
equations `IsReducedLubricationFlow` on $(\Lambda_1(t), \Lambda_2(t))$ satisfies:
1. vertical pressure constancy $p(x, y, t) = -\partial_x^2 h(x, t)$ and horizontal velocity
   $u(x, y, t) = \mathrm{poiseuilleMarangoniVel}(\dots, y)$ across $y \in [0, h(x, t)]$,
2. the coupled small-slip thin-film interior PDE system `IsSmallSlipThinFilmPDE` on
   $(\Lambda_1(t), \Lambda_2(t))$, and
3. the small-slip contact-point boundary conditions `IsSmallSlipContactBC` at both
   $\Lambda_1(t)$ and $\Lambda_2(t)$, deriving the endpoint interfacial velocities and kinematic
   contact-point speeds by continuity from the interior PDE and $h(\Lambda_i(t'), t') = 0$. -/
theorem reducedLubrication_to_smallSlipThinFilm
    {h : ℝ → ℝ → ℝ} {u v p : ℝ → ℝ → ℝ → ℝ} {us1 vs1 us2 vs2 ζ1 ζ2 : ℝ → ℝ → ℝ}
    {Λ1 Λ2 : ℝ → ℝ} {lam1 lam2 g d1 d2 a b m β ρ1e ρ2e q t : ℝ}
    (hβ : β ≠ 0) (hlam1 : lam1 ≠ 0) (hg : g ≠ 0) (hρ2e : ρ2e ≠ 0)
    (hlam2 : lam2 = g * lam1) (hq : q = ρ1e / ρ2e)
    (hflow : IsReducedLubricationFlow h u v p us1 vs1 us2 vs2 ζ1 ζ2 Λ1 Λ2
      lam1 lam2 d1 d2 a b m β ρ1e ρ2e t)
    (hΛ_lt : Λ1 t < Λ2 t)
    (hh_pos : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), 0 < h x t)
    (hh_c4 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 4 (fun x' ↦ h x' t) x)
    (hζ1_c2 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 2 (fun x' ↦ ζ1 x' t) x)
    (hζ2_c2 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 2 (fun x' ↦ ζ2 x' t) x)
    (hus1_cont : ContinuousOn (fun x' ↦ us1 x' t) (Set.Icc (Λ1 t) (Λ2 t)))
    (hus2_cont : ContinuousOn (fun x' ↦ us2 x' t) (Set.Icc (Λ1 t) (Λ2 t)))
    (hdt_cont : ContinuousOn (fun x' ↦ dt1 h x' t) (Set.Icc (Λ1 t) (Λ2 t)))
    (hp_diff : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Icc 0 (h x t),
      DifferentiableAt ℝ (fun y' ↦ p x y' t) y)
    (hu_c1 : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Icc 0 (h x t),
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y))
    (hu_y2 : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Icc 0 (h x t),
      HasDerivAt (fun y' ↦ by1 u x y' t) (by2 u x y t) y)
    (hv_cont : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
      ContinuousOn (fun y ↦ v x y t) (Set.Icc 0 (h x t)))
    (hv_diff : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Ioo 0 (h x t),
      DifferentiableAt ℝ (fun y' ↦ v x y' t) y)
    (hhΛ1_zero : ∀ᶠ t' in nhds t, h (Λ1 t') t' = 0)
    (hhΛ2_zero : ∀ᶠ t' in nhds t, h (Λ2 t') t' = 0)
    (hh_st1 : DifferentiableAt ℝ (Function.uncurry h) (Λ1 t, t))
    (hh_st2 : DifferentiableAt ℝ (Function.uncurry h) (Λ2 t, t))
    (hΛ1_diff : DifferentiableAt ℝ Λ1 t) (hΛ2_diff : DifferentiableAt ℝ Λ2 t)
    (hslope1 : dx1 h (Λ1 t) t ≠ 0) (hslope2 : dx1 h (Λ2 t) t ≠ 0) :
    (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Icc 0 (h x t),
      p x y t = -dx2 h x t ∧
      u x y t = poiseuilleMarangoniVel (h x t) (dx3 h x t) (dx1 ζ1 x t) (dx1 ζ2 x t) a β y) ∧
    (∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
      IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 (thinFilmB1 a β d2) x t) ∧
    IsSmallSlipContactBC h ζ1 ζ2 a b m (thinFilmC1 β d1 q) (thinFilmC2 a β d2) (Λ1 t) t ∧
    IsSmallSlipContactBC h ζ1 ζ2 a b m (thinFilmC1 β d1 q) (thinFilmC2 a β d2) (Λ2 t) t := by
  have hh_cont : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ContinuousAt (fun x' ↦ h x' t) x := fun x hx ↦
    (hh_c4 x (Set.Ioo_subset_Icc_self hx)).continuousAt
  have hh_diff : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), DifferentiableAt ℝ (fun x' ↦ h x' t) x := fun x hx ↦
    (hh_c4 x (Set.Ioo_subset_Icc_self hx)).differentiableAt (by norm_num)
  rw [IsReducedLubricationFlow_def] at hflow
  rcases hflow with ⟨hbulk, hfree, hsolid, htj1, htj2, hh1, hh2⟩
  have hp_const : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Icc 0 (h x t),
      p x y t = -dx2 h x t := by
    intro x hx y hy
    have hhle : 0 ≤ h x t := le_of_lt (hh_pos x hx)
    have hfx := hfree x hx
    rw [IsReducedFreeSurfaceBC_def] at hfx
    refine pressure_eq_neg_dx2_of_uIoo (fun y' hy' ↦
      (hp_diff x hx y' (by rwa [Set.uIcc_of_le hhle] at hy')).continuousAt.continuousWithinAt)
      (fun y' hy' ↦ by
        rw [min_eq_left hhle, max_eq_right hhle] at hy'
        exact hp_diff x hx y' (Set.Ioo_subset_Icc_self hy'))
      (fun y' hy' ↦ by
        rw [min_eq_left hhle, max_eq_right hhle] at hy'
        have hb := hbulk x hx y' hy'
        rw [IsReducedBulkLubrication_def] at hb
        exact hb.2.2) hfx.2.2.2.1 y (by rwa [Set.uIcc_of_le hhle])
  have hu_eq : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), ∀ y ∈ Set.Icc 0 (h x t),
      u x y t = poiseuilleMarangoniVel (h x t) (dx3 h x t) (dx1 ζ1 x t) (dx1 ζ2 x t) a β y := by
    intro x hx y hy
    have hhle : 0 ≤ h x t := le_of_lt (hh_pos x hx)
    have hU : ∀ y' ∈ Set.Icc 0 (h x t), HasDerivAt (fun s ↦ u x s t) (by1 u x y' t) y' := by
      intro y' hy'
      have hcd := hu_c1 x hx y' hy'
      have hd : DifferentiableAt ℝ (fun s ↦ u x s t) y' :=
        (hcd.differentiableAt one_ne_zero).comp y'
          ((differentiableAt_const x).prodMk differentiableAt_id)
      rw [by1_def]
      exact hd.hasDerivAt
    have hU'_open : ∀ y' ∈ Set.Ioo 0 (h x t), HasDerivAt (fun s ↦ by1 u x s t) (-dx3 h x t) y' := by
      intro y' hy'
      have h2 := hu_y2 x hx y' (Set.Ioo_subset_Icc_self hy')
      have hb := hbulk x hx y' hy'
      rw [IsReducedBulkLubrication_def] at hb
      rwa [hb.2.1, bx1_pressure_eq_neg_dx3 hx hy' (hh_cont x hx) hp_const] at h2
    have hU'_cont : ContinuousOn (fun y' ↦ by1 u x y' t) (Set.Icc 0 (h x t)) := by
      intro y' hy'
      have hcomp : ContinuousAt
          (fun y'' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y'') (0, 1)) y' :=
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.continuousAt.comp
          ((hu_c1 x hx y' hy').continuousAt_fderiv one_ne_zero)).comp
            (continuous_const.prodMk continuous_id).continuousAt
      have hproj_nhd := (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
        ((hu_c1 x hx y' hy').eventually (by simp))
      have heq : (fun y'' ↦ by1 u x y'' t) =ᶠ[nhds y']
          fun y'' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y'') (0, 1) := by
        filter_upwards [hproj_nhd] with y'' hy''
        have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y'') :=
          hy''.differentiableAt one_ne_zero
        have hderiv : HasDerivAt (fun s ↦ u x s t)
            (fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y'') (0, 1)) y'' := by
          simpa [Function.comp_def] using
            hd.hasFDerivAt.comp_hasDerivAt y'' ((hasDerivAt_const y'' x).prodMk (hasDerivAt_id y''))
        rw [by1_def]
        exact hderiv.deriv
      exact (hcomp.congr heq.symm).continuousWithinAt
    have hfx := hfree x hx
    have hsx := hsolid x hx
    rw [IsReducedFreeSurfaceBC_def] at hfx
    rw [IsReducedSolidSurfaceBC_def] at hsx
    have hbot' : by1 u x 0 t = (a / 2) * dx1 ζ2 x t + β * u x 0 t := by
      linarith [hsx.2.2.1]
    exact eq_poiseuilleMarangoniVel_of_hasDerivAt_Ioo hβ hhle
      (fun y' hy' ↦ (hU y' hy').continuousAt.continuousWithinAt) hU'_cont
      (fun y' hy' ↦ hU y' (Set.Ioo_subset_Icc_self hy')) hU'_open
      hfx.2.2.2.2.1 hbot' y hy
  have hpde : ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t),
      IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 (thinFilmB1 a β d2) x t := by
    intro x hx
    have hhle : 0 ≤ h x t := le_of_lt (hh_pos x hx)
    have hIoo : Set.Ioo (Λ1 t) (Λ2 t) ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
    have hfx := hfree x hx
    have hsx := hsolid x hx
    rw [IsReducedFreeSurfaceBC_def] at hfx
    rw [IsReducedSolidSurfaceBC_def] at hsx
    have hpde1 : dt1 h x t + deriv (fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t)
        (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) x = 0 := by
      have hcons := depthIntegrated_conservation hhle
        (fun y hy ↦ hu_c1 x hx y (by rwa [Set.uIcc_of_le hhle] at hy))
        (hv_cont x hx) (hv_diff x hx)
        (fun y hy ↦ by
          have hb := hbulk x hx y hy; rw [IsReducedBulkLubrication_def] at hb; exact hb.1)
        (v_zero_eq_zero_of_isReducedSolidSurfaceBC (hsolid x hx)) (hh_diff x hx) (hfree x hx)
      have hev_int : (fun x' ↦ ∫ y in (0 : ℝ)..h x' t, u x' y t) =ᶠ[nhds x]
          fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β := by
        filter_upwards [hIoo] with x' hx'
        rw [← integral_poiseuilleMarangoniVel (h x' t) (dx3 h x' t) (dx1 ζ1 x' t)
          (dx1 ζ2 x' t) a β]
        exact intervalIntegral.integral_congr fun y hy ↦
          hu_eq x' hx' y (by rwa [Set.uIcc_of_le (le_of_lt (hh_pos x' hx'))] at hy)
      rw [hev_int.deriv_eq] at hcons; linarith
    have hpde2 := pde2_of_freeSurface_relaxation hlam1 hfx.2.1 (by
      filter_upwards [hIoo] with x' hx'
      have hfx' := hfree x' hx'
      rw [IsReducedFreeSurfaceBC_def] at hfx'
      have hus1_x' := hfx'.2.2.2.2.2
      rwa [hu_eq x' hx' (h x' t) ⟨le_of_lt (hh_pos x' hx'), le_rfl⟩] at hus1_x')
    have hpde3 := pde3_of_solidSurface_relaxation hlam1 hg hβ hsx.1 hlam2 (by
      filter_upwards [hIoo] with x' hx'
      have hsx' := hsolid x' hx'
      rw [IsReducedSolidSurfaceBC_def] at hsx'
      have hus2_x' := hsx'.2.2.2.2
      rwa [hu_eq x' hx' 0 ⟨le_rfl, le_of_lt (hh_pos x' hx')⟩] at hus2_x')
    exact ⟨hpde1, hpde2, hpde3⟩
  have h_c1 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 1 (fun x' ↦ h x' t) x := fun x hx ↦
    (hh_c4 x hx).of_le (by norm_num)
  have hdx3_c1 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 1 (fun x' ↦ dx3 h x' t) x := by
    intro x hx
    have heq : (fun x' ↦ dx3 h x' t) = deriv (deriv (deriv fun x' ↦ h x' t)) :=
      funext fun x' ↦ dx3_def h x' t
    rw [heq]
    have h1 := contDiffAt_deriv_succ_tf (n := 3) (hh_c4 x hx)
    have h2 := contDiffAt_deriv_succ_tf (n := 2) h1
    exact contDiffAt_deriv_succ_tf (n := 1) h2
  have hζ1x_c1 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 1 (fun x' ↦ dx1 ζ1 x' t) x := by
    intro x hx
    have heq : (fun x' ↦ dx1 ζ1 x' t) = deriv fun x' ↦ ζ1 x' t :=
      funext fun x' ↦ dx1_def ζ1 x' t
    rw [heq]
    exact contDiffAt_deriv_succ_tf (n := 1) (hζ1_c2 x hx)
  have hζ2x_c1 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 1 (fun x' ↦ dx1 ζ2 x' t) x := by
    intro x hx
    have heq : (fun x' ↦ dx1 ζ2 x' t) = deriv fun x' ↦ ζ2 x' t :=
      funext fun x' ↦ dx1_def ζ2 x' t
    rw [heq]
    exact contDiffAt_deriv_succ_tf (n := 1) (hζ2_c2 x hx)
  let G : ℝ → ℝ := fun x' ↦ (h x' t / 3 + 1 / β) * h x' t * dx3 h x' t -
    (1 / 2) * dx1 ζ1 x' t * h x' t - (1 / β) * (dx1 ζ1 x' t + (a / 2) * dx1 ζ2 x' t)
  have hG_c1 : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), ContDiffAt ℝ 1 G x := by
    intro x hx
    have hc_h := h_c1 x hx; have hc_h3 := hdx3_c1 x hx
    have hc_z1 := hζ1x_c1 x hx; have hc_z2 := hζ2x_c1 x hx
    exact (((((hc_h.div_const 3).add contDiffAt_const).mul hc_h).mul hc_h3).sub
      ((contDiffAt_const.mul hc_z1).mul hc_h)).sub
      (contDiffAt_const.mul (hc_z1.add (contDiffAt_const.mul hc_z2)))
  let F : ℝ → ℝ := fun x' ↦
    thinFilmDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β
  have hF_eq : F = fun x' ↦ h x' t * G x' := by
    ext x'; dsimp only [F, G]; rw [thinFilmDepthFlux_def]; ring
  have hderivF_cont : ContinuousOn (deriv F) (Set.Icc (Λ1 t) (Λ2 t)) := fun x hx ↦ by
    have hF_c1 : ContDiffAt ℝ 1 F x := by
      rw [hF_eq]; exact (h_c1 x hx).mul (hG_c1 x hx)
    exact (contDiffAt_deriv_succ_tf (n := 0) hF_c1).continuousAt.continuousWithinAt
  have hdt_Icc : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t), dt1 h x t = -deriv F x :=
    eq_of_continuousOn_Ioo_tf hΛ_lt hdt_cont hderivF_cont.neg fun x hx ↦ by
      linarith [(hpde x hx).1]
  have hspeed_at : ∀ (Λ : ℝ → ℝ), Λ t ∈ Set.Icc (Λ1 t) (Λ2 t) → h (Λ t) t = 0 →
      (∀ᶠ t' in nhds t, h (Λ t') t' = 0) →
      DifferentiableAt ℝ (Function.uncurry h) (Λ t, t) →
      DifferentiableAt ℝ Λ t → dx1 h (Λ t) t ≠ 0 →
      deriv Λ t = (1 / β) *
        (h (Λ t) t * dx3 h (Λ t) t - dx1 ζ1 (Λ t) t - (a / 2) * dx1 ζ2 (Λ t) t) := by
    intro Λ hΛ_mem hhΛ_zero hhΛ_ev hh_st hΛ_diff hslope
    have hd_h : DifferentiableAt ℝ (fun x' ↦ h x' t) (Λ t) :=
      (h_c1 (Λ t) hΛ_mem).differentiableAt one_ne_zero
    have hd_G : DifferentiableAt ℝ G (Λ t) := (hG_c1 (Λ t) hΛ_mem).differentiableAt one_ne_zero
    have hderivF : deriv F (Λ t) = dx1 h (Λ t) t * G (Λ t) + h (Λ t) t * deriv G (Λ t) := by
      rw [hF_eq, deriv_fun_mul hd_h hd_G, dx1_def]
    have hdt_eq : dt1 h (Λ t) t = -((1 / β) *
        (h (Λ t) t * dx3 h (Λ t) t - dx1 ζ1 (Λ t) t - (a / 2) * dx1 ζ2 (Λ t) t) *
        dx1 h (Λ t) t) := by
      rw [hdt_Icc (Λ t) hΛ_mem, hderivF, hhΛ_zero]
      dsimp only [G]; rw [hhΛ_zero]; ring
    exact contactPoint_deriv_eq hhΛ_ev (hasFDerivAt_uncurry_of_differentiableAt_tf hh_st)
      hΛ_diff hslope hdt_eq
  have hspeed1 :=
    hspeed_at Λ1 (Set.left_mem_Icc.mpr hΛ_lt.le) hh1 hhΛ1_zero hh_st1 hΛ1_diff hslope1
  have hspeed2 :=
    hspeed_at Λ2 (Set.right_mem_Icc.mpr hΛ_lt.le) hh2 hhΛ2_zero hh_st2 hΛ2_diff hslope2
  have hus1_Icc : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t),
      us1 x t = poiseuilleMarangoniVel (h x t) (dx3 h x t) (dx1 ζ1 x t) (dx1 ζ2 x t) a β (h x t) -
        d1 * dx1 ζ1 x t := by
    refine eq_of_continuousOn_Ioo_tf hΛ_lt hus1_cont ?_ fun x hx ↦ ?_
    · intro x hx
      have hc_h := (h_c1 x hx).continuousAt; have hc_h3 := (hdx3_c1 x hx).continuousAt
      have hc_z1 := (hζ1x_c1 x hx).continuousAt; have hc_z2 := (hζ2x_c1 x hx).continuousAt
      simp only [poiseuilleMarangoniVel_def]
      exact (((((((continuousAt_const.mul hc_h3).mul ((continuousAt_const.mul hc_h).sub hc_h)).mul
        hc_h).sub (hc_z1.mul hc_h)).sub (continuousAt_const.mul
        ((hc_z1.sub (hc_h.mul hc_h3)).add (continuousAt_const.mul hc_z2))))).sub
        (continuousAt_const.mul hc_z1)).continuousWithinAt
    · have hfx := hfree x hx; rw [IsReducedFreeSurfaceBC_def] at hfx
      rw [← hu_eq x hx (h x t) ⟨le_of_lt (hh_pos x hx), le_rfl⟩]; linarith [hfx.2.2.2.2.2]
  have hus2_Icc : ∀ x ∈ Set.Icc (Λ1 t) (Λ2 t),
      us2 x t = (1 / 2) *
        poiseuilleMarangoniVel (h x t) (dx3 h x t) (dx1 ζ1 x t) (dx1 ζ2 x t) a β 0 -
        d2 * dx1 ζ2 x t := by
    refine eq_of_continuousOn_Ioo_tf hΛ_lt hus2_cont ?_ fun x hx ↦ ?_
    · intro x hx
      have hc_h := (h_c1 x hx).continuousAt; have hc_h3 := (hdx3_c1 x hx).continuousAt
      have hc_z1 := (hζ1x_c1 x hx).continuousAt; have hc_z2 := (hζ2x_c1 x hx).continuousAt
      simp only [poiseuilleMarangoniVel_def]
      exact ((continuousAt_const.mul ((((continuousAt_const.mul hc_h3).mul
        ((continuousAt_const.mul hc_h).sub continuousAt_const)).mul continuousAt_const).sub
        (hc_z1.mul continuousAt_const) |>.sub (continuousAt_const.mul
        ((hc_z1.sub (hc_h.mul hc_h3)).add (continuousAt_const.mul hc_z2))))).sub
        (continuousAt_const.mul hc_z2)).continuousWithinAt
    · have hsx := hsolid x hx; rw [IsReducedSolidSurfaceBC_def] at hsx
      rw [← hu_eq x hx 0 ⟨le_rfl, le_of_lt (hh_pos x hx)⟩]; exact hsx.2.2.2.2
  have hus1_bd1 : us1 (Λ1 t) t - poiseuilleMarangoniVel (h (Λ1 t) t) (dx3 h (Λ1 t) t)
      (dx1 ζ1 (Λ1 t) t) (dx1 ζ2 (Λ1 t) t) a β (h (Λ1 t) t) = -d1 * dx1 ζ1 (Λ1 t) t := by
    linarith [hus1_Icc (Λ1 t) (Set.left_mem_Icc.mpr hΛ_lt.le)]
  have hus2_bd1 := hus2_Icc (Λ1 t) (Set.left_mem_Icc.mpr hΛ_lt.le)
  have hus1_bd2 : us1 (Λ2 t) t - poiseuilleMarangoniVel (h (Λ2 t) t) (dx3 h (Λ2 t) t)
      (dx1 ζ1 (Λ2 t) t) (dx1 ζ2 (Λ2 t) t) a β (h (Λ2 t) t) = -d1 * dx1 ζ1 (Λ2 t) t := by
    linarith [hus1_Icc (Λ2 t) (Set.right_mem_Icc.mpr hΛ_lt.le)]
  have hus2_bd2 := hus2_Icc (Λ2 t) (Set.right_mem_Icc.mpr hΛ_lt.le)
  refine ⟨fun x hx y hy ↦ ⟨hp_const x hx y hy, hu_eq x hx y hy⟩, hpde, ?_, ?_⟩
  · have hj := jet_contact_bc_of_mass_balance_and_speed
      (tripleJunction_mass_balance_of_h_zero hρ2e hβ hq hh1 htj1 hus1_bd1 hus2_bd1) hspeed1 hβ
    rw [IsReducedTripleJunctionBC_def] at htj1
    exact ⟨by linarith, htj1.2.1, htj1.2.2, hh1⟩
  · have hj := jet_contact_bc_of_mass_balance_and_speed
      (tripleJunction_mass_balance_of_h_zero hρ2e hβ hq hh2 htj2 hus1_bd2 hus2_bd2) hspeed2 hβ
    rw [IsReducedTripleJunctionBC_def] at htj2
    exact ⟨by linarith, htj2.2.1, htj2.2.2, hh2⟩

/-! ### Remark 1: Small-slip ($\beta \to +\infty$) no-slip limit -/

/-- Asymptotic convergence of `thinFilmDepthFlux` to `noSlipDepthFlux` as $\beta \to +\infty$
($1 / \beta \to 0$). -/
theorem tendsto_thinFilmDepthFlux_atTop (hval hxxx ζ1x ζ2x a : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ thinFilmDepthFlux hval hxxx ζ1x ζ2x a β)
      Filter.atTop (nhds (noSlipDepthFlux hval hxxx ζ1x)) := by
  have hdecom : (fun β : ℝ ↦ thinFilmDepthFlux hval hxxx ζ1x ζ2x a β) =
      fun β : ℝ ↦ noSlipDepthFlux hval hxxx ζ1x +
        (1 / β) * largeSlipDepthFlux hval hxxx ζ1x ζ2x a := by
    ext β; exact thinFilmDepthFlux_eq_noSlip_add_largeSlip hval hxxx ζ1x ζ2x a β
  rw [hdecom]
  have hinv : Filter.Tendsto (fun β : ℝ ↦ (1 : ℝ) / β) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  simpa using (tendsto_const_nhds (x := noSlipDepthFlux hval hxxx ζ1x)).add
    (hinv.mul (tendsto_const_nhds (x := largeSlipDepthFlux hval hxxx ζ1x ζ2x a)))

/-- When $\partial_x \zeta_1 = 0$, `thinFilmDepthFlux` converges as $\beta \to +\infty$ to the
classical no-slip capillary flux $\frac{1}{3} h^3 \partial_x^3 h$. -/
theorem tendsto_thinFilmDepthFlux_atTop_zero_marangoni (hval hxxx ζ2x a : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ thinFilmDepthFlux hval hxxx 0 ζ2x a β)
      Filter.atTop (nhds ((1 / 3) * hval ^ 3 * hxxx)) := by
  simpa [noSlipDepthFlux_def] using tendsto_thinFilmDepthFlux_atTop hval hxxx 0 ζ2x a

/-- Convergence of the spatial flux derivative and time-evolution residual in the first small-slip
thin-film PDE to the Marangoni-coupled no-slip thin-film PDE
$\partial_t h + \partial_x (\frac{1}{3} h^3 \partial_x^3 h - \frac{1}{2} \partial_x \zeta_1
h^2) = 0$ as $\beta \to +\infty$ when the large-slip flux is differentiable in $x$. -/
theorem tendsto_smallSlipFilmResidual_atTop {h ζ1 ζ2 : ℝ → ℝ → ℝ} {a x t : ℝ}
    (hns_diff : DifferentiableAt ℝ (fun x' ↦ noSlipDepthFlux (h x' t) (dx3 h x' t)
      (dx1 ζ1 x' t)) x)
    (hls_diff : DifferentiableAt ℝ (fun x' ↦ largeSlipDepthFlux (h x' t) (dx3 h x' t)
      (dx1 ζ1 x' t) (dx1 ζ2 x' t) a) x) :
    Filter.Tendsto (fun β : ℝ ↦ dt1 h x t + deriv (fun x' ↦
        thinFilmDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) x)
      Filter.atTop (nhds (dt1 h x t + deriv (fun x' ↦ noSlipDepthFlux (h x' t) (dx3 h x' t)
        (dx1 ζ1 x' t)) x)) := by
  have heq : (fun β : ℝ ↦ dt1 h x t + deriv (fun x' ↦
        thinFilmDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) x) =
      fun β : ℝ ↦ dt1 h x t + deriv (fun x' ↦ noSlipDepthFlux (h x' t) (dx3 h x' t)
        (dx1 ζ1 x' t)) x + (1 / β) * deriv (fun x' ↦ largeSlipDepthFlux (h x' t) (dx3 h x' t)
          (dx1 ζ1 x' t) (dx1 ζ2 x' t) a) x := by
    ext β
    have hfun : (fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t)
        (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) =
        (fun x' ↦ noSlipDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t)) +
        fun x' ↦ (1 / β) * largeSlipDepthFlux (h x' t) (dx3 h x' t)
          (dx1 ζ1 x' t) (dx1 ζ2 x' t) a := by
      ext x'; exact thinFilmDepthFlux_eq_noSlip_add_largeSlip _ _ _ _ _ _
    rw [hfun, deriv_add hns_diff (hls_diff.const_mul (1 / β)), deriv_const_mul _ hls_diff]; ring
  rw [heq]
  have hinv : Filter.Tendsto (fun β : ℝ ↦ (1 : ℝ) / β) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  simpa using (tendsto_const_nhds (x := dt1 h x t + deriv (fun x' ↦
      noSlipDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t)) x)).add
    (hinv.mul (tendsto_const_nhds (x := deriv (fun x' ↦
      largeSlipDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t) (dx1 ζ2 x' t) a) x)))

/-- When $\partial_x \zeta_1 = 0$, the limiting no-slip thin-film PDE reduces to the classical
fourth-order thin-film equation $\partial_t h + \partial_x (\frac{1}{3} h^3 \partial_x^3 h) = 0$. -/
theorem noSlip_classical_thinFilm_of_zero_marangoni {h ζ1 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hζ1 : ∀ᶠ x' in nhds x, dx1 ζ1 x' t = 0)
    (hpde : dt1 h x t + deriv (fun x' ↦ noSlipDepthFlux (h x' t) (dx3 h x' t)
      (dx1 ζ1 x' t)) x = 0) :
    dt1 h x t + deriv (fun x' ↦ (1 / 3) * (h x' t) ^ 3 * dx3 h x' t) x = 0 := by
  have hev : (fun x' ↦ noSlipDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t)) =ᶠ[nhds x]
      fun x' ↦ (1 / 3) * (h x' t) ^ 3 * dx3 h x' t := by
    filter_upwards [hζ1] with x' hx'; rw [noSlipDepthFlux_def, hx']; ring
  rwa [hev.deriv_eq] at hpde

/-! ### Section 3.2: Large-slip thin-film model and rescaled $\beta \to 0^+$ limit -/

/-- Large-slip thin-film interior PDE system for $(h, \zeta_1, \zeta_2)$ at $(x, t)$. -/
def IsLargeSlipThinFilmPDE (h ζ1 ζ2 : ℝ → ℝ → ℝ) (lam1 g a x t : ℝ) : Prop :=
  dt1 h x t + deriv (fun x' ↦ largeSlipDepthFlux (h x' t) (dx3 h x' t)
      (dx1 ζ1 x' t) (dx1 ζ2 x' t) a) x = 0 ∧
    lam1 * deriv (fun x' ↦ dx1 ζ1 x' t + (a / 2) * dx1 ζ2 x' t - h x' t * dx3 h x' t) x =
      ζ1 x t ∧
    g * lam1 * deriv (fun x' ↦ (a / 4) * dx1 ζ2 x' t +
      (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t

theorem IsLargeSlipThinFilmPDE_def (h ζ1 ζ2 : ℝ → ℝ → ℝ) (lam1 g a x t : ℝ) :
    IsLargeSlipThinFilmPDE h ζ1 ζ2 lam1 g a x t =
      (dt1 h x t + deriv (fun x' ↦ largeSlipDepthFlux (h x' t) (dx3 h x' t)
          (dx1 ζ1 x' t) (dx1 ζ2 x' t) a) x = 0 ∧
        lam1 * deriv (fun x' ↦ dx1 ζ1 x' t + (a / 2) * dx1 ζ2 x' t - h x' t * dx3 h x' t) x =
          ζ1 x t ∧
        g * lam1 * deriv (fun x' ↦ (a / 4) * dx1 ζ2 x' t +
          (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t) := by rfl

@[simp, grind =]
theorem IsLargeSlipThinFilmPDE_iff (h ζ1 ζ2 : ℝ → ℝ → ℝ) (lam1 g a x t : ℝ) :
    IsLargeSlipThinFilmPDE h ζ1 ζ2 lam1 g a x t ↔
      dt1 h x t + deriv (fun x' ↦ largeSlipDepthFlux (h x' t) (dx3 h x' t)
          (dx1 ζ1 x' t) (dx1 ζ2 x' t) a) x = 0 ∧
        lam1 * deriv (fun x' ↦ dx1 ζ1 x' t + (a / 2) * dx1 ζ2 x' t - h x' t * dx3 h x' t) x =
          ζ1 x t ∧
        g * lam1 * deriv (fun x' ↦ (a / 4) * dx1 ζ2 x' t +
          (1 / 2) * (dx1 ζ1 x' t - h x' t * dx3 h x' t)) x = ζ2 x t := by rfl

/-- Large-slip contact-point boundary conditions at $x = \Lambda_i(t)$. -/
def IsLargeSlipContactBC (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m x t : ℝ) : Prop :=
  -h x t * dx3 h x t + dx1 ζ1 x t + (a / 2) * dx1 ζ2 x t = 0 ∧
    ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
    m * ζ1 x t = ζ2 x t ∧
    h x t = 0

theorem IsLargeSlipContactBC_def (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m x t : ℝ) :
    IsLargeSlipContactBC h ζ1 ζ2 a b m x t =
      (-h x t * dx3 h x t + dx1 ζ1 x t + (a / 2) * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧ h x t = 0) := by rfl

@[simp, grind =]
theorem IsLargeSlipContactBC_iff (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m x t : ℝ) :
    IsLargeSlipContactBC h ζ1 ζ2 a b m x t ↔
      -h x t * dx3 h x t + dx1 ζ1 x t + (a / 2) * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧ h x t = 0 := by rfl

/-- Time-rescaled field $\tilde{f}(x, \tilde{t}) = f(x, \beta \tilde{t})$ corresponding to the
large-slip timescale $\tilde{t} = t / \beta$ ($t = \beta \tilde{t}$). -/
noncomputable def timeRescale (β : ℝ) (f : ℝ → ℝ → ℝ) (x ttilde : ℝ) : ℝ := f x (β * ttilde)

theorem timeRescale_def (β : ℝ) (f : ℝ → ℝ → ℝ) (x ttilde : ℝ) :
    timeRescale β f x ttilde = f x (β * ttilde) := by rfl

@[simp, grind =]
theorem timeRescale_apply (β : ℝ) (f : ℝ → ℝ → ℝ) (x ttilde : ℝ) :
    timeRescale β f x ttilde = f x (β * ttilde) := by rfl

/-- Chain rule for temporal derivative under the large-slip time rescaling $t = \beta \tilde{t}$:
$\partial_{\tilde{t}} (h(x, \beta \tilde{t})) = \beta \partial_t h(x, \beta \tilde{t})$. -/
theorem dt1_timeRescale {h : ℝ → ℝ → ℝ} {β x ttilde : ℝ}
    (hh : DifferentiableAt ℝ (fun t' ↦ h x t') (β * ttilde)) :
    dt1 (timeRescale β h) x ttilde = β * dt1 h x (β * ttilde) := by
  have hs : HasDerivAt (fun s : ℝ ↦ β * s) β ttilde := by
    simpa using (hasDerivAt_id ttilde).const_mul β
  have hcomp : HasDerivAt (fun s ↦ h x (β * s)) (deriv (fun t' ↦ h x t') (β * ttilde) * β) ttilde :=
    hh.hasDerivAt.comp ttilde hs
  have hfun : (fun s ↦ timeRescale β h x s) = fun s ↦ h x (β * s) := rfl
  rw [dt1_def, hfun, hcomp.deriv, dt1_def]
  ring

/-- Under the time and relaxation rescaling $t = \beta \tilde{t}$ ($\partial_{\tilde{t}} h =
\beta \partial_t h$) and $\lambda_1 = \beta \tilde{\lambda}_1$, with fixed $d_1, d_2, q$, the
rescaled small-slip interior PDE residuals and contact-point boundary residuals converge as
$\beta \to 0^+$ to the exact `IsLargeSlipThinFilmPDE` and `IsLargeSlipContactBC` residuals. -/
theorem tendsto_smallSlip_to_largeSlip
    {h ζ1 ζ2 : ℝ → ℝ → ℝ} {lam1_tilde g a d1 d2 q x ttilde : ℝ}
    (hno_diff : DifferentiableAt ℝ (fun x' ↦ noSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde)
      (dx1 ζ1 x' ttilde)) x)
    (hls_diff : DifferentiableAt ℝ (fun x' ↦ largeSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde)
      (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a) x)
    (hmar1_diff : DifferentiableAt ℝ (fun x' ↦ (h x' ttilde + d1) * dx1 ζ1 x' ttilde -
      (h x' ttilde ^ 2 / 2) * dx3 h x' ttilde) x)
    (hlarge2_diff : DifferentiableAt ℝ (fun x' ↦ dx1 ζ1 x' ttilde +
      (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x)
    (hsol_d2_diff : DifferentiableAt ℝ (fun x' ↦ d2 * dx1 ζ2 x' ttilde) x)
    (hlarge3_diff : DifferentiableAt ℝ (fun x' ↦ (a / 4) * dx1 ζ2 x' ttilde +
      (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) x) :
    Filter.Tendsto (fun β : ℝ ↦ dt1 h x ttilde + β * deriv (fun x' ↦
        thinFilmDepthFlux (h x' ttilde) (dx3 h x' ttilde)
          (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a β) x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (dt1 h x ttilde + deriv (fun x' ↦ largeSlipDepthFlux (h x' ttilde)
        (dx3 h x' ttilde) (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a) x)) ∧
    Filter.Tendsto (fun β : ℝ ↦ (β * lam1_tilde) * deriv (fun x' ↦
        (h x' ttilde + 1 / β + d1) * dx1 ζ1 x' ttilde + (a / (2 * β)) * dx1 ζ2 x' ttilde -
          (h x' ttilde / 2 + 1 / β) * h x' ttilde * dx3 h x' ttilde) x - ζ1 x ttilde)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lam1_tilde * deriv (fun x' ↦ dx1 ζ1 x' ttilde +
        (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x - ζ1 x ttilde)) ∧
    Filter.Tendsto (fun β : ℝ ↦ (g * (β * lam1_tilde) / β) * deriv (fun x' ↦
        thinFilmB1 a β d2 * dx1 ζ2 x' ttilde +
          (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) x - ζ2 x ttilde)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (g * lam1_tilde * deriv (fun x' ↦ (a / 4) * dx1 ζ2 x' ttilde +
        (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) x - ζ2 x ttilde)) ∧
    Filter.Tendsto (fun β : ℝ ↦ -h x ttilde * dx3 h x ttilde +
        thinFilmC1 β d1 q * dx1 ζ1 x ttilde + thinFilmC2 a β d2 * dx1 ζ2 x ttilde)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-h x ttilde * dx3 h x ttilde + dx1 ζ1 x ttilde + (a / 2) * dx1 ζ2 x ttilde)) := by
  have htend0 : Filter.Tendsto (fun β : ℝ ↦ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hev : (fun β : ℝ ↦ dt1 h x ttilde + β * deriv (fun x' ↦
        thinFilmDepthFlux (h x' ttilde) (dx3 h x' ttilde)
          (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a β) x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun β : ℝ ↦ dt1 h x ttilde + deriv (fun x' ↦ largeSlipDepthFlux (h x' ttilde)
          (dx3 h x' ttilde) (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a) x +
          β * deriv (fun x' ↦ noSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde)
            (dx1 ζ1 x' ttilde)) x := by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have hfun : (fun x' ↦ thinFilmDepthFlux (h x' ttilde) (dx3 h x' ttilde)
          (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a β) =
          (fun x' ↦ noSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde) (dx1 ζ1 x' ttilde)) +
          fun x' ↦ (1 / β) * largeSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde)
            (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a := by
        ext x'; exact thinFilmDepthFlux_eq_noSlip_add_largeSlip _ _ _ _ _ _
      rw [hfun, deriv_add hno_diff (hls_diff.const_mul (1 / β)), deriv_const_mul _ hls_diff]
      field_simp [hβ_ne]; ring
    rw [Filter.tendsto_congr' hev]
    simpa using (tendsto_const_nhds (x := dt1 h x ttilde + deriv (fun x' ↦
      largeSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde)
        (dx1 ζ1 x' ttilde) (dx1 ζ2 x' ttilde) a) x)).add (htend0.mul (tendsto_const_nhds (x :=
      deriv (fun x' ↦ noSlipDepthFlux (h x' ttilde) (dx3 h x' ttilde) (dx1 ζ1 x' ttilde)) x)))
  · have hev : (fun β : ℝ ↦ (β * lam1_tilde) * deriv (fun x' ↦
        (h x' ttilde + 1 / β + d1) * dx1 ζ1 x' ttilde + (a / (2 * β)) * dx1 ζ2 x' ttilde -
          (h x' ttilde / 2 + 1 / β) * h x' ttilde * dx3 h x' ttilde) x - ζ1 x ttilde)
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun β : ℝ ↦ lam1_tilde * deriv (fun x' ↦ dx1 ζ1 x' ttilde +
          (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x - ζ1 x ttilde +
          β * (lam1_tilde * deriv (fun x' ↦ (h x' ttilde + d1) * dx1 ζ1 x' ttilde -
            (h x' ttilde ^ 2 / 2) * dx3 h x' ttilde) x) := by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have hfun : (fun x' ↦ (h x' ttilde + 1 / β + d1) * dx1 ζ1 x' ttilde +
            (a / (2 * β)) * dx1 ζ2 x' ttilde -
            (h x' ttilde / 2 + 1 / β) * h x' ttilde * dx3 h x' ttilde) =
          (fun x' ↦ (h x' ttilde + d1) * dx1 ζ1 x' ttilde -
            (h x' ttilde ^ 2 / 2) * dx3 h x' ttilde) +
          fun x' ↦ (1 / β) * (dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde -
            h x' ttilde * dx3 h x' ttilde) := by
        ext x'; dsimp only [Pi.add_apply]; ring
      rw [hfun, deriv_add hmar1_diff (hlarge2_diff.const_mul (1 / β)),
        deriv_const_mul _ hlarge2_diff]
      have hre : (β * lam1_tilde) * (deriv (fun x' ↦ (h x' ttilde + d1) * dx1 ζ1 x' ttilde -
          (h x' ttilde ^ 2 / 2) * dx3 h x' ttilde) x + (1 / β) * deriv (fun x' ↦
          dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x) -
          ζ1 x ttilde =
          lam1_tilde * deriv (fun x' ↦ dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde -
            h x' ttilde * dx3 h x' ttilde) x - ζ1 x ttilde +
          β * (lam1_tilde * deriv (fun x' ↦ (h x' ttilde + d1) * dx1 ζ1 x' ttilde -
            (h x' ttilde ^ 2 / 2) * dx3 h x' ttilde) x) := by
        have hmul : (β * lam1_tilde) * ((1 / β) * deriv (fun x' ↦
            dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x) =
            lam1_tilde * deriv (fun x' ↦
            dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x := by
          have h1 : β * (1 / β) = 1 := by field_simp [hβ_ne]
          calc (β * lam1_tilde) * ((1 / β) * deriv (fun x' ↦
                dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x)
              = (β * (1 / β)) * (lam1_tilde * deriv (fun x' ↦
                dx1 ζ1 x' ttilde + (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x) :=
                  by ring
            _ = _ := by rw [h1, one_mul]
        linarith
      exact hre
    rw [Filter.tendsto_congr' hev]
    simpa using (tendsto_const_nhds (x := lam1_tilde * deriv (fun x' ↦ dx1 ζ1 x' ttilde +
      (a / 2) * dx1 ζ2 x' ttilde - h x' ttilde * dx3 h x' ttilde) x - ζ1 x ttilde)).add
      (htend0.mul (tendsto_const_nhds (x := lam1_tilde * deriv (fun x' ↦
        (h x' ttilde + d1) * dx1 ζ1 x' ttilde - (h x' ttilde ^ 2 / 2) * dx3 h x' ttilde) x)))
  · have hev : (fun β : ℝ ↦ (g * (β * lam1_tilde) / β) * deriv (fun x' ↦
        thinFilmB1 a β d2 * dx1 ζ2 x' ttilde +
          (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) x - ζ2 x ttilde)
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun β : ℝ ↦ g * lam1_tilde * deriv (fun x' ↦ (a / 4) * dx1 ζ2 x' ttilde +
          (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) x - ζ2 x ttilde +
          β * (g * lam1_tilde * deriv (fun x' ↦ d2 * dx1 ζ2 x' ttilde) x) := by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have hfun : (fun x' ↦ thinFilmB1 a β d2 * dx1 ζ2 x' ttilde +
            (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) =
          (fun x' ↦ (a / 4) * dx1 ζ2 x' ttilde +
            (1 / 2) * (dx1 ζ1 x' ttilde - h x' ttilde * dx3 h x' ttilde)) +
          fun x' ↦ β * (d2 * dx1 ζ2 x' ttilde) := by
        ext x'; dsimp only [Pi.add_apply]; rw [thinFilmB1_def]; ring
      rw [hfun, deriv_add hlarge3_diff (hsol_d2_diff.const_mul β), deriv_const_mul _ hsol_d2_diff]
      have hdiv : g * (β * lam1_tilde) / β = g * lam1_tilde := by field_simp [hβ_ne]
      rw [hdiv]; ring
    rw [Filter.tendsto_congr' hev]
    simpa using (tendsto_const_nhds (x := g * lam1_tilde * deriv (fun x' ↦
      (a / 4) * dx1 ζ2 x' ttilde + (1 / 2) * (dx1 ζ1 x' ttilde -
        h x' ttilde * dx3 h x' ttilde)) x - ζ2 x ttilde)).add
      (htend0.mul (tendsto_const_nhds (x := g * lam1_tilde *
        deriv (fun x' ↦ d2 * dx1 ζ2 x' ttilde) x)))
  · have heq : (fun β : ℝ ↦ -h x ttilde * dx3 h x ttilde +
        thinFilmC1 β d1 q * dx1 ζ1 x ttilde + thinFilmC2 a β d2 * dx1 ζ2 x ttilde) =
        fun β : ℝ ↦ (-h x ttilde * dx3 h x ttilde + dx1 ζ1 x ttilde + (a / 2) * dx1 ζ2 x ttilde) -
          β * (2 * d1 * q * dx1 ζ1 x ttilde + 2 * d2 * dx1 ζ2 x ttilde) := by
      ext β; rw [thinFilmC1_def, thinFilmC2_def]; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := -h x ttilde * dx3 h x ttilde + dx1 ζ1 x ttilde +
      (a / 2) * dx1 ζ2 x ttilde)).sub
      (htend0.mul (tendsto_const_nhds (x := 2 * d1 * q * dx1 ζ1 x ttilde +
        2 * d2 * dx1 ζ2 x ttilde)))

/-- Remark 2: When $\partial_x \zeta_1 = 0$ and $\partial_x \zeta_2 = 0$, the first equation of
`IsLargeSlipThinFilmPDE` reduces to the classical slip thin-film equation
$\partial_t h + \partial_x (h^2 \partial_x^3 h) = 0$. -/
theorem isLargeSlipThinFilmPDE_classical_slip {h ζ1 ζ2 : ℝ → ℝ → ℝ} {lam1 g a x t : ℝ}
    (hζ1 : ∀ᶠ x' in nhds x, dx1 ζ1 x' t = 0) (hζ2 : ∀ᶠ x' in nhds x, dx1 ζ2 x' t = 0)
    (hpde : IsLargeSlipThinFilmPDE h ζ1 ζ2 lam1 g a x t) :
    dt1 h x t + deriv (fun x' ↦ (h x' t) ^ 2 * dx3 h x' t) x = 0 := by
  have hev : (fun x' ↦ largeSlipDepthFlux (h x' t) (dx3 h x' t) (dx1 ζ1 x' t)
      (dx1 ζ2 x' t) a) =ᶠ[nhds x] fun x' ↦ (h x' t) ^ 2 * dx3 h x' t := by
    filter_upwards [hζ1, hζ2] with x' hx1 hx2
    rw [largeSlipDepthFlux_def, hx1, hx2]; ring
  have h1 := hpde.1
  rwa [hev.deriv_eq] at h1

/-! ### Non-vacuity witnesses on a genuine curved droplet -/

/-- Explicit smooth curved parabolic droplet $h(x, t) = 1 - x^2$ on $[-1, 1]$ with positive height
on $(-1, 1)$, zero contact height $h(\pm 1, t) = 0$, and non-zero contact slopes $\mp 2$,
together with explicit linear surface density fields $\zeta_1, \zeta_2$ satisfying all small-slip
and large-slip contact-point boundary conditions simultaneously. -/
theorem exists_nonvacuous_curved_droplet_contactBC :
    ∃ (h ζ1 ζ2 : ℝ → ℝ → ℝ) (Λ1 Λ2 : ℝ → ℝ) (a b m β d1 d2 q : ℝ),
      0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < β ∧ 0 < d1 ∧ 0 < d2 ∧ 0 < q ∧ q < 1 ∧
      (∀ t : ℝ, Λ1 t < Λ2 t) ∧
      (∀ t : ℝ, ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), 0 < h x t) ∧
      (∀ t : ℝ, dx1 h (Λ1 t) t ≠ 0 ∧ dx1 h (Λ2 t) t ≠ 0) ∧
      (∀ t : ℝ,
        IsSmallSlipContactBC h ζ1 ζ2 a b m (thinFilmC1 β d1 q) (thinFilmC2 a β d2) (Λ1 t) t ∧
        IsSmallSlipContactBC h ζ1 ζ2 a b m (thinFilmC1 β d1 q) (thinFilmC2 a β d2) (Λ2 t) t ∧
        IsLargeSlipContactBC h ζ1 ζ2 a b m (Λ1 t) t ∧
        IsLargeSlipContactBC h ζ1 ζ2 a b m (Λ2 t) t) := by
  refine ⟨fun x _ ↦ 1 - x ^ 2, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun _ ↦ -1, fun _ ↦ 1, 1, 4, 1, 1, 1, 1, 1 / 2, ?_⟩
  have hdx1 : ∀ x t : ℝ, dx1 (fun x' _ ↦ 1 - x' ^ 2) x t = -2 * x := by
    intro x t; rw [dx1_def]
    exact (by convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring :
      HasDerivAt (fun x' : ℝ ↦ 1 - x' ^ 2) (-2 * x) x).deriv
  have hdx3 : ∀ x t : ℝ, dx3 (fun x' _ ↦ 1 - x' ^ 2) x t = 0 := by
    intro x t; rw [dx3_def]
    have hd1 : (deriv fun x' : ℝ ↦ 1 - x' ^ 2) = fun x' ↦ -2 * x' := funext fun x' ↦ by
      have h := hdx1 x' t; rwa [dx1_def] at h
    have hd2 : (deriv (deriv fun x' : ℝ ↦ 1 - x' ^ 2)) = fun _ ↦ (-2 : ℝ) := by
      ext x'; rw [hd1]
      exact (by simpa using (hasDerivAt_id x').const_mul (-2) :
        HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) x').deriv
    rw [hd2, deriv_const]
  have hζ1 : ∀ x t : ℝ, dx1 (fun _ _ ↦ (1 : ℝ)) x t = 0 := fun _ _ ↦ by rw [dx1_def, deriv_const]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · intro t x ⟨hgt, hlt⟩; nlinarith
  · intro t; rw [hdx1, hdx1]; constructor <;> norm_num
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨by simp, ?_, by simp, by norm_num⟩; simp; norm_num
    · refine ⟨by simp, ?_, by simp, by norm_num⟩; simp; norm_num
    · refine ⟨by simp, ?_, by simp, by norm_num⟩; simp; norm_num
    · refine ⟨by simp, ?_, by simp, by norm_num⟩; simp; norm_num

/-- Explicit steady constant-flux non-vacuous witness of `IsReducedBulkLubrication`,
`IsReducedFreeSurfaceBC`, `IsReducedSolidSurfaceBC`, `IsReducedTripleJunctionBC`, and
`IsReducedLubricationFlow` on the curved droplet $h(x, t) = 1 - x^2$ on $(-1, 1)$ with
$u = v = 0$, $p = 2$, $\zeta_1 = \zeta_2 = 0$, $u^s_1 = u^s_2 = 0$, and stationary contact points
$\Lambda_1 = -1$, $\Lambda_2 = 1$ (showing that all bulk, free-surface, solid-surface, and
triple-junction equations are jointly inhabited on a genuine curved droplet). -/
theorem exists_nonvacuous_reducedLubricationFlow :
    ∃ (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
      (us1 vs1 us2 vs2 ζ1 ζ2 : ℝ → ℝ → ℝ) (Λ1 Λ2 : ℝ → ℝ)
      (lam1 lam2 d1 d2 a b m β ρ1e ρ2e : ℝ),
      0 < lam1 ∧ 0 < lam2 ∧ 0 < d1 ∧ 0 < d2 ∧ 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < β ∧
      0 < ρ1e ∧ 0 < ρ2e ∧ (∀ t : ℝ, Λ1 t < Λ2 t) ∧
      (∀ t : ℝ, ∀ x ∈ Set.Ioo (Λ1 t) (Λ2 t), 0 < h x t) ∧
      (∀ t : ℝ, dx1 h (Λ1 t) t ≠ 0 ∧ dx1 h (Λ2 t) t ≠ 0) ∧
      (∀ t : ℝ, IsReducedLubricationFlow h u v p us1 vs1 us2 vs2 ζ1 ζ2 Λ1 Λ2
        lam1 lam2 d1 d2 a b m β ρ1e ρ2e t) := by
  refine ⟨fun x _ ↦ 1 - x ^ 2, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 2,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ -1, fun _ ↦ 1,
    1, 1, 1, 1, 1, 2, 1, 1, 1, 2, ?_⟩
  have hdx1 : ∀ x t : ℝ, dx1 (fun x' _ ↦ 1 - x' ^ 2) x t = -2 * x := by
    intro x t; rw [dx1_def]
    exact (by convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring :
      HasDerivAt (fun x' : ℝ ↦ 1 - x' ^ 2) (-2 * x) x).deriv
  have hdx2 : ∀ x t : ℝ, dx2 (fun x' _ ↦ 1 - x' ^ 2) x t = -2 := by
    intro x t; rw [dx2_def]
    have hd1 : (deriv fun x' : ℝ ↦ 1 - x' ^ 2) = fun x' ↦ -2 * x' := funext fun x' ↦ by
      have h := hdx1 x' t; rwa [dx1_def] at h
    rw [hd1]
    exact (by simpa using (hasDerivAt_id x).const_mul (-2) :
      HasDerivAt (fun x' : ℝ ↦ -2 * x') (-2) x).deriv
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · intro t x ⟨hgt, hlt⟩; nlinarith
  · intro t; rw [hdx1, hdx1]; constructor <;> norm_num
  · intro t
    rw [IsReducedLubricationFlow_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ y _; simp
    · intro x _; simp
    · intro x _; simp
    · simp; norm_num
    · simp; norm_num
    · norm_num
    · norm_num

end Papers.arxiv_2112_12406

end
