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

public import Papers.arxiv_2112_12406.SurfaceGeometry
public import Papers.arxiv_2112_12406.ThinFilmLimits

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thin-Film Nondimensional Rescaling, Differential Geometry, and Bulk Navier--Stokes

This module formalizes the two-dimensional dimensional-to-nondimensional thin-film scaling map,
the rescaled free-surface and flat-substrate differential geometry, and the rescaled bulk
Navier--Stokes equations (including the Reynolds-number reciprocal discrepancy) from Section 3.1
and Section 3.1.1 of Ghosh, Niethammer, and Velázquez (`arXiv:2112.12406v4`) under standard Lean
axioms. The boundary, contact-line, and full $\varepsilon \to 0^+$ asymptotic derivation of
`(3.1)`--`(3.4)` are continued in `Papers.arxiv_2112_12406.ThinFilmAsymptotics`.

## Main declarations

* `Papers.arxiv_2112_12406.thinFilmAspectRatio`,
  `Papers.arxiv_2112_12406.equilibriumSurfaceTension`,
  `Papers.arxiv_2112_12406.rescaledSurfacePressure1`,
  `Papers.arxiv_2112_12406.rescaledSurfacePressure2`,
  `Papers.arxiv_2112_12406.rescaledGasSolidPressure`,
  `Papers.arxiv_2112_12406.IsEquilibriumSurfaceTensionBalance`: thin-film aspect ratio,
  equilibrium surface tensions, rescaled linear surface pressures, and equilibrium force balance.
* `Papers.arxiv_2112_12406.thinFilmD1`, `Papers.arxiv_2112_12406.thinFilmInvLam`,
  `Papers.arxiv_2112_12406.thinFilmA`, `Papers.arxiv_2112_12406.thinFilmBeta`,
  `Papers.arxiv_2112_12406.thinFilmD2`, `Papers.arxiv_2112_12406.thinFilmB`: nondimensional
  thin-film parameters and compatibility identities with `thinFilmB1`, `thinFilmC1`, `thinFilmC2`.
* `Papers.arxiv_2112_12406.thinFilmPhysU`, `Papers.arxiv_2112_12406.thinFilmPhysV`,
  `Papers.arxiv_2112_12406.thinFilmPhysP`, `Papers.arxiv_2112_12406.thinFilmPhysH`,
  `Papers.arxiv_2112_12406.thinFilmPhysUs`, `Papers.arxiv_2112_12406.thinFilmPhysVs`,
  `Papers.arxiv_2112_12406.thinFilmPhysRhoS`, `Papers.arxiv_2112_12406.thinFilmPhysContact`,
  `Papers.arxiv_2112_12406.thinFilmDynContactAngle`: physical coordinate and field
  reconstruction maps with chain-rule partial derivative lemmas.
* `Papers.arxiv_2112_12406.symmGrad2D`, `Papers.arxiv_2112_12406.rescaled_normal_traction_eq`,
  `Papers.arxiv_2112_12406.rescaled_tangential_traction_eq`,
  `Papers.arxiv_2112_12406.rescaled_tangentialGrad_ps1_eq`,
  `Papers.arxiv_2112_12406.flat_substrate_shear_traction_eq`: 2D rate-of-strain matrix, exact
  rescaled viscous tractions with $O(\varepsilon^2)$ and $O(\varepsilon)$ remainders, limits, and
  tangential surface-pressure gradients.
* `Papers.arxiv_2112_12406.thinFilmReynoldsDerived`,
  `Papers.arxiv_2112_12406.thinFilmReynoldsSource`,
  `Papers.arxiv_2112_12406.exists_counterexample_thinFilmReynolds`,
  `Papers.arxiv_2112_12406.physNavierStokes_iff_rescaled`,
  `Papers.arxiv_2112_12406.tendsto_rescaledNavierStokes_bulk`: exact rescaled Navier--Stokes
  equations, reciprocal Reynolds-number discrepancy, and bulk $\varepsilon \to 0^+$ limit.

## Source correspondence

* Section 3.1 (`Revision_new.tex`), lines 1036--1048, 1089--1097, 1146--1156, equations
  `(3.10)`--`(3.11)`, `(3.13)`, and `(3.14)`: parameter definitions, surface pressures, and
  physical field maps (`thinFilmPhysU`, ..., `thinFilmDynContactAngle`).
* Section 3.1.1 (`Revision_new.tex`), lines 1099--1143, equations `(3.5)`--`(3.9)`:
  `rescaled_inwardNormal_eq`, `rescaled_unitTangent_eq`, `rescaled_curvature_eq`, `symmGrad2D`,
  `rescaled_normal_traction_eq`, `rescaled_tangential_traction_eq`,
  `rescaled_tangentialGrad_ps1_eq`, `flat_substrate_shear_traction_eq`.
* Section 3.1.1 (`Revision_new.tex`), lines 1160--1166: `phys_incompressibility_iff_rescaled`,
  `thinFilmReynoldsDerived`, `thinFilmReynoldsSource`, `physNavierStokes_iff_rescaled`,
  `tendsto_rescaledNavierStokes_bulk`, `tendsto_sq_mul_thinFilmReynoldsDerived`.

## Formalization Notes

* Section 3.1.1, line 1160 (unnumbered Reynolds-number definition preceding the rescaled horizontal
  Navier--Stokes display): the text defines $\mathrm{Re} = \mu^2 / (\varrho^L \varepsilon^3
  \sigma_{1e} L)$, which is the reciprocal of the dimensionless inertial coefficient
  $\varrho^L \varepsilon^3 \sigma_{1e} L / \mu^2$ actually obtained under the thin-film scaling
  (`thinFilmReynoldsSource_mul_derived`, `thinFilmReynoldsSource_ne_derived`,
  `exists_counterexample_thinFilmReynolds`).
-/

public section

namespace Papers.arxiv_2112_12406

open Filter
open scoped Matrix

/-! ### 1. Thin-Film Parameters, Surface-Pressure Laws, and Field Reconstruction Maps -/

/-- Thin-film aspect ratio $\varepsilon = H / L$ of characteristic thickness $H$ to length $L$. -/
noncomputable def thinFilmAspectRatio (H L : ℝ) : ℝ := H / L
theorem thinFilmAspectRatio_def (H L : ℝ) : thinFilmAspectRatio H L = H / L := by rfl
@[simp, grind =] theorem thinFilmAspectRatio_apply (H L : ℝ) :
    thinFilmAspectRatio H L = H / L := by rfl

/-- Recovering characteristic film thickness $H = \varepsilon L$ from `thinFilmAspectRatio`. -/
theorem thinFilmAspectRatio_mul_length {H L : ℝ} (hL : L ≠ 0) :
    thinFilmAspectRatio H L * L = H := div_mul_cancel₀ H hL

/-- Equilibrium surface tension $\sigma_{ie} = -\gamma_i (\varrho^s_{ie} - \varrho^s_{i,0})$. -/
def equilibriumSurfaceTension (γ ρse ρs0 : ℝ) : ℝ := -γ * (ρse - ρs0)
theorem equilibriumSurfaceTension_def (γ ρse ρs0 : ℝ) :
    equilibriumSurfaceTension γ ρse ρs0 = -γ * (ρse - ρs0) := by rfl
@[simp, grind =] theorem equilibriumSurfaceTension_apply (γ ρse ρs0 : ℝ) :
    equilibriumSurfaceTension γ ρse ρs0 = -γ * (ρse - ρs0) := by rfl

/-- Positivity criterion $\sigma_{ie} > 0 \leftrightarrow \varrho^s_{ie} < \varrho^s_{i,0}$ for
$\gamma_i > 0$. -/
theorem equilibriumSurfaceTension_pos_iff {γ ρse ρs0 : ℝ} (hγ : 0 < γ) :
    0 < equilibriumSurfaceTension γ ρse ρs0 ↔ ρse < ρs0 := by
  rw [equilibriumSurfaceTension_def]; constructor <;> intro h <;> nlinarith

/-- Linear surface-tension expansion $-p^s_i(\varrho^s_i) = \sigma_{ie} + \gamma_i (\varrho^s_{ie} -
\varrho^s_i)$. -/
theorem surface_tension_eq_equilibrium_add (γ ρse ρs0 ρs : ℝ) :
    -(γ * (ρs - ρs0)) = equilibriumSurfaceTension γ ρse ρs0 + γ * (ρse - ρs) := by
  rw [equilibriumSurfaceTension_def]; ring

/-- Rescaled liquid-gas surface pressure $\sigma_{1e} (\varepsilon^2 \zeta_1 - 1)$. -/
def rescaledSurfacePressure1 (σ1e ε ζ1 : ℝ) : ℝ := σ1e * (ε ^ 2 * ζ1 - 1)
theorem rescaledSurfacePressure1_def (σ1e ε ζ1 : ℝ) :
    rescaledSurfacePressure1 σ1e ε ζ1 = σ1e * (ε ^ 2 * ζ1 - 1) := by rfl
@[simp, grind =] theorem rescaledSurfacePressure1_apply (σ1e ε ζ1 : ℝ) :
    rescaledSurfacePressure1 σ1e ε ζ1 = σ1e * (ε ^ 2 * ζ1 - 1) := by rfl

/-- Rescaled liquid-solid surface pressure
$\varepsilon^2 \sigma_{1e} (\gamma_2 / \gamma_1) \zeta_2 - \sigma_{2e}$. -/
noncomputable def rescaledSurfacePressure2 (σ1e σ2e γ1 γ2 ε ζ2 : ℝ) : ℝ :=
  ε ^ 2 * σ1e * (γ2 / γ1) * ζ2 - σ2e
theorem rescaledSurfacePressure2_def (σ1e σ2e γ1 γ2 ε ζ2 : ℝ) :
    rescaledSurfacePressure2 σ1e σ2e γ1 γ2 ε ζ2 = ε ^ 2 * σ1e * (γ2 / γ1) * ζ2 - σ2e := by rfl
@[simp, grind =] theorem rescaledSurfacePressure2_apply (σ1e σ2e γ1 γ2 ε ζ2 : ℝ) :
    rescaledSurfacePressure2 σ1e σ2e γ1 γ2 ε ζ2 = ε ^ 2 * σ1e * (γ2 / γ1) * ζ2 - σ2e := by rfl

/-- Rescaled gas-solid surface pressure $\sigma_{3e} (1 - \varepsilon^2 \overline{\sigma}_3)$. -/
def rescaledGasSolidPressure (σ3e ε σ3bar : ℝ) : ℝ := σ3e * (1 - ε ^ 2 * σ3bar)
theorem rescaledGasSolidPressure_def (σ3e ε σ3bar : ℝ) :
    rescaledGasSolidPressure σ3e ε σ3bar = σ3e * (1 - ε ^ 2 * σ3bar) := by rfl
@[simp, grind =] theorem rescaledGasSolidPressure_apply (σ3e ε σ3bar : ℝ) :
    rescaledGasSolidPressure σ3e ε σ3bar = σ3e * (1 - ε ^ 2 * σ3bar) := by rfl

/-- Derivation of $p^s_1 = \sigma_{1e} (\varepsilon^2 \zeta_1 - 1)$ under
$\varrho^s_1 - \varrho^s_{1e} = (\varepsilon^2 \sigma_{1e} / \gamma_1) \zeta_1$. -/
theorem rescaledSurfacePressure1_eq {γ1 ρs1e ρs10 ρs1 σ1e ε ζ1 : ℝ} (hγ1 : γ1 ≠ 0)
    (hσ1e : σ1e = equilibriumSurfaceTension γ1 ρs1e ρs10)
    (hρs1 : ρs1 - ρs1e = (ε ^ 2 * σ1e / γ1) * ζ1) :
    γ1 * (ρs1 - ρs10) = rescaledSurfacePressure1 σ1e ε ζ1 := by
  have hdiff : ρs1 - ρs10 = (ρs1 - ρs1e) + (ρs1e - ρs10) := by ring
  rw [hdiff, mul_add, hρs1, rescaledSurfacePressure1_def]
  have h1 : γ1 * (ε ^ 2 * σ1e / γ1 * ζ1) = σ1e * ε ^ 2 * ζ1 := by field_simp [hγ1]
  rw [h1]; rw [equilibriumSurfaceTension_def] at hσ1e; linarith

/-- Derivation of $p^s_2 = \varepsilon^2 \sigma_{1e} (\gamma_2 / \gamma_1) \zeta_2 - \sigma_{2e}$
under $\varrho^s_2 - \varrho^s_{2e} = (\varepsilon^2 \sigma_{1e} / \gamma_1) \zeta_2$. -/
theorem rescaledSurfacePressure2_eq {γ1 γ2 ρs2e ρs20 ρs2 σ1e σ2e ε ζ2 : ℝ}
    (hσ2e : σ2e = equilibriumSurfaceTension γ2 ρs2e ρs20)
    (hρs2 : ρs2 - ρs2e = (ε ^ 2 * σ1e / γ1) * ζ2) :
    γ2 * (ρs2 - ρs20) = rescaledSurfacePressure2 σ1e σ2e γ1 γ2 ε ζ2 := by
  have hdiff : ρs2 - ρs20 = (ρs2 - ρs2e) + (ρs2e - ρs20) := by ring
  rw [hdiff, mul_add, hρs2, rescaledSurfacePressure2_def]
  rw [equilibriumSurfaceTension_def] at hσ2e
  have hmul : γ2 * (ε ^ 2 * σ1e / γ1 * ζ2) = ε ^ 2 * σ1e * (γ2 / γ1) * ζ2 := by ring
  linarith

/-- Nondimensional free-surface slip-Marangoni coefficient
$d_1 = \frac{\mu}{L} \frac{1 + 4 \alpha_1 \beta_1}{4 \varepsilon \beta_1}$. -/
noncomputable def thinFilmD1 (μ L α1 β1 ε : ℝ) : ℝ :=
  (μ / L) * ((1 + 4 * α1 * β1) / (4 * ε * β1))
theorem thinFilmD1_def (μ L α1 β1 ε : ℝ) :
    thinFilmD1 μ L α1 β1 ε = (μ / L) * ((1 + 4 * α1 * β1) / (4 * ε * β1)) := by rfl
@[simp, grind =] theorem thinFilmD1_apply (μ L α1 β1 ε : ℝ) :
    thinFilmD1 μ L α1 β1 ε = (μ / L) * ((1 + 4 * α1 * β1) / (4 * ε * β1)) := by rfl

/-- Nondimensional inverse interfacial relaxation parameter
$1 / \lambda_i = \frac{L \mu}{\varepsilon \varrho^s_{ie} \gamma_1 \tau_i}$. -/
noncomputable def thinFilmInvLam (μ L ε ρse γ1 τ : ℝ) : ℝ :=
  L * μ / (ε * ρse * γ1 * τ)
theorem thinFilmInvLam_def (μ L ε ρse γ1 τ : ℝ) :
    thinFilmInvLam μ L ε ρse γ1 τ = L * μ / (ε * ρse * γ1 * τ) := by rfl
@[simp, grind =] theorem thinFilmInvLam_apply (μ L ε ρse γ1 τ : ℝ) :
    thinFilmInvLam μ L ε ρse γ1 τ = L * μ / (ε * ρse * γ1 * τ) := by rfl

/-- Nondimensional surface-compressibility ratio $a = \gamma_2 / \gamma_1$. -/
noncomputable def thinFilmA (γ1 γ2 : ℝ) : ℝ := γ2 / γ1
theorem thinFilmA_def (γ1 γ2 : ℝ) : thinFilmA γ1 γ2 = γ2 / γ1 := by rfl
@[simp, grind =] theorem thinFilmA_apply (γ1 γ2 : ℝ) : thinFilmA γ1 γ2 = γ2 / γ1 := by rfl

/-- Nondimensional Navier slip parameter $\beta = \varepsilon \beta_2 (L / \mu)$. -/
noncomputable def thinFilmBeta (ε β2 L μ : ℝ) : ℝ := ε * β2 * (L / μ)
theorem thinFilmBeta_def (ε β2 L μ : ℝ) : thinFilmBeta ε β2 L μ = ε * β2 * (L / μ) := by rfl
@[simp, grind =] theorem thinFilmBeta_apply (ε β2 L μ : ℝ) :
    thinFilmBeta ε β2 L μ = ε * β2 * (L / μ) := by rfl

/-- Nondimensional solid-interface Marangoni coefficient
$d_2 = \alpha_2 \frac{\gamma_2}{\varepsilon \gamma_1} \frac{\mu}{L}$. -/
noncomputable def thinFilmD2 (α2 γ1 γ2 ε μ L : ℝ) : ℝ :=
  α2 * (γ2 / (ε * γ1)) * (μ / L)
theorem thinFilmD2_def (α2 γ1 γ2 ε μ L : ℝ) :
    thinFilmD2 α2 γ1 γ2 ε μ L = α2 * (γ2 / (ε * γ1)) * (μ / L) := by rfl
@[simp, grind =] theorem thinFilmD2_apply (α2 γ1 γ2 ε μ L : ℝ) :
    thinFilmD2 α2 γ1 γ2 ε μ L = α2 * (γ2 / (ε * γ1)) * (μ / L) := by rfl

/-- Nondimensional gas-solid surface-tension offset
$b = -(\sigma_{3e} / \sigma_{1e}) \overline{\sigma}_3$. -/
noncomputable def thinFilmB (σ1e σ3e σ3bar : ℝ) : ℝ := -(σ3e / σ1e) * σ3bar
theorem thinFilmB_def (σ1e σ3e σ3bar : ℝ) :
    thinFilmB σ1e σ3e σ3bar = -(σ3e / σ1e) * σ3bar := by rfl
@[simp, grind =] theorem thinFilmB_apply (σ1e σ3e σ3bar : ℝ) :
    thinFilmB σ1e σ3e σ3bar = -(σ3e / σ1e) * σ3bar := by rfl

/-- Equilibrium triple-junction surface-tension balance
$\sigma_{1e} + \sigma_{2e} + \sigma_{3e} = 0$. -/
def IsEquilibriumSurfaceTensionBalance (σ1e σ2e σ3e : ℝ) : Prop := σ1e + σ2e + σ3e = 0
theorem IsEquilibriumSurfaceTensionBalance_def (σ1e σ2e σ3e : ℝ) :
    IsEquilibriumSurfaceTensionBalance σ1e σ2e σ3e = (σ1e + σ2e + σ3e = 0) := by rfl
@[simp, grind =] theorem IsEquilibriumSurfaceTensionBalance_iff (σ1e σ2e σ3e : ℝ) :
    IsEquilibriumSurfaceTensionBalance σ1e σ2e σ3e ↔ σ1e + σ2e + σ3e = 0 := by rfl

/-- Compatibility of `thinFilmA`, `thinFilmBeta`, and `thinFilmD2` with `thinFilmB1`. -/
theorem thinFilmB1_thinFilmParams {α2 β2 γ1 γ2 ε L μ : ℝ}
    (hε : ε ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) (hγ1 : γ1 ≠ 0) :
    thinFilmB1 (thinFilmA γ1 γ2) (thinFilmBeta ε β2 L μ) (thinFilmD2 α2 γ1 γ2 ε μ L) =
      thinFilmA γ1 γ2 * (1 / 4 + α2 * β2) := by
  rw [thinFilmB1_def, thinFilmA_def, thinFilmBeta_def, thinFilmD2_def]
  field_simp [hε, hL, hμ, hγ1]

/-- Compatibility of `thinFilmBeta` and `thinFilmD1` with `thinFilmC1`: $\varepsilon, L, \mu$
cancel identically. -/
theorem thinFilmC1_thinFilmParams {α1 β1 β2 ε L μ q : ℝ}
    (hε : ε ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) (hβ1 : β1 ≠ 0) :
    thinFilmC1 (thinFilmBeta ε β2 L μ) (thinFilmD1 μ L α1 β1 ε) q =
      1 - (β2 * (1 + 4 * α1 * β1) / (2 * β1)) * q := by
  rw [thinFilmC1_def, thinFilmBeta_def, thinFilmD1_def]
  field_simp [hε, hL, hμ, hβ1]; ring

/-- Compatibility of `thinFilmA`, `thinFilmBeta`, and `thinFilmD2` with `thinFilmC2`. -/
theorem thinFilmC2_thinFilmParams {α2 β2 γ1 γ2 ε L μ : ℝ}
    (hε : ε ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) (hγ1 : γ1 ≠ 0) :
    thinFilmC2 (thinFilmA γ1 γ2) (thinFilmBeta ε β2 L μ) (thinFilmD2 α2 γ1 γ2 ε μ L) =
      2 * thinFilmA γ1 γ2 * (1 / 4 - α2 * β2) := by
  rw [thinFilmC2_def, thinFilmA_def, thinFilmBeta_def, thinFilmD2_def]
  field_simp [hε, hL, hμ, hγ1]

/-- Equivalence between relaxation-time smallness and relative surface-density deviation:
$\tau / (L \mu / (\varepsilon^3 \sigma_{1e})) = \lambda (\varepsilon^2 \sigma_{1e} /
(\gamma_1 \varrho^s_{ie}))$. -/
theorem relaxation_time_ratio_eq_lam_mul {μ L ε σ1e ρse γ1 τ lam : ℝ}
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hρse : ρse ≠ 0) (hγ1 : γ1 ≠ 0)
    (hτ : τ ≠ 0) (hlam : thinFilmInvLam μ L ε ρse γ1 τ = 1 / lam) :
    τ / (L * μ / (ε ^ 3 * σ1e)) = lam * (ε ^ 2 * σ1e / (γ1 * ρse)) := by
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, div_zero, thinFilmInvLam_def] at hlam
    exact div_ne_zero (mul_ne_zero hL hμ)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hε hρse) hγ1) hτ) hlam
  rw [thinFilmInvLam_def] at hlam
  have hcross : L * μ * lam = ε * ρse * γ1 * τ := by
    field_simp [hε, hρse, hγ1, hτ, hlam_ne] at hlam; linarith
  field_simp [hL, hμ, hε, hσ1e, hρse, hγ1]
  linarith [congrArg (· * (ε ^ 3 * σ1e)) hcross]

/-- Second horizontal partial derivative $\partial_x^2 F(x, y, t)$ of a 2D bulk field. -/
noncomputable def bx2 (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (deriv (fun x' ↦ F x' y t)) x
theorem bx2_def (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bx2 F x y t = deriv (deriv (fun x' ↦ F x' y t)) x := by rfl
@[simp, grind =] theorem bx2_apply (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bx2 F x y t = deriv (deriv (fun x' ↦ F x' y t)) x := by rfl

/-- First temporal partial derivative $\partial_t F(x, y, t)$ of a 2D bulk field. -/
noncomputable def bt1 (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun t' ↦ F x y t') t
theorem bt1_def (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bt1 F x y t = deriv (fun t' ↦ F x y t') t := by rfl
@[simp, grind =] theorem bt1_apply (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bt1 F x y t = deriv (fun t' ↦ F x y t') t := by rfl

/-- Physical horizontal coordinate $x = L \overline{x}$. -/
def thinFilmPhysX (L xBar : ℝ) : ℝ := L * xBar
theorem thinFilmPhysX_def (L xBar : ℝ) : thinFilmPhysX L xBar = L * xBar := by rfl
@[simp, grind =] theorem thinFilmPhysX_apply (L xBar : ℝ) :
    thinFilmPhysX L xBar = L * xBar := by rfl

/-- Physical vertical coordinate $y = \varepsilon L \overline{y}$. -/
def thinFilmPhysY (ε L yBar : ℝ) : ℝ := ε * L * yBar
theorem thinFilmPhysY_def (ε L yBar : ℝ) : thinFilmPhysY ε L yBar = ε * L * yBar := by rfl
@[simp, grind =] theorem thinFilmPhysY_apply (ε L yBar : ℝ) :
    thinFilmPhysY ε L yBar = ε * L * yBar := by rfl

/-- Physical time coordinate $t = \frac{L \mu}{\varepsilon^3 \sigma_{1e}} \overline{t}$. -/
noncomputable def thinFilmPhysT (ε σ1e L μ tBar : ℝ) : ℝ := (L * μ / (ε ^ 3 * σ1e)) * tBar
theorem thinFilmPhysT_def (ε σ1e L μ tBar : ℝ) :
    thinFilmPhysT ε σ1e L μ tBar = (L * μ / (ε ^ 3 * σ1e)) * tBar := by rfl
@[simp, grind =] theorem thinFilmPhysT_apply (ε σ1e L μ tBar : ℝ) :
    thinFilmPhysT ε σ1e L μ tBar = (L * μ / (ε ^ 3 * σ1e)) * tBar := by rfl

/-- Physical horizontal liquid velocity $u = (\varepsilon^3 \sigma_{1e} / \mu) \overline{u}$. -/
noncomputable def thinFilmPhysU (ε σ1e L μ : ℝ) (uBar : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (ε ^ 3 * σ1e / μ) * uBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysU_def (ε σ1e L μ : ℝ) (uBar : ℝ → ℝ → ℝ → ℝ) :
    thinFilmPhysU ε σ1e L μ uBar = fun x y t ↦
      (ε ^ 3 * σ1e / μ) * uBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysU_apply (ε σ1e L μ : ℝ) (uBar : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : thinFilmPhysU ε σ1e L μ uBar x y t =
      (ε ^ 3 * σ1e / μ) * uBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Physical vertical liquid velocity $v = (\varepsilon^4 \sigma_{1e} / \mu) \overline{v}$. -/
noncomputable def thinFilmPhysV (ε σ1e L μ : ℝ) (vBar : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (ε ^ 4 * σ1e / μ) * vBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysV_def (ε σ1e L μ : ℝ) (vBar : ℝ → ℝ → ℝ → ℝ) :
    thinFilmPhysV ε σ1e L μ vBar = fun x y t ↦
      (ε ^ 4 * σ1e / μ) * vBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysV_apply (ε σ1e L μ : ℝ) (vBar : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : thinFilmPhysV ε σ1e L μ vBar x y t =
      (ε ^ 4 * σ1e / μ) * vBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Physical liquid pressure $p = (\varepsilon \sigma_{1e} / L) \overline{p}$. -/
noncomputable def thinFilmPhysP (ε σ1e L μ : ℝ) (pBar : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (ε * σ1e / L) * pBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysP_def (ε σ1e L μ : ℝ) (pBar : ℝ → ℝ → ℝ → ℝ) :
    thinFilmPhysP ε σ1e L μ pBar = fun x y t ↦
      (ε * σ1e / L) * pBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysP_apply (ε σ1e L μ : ℝ) (pBar : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : thinFilmPhysP ε σ1e L μ pBar x y t =
      (ε * σ1e / L) * pBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Physical film height $h(x, t) = \varepsilon L \overline{h}(x / L, \overline{t})$. -/
noncomputable def thinFilmPhysH (ε σ1e L μ : ℝ) (hBar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (ε * L) * hBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysH_def (ε σ1e L μ : ℝ) (hBar : ℝ → ℝ → ℝ) :
    thinFilmPhysH ε σ1e L μ hBar = fun x t ↦
      (ε * L) * hBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysH_apply (ε σ1e L μ : ℝ) (hBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    thinFilmPhysH ε σ1e L μ hBar x t = (ε * L) * hBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by
  rfl

/-- Physical horizontal interfacial velocity
$u^s_i(x, t) = (\varepsilon^3 \sigma_{1e} / \mu) \overline{u}^s_i(x / L, \overline{t})$. -/
noncomputable def thinFilmPhysUs (ε σ1e L μ : ℝ) (usBar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (ε ^ 3 * σ1e / μ) * usBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysUs_def (ε σ1e L μ : ℝ) (usBar : ℝ → ℝ → ℝ) :
    thinFilmPhysUs ε σ1e L μ usBar = fun x t ↦
      (ε ^ 3 * σ1e / μ) * usBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysUs_apply (ε σ1e L μ : ℝ) (usBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    thinFilmPhysUs ε σ1e L μ usBar x t =
      (ε ^ 3 * σ1e / μ) * usBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Physical vertical interfacial velocity
$v^s_i(x, t) = (\varepsilon^4 \sigma_{1e} / \mu) \overline{v}^s_i(x / L, \overline{t})$. -/
noncomputable def thinFilmPhysVs (ε σ1e L μ : ℝ) (vsBar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (ε ^ 4 * σ1e / μ) * vsBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysVs_def (ε σ1e L μ : ℝ) (vsBar : ℝ → ℝ → ℝ) :
    thinFilmPhysVs ε σ1e L μ vsBar = fun x t ↦
      (ε ^ 4 * σ1e / μ) * vsBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysVs_apply (ε σ1e L μ : ℝ) (vsBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    thinFilmPhysVs ε σ1e L μ vsBar x t =
      (ε ^ 4 * σ1e / μ) * vsBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Physical interfacial density
$\varrho^s_i(x, t) = \varrho^s_{ie} + (\varepsilon^2 \sigma_{1e} / \gamma_1) \zeta_i(x / L,
\overline{t})$. -/
noncomputable def thinFilmPhysRhoS (ρse ε σ1e γ1 L μ : ℝ) (ζBar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ρse + (ε ^ 2 * σ1e / γ1) * ζBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysRhoS_def (ρse ε σ1e γ1 L μ : ℝ) (ζBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    thinFilmPhysRhoS ρse ε σ1e γ1 L μ ζBar x t =
      ρse + (ε ^ 2 * σ1e / γ1) * ζBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysRhoS_apply (ρse ε σ1e γ1 L μ : ℝ) (ζBar : ℝ → ℝ → ℝ)
    (x t : ℝ) : thinFilmPhysRhoS ρse ε σ1e γ1 L μ ζBar x t =
      ρse + (ε ^ 2 * σ1e / γ1) * ζBar (x / L) ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Physical contact-point trajectory $\Lambda_i(t) = L \overline{\Lambda}_i(\overline{t})$. -/
noncomputable def thinFilmPhysContact (ε σ1e L μ : ℝ) (ΛBar : ℝ → ℝ) (t : ℝ) : ℝ :=
  L * ΛBar ((ε ^ 3 * σ1e / (L * μ)) * t)
theorem thinFilmPhysContact_def (ε σ1e L μ : ℝ) (ΛBar : ℝ → ℝ) (t : ℝ) :
    thinFilmPhysContact ε σ1e L μ ΛBar t = L * ΛBar ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl
@[simp, grind =] theorem thinFilmPhysContact_apply (ε σ1e L μ : ℝ) (ΛBar : ℝ → ℝ) (t : ℝ) :
    thinFilmPhysContact ε σ1e L μ ΛBar t = L * ΛBar ((ε ^ 3 * σ1e / (L * μ)) * t) := by rfl

/-- Rescaled dynamic contact-angle slope $\theta_d = \varepsilon \partial_{\overline{x}}
\overline{h}(\overline{x}, \overline{t})$. -/
noncomputable def thinFilmDynContactAngle (ε : ℝ) (hBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) : ℝ :=
  ε * dx1 hBar xBar tBar
theorem thinFilmDynContactAngle_def (ε : ℝ) (hBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    thinFilmDynContactAngle ε hBar xBar tBar = ε * dx1 hBar xBar tBar := by rfl
@[simp, grind =] theorem thinFilmDynContactAngle_apply (ε : ℝ) (hBar : ℝ → ℝ → ℝ)
    (xBar tBar : ℝ) : thinFilmDynContactAngle ε hBar xBar tBar = ε * dx1 hBar xBar tBar := by rfl

private lemma deriv_scale_div (s a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun z ↦ s * f (z / a)) x = (s / a) * deriv f (x / a) := by
  have hfun : (fun z ↦ s * f (z / a)) = fun z ↦ s * f (a⁻¹ * z) := by
    ext z; rw [div_eq_inv_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← div_eq_inv_mul]; ring

private lemma deriv2_scale_div (s a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun z ↦ s * f (z / a))) x = (s / a ^ 2) * deriv (deriv f) (x / a) := by
  have hd1 : deriv (fun z ↦ s * f (z / a)) = fun z ↦ (s / a) * deriv f (z / a) := by
    ext z; exact deriv_scale_div s a f z
  rw [hd1, deriv_scale_div]; ring

private lemma deriv_scale_mul (s c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun z ↦ s * f (c * z)) t = (s * c) * deriv f (c * t) := by
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]; ring

private lemma coord_bar_x {L : ℝ} (hL : L ≠ 0) (xBar : ℝ) : thinFilmPhysX L xBar / L = xBar := by
  rw [thinFilmPhysX_def]; exact mul_div_cancel_left₀ xBar hL

private lemma coord_bar_y {ε L : ℝ} (hε : ε ≠ 0) (hL : L ≠ 0) (yBar : ℝ) :
    thinFilmPhysY ε L yBar / (ε * L) = yBar := by
  rw [thinFilmPhysY_def]; exact mul_div_cancel_left₀ yBar (mul_ne_zero hε hL)

private lemma coord_bar_t {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hL : L ≠ 0)
    (hμ : μ ≠ 0) (tBar : ℝ) : (ε ^ 3 * σ1e / (L * μ)) * thinFilmPhysT ε σ1e L μ tBar = tBar := by
  rw [thinFilmPhysT_def]; field_simp [hε, hσ1e, hL, hμ]

private lemma bulkField_partials {S ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (FBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    let F : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      S * FBar (x / L) (y / (ε * L)) ((ε ^ 3 * σ1e / (L * μ)) * t)
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    F x y t = S * FBar xBar yBar tBar ∧
      bx1 F x y t = (S / L) * bx1 FBar xBar yBar tBar ∧
      by1 F x y t = (S / (ε * L)) * by1 FBar xBar yBar tBar ∧
      bt1 F x y t = (S * (ε ^ 3 * σ1e / (L * μ))) * bt1 FBar xBar yBar tBar ∧
      bx2 F x y t = (S / L ^ 2) * bx2 FBar xBar yBar tBar ∧
      by2 F x y t = (S / (ε * L) ^ 2) * by2 FBar xBar yBar tBar := by
  intro F x y t
  have hx := coord_bar_x hL xBar
  have hy := coord_bar_y hε hL yBar
  have ht := coord_bar_t hε hσ1e hL hμ tBar
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [F]; rw [hx, hy, ht]
  · rw [bx1_def]; dsimp only [F]; rw [deriv_scale_div S L (fun z ↦ FBar z (y / (ε * L))
      ((ε ^ 3 * σ1e / (L * μ)) * t)) x, hx, hy, ht, bx1_def]
  · rw [by1_def]; dsimp only [F]; rw [deriv_scale_div S (ε * L) (fun z ↦ FBar (x / L) z
      ((ε ^ 3 * σ1e / (L * μ)) * t)) y, hx, hy, ht, by1_def]
  · rw [bt1_def]; dsimp only [F]; rw [deriv_scale_mul S (ε ^ 3 * σ1e / (L * μ))
      (fun z ↦ FBar (x / L) (y / (ε * L)) z) t, hx, hy, ht, bt1_def]
  · rw [bx2_def]; dsimp only [F]; rw [deriv2_scale_div S L (fun z ↦ FBar z (y / (ε * L))
      ((ε ^ 3 * σ1e / (L * μ)) * t)) x, hx, hy, ht, bx2_def]
  · rw [by2_def]; dsimp only [F]; rw [deriv2_scale_div S (ε * L) (fun z ↦ FBar (x / L) z
      ((ε ^ 3 * σ1e / (L * μ)) * t)) y, hx, hy, ht, by2_def]

/-- Chain-rule evaluation and partial derivatives of `thinFilmPhysU`. -/
theorem thinFilmPhysU_partials {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    thinFilmPhysU ε σ1e L μ uBar x y t = (ε ^ 3 * σ1e / μ) * uBar xBar yBar tBar ∧
      bx1 (thinFilmPhysU ε σ1e L μ uBar) x y t =
        (ε ^ 3 * σ1e / (L * μ)) * bx1 uBar xBar yBar tBar ∧
      by1 (thinFilmPhysU ε σ1e L μ uBar) x y t =
        (ε ^ 2 * σ1e / (L * μ)) * by1 uBar xBar yBar tBar ∧
      bt1 (thinFilmPhysU ε σ1e L μ uBar) x y t =
        (ε ^ 6 * σ1e ^ 2 / (L * μ ^ 2)) * bt1 uBar xBar yBar tBar ∧
      bx2 (thinFilmPhysU ε σ1e L μ uBar) x y t =
        (ε ^ 3 * σ1e / (L ^ 2 * μ)) * bx2 uBar xBar yBar tBar ∧
      by2 (thinFilmPhysU ε σ1e L μ uBar) x y t =
        (ε * σ1e / (L ^ 2 * μ)) * by2 uBar xBar yBar tBar := by
  have h := bulkField_partials (S := ε ^ 3 * σ1e / μ) hε hσ1e hL hμ uBar xBar yBar tBar
  rw [← thinFilmPhysU_def] at h
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.1]; ring
  · rw [h.2.2.1]; field_simp [hε, hL, hμ]
  · rw [h.2.2.2.1]; ring
  · rw [h.2.2.2.2.1]; ring
  · rw [h.2.2.2.2.2]; field_simp [hε, hL, hμ]

/-- Chain-rule evaluation and partial derivatives of `thinFilmPhysV`. -/
theorem thinFilmPhysV_partials {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (vBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    thinFilmPhysV ε σ1e L μ vBar x y t = (ε ^ 4 * σ1e / μ) * vBar xBar yBar tBar ∧
      bx1 (thinFilmPhysV ε σ1e L μ vBar) x y t =
        (ε ^ 4 * σ1e / (L * μ)) * bx1 vBar xBar yBar tBar ∧
      by1 (thinFilmPhysV ε σ1e L μ vBar) x y t =
        (ε ^ 3 * σ1e / (L * μ)) * by1 vBar xBar yBar tBar ∧
      bt1 (thinFilmPhysV ε σ1e L μ vBar) x y t =
        (ε ^ 7 * σ1e ^ 2 / (L * μ ^ 2)) * bt1 vBar xBar yBar tBar ∧
      bx2 (thinFilmPhysV ε σ1e L μ vBar) x y t =
        (ε ^ 4 * σ1e / (L ^ 2 * μ)) * bx2 vBar xBar yBar tBar ∧
      by2 (thinFilmPhysV ε σ1e L μ vBar) x y t =
        (ε ^ 2 * σ1e / (L ^ 2 * μ)) * by2 vBar xBar yBar tBar := by
  have h := bulkField_partials (S := ε ^ 4 * σ1e / μ) hε hσ1e hL hμ vBar xBar yBar tBar
  rw [← thinFilmPhysV_def] at h
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.1]; ring
  · rw [h.2.2.1]; field_simp [hε, hL, hμ]
  · rw [h.2.2.2.1]; ring
  · rw [h.2.2.2.2.1]; ring
  · rw [h.2.2.2.2.2]; field_simp [hε, hL, hμ]

/-- Chain-rule evaluation and partial derivatives of `thinFilmPhysP`. -/
theorem thinFilmPhysP_partials {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    thinFilmPhysP ε σ1e L μ pBar x y t = (ε * σ1e / L) * pBar xBar yBar tBar ∧
      bx1 (thinFilmPhysP ε σ1e L μ pBar) x y t = (ε * σ1e / L ^ 2) * bx1 pBar xBar yBar tBar ∧
      by1 (thinFilmPhysP ε σ1e L μ pBar) x y t = (σ1e / L ^ 2) * by1 pBar xBar yBar tBar := by
  have h := bulkField_partials (S := ε * σ1e / L) hε hσ1e hL hμ pBar xBar yBar tBar
  rw [← thinFilmPhysP_def] at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2.1]; ring
  · rw [h.2.2.1]; field_simp [hε, hL]

/-- Chain-rule derivatives for `thinFilmPhysH`:
$\partial_x h = \varepsilon \partial_{\overline{x}} \overline{h}$ (`thinFilmDynContactAngle`),
$\partial_x^2 h = (\varepsilon / L) \partial_{\overline{x}}^2 \overline{h}$, and
$\partial_t h = (\varepsilon^4 \sigma_{1e} / \mu) \partial_{\overline{t}} \overline{h}$. -/
theorem thinFilmPhysH_partials {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    let x := thinFilmPhysX L xBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    thinFilmPhysH ε σ1e L μ hBar x t = thinFilmPhysY ε L (hBar xBar tBar) ∧
      dx1 (thinFilmPhysH ε σ1e L μ hBar) x t = thinFilmDynContactAngle ε hBar xBar tBar ∧
      dx2 (thinFilmPhysH ε σ1e L μ hBar) x t = (ε / L) * dx2 hBar xBar tBar ∧
      dt1 (thinFilmPhysH ε σ1e L μ hBar) x t = (ε ^ 4 * σ1e / μ) * dt1 hBar xBar tBar := by
  intro x t
  have hx := coord_bar_x hL xBar
  have ht := coord_bar_t hε hσ1e hL hμ tBar
  rw [thinFilmPhysH_def, thinFilmPhysY_def, thinFilmDynContactAngle_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [x, t]; rw [hx, ht]
  · rw [dx1_def, deriv_scale_div (ε * L) L (fun z ↦ hBar z ((ε ^ 3 * σ1e / (L * μ)) * t)) x,
      hx, ht, dx1_def]; field_simp [hL]
  · rw [dx2_def, deriv2_scale_div (ε * L) L (fun z ↦ hBar z ((ε ^ 3 * σ1e / (L * μ)) * t)) x,
      hx, ht, dx2_def]; field_simp [hL]
  · rw [dt1_def, deriv_scale_mul (ε * L) (ε ^ 3 * σ1e / (L * μ)) (fun z ↦ hBar (x / L) z) t,
      hx, ht, dt1_def]; field_simp [hL, hμ]

/-- Chain-rule velocity of the physical contact point:
$\partial_t \Lambda_i(t) = (\varepsilon^3 \sigma_{1e} / \mu) \partial_{\overline{t}}
\overline{\Lambda}_i(\overline{t})$. -/
theorem deriv_thinFilmPhysContact {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (ΛBar : ℝ → ℝ) (tBar : ℝ) :
    deriv (thinFilmPhysContact ε σ1e L μ ΛBar) (thinFilmPhysT ε σ1e L μ tBar) =
      (ε ^ 3 * σ1e / μ) * deriv ΛBar tBar := by
  have ht := coord_bar_t hε hσ1e hL hμ tBar
  have hd := deriv_scale_mul L (ε ^ 3 * σ1e / (L * μ)) ΛBar (thinFilmPhysT ε σ1e L μ tBar)
  change deriv (fun z ↦ L * ΛBar (ε ^ 3 * σ1e / (L * μ) * z)) (thinFilmPhysT ε σ1e L μ tBar) = _
  rw [hd, ht]; field_simp [hL, hμ]

/-! ### 2. Rescaled Differential Geometry and 2D Strain-Rate Contractions -/

/-- Exact rescaled liquid-inward unit normal $\mathbf{n}_1 = (1 + \varepsilon^2 (\partial_{\bar x}
\bar h)^2)^{-1/2} (\varepsilon \partial_{\bar x} \bar h, -1)$ on $y = h(x, t)$. -/
theorem rescaled_inwardNormal_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    graphInwardLiquidNormal2D
        (dx1 (thinFilmPhysH ε σ1e L μ hBar) (thinFilmPhysX L xBar)
          (thinFilmPhysT ε σ1e L μ tBar)) =
      (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2))⁻¹ • ![ε * dx1 hBar xBar tBar, -1] := by
  have hp := thinFilmPhysH_partials hε hσ1e hL hμ hBar xBar tBar
  rw [hp.2.1, thinFilmDynContactAngle_def, graphInwardLiquidNormal2D_def, mul_pow]

/-- Exact rescaled free-surface unit tangent $\boldsymbol{\tau} = (1 + \varepsilon^2
(\partial_{\bar x} \bar h)^2)^{-1/2} (1, \varepsilon \partial_{\bar x} \bar h)$ on $y = h(x, t)$. -/
theorem rescaled_unitTangent_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    graphUnitTangent2D
        (dx1 (thinFilmPhysH ε σ1e L μ hBar) (thinFilmPhysX L xBar)
          (thinFilmPhysT ε σ1e L μ tBar)) =
      (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2))⁻¹ • ![1, ε * dx1 hBar xBar tBar] := by
  have hp := thinFilmPhysH_partials hε hσ1e hL hμ hBar xBar tBar
  rw [hp.2.1, thinFilmDynContactAngle_def, graphUnitTangent2D_def, mul_pow]

/-- Exact rescaled planar curvature
$\kappa_\Sigma = \varepsilon \partial_{\bar x}^2 \bar h / (L (1 + \varepsilon^2 (\partial_{\bar x}
\bar h)^2)^{3/2})$ on $y = h(x, t)$. -/
theorem rescaled_curvature_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    graphCurvature2D
        (dx1 (thinFilmPhysH ε σ1e L μ hBar) (thinFilmPhysX L xBar)
          (thinFilmPhysT ε σ1e L μ tBar))
        (dx2 (thinFilmPhysH ε σ1e L μ hBar) (thinFilmPhysX L xBar)
          (thinFilmPhysT ε σ1e L μ tBar)) =
      ε * dx2 hBar xBar tBar / (L * (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) ^ 3) := by
  have hp := thinFilmPhysH_partials hε hσ1e hL hμ hBar xBar tBar
  rw [hp.2.1, hp.2.2.1, thinFilmDynContactAngle_def, graphCurvature2D_def, mul_pow]; ring

/-- Two-dimensional symmetric velocity gradient (rate-of-strain matrix) $\mathbb{D} \mathbf{v}^L$
of a bulk velocity field $(u, v)$ at $(x, y, t)$. -/
noncomputable def symmGrad2D (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![
    ![2 * bx1 u x y t, by1 u x y t + bx1 v x y t],
    ![by1 u x y t + bx1 v x y t, 2 * by1 v x y t]]
theorem symmGrad2D_def (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : symmGrad2D u v x y t = (1 / 2 : ℝ) •
    Matrix.of ![![2 * bx1 u x y t, by1 u x y t + bx1 v x y t],
      ![by1 u x y t + bx1 v x y t, 2 * by1 v x y t]] := by rfl
@[simp, grind =] theorem symmGrad2D_apply (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) (i j : Fin 2) :
    symmGrad2D u v x y t i j = (1 / 2 : ℝ) * (![![2 * bx1 u x y t, by1 u x y t + bx1 v x y t],
      ![by1 u x y t + bx1 v x y t, 2 * by1 v x y t]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Exact thin-film rescaling of the 2D rate-of-strain matrix $\mathbb{D} \mathbf{v}^L$. -/
theorem symmGrad2D_rescaled_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar vBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
        (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) =
      ((1 / 2 : ℝ) * (ε ^ 3 * σ1e / (L * μ))) • Matrix.of ![
        ![2 * bx1 uBar xBar yBar tBar,
          (1 / ε) * by1 uBar xBar yBar tBar + ε * bx1 vBar xBar yBar tBar],
        ![(1 / ε) * by1 uBar xBar yBar tBar + ε * bx1 vBar xBar yBar tBar,
          2 * by1 vBar xBar yBar tBar]] := by
  have hu := thinFilmPhysU_partials hε hσ1e hL hμ uBar xBar yBar tBar
  have hv := thinFilmPhysV_partials hε hσ1e hL hμ vBar xBar yBar tBar
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [symmGrad2D_apply, hu.2.1, hu.2.2.1, hv.2.1, hv.2.2.1, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      dsimp
      field_simp [hε, hL, hμ]

/-- Explicit $O(\varepsilon^2)$ remainder in the rescaled free-surface normal strain-rate
contraction. -/
noncomputable def normalStrainRemainder (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ε xBar yBar tBar : ℝ) : ℝ :=
  ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 * bx1 uBar xBar yBar tBar -
    ε ^ 2 * dx1 hBar xBar tBar * bx1 vBar xBar yBar tBar
theorem normalStrainRemainder_def (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ε xBar yBar tBar : ℝ) : normalStrainRemainder hBar uBar vBar ε xBar yBar tBar =
      ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 * bx1 uBar xBar yBar tBar -
        ε ^ 2 * dx1 hBar xBar tBar * bx1 vBar xBar yBar tBar := by rfl
@[simp, grind =] theorem normalStrainRemainder_apply (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (ε xBar yBar tBar : ℝ) :
    normalStrainRemainder hBar uBar vBar ε xBar yBar tBar =
      ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 * bx1 uBar xBar yBar tBar -
        ε ^ 2 * dx1 hBar xBar tBar * bx1 vBar xBar yBar tBar := by rfl

/-- Explicit $O(\varepsilon)$ remainder in the rescaled free-surface tangential strain-rate
contraction. -/
noncomputable def tangentialStrainRemainder (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ε xBar yBar tBar : ℝ) : ℝ :=
  ε * (-bx1 vBar xBar yBar tBar +
    2 * dx1 hBar xBar tBar * (bx1 uBar xBar yBar tBar - by1 vBar xBar yBar tBar) +
    (dx1 hBar xBar tBar) ^ 2 * by1 uBar xBar yBar tBar +
    ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 * bx1 vBar xBar yBar tBar)
theorem tangentialStrainRemainder_def (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ε xBar yBar tBar : ℝ) : tangentialStrainRemainder hBar uBar vBar ε xBar yBar tBar =
      ε * (-bx1 vBar xBar yBar tBar +
        2 * dx1 hBar xBar tBar * (bx1 uBar xBar yBar tBar - by1 vBar xBar yBar tBar) +
        (dx1 hBar xBar tBar) ^ 2 * by1 uBar xBar yBar tBar +
        ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 * bx1 vBar xBar yBar tBar) := by rfl
@[simp, grind =] theorem tangentialStrainRemainder_apply (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (ε xBar yBar tBar : ℝ) :
    tangentialStrainRemainder hBar uBar vBar ε xBar yBar tBar =
      ε * (-bx1 vBar xBar yBar tBar +
        2 * dx1 hBar xBar tBar * (bx1 uBar xBar yBar tBar - by1 vBar xBar yBar tBar) +
        (dx1 hBar xBar tBar) ^ 2 * by1 uBar xBar yBar tBar +
        ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 * bx1 vBar xBar yBar tBar) := by rfl

/-- Exact rescaled normal strain-rate contraction $[\mathbb{D} \mathbf{v}^L \cdot \mathbf{n}_1]
\cdot \mathbf{n}_1$ with explicit $O(\varepsilon^2)$ remainder `normalStrainRemainder`. -/
theorem rescaled_normal_traction_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (xBar yBar tBar : ℝ) :
    let n1 := graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar)
    let D := symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
      (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar)
    dotProduct (D *ᵥ n1) n1 =
      (ε ^ 3 * σ1e / (L * μ)) * (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar yBar tBar * dx1 hBar xBar tBar + by1 vBar xBar yBar tBar +
          normalStrainRemainder hBar uBar vBar ε xBar yBar tBar) := by
  intro n1 D
  have hpos : 0 < 1 + (ε * dx1 hBar xBar tBar) ^ 2 := by positivity
  have hpos' : 0 < 1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 := by positivity
  have hne : Real.sqrt (1 + (ε * dx1 hBar xBar tBar) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [D, n1]
  rw [symmGrad2D_rescaled_eq hε hσ1e hL hμ]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, graphInwardLiquidNormal2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    normalStrainRemainder_def]
  field_simp [hε, hL, hμ, hne, hpos'.ne']
  rw [Real.sq_sqrt hpos'.le]; ring

/-- Exact rescaled tangential strain-rate contraction $[\mathbb{D} \mathbf{v}^L \cdot \mathbf{n}_1]
\cdot \boldsymbol{\tau}$ with explicit $O(\varepsilon)$ remainder `tangentialStrainRemainder`. -/
theorem rescaled_tangential_traction_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (xBar yBar tBar : ℝ) :
    let n1 := graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar)
    let τ := graphUnitTangent2D (ε * dx1 hBar xBar tBar)
    let D := symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
      (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar)
    dotProduct (D *ᵥ n1) τ =
      (ε ^ 3 * σ1e / (L * μ)) * (1 / 2) * (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-(1 / ε) * by1 uBar xBar yBar tBar +
          tangentialStrainRemainder hBar uBar vBar ε xBar yBar tBar) := by
  intro n1 τ D
  have hpos : 0 < 1 + (ε * dx1 hBar xBar tBar) ^ 2 := by positivity
  have hpos' : 0 < 1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2 := by positivity
  have hne : Real.sqrt (1 + (ε * dx1 hBar xBar tBar) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [D, n1, τ]
  rw [symmGrad2D_rescaled_eq hε hσ1e hL hμ]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, graphInwardLiquidNormal2D_apply, graphUnitTangent2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, tangentialStrainRemainder_def]
  field_simp [hε, hL, hμ, hne, hpos'.ne']
  rw [Real.sq_sqrt hpos'.le]; ring

/-- Asymptotic limit as $\varepsilon \to 0^+$ of the normalized normal strain-rate contraction. -/
theorem tendsto_rescaled_normal_traction {σ1e L μ : ℝ} (hσ1e : σ1e ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0)
    (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    Tendsto (fun ε : ℝ ↦ (L * μ / (ε ^ 3 * σ1e)) *
        dotProduct (symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
          (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) *ᵥ
            graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar))
          (graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-by1 uBar xBar yBar tBar * dx1 hBar xBar tBar + by1 vBar xBar yBar tBar)) := by
  have hev : (fun ε : ℝ ↦ (L * μ / (ε ^ 3 * σ1e)) *
      dotProduct (symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
        (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) *ᵥ
          graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar))
        (graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar yBar tBar * dx1 hBar xBar tBar + by1 vBar xBar yBar tBar +
          normalStrainRemainder hBar uBar vBar ε xBar yBar tBar) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [rescaled_normal_traction_eq (ne_of_gt hε) hσ1e hL hμ]
    field_simp [ne_of_gt hε, hσ1e, hL, hμ]
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar yBar tBar * dx1 hBar xBar tBar + by1 vBar xBar yBar tBar +
          normalStrainRemainder hBar uBar vBar ε xBar yBar tBar)) 0 := by
    simp only [normalStrainRemainder_def]; fun_prop (disch := positivity)
  simpa [normalStrainRemainder_def] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic limit as $\varepsilon \to 0^+$ of the normalized tangential strain-rate contraction.
-/
theorem tendsto_rescaled_tangential_traction {σ1e L μ : ℝ} (hσ1e : σ1e ≠ 0) (hL : L ≠ 0)
    (hμ : μ ≠ 0) (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    Tendsto (fun ε : ℝ ↦ (2 * L * μ / (ε ^ 2 * σ1e)) *
        dotProduct (symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
          (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) *ᵥ
            graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar))
          (graphUnitTangent2D (ε * dx1 hBar xBar tBar)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-by1 uBar xBar yBar tBar)) := by
  have hev : (fun ε : ℝ ↦ (2 * L * μ / (ε ^ 2 * σ1e)) *
      dotProduct (symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
        (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) *ᵥ
          graphInwardLiquidNormal2D (ε * dx1 hBar xBar tBar))
        (graphUnitTangent2D (ε * dx1 hBar xBar tBar))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar yBar tBar +
          ε * tangentialStrainRemainder hBar uBar vBar ε xBar yBar tBar) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [rescaled_tangential_traction_eq (ne_of_gt hε) hσ1e hL hμ]
    field_simp [ne_of_gt hε, hσ1e, hL, hμ]
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar yBar tBar +
          ε * tangentialStrainRemainder hBar uBar vBar ε xBar yBar tBar)) 0 := by
    simp only [tangentialStrainRemainder_def]; fun_prop (disch := positivity)
  simpa [tangentialStrainRemainder_def] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sign-invariance of `scalarTangentialGrad2D` under replacing `graphOutwardNormal2D` with
`graphInwardLiquidNormal2D`. -/
theorem scalarTangentialGrad2D_graphInwardLiquidNormal2D (hx : ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (p : Fin 2 → ℝ) :
    scalarTangentialGrad2D (graphInwardLiquidNormal2D hx) f p =
      scalarTangentialGrad2D (graphOutwardNormal2D hx) f p := by
  have hproj : tangentProj2D (graphInwardLiquidNormal2D hx) =
      tangentProj2D (graphOutwardNormal2D hx) := by
    ext i j; rw [graphInwardLiquidNormal2D_eq_neg]; simp [tangentProj2D_apply]
  rw [scalarTangentialGrad2D_def, scalarTangentialGrad2D_def, hproj]

/-- Rescaled tangential surface-pressure gradient along $y = h(x, t)$:
$(\nabla_\tau p^s_1) \cdot \boldsymbol{\tau} =
(L \sqrt{1 + \varepsilon^2 (\partial_{\bar x} \bar h)^2})^{-1} \partial_{\bar x} \tilde{p}^s_1$. -/
theorem rescaled_tangentialGrad_ps1_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) {hBar ps1Bar : ℝ → ℝ → ℝ} {ps1Amb : (Fin 2 → ℝ) → ℝ}
    {xBar tBar : ℝ} (hh : DifferentiableAt ℝ (fun x' ↦ hBar x' tBar) xBar)
    (hps1 : DifferentiableAt ℝ ps1Amb ![thinFilmPhysX L xBar,
      thinFilmPhysH ε σ1e L μ hBar (thinFilmPhysX L xBar) (thinFilmPhysT ε σ1e L μ tBar)])
    (heq : ∀ ξ : ℝ,
      ps1Amb ![ξ, thinFilmPhysH ε σ1e L μ hBar ξ (thinFilmPhysT ε σ1e L μ tBar)] =
        ps1Bar (ξ / L) tBar) :
    let x := thinFilmPhysX L xBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    let hx := dx1 (thinFilmPhysH ε σ1e L μ hBar) x t
    dotProduct (scalarTangentialGrad2D (graphInwardLiquidNormal2D hx) ps1Amb
        ![x, thinFilmPhysH ε σ1e L μ hBar x t]) (graphUnitTangent2D hx) =
      (1 / (L * Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2))) * dx1 ps1Bar xBar tBar := by
  intro x t hx
  have hh_phys : DifferentiableAt ℝ (fun ξ ↦ thinFilmPhysH ε σ1e L μ hBar ξ t) x := by
    have ht_eq : (ε ^ 3 * σ1e / (L * μ)) * t = tBar := coord_bar_t hε hσ1e hL hμ tBar
    have hfun : (fun ξ ↦ thinFilmPhysH ε σ1e L μ hBar ξ t) =
        fun ξ ↦ (ε * L) * hBar (ξ / L) tBar := by ext ξ; simp only [thinFilmPhysH_apply, ht_eq]
    rw [hfun]
    have hh' : DifferentiableAt ℝ (fun z ↦ hBar z tBar) (x / L) := by
      rwa [show x / L = xBar from coord_bar_x hL xBar]
    exact (hh'.comp x (differentiableAt_id.div_const L)).const_mul (ε * L)
  rw [scalarTangentialGrad2D_graphInwardLiquidNormal2D]
  have hdot := dotProduct_scalarTangentialGrad2D_unitTangent (h := fun ξ ↦
    thinFilmPhysH ε σ1e L μ hBar ξ t) (f := ps1Amb) (x := x) hh_phys hps1
  have hdx_eq : deriv (fun ξ ↦ thinFilmPhysH ε σ1e L μ hBar ξ t) x = ε * dx1 hBar xBar tBar := by
    rw [← dx1_def, (thinFilmPhysH_partials hε hσ1e hL hμ hBar xBar tBar).2.1,
      thinFilmDynContactAngle_def]
  have hpull : (fun ξ ↦ ps1Amb ![ξ, thinFilmPhysH ε σ1e L μ hBar ξ t]) =
      fun ξ ↦ 1 * ps1Bar (ξ / L) tBar := by ext ξ; rw [heq ξ, one_mul]
  have hd_ps1 : deriv (fun ξ ↦ ps1Amb ![ξ, thinFilmPhysH ε σ1e L μ hBar ξ t]) x =
      (1 / L) * dx1 ps1Bar xBar tBar := by
    rw [hpull, deriv_scale_div 1 L (fun z ↦ ps1Bar z tBar) x, coord_bar_x hL xBar, dx1_def]
  have hsub : hx = deriv (fun ξ ↦ thinFilmPhysH ε σ1e L μ hBar ξ t) x := by
    dsimp only [hx]; rw [dx1_def]
  rw [hsub, hdot, hdx_eq, hd_ps1, mul_pow]; ring

/-- Flat-substrate geometric and shear-traction identities on $\overline{y} = 0$:
$\mathbf{n}_2 = (0, 1)$, $\boldsymbol{\tau} = (1, 0)$, $\kappa_\Sigma = 0$, and
$[\mathbb{D} \mathbf{v}^L \cdot \mathbf{n}_2] \cdot \boldsymbol{\tau} =
\frac{1}{2} \frac{\varepsilon^3 \sigma_{1e}}{L \mu} (\varepsilon^{-1} \partial_{\bar y} \bar u +
\varepsilon \partial_{\bar x} \bar v)$. -/
theorem flat_substrate_shear_traction_eq {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar vBar : ℝ → ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    graphOutwardNormal2D 0 = ![0, 1] ∧ graphUnitTangent2D 0 = ![1, 0] ∧
      graphCurvature2D 0 0 = 0 ∧
      dotProduct (symmGrad2D (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
          (thinFilmPhysX L xBar) 0 (thinFilmPhysT ε σ1e L μ tBar) *ᵥ ![0, 1]) ![1, 0] =
        (1 / 2) * (ε ^ 3 * σ1e / (L * μ)) *
          ((1 / ε) * by1 uBar xBar 0 tBar + ε * bx1 vBar xBar 0 tBar) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [graphOutwardNormal2D_apply]
  · ext i; fin_cases i <;> simp [graphUnitTangent2D_apply]
  · simp [graphCurvature2D_apply]
  · have hs := symmGrad2D_rescaled_eq hε hσ1e hL hμ uBar vBar xBar 0 tBar
    rw [thinFilmPhysY_apply, mul_zero] at hs
    rw [hs]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### 3. Rescaled Bulk Navier--Stokes, Reynolds-Number Discrepancy, and $\varepsilon \to 0^+$ -/

/-- Exact scale invariance of two-dimensional bulk incompressibility:
$\partial_x u + \partial_y v = 0 \leftrightarrow \partial_{\bar x} \bar u +
\partial_{\bar y} \bar v = 0$. -/
theorem phys_incompressibility_iff_rescaled {ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar vBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    bx1 (thinFilmPhysU ε σ1e L μ uBar) x y t + by1 (thinFilmPhysV ε σ1e L μ vBar) x y t = 0 ↔
      bx1 uBar xBar yBar tBar + by1 vBar xBar yBar tBar = 0 := by
  intro x y t
  have hu := (thinFilmPhysU_partials hε hσ1e hL hμ uBar xBar yBar tBar).2.1
  have hv := (thinFilmPhysV_partials hε hσ1e hL hμ vBar xBar yBar tBar).2.2.1
  have hsum : bx1 (thinFilmPhysU ε σ1e L μ uBar) x y t +
      by1 (thinFilmPhysV ε σ1e L μ vBar) x y t =
      (ε ^ 3 * σ1e / (L * μ)) * (bx1 uBar xBar yBar tBar + by1 vBar xBar yBar tBar) := by
    dsimp only [x, y, t]; rw [hu, hv]; field_simp [hε, hL, hμ]
  rw [hsum, mul_eq_zero,
    or_iff_right (div_ne_zero (mul_ne_zero (pow_ne_zero 3 hε) hσ1e) (mul_ne_zero hL hμ))]

/-- Dimensional horizontal 2D Navier--Stokes residual. -/
noncomputable def physNavierStokesXResidual (ρL μ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  ρL * (bt1 u x y t + u x y t * bx1 u x y t + v x y t * by1 u x y t) -
    (μ * (bx2 u x y t + by2 u x y t) - bx1 p x y t)
theorem physNavierStokesXResidual_def (ρL μ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    physNavierStokesXResidual ρL μ u v p x y t =
      ρL * (bt1 u x y t + u x y t * bx1 u x y t + v x y t * by1 u x y t) -
        (μ * (bx2 u x y t + by2 u x y t) - bx1 p x y t) := by rfl
@[simp, grind =] theorem physNavierStokesXResidual_apply (ρL μ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : physNavierStokesXResidual ρL μ u v p x y t =
      ρL * (bt1 u x y t + u x y t * bx1 u x y t + v x y t * by1 u x y t) -
        (μ * (bx2 u x y t + by2 u x y t) - bx1 p x y t) := by rfl

/-- Dimensional vertical 2D Navier--Stokes residual. -/
noncomputable def physNavierStokesYResidual (ρL μ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  ρL * (bt1 v x y t + u x y t * bx1 v x y t + v x y t * by1 v x y t) -
    (μ * (bx2 v x y t + by2 v x y t) - by1 p x y t)
theorem physNavierStokesYResidual_def (ρL μ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    physNavierStokesYResidual ρL μ u v p x y t =
      ρL * (bt1 v x y t + u x y t * bx1 v x y t + v x y t * by1 v x y t) -
        (μ * (bx2 v x y t + by2 v x y t) - by1 p x y t) := by rfl
@[simp, grind =] theorem physNavierStokesYResidual_apply (ρL μ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : physNavierStokesYResidual ρL μ u v p x y t =
      ρL * (bt1 v x y t + u x y t * bx1 v x y t + v x y t * by1 v x y t) -
        (μ * (bx2 v x y t + by2 v x y t) - by1 p x y t) := by rfl

/-- Derived dimensionless Reynolds number
$\mathrm{Re}_{\mathrm{derived}} = \varrho^L \varepsilon^3 \sigma_{1e} L / \mu^2$ multiplying
the inertial terms in the rescaled horizontal Navier--Stokes equation. -/
noncomputable def thinFilmReynoldsDerived (ρL ε σ1e L μ : ℝ) : ℝ :=
  ρL * ε ^ 3 * σ1e * L / μ ^ 2
theorem thinFilmReynoldsDerived_def (ρL ε σ1e L μ : ℝ) :
    thinFilmReynoldsDerived ρL ε σ1e L μ = ρL * ε ^ 3 * σ1e * L / μ ^ 2 := by rfl
@[simp, grind =] theorem thinFilmReynoldsDerived_apply (ρL ε σ1e L μ : ℝ) :
    thinFilmReynoldsDerived ρL ε σ1e L μ = ρL * ε ^ 3 * σ1e * L / μ ^ 2 := by rfl

/-- Printed source expression $\mathrm{Re}_{\mathrm{source}} = \mu^2 / (\varrho^L \varepsilon^3
\sigma_{1e} L)$, the reciprocal of `thinFilmReynoldsDerived` (Section 3.1.1 erratum). -/
noncomputable def thinFilmReynoldsSource (ρL ε σ1e L μ : ℝ) : ℝ :=
  μ ^ 2 / (ρL * ε ^ 3 * σ1e * L)
theorem thinFilmReynoldsSource_def (ρL ε σ1e L μ : ℝ) :
    thinFilmReynoldsSource ρL ε σ1e L μ = μ ^ 2 / (ρL * ε ^ 3 * σ1e * L) := by rfl
@[simp, grind =] theorem thinFilmReynoldsSource_apply (ρL ε σ1e L μ : ℝ) :
    thinFilmReynoldsSource ρL ε σ1e L μ = μ ^ 2 / (ρL * ε ^ 3 * σ1e * L) := by rfl

/-- Reciprocal relation `thinFilmReynoldsSource * thinFilmReynoldsDerived = 1`. -/
theorem thinFilmReynoldsSource_mul_derived {ρL ε σ1e L μ : ℝ}
    (hρL : ρL ≠ 0) (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) :
    thinFilmReynoldsSource ρL ε σ1e L μ * thinFilmReynoldsDerived ρL ε σ1e L μ = 1 := by
  rw [thinFilmReynoldsSource_def, thinFilmReynoldsDerived_def]
  field_simp [hρL, hε, hσ1e, hL, hμ]

/-- Discrepancy criterion: `thinFilmReynoldsSource ≠ thinFilmReynoldsDerived` whenever
$\varrho^L \varepsilon^3 \sigma_{1e} L \neq \mu^2$. -/
theorem thinFilmReynoldsSource_ne_derived {ρL ε σ1e L μ : ℝ}
    (hρL : 0 < ρL) (hε : 0 < ε) (hσ1e : 0 < σ1e) (hL : 0 < L) (hμ : 0 < μ)
    (hne : ρL * ε ^ 3 * σ1e * L ≠ μ ^ 2) :
    thinFilmReynoldsSource ρL ε σ1e L μ ≠ thinFilmReynoldsDerived ρL ε σ1e L μ := by
  intro heq; rw [thinFilmReynoldsSource_def, thinFilmReynoldsDerived_def] at heq
  have h1 : 0 < ρL * ε ^ 3 * σ1e * L := by positivity
  have h2 : 0 < μ ^ 2 := by positivity
  have hsq : (μ ^ 2) ^ 2 = (ρL * ε ^ 3 * σ1e * L) ^ 2 := by
    field_simp [h1.ne', h2.ne'] at heq; linarith
  exact hne (sq_eq_sq₀ h2.le h1.le |>.mp hsq).symm

/-- Explicit positive-parameter counterexample ($\varrho^L = 2, \varepsilon = \sigma_{1e} = L =
\mu = 1$) refuting `thinFilmReynoldsSource = thinFilmReynoldsDerived`. -/
theorem exists_counterexample_thinFilmReynolds :
    0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧
      thinFilmReynoldsSource 2 1 1 1 1 = 1 / 2 ∧ thinFilmReynoldsDerived 2 1 1 1 1 = 2 ∧
      thinFilmReynoldsSource 2 1 1 1 1 ≠ thinFilmReynoldsDerived 2 1 1 1 1 := by
  rw [thinFilmReynoldsSource_def, thinFilmReynoldsDerived_def]; norm_num

/-- Exact derivation of the rescaled horizontal Navier--Stokes equation from
`physNavierStokesXResidual`, obtaining `thinFilmReynoldsDerived`. -/
theorem physNavierStokesXResidual_rescaled_eq {ρL ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    physNavierStokesXResidual ρL μ
        (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
        (thinFilmPhysP ε σ1e L μ pBar)
        (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) =
      (ε ^ 3 * σ1e / L ^ 2) *
        (thinFilmReynoldsDerived ρL ε σ1e L μ *
            (bt1 uBar xBar yBar tBar + uBar xBar yBar tBar * bx1 uBar xBar yBar tBar +
              vBar xBar yBar tBar * by1 uBar xBar yBar tBar) -
          ((bx2 uBar xBar yBar tBar + (1 / ε ^ 2) * by2 uBar xBar yBar tBar) -
            (1 / ε ^ 2) * bx1 pBar xBar yBar tBar)) := by
  have hu := thinFilmPhysU_partials hε hσ1e hL hμ uBar xBar yBar tBar
  have hv := thinFilmPhysV_partials hε hσ1e hL hμ vBar xBar yBar tBar
  have hp := thinFilmPhysP_partials hε hσ1e hL hμ pBar xBar yBar tBar
  rw [physNavierStokesXResidual_def, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1,
    hu.2.2.2.2.2, hv.1, hp.2.1, thinFilmReynoldsDerived_def]
  field_simp [hε, hL, hμ]

/-- Exact derivation of the rescaled vertical Navier--Stokes equation from
`physNavierStokesYResidual`. -/
theorem physNavierStokesYResidual_rescaled_eq {ρL ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    physNavierStokesYResidual ρL μ
        (thinFilmPhysU ε σ1e L μ uBar) (thinFilmPhysV ε σ1e L μ vBar)
        (thinFilmPhysP ε σ1e L μ pBar)
        (thinFilmPhysX L xBar) (thinFilmPhysY ε L yBar) (thinFilmPhysT ε σ1e L μ tBar) =
      (σ1e / L ^ 2) *
        (by1 pBar xBar yBar tBar - ε ^ 2 * by2 vBar xBar yBar tBar -
          ε ^ 4 * bx2 vBar xBar yBar tBar +
          ε ^ 4 * thinFilmReynoldsDerived ρL ε σ1e L μ *
            (bt1 vBar xBar yBar tBar + uBar xBar yBar tBar * bx1 vBar xBar yBar tBar +
              vBar xBar yBar tBar * by1 vBar xBar yBar tBar)) := by
  have hu := thinFilmPhysU_partials hε hσ1e hL hμ uBar xBar yBar tBar
  have hv := thinFilmPhysV_partials hε hσ1e hL hμ vBar xBar yBar tBar
  have hp := thinFilmPhysP_partials hε hσ1e hL hμ pBar xBar yBar tBar
  rw [physNavierStokesYResidual_def, hu.1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
    hv.2.2.2.2.2, hp.2.2, thinFilmReynoldsDerived_def]
  field_simp [hε, hL, hμ]; ring

/-- Normalized ($\times \varepsilon^2$) rescaled horizontal Navier--Stokes residual. -/
noncomputable def rescaledNavierStokesXResidual (Re ε : ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (xBar yBar tBar : ℝ) : ℝ :=
  (ε ^ 2 * bx2 uBar xBar yBar tBar + by2 uBar xBar yBar tBar - bx1 pBar xBar yBar tBar) -
    ε ^ 2 * Re * (bt1 uBar xBar yBar tBar + uBar xBar yBar tBar * bx1 uBar xBar yBar tBar +
      vBar xBar yBar tBar * by1 uBar xBar yBar tBar)
theorem rescaledNavierStokesXResidual_def (Re ε : ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (xBar yBar tBar : ℝ) : rescaledNavierStokesXResidual Re ε uBar vBar pBar xBar yBar tBar =
      (ε ^ 2 * bx2 uBar xBar yBar tBar + by2 uBar xBar yBar tBar - bx1 pBar xBar yBar tBar) -
        ε ^ 2 * Re * (bt1 uBar xBar yBar tBar + uBar xBar yBar tBar * bx1 uBar xBar yBar tBar +
          vBar xBar yBar tBar * by1 uBar xBar yBar tBar) := by rfl
@[simp, grind =] theorem rescaledNavierStokesXResidual_apply (Re ε : ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    rescaledNavierStokesXResidual Re ε uBar vBar pBar xBar yBar tBar =
      (ε ^ 2 * bx2 uBar xBar yBar tBar + by2 uBar xBar yBar tBar - bx1 pBar xBar yBar tBar) -
        ε ^ 2 * Re * (bt1 uBar xBar yBar tBar + uBar xBar yBar tBar * bx1 uBar xBar yBar tBar +
          vBar xBar yBar tBar * by1 uBar xBar yBar tBar) := by rfl

/-- Normalized ($\times 1$) rescaled vertical Navier--Stokes residual. -/
noncomputable def rescaledNavierStokesYResidual (Re ε : ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (xBar yBar tBar : ℝ) : ℝ :=
  by1 pBar xBar yBar tBar - ε ^ 2 * by2 vBar xBar yBar tBar - ε ^ 4 * bx2 vBar xBar yBar tBar +
    ε ^ 4 * Re * (bt1 vBar xBar yBar tBar + uBar xBar yBar tBar * bx1 vBar xBar yBar tBar +
      vBar xBar yBar tBar * by1 vBar xBar yBar tBar)
theorem rescaledNavierStokesYResidual_def (Re ε : ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (xBar yBar tBar : ℝ) : rescaledNavierStokesYResidual Re ε uBar vBar pBar xBar yBar tBar =
      by1 pBar xBar yBar tBar - ε ^ 2 * by2 vBar xBar yBar tBar -
        ε ^ 4 * bx2 vBar xBar yBar tBar +
        ε ^ 4 * Re * (bt1 vBar xBar yBar tBar + uBar xBar yBar tBar * bx1 vBar xBar yBar tBar +
          vBar xBar yBar tBar * by1 vBar xBar yBar tBar) := by rfl
@[simp, grind =] theorem rescaledNavierStokesYResidual_apply (Re ε : ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    rescaledNavierStokesYResidual Re ε uBar vBar pBar xBar yBar tBar =
      by1 pBar xBar yBar tBar - ε ^ 2 * by2 vBar xBar yBar tBar -
        ε ^ 4 * bx2 vBar xBar yBar tBar +
        ε ^ 4 * Re * (bt1 vBar xBar yBar tBar + uBar xBar yBar tBar * bx1 vBar xBar yBar tBar +
          vBar xBar yBar tBar * by1 vBar xBar yBar tBar) := by rfl

/-- Exact bridge between dimensional Navier--Stokes residuals and
`rescaledNavierStokesXResidual`, `rescaledNavierStokesYResidual`. -/
theorem physNavierStokes_iff_rescaled {ρL ε σ1e L μ : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0)
    (hL : L ≠ 0) (hμ : μ ≠ 0) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    let u := thinFilmPhysU ε σ1e L μ uBar
    let v := thinFilmPhysV ε σ1e L μ vBar
    let p := thinFilmPhysP ε σ1e L μ pBar
    (-(L ^ 2 / (ε * σ1e)) * physNavierStokesXResidual ρL μ u v p x y t =
      rescaledNavierStokesXResidual (thinFilmReynoldsDerived ρL ε σ1e L μ) ε
        uBar vBar pBar xBar yBar tBar) ∧
    ((L ^ 2 / σ1e) * physNavierStokesYResidual ρL μ u v p x y t =
      rescaledNavierStokesYResidual (thinFilmReynoldsDerived ρL ε σ1e L μ) ε
        uBar vBar pBar xBar yBar tBar) := by
  intro x y t u v p
  refine ⟨?_, ?_⟩
  · dsimp only [x, y, t, u, v, p]
    rw [physNavierStokesXResidual_rescaled_eq hε hσ1e hL hμ, rescaledNavierStokesXResidual_def]
    field_simp [hε, hσ1e, hL]; ring
  · dsimp only [x, y, t, u, v, p]
    rw [physNavierStokesYResidual_rescaled_eq hε hσ1e hL hμ, rescaledNavierStokesYResidual_def]
    field_simp [hσ1e, hL]

/-- Convergence of the rescaled horizontal and vertical Navier--Stokes residuals as
$\varepsilon \to 0^+$ when $\varepsilon^2 \mathrm{Re}(\varepsilon) \to 0$. -/
theorem tendsto_rescaledNavierStokes_bulk {Re : ℝ → ℝ}
    (hRe : Tendsto (fun ε : ℝ ↦ ε ^ 2 * Re ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    Tendsto (fun ε : ℝ ↦ rescaledNavierStokesXResidual (Re ε) ε uBar vBar pBar xBar yBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (by2 uBar xBar yBar tBar - bx1 pBar xBar yBar tBar)) ∧
    Tendsto (fun ε : ℝ ↦ rescaledNavierStokesYResidual (Re ε) ε uBar vBar pBar xBar yBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (by1 pBar xBar yBar tBar)) := by
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto
  have ht2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht0.pow 2
  have ht4 : Tendsto (fun ε : ℝ ↦ ε ^ 4) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht0.pow 4
  refine ⟨?_, ?_⟩
  · simp only [rescaledNavierStokesXResidual_def]
    have h1 := ((ht2.mul (tendsto_const_nhds (x := bx2 uBar xBar yBar tBar))).add
      (tendsto_const_nhds (x := by2 uBar xBar yBar tBar))).sub
      (tendsto_const_nhds (x := bx1 pBar xBar yBar tBar))
    have h2 := hRe.mul (tendsto_const_nhds (x := bt1 uBar xBar yBar tBar +
      uBar xBar yBar tBar * bx1 uBar xBar yBar tBar +
      vBar xBar yBar tBar * by1 uBar xBar yBar tBar))
    simpa using h1.sub h2
  · have hfun : (fun ε : ℝ ↦ rescaledNavierStokesYResidual (Re ε) ε uBar vBar pBar xBar yBar tBar) =
        fun ε : ℝ ↦ by1 pBar xBar yBar tBar - ε ^ 2 * by2 vBar xBar yBar tBar -
          ε ^ 4 * bx2 vBar xBar yBar tBar +
          ε ^ 2 * (ε ^ 2 * Re ε) *
            (bt1 vBar xBar yBar tBar + uBar xBar yBar tBar * bx1 vBar xBar yBar tBar +
              vBar xBar yBar tBar * by1 vBar xBar yBar tBar) := by
      ext ε; rw [rescaledNavierStokesYResidual_def]; ring
    rw [hfun]
    have h1 := ((tendsto_const_nhds (x := by1 pBar xBar yBar tBar)).sub
      (ht2.mul (tendsto_const_nhds (x := by2 vBar xBar yBar tBar)))).sub
      (ht4.mul (tendsto_const_nhds (x := bx2 vBar xBar yBar tBar)))
    have h2 := (ht2.mul hRe).mul (tendsto_const_nhds (x := bt1 vBar xBar yBar tBar +
      uBar xBar yBar tBar * bx1 vBar xBar yBar tBar +
      vBar xBar yBar tBar * by1 vBar xBar yBar tBar))
    simpa using h1.add h2

/-- For fixed $\sigma_{1e}$, $\varepsilon^2 \mathrm{Re}_{\mathrm{derived}} \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_sq_mul_thinFilmReynoldsDerived (ρL σ1e L μ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * thinFilmReynoldsDerived ρL ε σ1e L μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ 2 * thinFilmReynoldsDerived ρL ε σ1e L μ) 0 := by
    simp only [thinFilmReynoldsDerived_def]; fun_prop
  simpa [thinFilmReynoldsDerived_def] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2112_12406

end
