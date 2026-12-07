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

public import Papers.arxiv_2112_12406.ConservationLaws
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Fourier Heat Conduction, High-Conductivity Asymptotics, and the Isothermal Limit

This module formalizes the constitutive Fourier heat flux laws, nondimensional conduction numbers,
high-conductivity asymptotic reductions, and the three-dimensional nonlinear elliptic transmission
theorem establishing constancy of temperature across the liquid and solid phases in the isothermal
limit of Ghosh, Niethammer, and Velázquez (`arXiv:2112.12406v4`).

All results are proved under standard Lean axioms on `Fin 3 → ℝ` and on genuine compact
smooth-boundary domains `TauCeti.PDE.IsCompactSmoothDomain` in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2112_12406.fourierBulkHeatFlux`,
  `Papers.arxiv_2112_12406.fourierSurfaceHeatFlux`,
  `Papers.arxiv_2112_12406.isothermalTempAnsatz`,
  `Papers.arxiv_2112_12406.liquidConductionNumber`,
  `Papers.arxiv_2112_12406.solidConductionNumber`,
  `Papers.arxiv_2112_12406.idealGas_volumetric_internalEnergy_eq`: bulk and interfacial Fourier
  heat fluxes `-(a / T²) ∇T` and `-(a^s / T²) ∇_τ T` (with inverse-temperature gradient forms),
  asymptotic temperature ansatz `T₀ (1 + θ^L / ã^L)`, liquid and solid conduction numbers
  `ã^L, ã^S` with positivity and component ratio bounds, and the monoatomic ideal-gas identity
  `ρ^G u^G = (3/2) p^G`.
* `Papers.arxiv_2112_12406.bulkInternalEnergyResidual`,
  `Papers.arxiv_2112_12406.solid_energy_of_rigidVelocity`,
  `Papers.arxiv_2112_12406.liquidSolidEnergyResidual`,
  `Papers.arxiv_2112_12406.liquidGasEnergyResidual`,
  `Papers.arxiv_2112_12406.gasSolidEnergyResidual`: bulk and interfacial thermal balance
  residuals, exact rigid-solid simplification of the solid internal energy equation, and
  `a^L → +∞`, `a^S → +∞` convergence (`Filter.Tendsto ... atTop (𝓝 0)`) to the bulk nonlinear
  heat equations, liquid-solid flux continuity, and homogeneous Neumann boundary conditions.
* `Papers.arxiv_2112_12406.IsNonlinearHeatHarmonicOn`,
  `Papers.arxiv_2112_12406.divVec_neg_div_cube_smul_gradient`,
  `Papers.arxiv_2112_12406.isothermal_transmission_energy_identity`,
  `Papers.arxiv_2112_12406.isothermal_transmission_eq_const`: stationary nonlinear heat
  operator on `EuclideanSpace ℝ (Fin 3)` (equivalent to `ambientDivVec` via
  `ofEuclidean3`/`toEuclidean3`), key weighted divergence identity, coupled two-domain Gauss–Green
  energy identity, and global constancy `TL ≡ T₀` on `ΩL` and `TS ≡ T₀` on `ΩS` for `T₀ > 0`.
* `Papers.arxiv_2112_12406.exists_spherical_isothermal_transmission_domain`,
  `Papers.arxiv_2112_12406.exists_spherical_isothermal_transmission_solution`,
  `Papers.arxiv_2112_12406.exists_nonconstant_radial_nonlinearHeatHarmonicOn`: three-dimensional
  ball-and-spherical-shell geometric and PDE witnesses together with a non-constant radial
  nonlinear-heat-harmonic field on the spherical shell when the outer Neumann condition is dropped.

## Source correspondence

* `Revision_new.tex`, Section 2.1.1 (`(2.2)`, lines 198–204): continuity of temperature across
  phase interfaces.
* `Revision_new.tex`, Section 2.3.2 (`(2.54)`–`(2.55)`, lines 665–672): bulk and surface Fourier
  heat flux laws `J_q = -(a / T²) ∇_x T` and `J^s_{q,i} = -(a^s_i / T²) ∇_τ T`.
* `Revision_new.tex`, Section 2.3.4 (`(2.82)`, line 873; lines 863–955):
  temperature ansatz, liquid and solid conduction numbers, high-conductivity asymptotic limits,
  ideal-gas internal energy relation, rigid-solid heat advection-conduction reduction, and
  constancy of temperature in the liquid and solid phases.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

/-! ### 1. Fourier Heat Fluxes, Isothermal Ansatz, Conduction Numbers, and Ideal-Gas Law -/

section FourierAndConduction

/-- Bulk Fourier heat flux `J_q(x) = -(a / T(x)²) ∇_x T(x)` with thermal conductivity `a`. -/
def fourierBulkHeatFlux (a : ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(a / (T x) ^ 2)) • ambientGrad T x
theorem fourierBulkHeatFlux_def (a : ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    fourierBulkHeatFlux a T x = (-(a / (T x) ^ 2)) • ambientGrad T x := by rfl
@[simp, grind =] theorem fourierBulkHeatFlux_apply (a : ℝ) (T : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    fourierBulkHeatFlux a T x i = -(a / (T x) ^ 2) * ambientGrad T x i := by rfl

/-- Ambient gradient of `T⁻¹`: `∇_x(T⁻¹)(x) = -(T(x)²)⁻¹ ∇_x T(x)`. -/
theorem ambientGrad_inv {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    ambientGrad (fun y ↦ (T y)⁻¹) x = -((T x) ^ 2)⁻¹ • ambientGrad T x := by
  have hinv : HasFDerivAt (fun y ↦ (T y)⁻¹) (-((T x) ^ 2)⁻¹ • fderiv ℝ T x) x :=
    (hasDerivAt_inv hT0).comp_hasFDerivAt x hT.hasFDerivAt
  ext i; rw [ambientGrad_apply, hinv.fderiv]; simp [ambientGrad_apply, smul_eq_mul]

/-- Ambient gradient of `-T⁻¹`: `∇_x(-T⁻¹)(x) = (T(x)²)⁻¹ ∇_x T(x)`. -/
theorem ambientGrad_neg_inv {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    ambientGrad (fun y ↦ -(T y)⁻¹) x = ((T x) ^ 2)⁻¹ • ambientGrad T x := by
  have hinv : HasFDerivAt (fun y ↦ -(T y)⁻¹) (((T x) ^ 2)⁻¹ • fderiv ℝ T x) x :=
    (((hasDerivAt_inv hT0).comp_hasFDerivAt x hT.hasFDerivAt).neg).congr_fderiv (by simp)
  ext i; rw [ambientGrad_apply, hinv.fderiv]; simp [ambientGrad_apply, smul_eq_mul]

/-- Unconditional factored form `fourierBulkHeatFlux a T x = (-a) • (T(x)⁻² • ∇_x T(x))`. -/
theorem fourierBulkHeatFlux_eq_neg_smul_invSq (a : ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    fourierBulkHeatFlux a T x = (-a) • (((T x) ^ 2)⁻¹ • ambientGrad T x) := by
  rw [fourierBulkHeatFlux_def, smul_smul]; congr 1; ring

/-- Onsager force-flux equivalence `fourierBulkHeatFlux a T x = a • ∇_x(T⁻¹)(x)`. -/
theorem fourierBulkHeatFlux_eq_smul_ambientGrad_inv (a : ℝ) {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    fourierBulkHeatFlux a T x = a • ambientGrad (fun y ↦ (T y)⁻¹) x := by
  rw [fourierBulkHeatFlux_def, ambientGrad_inv hT hT0, smul_smul]; congr 1; ring

/-- Inverse-temperature flux identity `fourierBulkHeatFlux a T x = (-a) • ∇_x(-T⁻¹)(x)`. -/
theorem fourierBulkHeatFlux_eq_smul_ambientGrad_neg_inv (a : ℝ) {T : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    fourierBulkHeatFlux a T x = (-a) • ambientGrad (fun y ↦ -(T y)⁻¹) x := by
  rw [fourierBulkHeatFlux_eq_neg_smul_invSq, ambientGrad_neg_inv hT hT0]

/-- Normal component of the bulk Fourier heat flux:
`J_q(x) ⬝ᵥ n = -(a / T(x)²) (∇_x T(x) ⬝ᵥ n)`. -/
theorem dotProduct_fourierBulkHeatFlux (a : ℝ) (T : (Fin 3 → ℝ) → ℝ) (x n : Fin 3 → ℝ) :
    dotProduct (fourierBulkHeatFlux a T x) n = -(a / (T x) ^ 2) * dotProduct (ambientGrad T x) n :=
  by rw [fourierBulkHeatFlux_def, smul_dotProduct, smul_eq_mul]

/-- Surface Fourier heat flux `J_q^s(x) = -(a^s / T(x)²) ∇_τ T(x)` along an interface with unit
normal `n`. -/
def fourierSurfaceHeatFlux (as : ℝ) (n : Fin 3 → ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ := (-(as / (T x) ^ 2)) • scalarTangentialGrad n T x
theorem fourierSurfaceHeatFlux_def (as : ℝ) (n : Fin 3 → ℝ) (T : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    fourierSurfaceHeatFlux as n T x = (-(as / (T x) ^ 2)) • scalarTangentialGrad n T x := by rfl
@[simp, grind =] theorem fourierSurfaceHeatFlux_apply (as : ℝ) (n : Fin 3 → ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    fourierSurfaceHeatFlux as n T x i = -(as / (T x) ^ 2) * scalarTangentialGrad n T x i := by rfl

/-- Orientation invariance of `fourierSurfaceHeatFlux` under reversing the unit normal `n ↦ -n`. -/
@[simp] theorem fourierSurfaceHeatFlux_neg_normal (as : ℝ) (n : Fin 3 → ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    fourierSurfaceHeatFlux as (-n) T x = fourierSurfaceHeatFlux as n T x := by
  rw [fourierSurfaceHeatFlux_def, fourierSurfaceHeatFlux_def, scalarTangentialGrad_neg_normal]

/-- For a unit normal `n`, `fourierSurfaceHeatFlux as n T x` is a tangential vector field. -/
theorem isTangentialVec_fourierSurfaceHeatFlux (as : ℝ) {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    IsTangentialVec n (fourierSurfaceHeatFlux as n T x) := by
  rw [fourierSurfaceHeatFlux_def, isTangentialVec_def, dotProduct_smul, smul_eq_mul,
    isTangentialVec_scalarTangentialGrad hn T x, mul_zero]

/-- Factored surface Fourier flux `fourierSurfaceHeatFlux as n T x = (-as) • (T⁻² • ∇_τ T)`. -/
theorem fourierSurfaceHeatFlux_eq_neg_smul_invSq (as : ℝ) (n : Fin 3 → ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    fourierSurfaceHeatFlux as n T x = (-as) • (((T x) ^ 2)⁻¹ • scalarTangentialGrad n T x) := by
  rw [fourierSurfaceHeatFlux_def, smul_smul]; congr 1; ring

/-- Isothermal asymptotic temperature ansatz `T = T₀ (1 + θ^L / ã^L)` in the liquid phase. -/
def isothermalTempAnsatz (T0 aTildeL θL : ℝ) : ℝ := T0 * (1 + θL / aTildeL)
theorem isothermalTempAnsatz_def (T0 aTildeL θL : ℝ) :
    isothermalTempAnsatz T0 aTildeL θL = T0 * (1 + θL / aTildeL) := by rfl
@[simp, grind =] theorem isothermalTempAnsatz_apply (T0 aTildeL θL : ℝ) :
    isothermalTempAnsatz T0 aTildeL θL = T0 * (1 + θL / aTildeL) := by rfl

/-- Convergence of the isothermal temperature ansatz `T₀ (1 + θ^L / ã^L)` to the uniform reference
temperature `T₀` as the liquid conduction number `ã^L → +∞`. -/
theorem tendsto_isothermalTempAnsatz (T0 θL : ℝ) :
    Tendsto (fun aTildeL ↦ isothermalTempAnsatz T0 aTildeL θL) atTop (𝓝 T0) := by
  have hdiv : Tendsto (fun aTildeL : ℝ ↦ θL / aTildeL) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := θL)).mul tendsto_inv_atTop_zero
  simpa [isothermalTempAnsatz_def] using
    (tendsto_const_nhds (x := T0)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv)

section LiquidConductionNumber
variable (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ)

/-- Nondimensional liquid conduction number `ã^L` comparing bulk liquid thermal conduction against
viscous heating, liquid convection, liquid-solid and liquid-gas surface conduction, kinetic
transfer, and gas-phase conduction. -/
def liquidConductionNumber : ℝ :=
  min (min (min (min (min (aL * dT / (bL * T * vL ^ 2)) (aL * dT / (L * T ^ 3 * ρL * vL * cmL)))
    (aL * L / as2)) (aL * L / as1)) (aL * dT / (L * T ^ 2 * ρL * vL ^ 3))) (aL / aG)
theorem liquidConductionNumber_def :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG =
      min (min (min (min (min (aL * dT / (bL * T * vL ^ 2))
        (aL * dT / (L * T ^ 3 * ρL * vL * cmL))) (aL * L / as2)) (aL * L / as1))
        (aL * dT / (L * T ^ 2 * ρL * vL ^ 3))) (aL / aG) := by rfl
@[simp, grind =] theorem liquidConductionNumber_apply :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG =
      min (min (min (min (min (aL * dT / (bL * T * vL ^ 2))
        (aL * dT / (L * T ^ 3 * ρL * vL * cmL))) (aL * L / as2)) (aL * L / as1))
        (aL * dT / (L * T ^ 2 * ρL * vL ^ 3))) (aL / aG) := by rfl
end LiquidConductionNumber

/-- Positivity of `liquidConductionNumber` when all physical scales are strictly positive. -/
theorem liquidConductionNumber_pos {aL dT bL T vL L ρL cmL as2 as1 aG : ℝ}
    (haL : 0 < aL) (hdT : 0 < dT) (hbL : 0 < bL) (hT : 0 < T) (hvL : 0 < vL)
    (hL : 0 < L) (hρL : 0 < ρL) (hcmL : 0 < cmL) (has2 : 0 < as2) (has1 : 0 < as1)
    (haG : 0 < aG) :
    0 < liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG := by
  rw [liquidConductionNumber_def]
  exact lt_min (lt_min (lt_min (lt_min (lt_min (by positivity) (by positivity))
    (by positivity)) (by positivity)) (by positivity)) (by positivity)

theorem liquidConductionNumber_le_viscousRatio (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ) :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG ≤ aL * dT / (bL * T * vL ^ 2) :=
  (min_le_left _ _).trans ((min_le_left _ _).trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))

theorem liquidConductionNumber_le_convectionRatio (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ) :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG ≤
      aL * dT / (L * T ^ 3 * ρL * vL * cmL) :=
  (min_le_left _ _).trans ((min_le_left _ _).trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))

theorem liquidConductionNumber_le_solidInterfaceRatio (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ) :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG ≤ aL * L / as2 :=
  (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))

theorem liquidConductionNumber_le_gasInterfaceRatio (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ) :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG ≤ aL * L / as1 :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))

theorem liquidConductionNumber_le_kineticRatio (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ) :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG ≤
      aL * dT / (L * T ^ 2 * ρL * vL ^ 3) :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem liquidConductionNumber_le_gasBulkRatio (aL dT bL T vL L ρL cmL as2 as1 aG : ℝ) :
    liquidConductionNumber aL dT bL T vL L ρL cmL as2 as1 aG ≤ aL / aG := min_le_right _ _

/-- Sending `liquidConductionNumber` to `+∞` with fixed positive scales forces all six inverse
conduction ratios to `0` and forces the bulk liquid conductivity to `+∞`. -/
theorem tendsto_inv_ratios_of_tendsto_liquidConductionNumber {ι : Type*} {l : Filter ι}
    {aL : ι → ℝ} {dT bL T vL L ρL cmL as2 as1 aG : ℝ} (haG : 0 < aG)
    (htend : Tendsto (fun i ↦ liquidConductionNumber (aL i) dT bL T vL L ρL cmL as2 as1 aG)
      l atTop) :
    Tendsto aL l atTop ∧ Tendsto (fun i ↦ bL * T * vL ^ 2 / (aL i * dT)) l (𝓝 0) ∧
      Tendsto (fun i ↦ L * T ^ 3 * ρL * vL * cmL / (aL i * dT)) l (𝓝 0) ∧
      Tendsto (fun i ↦ as2 / (aL i * L)) l (𝓝 0) ∧ Tendsto (fun i ↦ as1 / (aL i * L)) l (𝓝 0) ∧
      Tendsto (fun i ↦ L * T ^ 2 * ρL * vL ^ 3 / (aL i * dT)) l (𝓝 0) ∧
      Tendsto (fun i ↦ aG / aL i) l (𝓝 0) := by
  have h1 := tendsto_atTop_mono (fun i ↦ liquidConductionNumber_le_viscousRatio
    (aL i) dT bL T vL L ρL cmL as2 as1 aG) htend
  have h2 := tendsto_atTop_mono (fun i ↦ liquidConductionNumber_le_convectionRatio
    (aL i) dT bL T vL L ρL cmL as2 as1 aG) htend
  have h3 := tendsto_atTop_mono (fun i ↦ liquidConductionNumber_le_solidInterfaceRatio
    (aL i) dT bL T vL L ρL cmL as2 as1 aG) htend
  have h4 := tendsto_atTop_mono (fun i ↦ liquidConductionNumber_le_gasInterfaceRatio
    (aL i) dT bL T vL L ρL cmL as2 as1 aG) htend
  have h5 := tendsto_atTop_mono (fun i ↦ liquidConductionNumber_le_kineticRatio
    (aL i) dT bL T vL L ρL cmL as2 as1 aG) htend
  have h6 := tendsto_atTop_mono (fun i ↦ liquidConductionNumber_le_gasBulkRatio
    (aL i) dT bL T vL L ρL cmL as2 as1 aG) htend
  refine ⟨by simpa [div_mul_cancel₀ _ haG.ne'] using h6.atTop_mul_const haG,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h1,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h2,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h3,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h4,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h5,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h6⟩

section SolidConductionNumber
variable (aS L T ρS vS cmS dT pG vG as3 aG : ℝ)

/-- Nondimensional solid conduction number `ã^S` comparing solid thermal conduction against solid
convection, gas-phase compression work, gas-solid surface conduction, and gas-phase bulk
conduction. -/
def solidConductionNumber : ℝ :=
  min (min (min (aS / (L * T ^ 2 * ρS * vS * cmS)) (aS * dT / (L * T ^ 2 * pG * vG)))
    (aS * L / as3)) (aS / aG)
theorem solidConductionNumber_def :
    solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG =
      min (min (min (aS / (L * T ^ 2 * ρS * vS * cmS)) (aS * dT / (L * T ^ 2 * pG * vG)))
        (aS * L / as3)) (aS / aG) := by rfl
@[simp, grind =] theorem solidConductionNumber_apply :
    solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG =
      min (min (min (aS / (L * T ^ 2 * ρS * vS * cmS)) (aS * dT / (L * T ^ 2 * pG * vG)))
        (aS * L / as3)) (aS / aG) := by rfl
end SolidConductionNumber

/-- Positivity of `solidConductionNumber` when all physical scales are strictly positive. -/
theorem solidConductionNumber_pos {aS L T ρS vS cmS dT pG vG as3 aG : ℝ}
    (haS : 0 < aS) (hL : 0 < L) (hT : 0 < T) (hρS : 0 < ρS) (hvS : 0 < vS)
    (hcmS : 0 < cmS) (hdT : 0 < dT) (hpG : 0 < pG) (hvG : 0 < vG) (has3 : 0 < as3)
    (haG : 0 < aG) :
    0 < solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG := by
  rw [solidConductionNumber_def]
  exact lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity)) (by positivity)

theorem solidConductionNumber_le_convectionRatio (aS L T ρS vS cmS dT pG vG as3 aG : ℝ) :
    solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG ≤ aS / (L * T ^ 2 * ρS * vS * cmS) :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))

theorem solidConductionNumber_le_gasPressureRatio (aS L T ρS vS cmS dT pG vG as3 aG : ℝ) :
    solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG ≤ aS * dT / (L * T ^ 2 * pG * vG) :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))

theorem solidConductionNumber_le_gasSolidInterfaceRatio (aS L T ρS vS cmS dT pG vG as3 aG : ℝ) :
    solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG ≤ aS * L / as3 :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem solidConductionNumber_le_gasBulkRatio (aS L T ρS vS cmS dT pG vG as3 aG : ℝ) :
    solidConductionNumber aS L T ρS vS cmS dT pG vG as3 aG ≤ aS / aG := min_le_right _ _

/-- Sending `solidConductionNumber` to `+∞` with fixed positive scales forces all four inverse
conduction ratios to `0` and forces the solid thermal conductivity to `+∞`. -/
theorem tendsto_inv_ratios_of_tendsto_solidConductionNumber {ι : Type*} {l : Filter ι}
    {aS : ι → ℝ} {L T ρS vS cmS dT pG vG as3 aG : ℝ} (haG : 0 < aG)
    (htend : Tendsto (fun i ↦ solidConductionNumber (aS i) L T ρS vS cmS dT pG vG as3 aG)
      l atTop) :
    Tendsto aS l atTop ∧ Tendsto (fun i ↦ L * T ^ 2 * ρS * vS * cmS / aS i) l (𝓝 0) ∧
      Tendsto (fun i ↦ L * T ^ 2 * pG * vG / (aS i * dT)) l (𝓝 0) ∧
      Tendsto (fun i ↦ as3 / (aS i * L)) l (𝓝 0) ∧ Tendsto (fun i ↦ aG / aS i) l (𝓝 0) := by
  have h1 := tendsto_atTop_mono (fun i ↦ solidConductionNumber_le_convectionRatio
    (aS i) L T ρS vS cmS dT pG vG as3 aG) htend
  have h2 := tendsto_atTop_mono (fun i ↦ solidConductionNumber_le_gasPressureRatio
    (aS i) L T ρS vS cmS dT pG vG as3 aG) htend
  have h3 := tendsto_atTop_mono (fun i ↦ solidConductionNumber_le_gasSolidInterfaceRatio
    (aS i) L T ρS vS cmS dT pG vG as3 aG) htend
  have h4 := tendsto_atTop_mono (fun i ↦ solidConductionNumber_le_gasBulkRatio
    (aS i) L T ρS vS cmS dT pG vG as3 aG) htend
  refine ⟨by simpa [div_mul_cancel₀ _ haG.ne'] using h4.atTop_mul_const haG,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h1,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h2,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h3,
    by simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h4⟩

/-- Monoatomic ideal-gas volumetric internal energy identity: when `u^G = (3/2) R^G T` and
`p^G = R^G ρ^G T`, `ρ^G u^G = (3/2) p^G`. -/
theorem idealGas_volumetric_internalEnergy_eq {ρG uG RG T pG : ℝ}
    (hu : uG = (3 / 2 : ℝ) * RG * T) (hp : pG = RG * ρG * T) :
    ρG * uG = (3 / 2 : ℝ) * pG := by rw [hu, hp]; ring

end FourierAndConduction

/-! ### 2. Solid Energy Simplification and High-Conductivity Asymptotic Reductions -/

section AsymptoticReductions

private lemma ambientDivVec_const_smul (c : ℝ) {w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ w x) :
    ambientDivVec (fun y ↦ c • w y) x = c * ambientDivVec w x := by
  rw [ambientDivVec_def, ambientJacobian_smul c hw, trace_smul, smul_eq_mul, ← ambientDivVec_def]

private lemma differentiableAt_invSq_smul_ambientGrad {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hT : ContDiffAt ℝ 2 T x) (hT0 : T x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ ((T y) ^ 2)⁻¹ • ambientGrad T y) x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ ((T y) ^ 2)⁻¹) x :=
    ((hT.differentiableAt (by norm_num)).pow 2).inv (pow_ne_zero 2 hT0)
  exact hinv.fun_smul (differentiableAt_ambientGrad_of_contDiffAt_two hT)

private lemma tendsto_div_atTop_zero_of_eventually_abs_le {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ a in atTop, |f a| ≤ C) :
    Tendsto (fun a ↦ f a / a) atTop (𝓝 0) := by
  have h0 : Tendsto (fun a : ℝ ↦ |C| * a⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |C|)).mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hf, eventually_ge_atTop (1 : ℝ)] with a ha ha1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ha_pos, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (ha.trans (le_abs_self C)) (inv_nonneg.mpr ha_pos.le)

private lemma tendsto_mul_div_atTop_zero {c g : ℝ → ℝ} {C : ℝ}
    (hc : Tendsto (fun a ↦ c a / a) atTop (𝓝 0)) (hg : ∀ᶠ a in atTop, |g a| ≤ C) :
    Tendsto (fun a ↦ (c a / a) * g a) atTop (𝓝 0) := by
  have h0 : Tendsto (fun a ↦ |c a / a| * |C|) atTop (𝓝 0) := by
    simpa using (hc.abs.mul (tendsto_const_nhds (x := |C|)))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hg] with a ha
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (ha.trans (le_abs_self C)) (abs_nonneg _)

private lemma tendsto_interface_flux_reduction {cs cg sd gs nc flux : ℝ → ℝ} {C : ℝ}
    (hcs : Tendsto (fun a ↦ cs a / a) atTop (𝓝 0))
    (hcg : Tendsto (fun a ↦ cg a / a) atTop (𝓝 0))
    (hsd : ∀ᶠ a in atTop, |sd a| ≤ C) (hgs : ∀ᶠ a in atTop, |gs a| ≤ C)
    (hnc : ∀ᶠ a in atTop, |nc a| ≤ C)
    (hbal : ∀ᶠ a in atTop, cs a * sd a + cg a * gs a + nc a = a * flux a) :
    Tendsto flux atTop (𝓝 0) := by
  have h1 := tendsto_mul_div_atTop_zero hcs hsd
  have h2 := tendsto_mul_div_atTop_zero hcg hgs
  have h3 := tendsto_div_atTop_zero_of_eventually_abs_le C hnc
  have hsum : Tendsto (fun a ↦ (cs a / a) * sd a + (cg a / a) * gs a + nc a / a) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [hbal, eventually_gt_atTop (0 : ℝ)] with a ha ha_pos
  calc (cs a / a) * sd a + (cg a / a) * gs a + nc a / a
      = (cs a * sd a + cg a * gs a + nc a) / a := by ring
    _ = (a * flux a) / a := by rw [ha]
    _ = flux a := mul_div_cancel_left₀ _ ha_pos.ne'

section BulkEnergy
variable (ρ dtu : ℝ) (u : (Fin 3 → ℝ) → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)

/-- Residual `ρ ∂_t u + div_x (ρ u v + J_q) - ⟪S, ∇_x v⟫_ℝ` of the bulk internal energy balance
equation with Fourier heat flux `J_q = fourierBulkHeatFlux a T`. -/
def bulkInternalEnergyResidual : ℝ :=
  ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y + fourierBulkHeatFlux a T y) x -
    ⟪S x, ambientJacobian v x⟫_ℝ
theorem bulkInternalEnergyResidual_def :
    bulkInternalEnergyResidual ρ dtu u v S a T x =
      ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y + fourierBulkHeatFlux a T y) x -
        ⟪S x, ambientJacobian v x⟫_ℝ := by rfl
@[simp, grind =] theorem bulkInternalEnergyResidual_apply :
    bulkInternalEnergyResidual ρ dtu u v S a T x =
      ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y + fourierBulkHeatFlux a T y) x -
        ⟪S x, ambientJacobian v x⟫_ℝ := by rfl
end BulkEnergy

/-- Splitting of `bulkInternalEnergyResidual` into its non-conductive transport/stress terms and
the conductive Fourier divergence term `-a div_x (T⁻² ∇_x T)`. -/
theorem bulkInternalEnergyResidual_eq_convective_sub_conduction {ρ dtu : ℝ}
    {u : (Fin 3 → ℝ) → ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {a : ℝ} {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hT : ContDiffAt ℝ 2 T x) (hT0 : T x ≠ 0) :
    bulkInternalEnergyResidual ρ dtu u v S a T x =
      (ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y) x - ⟪S x, ambientJacobian v x⟫_ℝ) -
        a * ambientDivVec (fun y ↦ ((T y) ^ 2)⁻¹ • ambientGrad T y) x := by
  have hconv_d : DifferentiableAt ℝ (fun y ↦ (ρ * u y) • v y) x :=
    ((differentiableAt_const ρ).fun_mul hu).fun_smul hv
  have hflux_eq : fourierBulkHeatFlux a T =
      fun y ↦ (-a) • (((T y) ^ 2)⁻¹ • ambientGrad T y) :=
    funext (fourierBulkHeatFlux_eq_neg_smul_invSq a T)
  have hinv_d := differentiableAt_invSq_smul_ambientGrad hT hT0
  have hflux_d : DifferentiableAt ℝ (fourierBulkHeatFlux a T) x := by
    rw [hflux_eq]; exact hinv_d.const_smul (-a)
  rw [bulkInternalEnergyResidual_def, ambientDivVec_add hconv_d hflux_d, hflux_eq,
    ambientDivVec_const_smul (-a) hinv_d]
  ring

/-- **Rigid-solid internal energy simplification**: for rigid velocity `v^S(x) = U(t) + ω(t) × x`,
symmetric solid stress `S^S`, linear caloric relation `u^S = u₀ + c_m^S T`, and Fourier heat flux
`J_q^S = -(a^S / T²) ∇_x T`, the bulk internal energy equation simplifies identically to
`c_m^S ρ^S (∂_t T + v^S ⬝ᵥ ∇_x T) = a^S div_x (T⁻² ∇_x T)`. -/
theorem solid_energy_of_rigidVelocity {ρS u0 cmS dtT aS : ℝ}
    (U ω : ℝ → (Fin 3 → ℝ)) (t : ℝ) {SS : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hSS : (SS x)ᵀ = SS x) (hT : ContDiffAt ℝ 2 T x) (hT0 : T x ≠ 0) :
    bulkInternalEnergyResidual ρS (cmS * dtT) (fun y ↦ u0 + cmS * T y)
        (fun y ↦ rigidVelocity U ω y t) SS aS T x = 0 ↔
      cmS * ρS * (dtT + dotProduct (rigidVelocity U ω x t) (ambientGrad T x)) =
        aS * ambientDivVec (fun y ↦ ((T y) ^ 2)⁻¹ • ambientGrad T y) x := by
  have hT1 : DifferentiableAt ℝ T x := hT.differentiableAt (by norm_num)
  have huS : DifferentiableAt ℝ (fun y ↦ u0 + cmS * T y) x :=
    (differentiableAt_const u0).add ((differentiableAt_const cmS).fun_mul hT1)
  have hvS : DifferentiableAt ℝ (fun y ↦ rigidVelocity U ω y t) x :=
    (contDiff_rigidVelocity U ω t (n := 1)).differentiable one_ne_zero x
  have hgrad : ambientGrad (fun y ↦ ρS * (u0 + cmS * T y)) x = (ρS * cmS) • ambientGrad T x := by
    rw [ambientGrad_smul ρS huS, ambientGrad_add (differentiableAt_const u0)
      ((differentiableAt_const cmS).fun_mul hT1), ambientGrad_const, zero_add,
      ambientGrad_smul cmS hT1, smul_smul]
  have hconv : ambientDivVec (fun y ↦ (ρS * (u0 + cmS * T y)) • rigidVelocity U ω y t) x =
      ρS * cmS * dotProduct (rigidVelocity U ω x t) (ambientGrad T x) := by
    rw [ambientDivVec_smul ((differentiableAt_const ρS).fun_mul huS) hvS,
      ambientDivVec_rigidVelocity_eq_zero, mul_zero, zero_add, hgrad, dotProduct_smul, smul_eq_mul]
  have hstress : ⟪SS x, ambientJacobian (fun y ↦ rigidVelocity U ω y t) x⟫_ℝ = 0 := by
    rw [frobenius_inner_ambientJacobian_eq_traceless hSS, symmGradVec_rigidVelocity_eq_zero,
      ambientDivVec_rigidVelocity_eq_zero, inner_zero_right, mul_zero, sub_zero]
  rw [bulkInternalEnergyResidual_eq_convective_sub_conduction huS hvS hT hT0, hconv, hstress,
    sub_zero, sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- Spacetime version of `solid_energy_of_rigidVelocity` with explicit time derivatives
`∂_t(u₀ + c_m^S T) = c_m^S ∂_t T`. -/
theorem solid_energy_of_rigidVelocity_spacetime {ρS u0 cmS aS : ℝ}
    (U ω : ℝ → (Fin 3 → ℝ)) (t : ℝ) {SS : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {T : (Fin 3 → ℝ) → ℝ → ℝ} {x : Fin 3 → ℝ}
    (hSS : (SS x)ᵀ = SS x) (hTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hTx : ContDiffAt ℝ 2 (fun y ↦ T y t) x) (hT0 : T x t ≠ 0) :
    bulkInternalEnergyResidual ρS (deriv (fun s ↦ u0 + cmS * T x s) t)
        (fun y ↦ u0 + cmS * T y t) (fun y ↦ rigidVelocity U ω y t) SS aS (fun y ↦ T y t) x =
        0 ↔
      cmS * ρS * (deriv (fun s ↦ T x s) t +
          dotProduct (rigidVelocity U ω x t) (ambientGrad (fun y ↦ T y t) x)) =
        aS * ambientDivVec (fun y ↦ ((T y t) ^ 2)⁻¹ • ambientGrad (fun y ↦ T y t) y) x := by
  have hdt : deriv (fun s ↦ u0 + cmS * T x s) t = cmS * deriv (fun s ↦ T x s) t := by
    have hd := (hasDerivAt_const t u0).add ((hasDerivAt_const t cmS).mul hTt.hasDerivAt)
    have hfun : (fun s ↦ u0 + cmS * T x s) = (fun _ ↦ u0) + (fun _ ↦ cmS) * fun s ↦ T x s := rfl
    rw [hfun, hd.deriv]; ring
  rw [hdt]
  exact solid_energy_of_rigidVelocity U ω t hSS hTx hT0

section LiquidSolidEnergy
variable (nField2 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρs2 dtSigma_u2s : ℝ)
  (u2s : (Fin 3 → ℝ) → ℝ) (vs2τ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (ρL uLx vLn vs2n a2s : ℝ) (Ss2 : Matrix (Fin 3) (Fin 3) ℝ)
  (vs2 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SL SS : Matrix (Fin 3) (Fin 3) ℝ)
  (vLx vSx : Fin 3 → ℝ) (aL aS : ℝ) (T : (Fin 3 → ℝ) → ℝ)
  (gradTL gradTS : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Residual of the liquid-solid interfacial internal energy equation along `Σ₂` combining bulk
heat fluxes, interfacial Fourier conduction, convective enthalpy transport, and stress work. -/
def liquidSolidEnergyResidual : ℝ :=
  (ρs2 * (dtSigma_u2s + dotProduct (vs2τ x) (scalarTangentialGrad (nField2 x) u2s x)) +
    ρL * (uLx - u2s x) * (vLn - vs2n) +
    vecSurfaceDiv (nField2 x) (fun y ↦ fourierSurfaceHeatFlux a2s (nField2 y) T y) x) -
  (⟪Ss2, dirVecSurfaceGrad (nField2 x) vs2 x⟫_ℝ + dotProduct (nField2 x) (SL *ᵥ (vLx - vs2 x)) -
    dotProduct (nField2 x) (SS *ᵥ (vSx - vs2 x)) +
    (aL / (T x) ^ 2) * dotProduct gradTL (nField2 x) -
    (aS / (T x) ^ 2) * dotProduct gradTS (nField2 x) -
    (2 : ℝ)⁻¹ * ρL * (vLn - vs2n) * dotProduct (vs2 x - vLx) (vs2 x - vLx))
theorem liquidSolidEnergyResidual_def :
    liquidSolidEnergyResidual nField2 ρs2 dtSigma_u2s u2s vs2τ ρL uLx vLn vs2n a2s Ss2 vs2 SL SS
        vLx vSx aL aS T gradTL gradTS x =
      (ρs2 * (dtSigma_u2s + dotProduct (vs2τ x) (scalarTangentialGrad (nField2 x) u2s x)) +
        ρL * (uLx - u2s x) * (vLn - vs2n) +
        vecSurfaceDiv (nField2 x) (fun y ↦ fourierSurfaceHeatFlux a2s (nField2 y) T y) x) -
      (⟪Ss2, dirVecSurfaceGrad (nField2 x) vs2 x⟫_ℝ + dotProduct (nField2 x) (SL *ᵥ (vLx - vs2 x)) -
        dotProduct (nField2 x) (SS *ᵥ (vSx - vs2 x)) + (aL / (T x) ^ 2) *
        dotProduct gradTL (nField2 x) - (aS / (T x) ^ 2) * dotProduct gradTS (nField2 x) -
        (2 : ℝ)⁻¹ * ρL * (vLn - vs2n) * dotProduct (vs2 x - vLx) (vs2 x - vLx)) := by rfl
@[simp, grind =] theorem liquidSolidEnergyResidual_apply :
    liquidSolidEnergyResidual nField2 ρs2 dtSigma_u2s u2s vs2τ ρL uLx vLn vs2n a2s Ss2 vs2 SL SS
        vLx vSx aL aS T gradTL gradTS x =
      (ρs2 * (dtSigma_u2s + dotProduct (vs2τ x) (scalarTangentialGrad (nField2 x) u2s x)) +
        ρL * (uLx - u2s x) * (vLn - vs2n) +
        vecSurfaceDiv (nField2 x) (fun y ↦ fourierSurfaceHeatFlux a2s (nField2 y) T y) x) -
      (⟪Ss2, dirVecSurfaceGrad (nField2 x) vs2 x⟫_ℝ + dotProduct (nField2 x) (SL *ᵥ (vLx - vs2 x)) -
        dotProduct (nField2 x) (SS *ᵥ (vSx - vs2 x)) + (aL / (T x) ^ 2) *
        dotProduct gradTL (nField2 x) - (aS / (T x) ^ 2) * dotProduct gradTS (nField2 x) -
        (2 : ℝ)⁻¹ * ρL * (vLn - vs2n) * dotProduct (vs2 x - vLx) (vs2 x - vLx)) := by rfl
end LiquidSolidEnergy

section LiquidGasEnergy
variable (nField1 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρs1 dtSigma_u1s : ℝ) (u1s : (Fin 3 → ℝ) → ℝ)
  (vs1τ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρL uLx vLn vs1n a1s : ℝ) (Ss1 : Matrix (Fin 3) (Fin 3) ℝ)
  (vs1 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SL : Matrix (Fin 3) (Fin 3) ℝ) (vLx : Fin 3 → ℝ)
  (pG vGn aL aG : ℝ) (T : (Fin 3 → ℝ) → ℝ) (gradTL gradTG : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Residual of the liquid-gas interfacial internal energy equation along `Σ₁`. -/
def liquidGasEnergyResidual : ℝ :=
  (ρs1 * (dtSigma_u1s + dotProduct (vs1τ x) (scalarTangentialGrad (nField1 x) u1s x)) +
    ρL * (uLx - u1s x) * (vLn - vs1n) +
    vecSurfaceDiv (nField1 x) (fun y ↦ fourierSurfaceHeatFlux a1s (nField1 y) T y) x) -
  (⟪Ss1, dirVecSurfaceGrad (nField1 x) vs1 x⟫_ℝ + dotProduct (nField1 x) (SL *ᵥ (vLx - vs1 x)) -
    pG * (vGn - vs1n) + (aL / (T x) ^ 2) * dotProduct gradTL (nField1 x) -
    (aG / (T x) ^ 2) * dotProduct gradTG (nField1 x) -
    (2 : ℝ)⁻¹ * ρL * (vLn - vs1n) * dotProduct (vLx - vs1 x) (vLx - vs1 x))
theorem liquidGasEnergyResidual_def :
    liquidGasEnergyResidual nField1 ρs1 dtSigma_u1s u1s vs1τ ρL uLx vLn vs1n a1s Ss1 vs1 SL vLx pG
        vGn aL aG T gradTL gradTG x =
      (ρs1 * (dtSigma_u1s + dotProduct (vs1τ x) (scalarTangentialGrad (nField1 x) u1s x)) +
        ρL * (uLx - u1s x) * (vLn - vs1n) +
        vecSurfaceDiv (nField1 x) (fun y ↦ fourierSurfaceHeatFlux a1s (nField1 y) T y) x) -
      (⟪Ss1, dirVecSurfaceGrad (nField1 x) vs1 x⟫_ℝ + dotProduct (nField1 x) (SL *ᵥ (vLx - vs1 x)) -
        pG * (vGn - vs1n) + (aL / (T x) ^ 2) * dotProduct gradTL (nField1 x) -
        (aG / (T x) ^ 2) * dotProduct gradTG (nField1 x) -
        (2 : ℝ)⁻¹ * ρL * (vLn - vs1n) * dotProduct (vLx - vs1 x) (vLx - vs1 x)) := by rfl
@[simp, grind =] theorem liquidGasEnergyResidual_apply :
    liquidGasEnergyResidual nField1 ρs1 dtSigma_u1s u1s vs1τ ρL uLx vLn vs1n a1s Ss1 vs1 SL vLx pG
        vGn aL aG T gradTL gradTG x =
      (ρs1 * (dtSigma_u1s + dotProduct (vs1τ x) (scalarTangentialGrad (nField1 x) u1s x)) +
        ρL * (uLx - u1s x) * (vLn - vs1n) +
        vecSurfaceDiv (nField1 x) (fun y ↦ fourierSurfaceHeatFlux a1s (nField1 y) T y) x) -
      (⟪Ss1, dirVecSurfaceGrad (nField1 x) vs1 x⟫_ℝ + dotProduct (nField1 x) (SL *ᵥ (vLx - vs1 x)) -
        pG * (vGn - vs1n) + (aL / (T x) ^ 2) * dotProduct gradTL (nField1 x) -
        (aG / (T x) ^ 2) * dotProduct gradTG (nField1 x) -
        (2 : ℝ)⁻¹ * ρL * (vLn - vs1n) * dotProduct (vLx - vs1 x) (vLx - vs1 x)) := by rfl
end LiquidGasEnergy

section GasSolidEnergy
variable (nField3 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρs3 dtSigma_u3s : ℝ) (u3s : (Fin 3 → ℝ) → ℝ)
  (vs3τ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (a3s : ℝ) (Ss3 : Matrix (Fin 3) (Fin 3) ℝ)
  (vs3 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SG SS : Matrix (Fin 3) (Fin 3) ℝ) (vGx vSx : Fin 3 → ℝ)
  (aG aS : ℝ) (T : (Fin 3 → ℝ) → ℝ) (gradTG gradTS : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Residual of the gas-solid interfacial internal energy equation along `Σ₃`. -/
def gasSolidEnergyResidual : ℝ :=
  (ρs3 * (dtSigma_u3s + dotProduct (vs3τ x) (scalarTangentialGrad (nField3 x) u3s x)) +
    vecSurfaceDiv (nField3 x) (fun y ↦ fourierSurfaceHeatFlux a3s (nField3 y) T y) x) -
  (⟪Ss3, dirVecSurfaceGrad (nField3 x) vs3 x⟫_ℝ + dotProduct (nField3 x) (SG *ᵥ (vGx - vs3 x)) -
    dotProduct (nField3 x) (SS *ᵥ (vSx - vs3 x)) + (aG / (T x) ^ 2) *
    dotProduct gradTG (nField3 x) - (aS / (T x) ^ 2) * dotProduct gradTS (nField3 x))
theorem gasSolidEnergyResidual_def :
    gasSolidEnergyResidual nField3 ρs3 dtSigma_u3s u3s vs3τ a3s Ss3 vs3 SG SS vGx vSx aG aS T
        gradTG gradTS x =
      (ρs3 * (dtSigma_u3s + dotProduct (vs3τ x) (scalarTangentialGrad (nField3 x) u3s x)) +
        vecSurfaceDiv (nField3 x) (fun y ↦ fourierSurfaceHeatFlux a3s (nField3 y) T y) x) -
      (⟪Ss3, dirVecSurfaceGrad (nField3 x) vs3 x⟫_ℝ + dotProduct (nField3 x) (SG *ᵥ (vGx - vs3 x)) -
        dotProduct (nField3 x) (SS *ᵥ (vSx - vs3 x)) + (aG / (T x) ^ 2) *
        dotProduct gradTG (nField3 x) - (aS / (T x) ^ 2) * dotProduct gradTS (nField3 x)) := by rfl
@[simp, grind =] theorem gasSolidEnergyResidual_apply :
    gasSolidEnergyResidual nField3 ρs3 dtSigma_u3s u3s vs3τ a3s Ss3 vs3 SG SS vGx vSx aG aS T
        gradTG gradTS x =
      (ρs3 * (dtSigma_u3s + dotProduct (vs3τ x) (scalarTangentialGrad (nField3 x) u3s x)) +
        vecSurfaceDiv (nField3 x) (fun y ↦ fourierSurfaceHeatFlux a3s (nField3 y) T y) x) -
      (⟪Ss3, dirVecSurfaceGrad (nField3 x) vs3 x⟫_ℝ + dotProduct (nField3 x) (SG *ᵥ (vGx - vs3 x)) -
        dotProduct (nField3 x) (SS *ᵥ (vSx - vs3 x)) + (aG / (T x) ^ 2) *
        dotProduct gradTG (nField3 x) - (aS / (T x) ^ 2) * dotProduct gradTS (nField3 x)) := by rfl
end GasSolidEnergy

private lemma differentiableAt_invSq_smul_scalarTangentialGrad
    {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hn : DifferentiableAt ℝ nField x) (hT : ContDiffAt ℝ 2 T x) (hT0 : T x ≠ 0) :
    DifferentiableAt ℝ
      (fun y ↦ ((T y) ^ 2)⁻¹ • scalarTangentialGrad (nField y) T y) x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ ((T y) ^ 2)⁻¹) x :=
    ((hT.differentiableAt (by norm_num)).pow 2).inv (pow_ne_zero 2 hT0)
  have hgrad := differentiableAt_ambientGrad_of_contDiffAt_two hT
  have htgrad : DifferentiableAt ℝ (fun y ↦ scalarTangentialGrad (nField y) T y) x := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    have heq : (fun y ↦ scalarTangentialGrad (nField y) T y i) =
        fun y ↦ ambientGrad T y i -
          (∑ k : Fin 3, nField y k * ambientGrad T y k) * nField y i := by
      funext y; simp [scalarTangentialGrad_def, tangentProj_mulVec, dotProduct, smul_eq_mul]
    rw [heq]
    have hdot : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3, nField y k * ambientGrad T y k) x :=
      DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_pi.mp hn k).fun_mul (differentiableAt_pi.mp hgrad k)
    exact (differentiableAt_pi.mp hgrad i).sub (hdot.fun_mul (differentiableAt_pi.mp hn i))
  exact hinv.fun_smul htgrad

/-- **High-conductivity bulk liquid asymptotic limit**: dividing the bulk liquid internal energy
balance by `a^L` and sending `a^L → +∞` with bounded non-conductive terms drives
`-div_x (T⁻² ∇_x T)` to `0`. -/
theorem tendsto_liquidHeat_of_bulkInternalEnergyResidual {x : Fin 3 → ℝ}
    {ρL dtuL : ℝ → ℝ} {uL : ℝ → (Fin 3 → ℝ) → ℝ} {vL : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SL : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {T : ℝ → (Fin 3 → ℝ) → ℝ}
    (hres : ∀ᶠ aL in atTop,
      bulkInternalEnergyResidual (ρL aL) (dtuL aL) (uL aL) (vL aL) (SL aL) aL (T aL) x = 0)
    (hreg : ∀ᶠ aL in atTop, DifferentiableAt ℝ (uL aL) x ∧ DifferentiableAt ℝ (vL aL) x ∧
      ContDiffAt ℝ 2 (T aL) x ∧ T aL x ≠ 0)
    {C : ℝ} (hbd : ∀ᶠ aL in atTop,
      |ρL aL * dtuL aL + ambientDivVec (fun y ↦ (ρL aL * uL aL y) • vL aL y) x -
        ⟪SL aL x, ambientJacobian (vL aL) x⟫_ℝ| ≤ C) :
    Tendsto (fun aL ↦ -ambientDivVec (fun y ↦ ((T aL y) ^ 2)⁻¹ • ambientGrad (T aL) y) x)
      atTop (𝓝 0) := by
  let nc : ℝ → ℝ := fun aL ↦ ρL aL * dtuL aL +
    ambientDivVec (fun y ↦ (ρL aL * uL aL y) • vL aL y) x - ⟪SL aL x, ambientJacobian (vL aL) x⟫_ℝ
  have hdiv : Tendsto (fun aL ↦ -(nc aL) / aL) atTop (𝓝 0) :=
    tendsto_div_atTop_zero_of_eventually_abs_le C
      (by filter_upwards [hbd] with aL ha; rw [abs_neg]; exact ha)
  refine hdiv.congr' ?_
  filter_upwards [hres, hreg, eventually_gt_atTop (0 : ℝ)] with aL h0 ⟨hu, hv, hT, hT0⟩ haL
  rw [bulkInternalEnergyResidual_eq_convective_sub_conduction hu hv hT hT0] at h0
  have h1 : aL * ambientDivVec (fun y ↦ ((T aL y) ^ 2)⁻¹ • ambientGrad (T aL) y) x = nc aL := by
    dsimp only [nc]; linarith
  rw [← h1, neg_div, mul_div_cancel_left₀ _ haL.ne']

/-- Stationary bulk liquid heat equation corollary: if `-div_x (T⁻² ∇_x T)` converges to its
limiting value at `Tlim` as `a^L → +∞`, then `-div_x (Tlim⁻² ∇_x Tlim) = 0`. -/
theorem liquidHeat_eq_zero_of_tendsto {x : Fin 3 → ℝ} {T : ℝ → (Fin 3 → ℝ) → ℝ}
    {Tlim : (Fin 3 → ℝ) → ℝ}
    (hzero : Tendsto (fun aL ↦ -ambientDivVec (fun y ↦ ((T aL y) ^ 2)⁻¹ • ambientGrad (T aL) y) x)
      atTop (𝓝 0))
    (hlim : Tendsto (fun aL ↦ -ambientDivVec (fun y ↦ ((T aL y) ^ 2)⁻¹ • ambientGrad (T aL) y) x)
      atTop (𝓝 (-ambientDivVec (fun y ↦ ((Tlim y) ^ 2)⁻¹ • ambientGrad Tlim y) x))) :
    -ambientDivVec (fun y ↦ ((Tlim y) ^ 2)⁻¹ • ambientGrad Tlim y) x = 0 :=
  tendsto_nhds_unique hlim hzero

/-- **High-conductivity liquid-solid interface limit**: for fixed conductivity ratio
`κ_SL = a^S / a^L` and `a_2^s / a^L → 0`, dividing the liquid-solid energy equation by `a^L` and
sending `a^L → +∞` drives `T(x)⁻² (∇_x T|_L ⬝ᵥ n₂ - κ_SL ∇_x T|_S ⬝ᵥ n₂)` to `0`. -/
theorem tendsto_liquidSolidFlux_of_liquidSolidEnergyResidual {nField2 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} {κSL : ℝ} {ρs2 dtSigma_u2s : ℝ → ℝ} {u2s : ℝ → (Fin 3 → ℝ) → ℝ}
    {vs2τ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρL uLx vLn vs2n a2s : ℝ → ℝ}
    {Ss2 : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {vs2 : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SL SS : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {vLx vSx : ℝ → Fin 3 → ℝ}
    {T : ℝ → (Fin 3 → ℝ) → ℝ} {gradTL gradTS : ℝ → Fin 3 → ℝ}
    (hres : ∀ᶠ aL in atTop,
      liquidSolidEnergyResidual nField2 (ρs2 aL) (dtSigma_u2s aL) (u2s aL) (vs2τ aL)
        (ρL aL) (uLx aL) (vLn aL) (vs2n aL) (a2s aL) (Ss2 aL) (vs2 aL) (SL aL) (SS aL)
        (vLx aL) (vSx aL) aL (κSL * aL) (T aL) (gradTL aL) (gradTS aL) x = 0)
    (hreg : ∀ᶠ aL in atTop,
      DifferentiableAt ℝ nField2 x ∧ ContDiffAt ℝ 2 (T aL) x ∧ T aL x ≠ 0)
    (ha2s : Tendsto (fun aL ↦ a2s aL / aL) atTop (𝓝 0))
    {C : ℝ}
    (hbd_surf : ∀ᶠ aL in atTop, |vecSurfaceDiv (nField2 x)
      (fun y ↦ ((T aL y) ^ 2)⁻¹ • scalarTangentialGrad (nField2 y) (T aL) y) x| ≤ C)
    (hbd_noncond : ∀ᶠ aL in atTop,
      |(ρs2 aL * (dtSigma_u2s aL +
          dotProduct (vs2τ aL x) (scalarTangentialGrad (nField2 x) (u2s aL) x))
        + ρL aL * (uLx aL - u2s aL x) * (vLn aL - vs2n aL)) -
      (⟪Ss2 aL, dirVecSurfaceGrad (nField2 x) (vs2 aL) x⟫_ℝ +
        dotProduct (nField2 x) (SL aL *ᵥ (vLx aL - vs2 aL x)) -
        dotProduct (nField2 x) (SS aL *ᵥ (vSx aL - vs2 aL x)) -
        (2 : ℝ)⁻¹ * ρL aL * (vLn aL - vs2n aL) *
          dotProduct (vs2 aL x - vLx aL) (vs2 aL x - vLx aL))| ≤ C) :
    Tendsto (fun aL ↦ ((T aL x) ^ 2)⁻¹ *
      (dotProduct (gradTL aL) (nField2 x) - κSL * dotProduct (gradTS aL) (nField2 x)))
      atTop (𝓝 0) := by
  refine tendsto_interface_flux_reduction (cg := fun _ ↦ 0) (gs := fun _ ↦ 0) (C := max C 0)
    ha2s (by simp only [zero_div, tendsto_const_nhds])
    (by filter_upwards [hbd_surf] with aL ha; rw [abs_neg]; exact ha.trans (le_max_left _ _))
    (Eventually.of_forall fun _ ↦ by rw [abs_zero]; exact le_max_right C 0)
    (by filter_upwards [hbd_noncond] with aL ha; exact ha.trans (le_max_left _ _)) ?_
  filter_upwards [hres, hreg] with aL h0 ⟨hn, hT, hT0⟩
  have hflux_eq : (fun y ↦ fourierSurfaceHeatFlux (a2s aL) (nField2 y) (T aL) y) =
      fun y ↦ (-a2s aL) • (((T aL y) ^ 2)⁻¹ • scalarTangentialGrad (nField2 y) (T aL) y) :=
    funext fun y ↦ fourierSurfaceHeatFlux_eq_neg_smul_invSq (a2s aL) (nField2 y) (T aL) y
  have hinv_d := differentiableAt_invSq_smul_scalarTangentialGrad hn hT hT0
  rw [liquidSolidEnergyResidual_def, hflux_eq, vecSurfaceDiv_smul (nField2 x) (-a2s aL) hinv_d]
    at h0
  linarith [show (aL / (T aL x) ^ 2) * dotProduct (gradTL aL) (nField2 x) -
      (κSL * aL / (T aL x) ^ 2) * dotProduct (gradTS aL) (nField2 x) =
      aL * (((T aL x) ^ 2)⁻¹ *
        (dotProduct (gradTL aL) (nField2 x) - κSL * dotProduct (gradTS aL) (nField2 x))) by ring]

/-- Cancellation of `T(x)⁻²` in the limiting liquid-solid normal heat-flux continuity condition
`a^L (∇T|_L ⬝ᵥ n₂) = a^S (∇T|_S ⬝ᵥ n₂)` for `T(x) ≠ 0`. -/
theorem liquidSolid_normalFlux_continuity {T0 aL aS : ℝ} {gradTL gradTS n2 : Fin 3 → ℝ}
    (hT0 : T0 ≠ 0) (haL : aL ≠ 0)
    (h : ((T0) ^ 2)⁻¹ * (dotProduct gradTL n2 - (aS / aL) * dotProduct gradTS n2) = 0) :
    aL * dotProduct gradTL n2 = aS * dotProduct gradTS n2 := by
  have hdiff : dotProduct gradTL n2 - (aS / aL) * dotProduct gradTS n2 = 0 :=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero 2 hT0))
  have hmul := congrArg (aL * ·) hdiff
  rw [mul_zero, mul_sub] at hmul
  field_simp [haL] at hmul
  linarith

/-- Limiting liquid-solid normal heat-flux continuity from convergence of temperature and normal
gradients along `a^L → +∞`. -/
theorem liquidSolid_normalFlux_continuity_of_tendsto {n2 : Fin 3 → ℝ} {T0 κSL : ℝ}
    {T : ℝ → ℝ} {gradTL gradTS : ℝ → Fin 3 → ℝ} {gradTL0 gradTS0 : Fin 3 → ℝ}
    (hT0 : T0 ≠ 0) (hT : Tendsto T atTop (𝓝 T0))
    (hL : Tendsto gradTL atTop (𝓝 gradTL0)) (hS : Tendsto gradTS atTop (𝓝 gradTS0))
    (hflux : Tendsto (fun aL ↦ (T aL ^ 2)⁻¹ *
      (dotProduct (gradTL aL) n2 - κSL * dotProduct (gradTS aL) n2)) atTop (𝓝 0)) :
    dotProduct gradTL0 n2 = κSL * dotProduct gradTS0 n2 := by
  have hdot {g : ℝ → Fin 3 → ℝ} {g0 : Fin 3 → ℝ} (hg : Tendsto g atTop (𝓝 g0)) :
      Tendsto (fun a ↦ dotProduct (g a) n2) atTop (𝓝 (dotProduct g0 n2)) := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((((continuous_apply 0).tendsto g0).comp hg).mul tendsto_const_nhds).add
      ((((continuous_apply 1).tendsto g0).comp hg).mul tendsto_const_nhds)).add
      ((((continuous_apply 2).tendsto g0).comp hg).mul tendsto_const_nhds)
  have hlim : Tendsto (fun aL ↦ (T aL ^ 2)⁻¹ *
      (dotProduct (gradTL aL) n2 - κSL * dotProduct (gradTS aL) n2)) atTop
      (𝓝 ((T0 ^ 2)⁻¹ * (dotProduct gradTL0 n2 - κSL * dotProduct gradTS0 n2))) :=
    ((hT.pow 2).inv₀ (pow_ne_zero 2 hT0)).mul
      ((hdot hL).sub (tendsto_const_nhds.mul (hdot hS)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp (tendsto_nhds_unique hlim hflux)).resolve_left
    (inv_ne_zero (pow_ne_zero 2 hT0)))

/-- **High-conductivity liquid-gas interface limit**: when `a₁^s / a^L → 0` and `a^G / a^L → 0`,
dividing the liquid-gas energy equation by `a^L` and sending `a^L → +∞` drives
`T(x)⁻² (∇_x T|_L ⬝ᵥ n₁)` to `0`. -/
theorem tendsto_liquidGasNeumann_of_liquidGasEnergyResidual {nField1 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} {ρs1 dtSigma_u1s : ℝ → ℝ} {u1s : ℝ → (Fin 3 → ℝ) → ℝ}
    {vs1τ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρL uLx vLn vs1n a1s : ℝ → ℝ}
    {Ss1 : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {vs1 : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {vLx : ℝ → Fin 3 → ℝ} {pG vGn aG : ℝ → ℝ}
    {T : ℝ → (Fin 3 → ℝ) → ℝ} {gradTL gradTG : ℝ → Fin 3 → ℝ}
    (hres : ∀ᶠ aL in atTop,
      liquidGasEnergyResidual nField1 (ρs1 aL) (dtSigma_u1s aL) (u1s aL) (vs1τ aL)
        (ρL aL) (uLx aL) (vLn aL) (vs1n aL) (a1s aL) (Ss1 aL) (vs1 aL) (SL aL)
        (vLx aL) (pG aL) (vGn aL) aL (aG aL) (T aL) (gradTL aL) (gradTG aL) x = 0)
    (hreg : ∀ᶠ aL in atTop,
      DifferentiableAt ℝ nField1 x ∧ ContDiffAt ℝ 2 (T aL) x ∧ T aL x ≠ 0)
    (ha1s : Tendsto (fun aL ↦ a1s aL / aL) atTop (𝓝 0))
    (haG : Tendsto (fun aL ↦ aG aL / aL) atTop (𝓝 0))
    {C : ℝ}
    (hbd_surf : ∀ᶠ aL in atTop, |vecSurfaceDiv (nField1 x)
      (fun y ↦ ((T aL y) ^ 2)⁻¹ • scalarTangentialGrad (nField1 y) (T aL) y) x| ≤ C)
    (hbd_gas : ∀ᶠ aL in atTop, |((T aL x) ^ 2)⁻¹ * dotProduct (gradTG aL) (nField1 x)| ≤ C)
    (hbd_noncond : ∀ᶠ aL in atTop,
      |(ρs1 aL * (dtSigma_u1s aL +
          dotProduct (vs1τ aL x) (scalarTangentialGrad (nField1 x) (u1s aL) x))
        + ρL aL * (uLx aL - u1s aL x) * (vLn aL - vs1n aL)) -
      (⟪Ss1 aL, dirVecSurfaceGrad (nField1 x) (vs1 aL) x⟫_ℝ +
        dotProduct (nField1 x) (SL aL *ᵥ (vLx aL - vs1 aL x)) -
        pG aL * (vGn aL - vs1n aL) -
        (2 : ℝ)⁻¹ * ρL aL * (vLn aL - vs1n aL) *
          dotProduct (vLx aL - vs1 aL x) (vLx aL - vs1 aL x))| ≤ C) :
    Tendsto (fun aL ↦ ((T aL x) ^ 2)⁻¹ * dotProduct (gradTL aL) (nField1 x)) atTop (𝓝 0) := by
  refine tendsto_interface_flux_reduction (C := C) ha1s haG
    (by filter_upwards [hbd_surf] with aL ha; rw [abs_neg]; exact ha) hbd_gas hbd_noncond ?_
  filter_upwards [hres, hreg] with aL h0 ⟨hn, hT, hT0⟩
  have hflux_eq : (fun y ↦ fourierSurfaceHeatFlux (a1s aL) (nField1 y) (T aL) y) =
      fun y ↦ (-a1s aL) • (((T aL y) ^ 2)⁻¹ • scalarTangentialGrad (nField1 y) (T aL) y) :=
    funext fun y ↦ fourierSurfaceHeatFlux_eq_neg_smul_invSq (a1s aL) (nField1 y) (T aL) y
  have hinv_d := differentiableAt_invSq_smul_scalarTangentialGrad hn hT hT0
  rw [liquidGasEnergyResidual_def, hflux_eq, vecSurfaceDiv_smul (nField1 x) (-a1s aL) hinv_d] at h0
  linarith [show (aL / (T aL x) ^ 2) * dotProduct (gradTL aL) (nField1 x) =
      aL * (((T aL x) ^ 2)⁻¹ * dotProduct (gradTL aL) (nField1 x)) by ring,
    show (aG aL / (T aL x) ^ 2) * dotProduct (gradTG aL) (nField1 x) =
      aG aL * (((T aL x) ^ 2)⁻¹ * dotProduct (gradTG aL) (nField1 x)) by ring]

/-- Homogeneous Neumann condition on `Σ₁` or `Σ₃` from `T(x)⁻² (∇T ⬝ᵥ n) = 0` when `T(x) ≠ 0`. -/
theorem normalGrad_eq_zero_of_invSq_mul {T0 : ℝ} {gradT n : Fin 3 → ℝ} (hT0 : T0 ≠ 0)
    (h : ((T0) ^ 2)⁻¹ * dotProduct gradT n = 0) :
    dotProduct gradT n = 0 :=
  (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero 2 hT0))

/-- **High-conductivity solid heat equation limit**: dividing the rigid-solid advection-conduction
equation by `a^S` and sending `a^S → +∞` with bounded convective terms drives
`div_x (T⁻² ∇_x T)` to `0`. -/
theorem tendsto_solidHeat_of_solidEnergy {x : Fin 3 → ℝ} {cmS ρS dtT : ℝ → ℝ}
    {U ω : ℝ → ℝ → (Fin 3 → ℝ)} {t : ℝ → ℝ} {T : ℝ → (Fin 3 → ℝ) → ℝ}
    (heq : ∀ᶠ aS in atTop, cmS aS * ρS aS * (dtT aS +
        dotProduct (rigidVelocity (U aS) (ω aS) x (t aS)) (ambientGrad (T aS) x)) =
      aS * ambientDivVec (fun y ↦ ((T aS y) ^ 2)⁻¹ • ambientGrad (T aS) y) x)
    {C : ℝ} (hbd : ∀ᶠ aS in atTop, |cmS aS * ρS aS * (dtT aS +
        dotProduct (rigidVelocity (U aS) (ω aS) x (t aS)) (ambientGrad (T aS) x))| ≤ C) :
    Tendsto (fun aS ↦ ambientDivVec (fun y ↦ ((T aS y) ^ 2)⁻¹ • ambientGrad (T aS) y) x)
      atTop (𝓝 0) := by
  refine (tendsto_div_atTop_zero_of_eventually_abs_le C hbd).congr' ?_
  filter_upwards [heq, eventually_gt_atTop (0 : ℝ)] with aS h haS
  rw [h, mul_div_cancel_left₀ _ haS.ne']

/-- **High-conductivity gas-solid interface limit**: when `a₃^s / a^S → 0` and `a^G / a^S → 0`,
dividing the gas-solid energy equation by `a^S` and sending `a^S → +∞` drives
`T(x)⁻² (∇_x T|_S ⬝ᵥ n₃)` to `0`. -/
theorem tendsto_gasSolidNeumann_of_gasSolidEnergyResidual {nField3 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} {ρs3 dtSigma_u3s : ℝ → ℝ} {u3s : ℝ → (Fin 3 → ℝ) → ℝ}
    {vs3τ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {a3s : ℝ → ℝ} {Ss3 : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {vs3 : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SG SS : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {vGx vSx : ℝ → Fin 3 → ℝ} {aG : ℝ → ℝ} {T : ℝ → (Fin 3 → ℝ) → ℝ}
    {gradTG gradTS : ℝ → Fin 3 → ℝ}
    (hres : ∀ᶠ aS in atTop,
      gasSolidEnergyResidual nField3 (ρs3 aS) (dtSigma_u3s aS) (u3s aS) (vs3τ aS) (a3s aS)
        (Ss3 aS) (vs3 aS) (SG aS) (SS aS) (vGx aS) (vSx aS) (aG aS) aS (T aS)
        (gradTG aS) (gradTS aS) x = 0)
    (hreg : ∀ᶠ aS in atTop,
      DifferentiableAt ℝ nField3 x ∧ ContDiffAt ℝ 2 (T aS) x ∧ T aS x ≠ 0)
    (ha3s : Tendsto (fun aS ↦ a3s aS / aS) atTop (𝓝 0))
    (haG : Tendsto (fun aS ↦ aG aS / aS) atTop (𝓝 0))
    {C : ℝ}
    (hbd_surf : ∀ᶠ aS in atTop, |vecSurfaceDiv (nField3 x)
      (fun y ↦ ((T aS y) ^ 2)⁻¹ • scalarTangentialGrad (nField3 y) (T aS) y) x| ≤ C)
    (hbd_gas : ∀ᶠ aS in atTop, |((T aS x) ^ 2)⁻¹ * dotProduct (gradTG aS) (nField3 x)| ≤ C)
    (hbd_noncond : ∀ᶠ aS in atTop,
      |ρs3 aS * (dtSigma_u3s aS +
          dotProduct (vs3τ aS x) (scalarTangentialGrad (nField3 x) (u3s aS) x)) -
      (⟪Ss3 aS, dirVecSurfaceGrad (nField3 x) (vs3 aS) x⟫_ℝ +
        dotProduct (nField3 x) (SG aS *ᵥ (vGx aS - vs3 aS x)) -
        dotProduct (nField3 x) (SS aS *ᵥ (vSx aS - vs3 aS x)))| ≤ C) :
    Tendsto (fun aS ↦ ((T aS x) ^ 2)⁻¹ * dotProduct (gradTS aS) (nField3 x)) atTop (𝓝 0) := by
  refine tendsto_interface_flux_reduction (C := C) ha3s haG hbd_surf hbd_gas
    (by filter_upwards [hbd_noncond] with aS ha; rw [abs_neg]; exact ha) ?_
  filter_upwards [hres, hreg] with aS h0 ⟨hn, hT, hT0⟩
  have hflux_eq : (fun y ↦ fourierSurfaceHeatFlux (a3s aS) (nField3 y) (T aS) y) =
      fun y ↦ (-a3s aS) • (((T aS y) ^ 2)⁻¹ • scalarTangentialGrad (nField3 y) (T aS) y) :=
    funext fun y ↦ fourierSurfaceHeatFlux_eq_neg_smul_invSq (a3s aS) (nField3 y) (T aS) y
  have hinv_d := differentiableAt_invSq_smul_scalarTangentialGrad hn hT hT0
  rw [gasSolidEnergyResidual_def, hflux_eq, vecSurfaceDiv_smul (nField3 x) (-a3s aS) hinv_d] at h0
  linarith [show (aG aS / (T aS x) ^ 2) * dotProduct (gradTG aS) (nField3 x) =
      aG aS * (((T aS x) ^ 2)⁻¹ * dotProduct (gradTG aS) (nField3 x)) by ring,
    show (aS / (T aS x) ^ 2) * dotProduct (gradTS aS) (nField3 x) =
      aS * (((T aS x) ^ 2)⁻¹ * dotProduct (gradTS aS) (nField3 x)) by ring]

end AsymptoticReductions

/-! ### 3. Headline 3D Nonlinear Elliptic Transmission Constancy Theorem -/

section NonlinearHeatTransmission

/-- Stationary nonlinear heat equation `div(T⁻² ∇T) = 0` on a subset `U ⊆ ℝ³`. -/
def IsNonlinearHeatHarmonicOn (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ U, TauCeti.PDE.divVec (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x = 0
theorem isNonlinearHeatHarmonicOn_def (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    IsNonlinearHeatHarmonicOn T U ↔
      ∀ x ∈ U, TauCeti.PDE.divVec (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x = 0 := Iff.rfl
@[simp, grind =] theorem isNonlinearHeatHarmonicOn_iff (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    IsNonlinearHeatHarmonicOn T U ↔
      ∀ x ∈ U, TauCeti.PDE.divVec (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x = 0 := Iff.rfl

private def eLp3' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
private lemma eLp3'_apply (x : EuclideanSpace ℝ (Fin 3)) : eLp3' x = ofEuclidean3 x := by
  rw [ofEuclidean3_def]; rfl
private lemma eLp3'_symm_apply (v : Fin 3 → ℝ) : eLp3'.symm v = toEuclidean3 v := by
  rw [toEuclidean3_def]; rfl
private lemma eLp3'_single (i : Fin 3) :
    eLp3' (EuclideanSpace.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  ext j; simp [eLp3', Pi.single_apply, eq_comm]

private lemma divVec_toEuclidean3_comp' {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u (ofEuclidean3 x)) :
    TauCeti.PDE.divVec (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) x =
      ambientDivVec u (ofEuclidean3 x) := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ eLp3'.symm (u (eLp3' y))
  have hFeq : (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) = F := by
    funext y; simp [F, eLp3'_apply, eLp3'_symm_apply]
  have hu' : DifferentiableAt ℝ u (eLp3' x) := by rwa [eLp3'_apply]
  have hF_diff : DifferentiableAt ℝ F x :=
    eLp3'.symm.differentiableAt.comp x (hu'.comp x eLp3'.differentiableAt)
  rw [hFeq, TauCeti.PDE.divVec_eq_sum_single hF_diff, ambientDivVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 3) ↦ F y i) = (fun z : Fin 3 → ℝ ↦ u z i) ∘ eLp3' :=
    rfl
  have hui : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ u z i) (eLp3' x) :=
    differentiableAt_pi.mp hu' i
  have hcomp := (hui.hasFDerivAt.comp x eLp3'.hasFDerivAt).fderiv
  rw [hcoord, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eLp3'_single,
    eLp3'_apply]

/-- Pointwise equivalence between `TauCeti.PDE.divVec (T⁻² • gradient T)` on `EuclideanSpace`
and `ambientDivVec (T⁻² • ambientGrad T)` on `Fin 3 → ℝ`. -/
theorem divVec_invSq_smul_gradient_eq_ambientDivVec {T : (Fin 3 → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hT : ContDiffAt ℝ 2 T (ofEuclidean3 x))
    (hT0 : T (ofEuclidean3 x) ≠ 0) :
    TauCeti.PDE.divVec
        (fun y ↦ ((T (ofEuclidean3 y)) ^ 2)⁻¹ • gradient (fun z ↦ T (ofEuclidean3 z)) y) x =
      ambientDivVec (fun z ↦ ((T z) ^ 2)⁻¹ • ambientGrad T z) (ofEuclidean3 x) := by
  have hgrad_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((T (ofEuclidean3 y)) ^ 2)⁻¹ • gradient (fun z ↦ T (ofEuclidean3 z)) y) =
      fun y ↦ toEuclidean3 (((T (ofEuclidean3 y)) ^ 2)⁻¹ • ambientGrad T (ofEuclidean3 y)) := by
    funext y
    have hgr : gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ T (ofEuclidean3 z)) y =
        toEuclidean3 (ambientGrad T (ofEuclidean3 y)) := by
      simpa [ofEuclidean3_def, ambientGrad_def] using gradient_comp_ofLp T y
    rw [hgr, ← eLp3'_symm_apply, ← eLp3'_symm_apply, map_smul]
  rw [hgrad_eq]
  exact divVec_toEuclidean3_comp' (differentiableAt_invSq_smul_ambientGrad hT hT0)

/-- Equivalence between `IsNonlinearHeatHarmonicOn` on `EuclideanSpace ℝ (Fin 3)` and the
coordinate `ambientDivVec` stationary heat equation. -/
theorem isNonlinearHeatHarmonicOn_comp_ofEuclidean3_iff {T : (Fin 3 → ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hreg : ∀ x ∈ U, ContDiffAt ℝ 2 T (ofEuclidean3 x) ∧ T (ofEuclidean3 x) ≠ 0) :
    IsNonlinearHeatHarmonicOn (fun y ↦ T (ofEuclidean3 y)) U ↔
      ∀ x ∈ U, ambientDivVec (fun z ↦ ((T z) ^ 2)⁻¹ • ambientGrad T z) (ofEuclidean3 x) = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← divVec_invSq_smul_gradient_eq_ambientDivVec (hreg x hx).1 (hreg x hx).2]; exact h x hx
  · rw [divVec_invSq_smul_gradient_eq_ambientDivVec (hreg x hx).1 (hreg x hx).2]; exact h x hx

private lemma contDiffAt_gradient_of_contDiffAt_two {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hT : ContDiffAt ℝ 2 T x) :
    ContDiffAt ℝ 1 (gradient T) x := by
  let dualInv : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hgr_eq : gradient T = fun y ↦ dualInv (fderiv ℝ T y) := by funext y; rfl
  rw [hgr_eq]; exact dualInv.contDiff.contDiffAt.comp x (hT.fderiv_right (m := 1) (by norm_num))

private lemma contDiffOn_invSq_smul_gradient {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hT : ContDiffOn ℝ 2 T W)
    (hT_pos : ∀ y ∈ W, 0 < T y) :
    ContDiffOn ℝ 1 (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) W :=
  (((hT.of_le (by norm_num)).pow 2).inv fun y hy ↦ pow_ne_zero 2 (hT_pos y hy).ne').smul
    fun y hy ↦ (contDiffAt_gradient_of_contDiffAt_two (hT.contDiffAt (hW.mem_nhds hy)))
      |>.contDiffWithinAt

private lemma contDiffOn_neg_div_cube_smul_gradient (a : ℝ) {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hT : ContDiffOn ℝ 2 T W)
    (hT_pos : ∀ y ∈ W, 0 < T y) :
    ContDiffOn ℝ 1 (fun y ↦ -(a / (T y) ^ 3) • gradient T y) W :=
  ((contDiffOn_const.div ((hT.of_le (by norm_num)).pow 3)
    fun y hy ↦ pow_ne_zero 3 (hT_pos y hy).ne').neg).smul
    fun y hy ↦ (contDiffAt_gradient_of_contDiffAt_two (hT.contDiffAt (hW.mem_nhds hy)))
      |>.contDiffWithinAt

/-- **Key weighted divergence identity**: for `C²` `T > 0` on an open set `W ⊆ ℝ³` and `a : ℝ`,
`div(-(a / T³) ∇T) = -(a / T) div(T⁻² ∇T) + a ‖∇T‖² / T⁴` at every `x ∈ W`. -/
theorem divVec_neg_div_cube_smul_gradient {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hT : ContDiffOn ℝ 2 T W)
    (hT_pos : ∀ y ∈ W, 0 < T y) (a : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ W) :
    TauCeti.PDE.divVec (fun y ↦ -(a / (T y) ^ 3) • gradient T y) x =
      -(a / T x) * TauCeti.PDE.divVec (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x +
        a * ‖gradient T x‖ ^ 2 / (T x) ^ 4 := by
  have hTx : ContDiffAt ℝ 2 T x := hT.contDiffAt (hW.mem_nhds hx)
  have hTx_pos : 0 < T x := hT_pos x hx
  have hT_diff : DifferentiableAt ℝ T x := hTx.differentiableAt (by norm_num)
  have hG_diff : DifferentiableAt ℝ (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x :=
    ((contDiffOn_invSq_smul_gradient hW hT hT_pos).contDiffAt (hW.mem_nhds hx)).differentiableAt
      one_ne_zero
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ -a / T y
  have hf_eq : f = fun y ↦ (-a) * (T y)⁻¹ := funext fun y ↦ div_eq_mul_inv (-a) (T y)
  have hfinv : HasFDerivAt (fun y ↦ (T y)⁻¹) (-((T x) ^ 2)⁻¹ • fderiv ℝ T x) x :=
    (hasDerivAt_inv hTx_pos.ne').comp_hasFDerivAt x hT_diff.hasFDerivAt
  have hf_fd :
      HasFDerivAt f (InnerProductSpace.toDual ℝ _ ((a / (T x) ^ 2) • gradient T x)) x := by
    have h1 := hfinv.const_mul (-a)
    rw [← hf_eq] at h1
    refine h1.congr_fderiv ?_
    rw [map_smul, toDual_gradient]
    ext v; simp [smul_eq_mul]; ring
  have hf_grad : HasGradientAt f ((a / (T x) ^ 2) • gradient T x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hf_fd
  have hsplit : (fun y ↦ -(a / (T y) ^ 3) • gradient T y) =
      fun y ↦ f y • (((T y) ^ 2)⁻¹ • gradient T y) := by
    funext y; rw [smul_smul]; congr 1
    by_cases hy : T y = 0
    · simp [f, hy]
    · simp only [f]; field_simp [hy]
  rw [hsplit, TauCeti.PDE.divVec_smul_fun hf_fd.differentiableAt hG_diff, hf_grad.gradient,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  dsimp only [f]
  have hcoeff1 : (a / (T x) ^ 2) * (((T x) ^ 2)⁻¹ * ‖gradient T x‖ ^ 2) =
      a * ‖gradient T x‖ ^ 2 / (T x) ^ 4 := by field_simp [hTx_pos.ne']
  have hcoeff2 : -a / T x = -(a / T x) := by ring
  rw [hcoeff1, hcoeff2, add_comm]

private lemma continuousOn_divVec_of_contDiffOn
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W) :
    ContinuousOn (TauCeti.PDE.divVec F) W := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum : TauCeti.PDE.divVec F =
      fun x ↦ ∑ i : Fin 3, ⟪fderiv ℝ F x (b i), b i⟫_ℝ :=
    funext fun x ↦ TauCeti.PDE.divVec_eq_sum_orthonormalBasis b F x
  have hterm (i : Fin 3) : ContinuousOn (fun x ↦ ⟪fderiv ℝ F x (b i), b i⟫_ℝ) W :=
    ((hF.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const).inner
      continuousOn_const
  rw [hsum]; simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma eq_zero_on_closure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {g : E → ℝ} {s : Set E} (hg : ContinuousOn g (closure s))
    (hs : ∀ x ∈ s, g x = 0) : ∀ x ∈ closure s, g x = 0 := by
  intro x hx; by_contra hne
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hg x hx) |g x| (abs_pos.mpr hne)
  obtain ⟨y, hy_s, hy_dist⟩ := Metric.mem_closure_iff.mp hx δ hδ
  have h1 := hclose (subset_closure hy_s) (by rwa [dist_comm])
  rw [hs y hy_s, dist_zero_left] at h1; exact lt_irrefl _ h1

/-- Surface-measure restriction agreement: for any domain `Ω ⊆ ℝⁿ` and any measurable subset
`Σ₂ ⊆ frontier Ω`, `(surfaceMeasure Ω).restrict Σ₂ = μHE[n - 1].restrict Σ₂`. -/
theorem surfaceMeasure_restrict_eq_of_subset_frontier {n : ℕ}
    {Ω Sigma2 : Set (EuclideanSpace ℝ (Fin n))} (hSigma2 : MeasurableSet Sigma2)
    (hsub : Sigma2 ⊆ frontier Ω) :
    (TauCeti.PDE.surfaceMeasure Ω).restrict Sigma2 =
      (Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict Sigma2 := by
  rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_restrict hSigma2,
    Set.inter_eq_left.mpr hsub]

/-- Reducing a `surfaceMeasure Ω` integral to `μHE[n - 1]` over `Σ₂ ⊆ frontier Ω` when the
integrand vanishes on `frontier Ω \ Σ₂`. -/
theorem surfaceMeasure_integral_eq_setIntegral_of_zero_outside {n : ℕ}
    {Ω Sigma2 : Set (EuclideanSpace ℝ (Fin n))} (hSigma2 : MeasurableSet Sigma2)
    (hsub : Sigma2 ⊆ frontier Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : ∀ x ∈ frontier Ω \ Sigma2, f x = 0) :
    (∫ x, f x ∂TauCeti.PDE.surfaceMeasure Ω) =
      ∫ x in Sigma2, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [TauCeti.PDE.surfaceMeasure_def, ← integral_indicator isClosed_frontier.measurableSet,
    ← integral_indicator hSigma2]
  congr 1; ext x
  by_cases hxS : x ∈ Sigma2
  · rw [indicator_of_mem (hsub hxS), indicator_of_mem hxS]
  · rw [indicator_of_notMem hxS]
    by_cases hxfr : x ∈ frontier Ω
    · rw [indicator_of_mem hxfr, hf0 x ⟨hxfr, hxS⟩]
    · rw [indicator_of_notMem hxfr]

/-- **Two-domain coupled nonlinear heat energy identity**: on compact smooth-boundary liquid and
solid domains `ΩL, ΩS ⊆ ℝ³` sharing an interface `Σ₂ ⊆ frontier ΩL ∩ frontier ΩS` with opposite
outward normals, temperature continuity, heat-flux continuity on `Σ₂`, and homogeneous Neumann
conditions on `frontier ΩL \ Σ₂` and `frontier ΩS \ Σ₂`, the combined gradient energy vanishes:
`∫_{ΩL} a^L ‖∇T_L‖² / T_L⁴ + ∫_{ΩS} a^S ‖∇T_S‖² / T_S⁴ = 0`. -/
theorem isothermal_transmission_energy_identity
    {ΩL ΩS Sigma2 WL WS : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL) (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    (hSigma2_meas : MeasurableSet Sigma2) (hSigma2_subL : Sigma2 ⊆ frontier ΩL)
    (hSigma2_subS : Sigma2 ⊆ frontier ΩS)
    (hn_opp : ∀ x ∈ Sigma2,
      TauCeti.PDE.boundaryOutwardUnitNormal ΩL x = -TauCeti.PDE.boundaryOutwardUnitNormal ΩS x)
    (hWL : IsOpen WL) (hΩL_sub : ΩL ⊆ WL) (hWS : IsOpen WS) (hΩS_sub : ΩS ⊆ WS)
    {TL TS : EuclideanSpace ℝ (Fin 3) → ℝ} (hTL_cd : ContDiffOn ℝ 2 TL WL)
    (hTS_cd : ContDiffOn ℝ 2 TS WS) (hTL_pos : ∀ x ∈ WL, 0 < TL x) (hTS_pos : ∀ x ∈ WS, 0 < TS x)
    (aL aS : ℝ) (hL_harm : IsNonlinearHeatHarmonicOn TL (interior ΩL))
    (hS_harm : IsNonlinearHeatHarmonicOn TS (interior ΩS)) (hT_cont : ∀ x ∈ Sigma2, TL x = TS x)
    (hflux_cont : ∀ x ∈ Sigma2,
      aL * ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        aS * ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ)
    (hLG_bc : ∀ x ∈ frontier ΩL \ Sigma2,
      ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ = 0)
    (hGS_bc : ∀ x ∈ frontier ΩS \ Sigma2,
      ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ = 0) :
    (∫ x in ΩL, aL * ‖gradient TL x‖ ^ 2 / (TL x) ^ 4) +
      (∫ x in ΩS, aS * ‖gradient TS x‖ ^ 2 / (TS x) ^ 4) = 0 := by
  let FL : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ -(aL / (TL y) ^ 3) • gradient TL y
  let FS : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ -(aS / (TS y) ^ 3) • gradient TS y
  have hggL := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩL hWL hΩL_sub
    (contDiffOn_neg_div_cube_smul_gradient aL hWL hTL_cd hTL_pos)
  have hggS := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩS hWS hΩS_sub
    (contDiffOn_neg_div_cube_smul_gradient aS hWS hTS_cd hTS_pos)
  have hharmL_cl : ∀ x ∈ ΩL, TauCeti.PDE.divVec (fun y ↦ ((TL y) ^ 2)⁻¹ • gradient TL y) x = 0 :=
    fun x hx ↦ eq_zero_on_closure_of_continuousOn
      ((continuousOn_divVec_of_contDiffOn hWL (contDiffOn_invSq_smul_gradient hWL hTL_cd hTL_pos))
        |>.mono (hΩL.closure_interior.symm ▸ hΩL_sub))
      (fun y hy ↦ hL_harm y hy) x (hΩL.closure_interior.symm ▸ hx)
  have hharmS_cl : ∀ x ∈ ΩS, TauCeti.PDE.divVec (fun y ↦ ((TS y) ^ 2)⁻¹ • gradient TS y) x = 0 :=
    fun x hx ↦ eq_zero_on_closure_of_continuousOn
      ((continuousOn_divVec_of_contDiffOn hWS (contDiffOn_invSq_smul_gradient hWS hTS_cd hTS_pos))
        |>.mono (hΩS.closure_interior.symm ▸ hΩS_sub))
      (fun y hy ↦ hS_harm y hy) x (hΩS.closure_interior.symm ▸ hx)
  have hdivL_eq : (∫ x in ΩL, TauCeti.PDE.divVec FL x) =
      ∫ x in ΩL, aL * ‖gradient TL x‖ ^ 2 / (TL x) ^ 4 :=
    setIntegral_congr_fun hΩL.isClosed.measurableSet fun x hx ↦ by
      rw [divVec_neg_div_cube_smul_gradient hWL hTL_cd hTL_pos aL (hΩL_sub hx),
        hharmL_cl x hx, mul_zero, zero_add]
  have hdivS_eq : (∫ x in ΩS, TauCeti.PDE.divVec FS x) =
      ∫ x in ΩS, aS * ‖gradient TS x‖ ^ 2 / (TS x) ^ 4 :=
    setIntegral_congr_fun hΩS.isClosed.measurableSet fun x hx ↦ by
      rw [divVec_neg_div_cube_smul_gradient hWS hTS_cd hTS_pos aS (hΩS_sub hx),
        hharmS_cl x hx, mul_zero, zero_add]
  let gS : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (aS / (TS x) ^ 3) * ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ
  have hbdL : (∫ x, ⟪FL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ
      ∂TauCeti.PDE.surfaceMeasure ΩL) =
      ∫ x in Sigma2, gS x ∂(Measure.euclideanHausdorffMeasure (3 - 1)) := by
    rw [surfaceMeasure_integral_eq_setIntegral_of_zero_outside hSigma2_meas hSigma2_subL
      (fun x hx ↦ by simp only [FL, real_inner_smul_left, hLG_bc x hx, mul_zero])]
    refine setIntegral_congr_fun hSigma2_meas fun x hx ↦ ?_
    have hTS0 : TS x ≠ 0 := (hTS_pos x (hΩS_sub (hΩS.frontier_subset (hSigma2_subS hx)))).ne'
    dsimp only [FL, gS]
    rw [hn_opp x hx, inner_neg_right, real_inner_smul_left, neg_mul, neg_neg,
      show (aL / (TL x) ^ 3) * ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        ((TL x) ^ 3)⁻¹ * (aL * ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ)
      by ring, hT_cont x hx, hflux_cont x hx]
    field_simp [hTS0]
  have hbdS : (∫ x, ⟪FS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ
      ∂TauCeti.PDE.surfaceMeasure ΩS) =
      -∫ x in Sigma2, gS x ∂(Measure.euclideanHausdorffMeasure (3 - 1)) := by
    rw [surfaceMeasure_integral_eq_setIntegral_of_zero_outside hSigma2_meas hSigma2_subS
      (fun x hx ↦ by simp only [FS, real_inner_smul_left, hGS_bc x hx, mul_zero]), ← integral_neg]
    exact setIntegral_congr_fun hSigma2_meas fun x _ ↦ by
      simp only [FS, gS, real_inner_smul_left, neg_mul]
  linarith [hggL, hggS, hdivL_eq, hdivS_eq, hbdL, hbdS]

private lemma continuousOn_energyIntegrand {a : ℝ} {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hΩ_sub : Ω ⊆ W)
    (hT_cd : ContDiffOn ℝ 2 T W) (hT_pos : ∀ x ∈ W, 0 < T x) :
    ContinuousOn (fun x ↦ a * ‖gradient T x‖ ^ 2 / (T x) ^ 4) Ω :=
  ((continuousOn_const.mul ((show ContinuousOn (gradient T) W from fun _ hx ↦
    (contDiffAt_gradient_of_contDiffAt_two
      (hT_cd.contDiffAt (hW.mem_nhds hx))).continuousAt.continuousWithinAt).norm.pow 2)).div
    (hT_cd.continuousOn.pow 4) fun x hx ↦ pow_ne_zero 4 (hT_pos x hx).ne').mono hΩ_sub

private lemma eq_zero_on_interior_of_continuousOn_nonneg_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cont : ContinuousOn g Ω)
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hint0 : (∫ x in Ω, g x) = 0) :
    ∀ x ∈ interior Ω, g x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hg_nn x₀ (interior_subset hx₀)) (Ne.symm hne)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨r₂, hr₂, hclose⟩ := Metric.continuousOn_iff.mp hg_cont x₀ (interior_subset hx₀)
    (g x₀ / 2) (half_pos hpos)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub_Ω : ball x₀ r ⊆ Ω := ((ball_subset_ball (min_le_left _ _)).trans hball₁).trans
    interior_subset
  have hlow : ∀ y ∈ ball x₀ r, g x₀ / 2 ≤ g y := fun y hy ↦ by
    have h1 := hclose y (hsub_Ω hy) ((mem_ball.mp hy).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hint_ball : ∫ y in ball x₀ r, g x₀ / 2 ≤ ∫ y in ball x₀ r, g y :=
    setIntegral_mono_on (integrableOn_const isBounded_ball.measure_lt_top.ne)
      ((hg_cont.integrableOn_compact hΩ.isCompact).mono_set hsub_Ω)
      isOpen_ball.measurableSet hlow
  have hint_le : ∫ y in ball x₀ r, g y ≤ ∫ y in Ω, g y :=
    setIntegral_mono_set (hg_cont.integrableOn_compact hΩ.isCompact)
      (ae_restrict_of_forall_mem hΩ.isClosed.measurableSet hg_nn)
      (Filter.Eventually.of_forall hsub_Ω)
  have hball_pos : 0 < (volume.real (ball x₀ r)) * (g x₀ / 2) :=
    mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne'
      isBounded_ball.measure_lt_top.ne) (half_pos hpos)
  rw [setIntegral_const, smul_eq_mul] at hint_ball; linarith

private lemma isConst_on_compactDomain_of_integral_zero
    {Ω W : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hconn : IsConnected (interior Ω)) (hW : IsOpen W) (hΩ_sub : Ω ⊆ W)
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT_cd : ContDiffOn ℝ 2 T W)
    (hT_pos : ∀ x ∈ W, 0 < T x) {a : ℝ} (ha : 0 < a)
    (hint0 : (∫ x in Ω, a * ‖gradient T x‖ ^ 2 / (T x) ^ 4) = 0) :
    ∃ T0 : ℝ, ∀ x ∈ Ω, T x = T0 := by
  have hg_cont := continuousOn_energyIntegrand (a := a) hW hΩ_sub hT_cd hT_pos
  have hg_nn : ∀ x ∈ Ω, 0 ≤ a * ‖gradient T x‖ ^ 2 / (T x) ^ 4 := fun x hx ↦ by
    have hT := hT_pos x (hΩ_sub hx); positivity
  have hg_0 := eq_zero_on_interior_of_continuousOn_nonneg_integral_eq_zero hΩ hg_cont hg_nn hint0
  have hf_0 : ∀ x ∈ interior Ω, fderiv ℝ T x = 0 := fun x hx ↦ by
    have hnorm0 : ‖gradient T x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp (hg_0 x hx)).resolve_right
        (pow_ne_zero 4 (hT_pos x (hΩ_sub (interior_subset hx))).ne'))).resolve_left ha.ne'
    rw [← toDual_gradient (𝕜 := ℝ), norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), map_zero]
  obtain ⟨T0, hT0⟩ := isOpen_interior.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected
    ((hT_cd.differentiableOn (by norm_num)).mono (interior_subset.trans hΩ_sub)) hf_0
  refine ⟨T0, fun x hx ↦ sub_eq_zero.mp (eq_zero_on_closure_of_continuousOn
    ((hT_cd.continuousOn.mono (hΩ.closure_interior.symm ▸ hΩ_sub)).sub continuousOn_const)
    (fun y hy ↦ sub_eq_zero.mpr (hT0 y hy)) x (hΩ.closure_interior.symm ▸ hx))⟩

/-- **Headline 3D Isothermal Transmission Constancy Theorem**: if `ΩL, ΩS ⊆ ℝ³` are compact
smooth-boundary domains with connected interiors sharing a measurable nonempty interface
`Σ₂ ⊆ frontier ΩL ∩ frontier ΩS` with opposite outward unit normals, and positive `C²` temperatures
`TL, TS` satisfy `div(T⁻² ∇T) = 0` in `interior ΩL` and `interior ΩS`, temperature continuity
`TL = TS` and normal heat-flux continuity `a^L ∂_n TL = a^S ∂_n TS` on `Σ₂`, and homogeneous
Neumann conditions on `frontier ΩL \ Σ₂` and `frontier ΩS \ Σ₂`, then there exists a uniform
constant temperature `T₀ > 0` such that `TL ≡ T₀` on `ΩL` and `TS ≡ T₀` on `ΩS`. -/
theorem isothermal_transmission_eq_const
    {ΩL ΩS Sigma2 WL WS : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL) (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    (hconnL : IsConnected (interior ΩL)) (hconnS : IsConnected (interior ΩS))
    (hSigma2_meas : MeasurableSet Sigma2) (hSigma2_ne : Sigma2.Nonempty)
    (hSigma2_subL : Sigma2 ⊆ frontier ΩL) (hSigma2_subS : Sigma2 ⊆ frontier ΩS)
    (hn_opp : ∀ x ∈ Sigma2,
      TauCeti.PDE.boundaryOutwardUnitNormal ΩL x = -TauCeti.PDE.boundaryOutwardUnitNormal ΩS x)
    (hWL : IsOpen WL) (hΩL_sub : ΩL ⊆ WL) (hWS : IsOpen WS) (hΩS_sub : ΩS ⊆ WS)
    {TL TS : EuclideanSpace ℝ (Fin 3) → ℝ} (hTL_cd : ContDiffOn ℝ 2 TL WL)
    (hTS_cd : ContDiffOn ℝ 2 TS WS) (hTL_pos : ∀ x ∈ WL, 0 < TL x) (hTS_pos : ∀ x ∈ WS, 0 < TS x)
    {aL aS : ℝ} (haL : 0 < aL) (haS : 0 < aS)
    (hL_harm : IsNonlinearHeatHarmonicOn TL (interior ΩL))
    (hS_harm : IsNonlinearHeatHarmonicOn TS (interior ΩS)) (hT_cont : ∀ x ∈ Sigma2, TL x = TS x)
    (hflux_cont : ∀ x ∈ Sigma2,
      aL * ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        aS * ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ)
    (hLG_bc : ∀ x ∈ frontier ΩL \ Sigma2,
      ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ = 0)
    (hGS_bc : ∀ x ∈ frontier ΩS \ Sigma2,
      ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ = 0) :
    ∃ T0 > 0, (∀ x ∈ ΩL, TL x = T0) ∧ (∀ x ∈ ΩS, TS x = T0) := by
  have henergy := isothermal_transmission_energy_identity hΩL hΩS hSigma2_meas hSigma2_subL
    hSigma2_subS hn_opp hWL hΩL_sub hWS hΩS_sub hTL_cd hTS_cd hTL_pos hTS_pos aL aS
    hL_harm hS_harm hT_cont hflux_cont hLG_bc hGS_bc
  have hIL_nn : 0 ≤ ∫ x in ΩL, aL * ‖gradient TL x‖ ^ 2 / (TL x) ^ 4 :=
    setIntegral_nonneg hΩL.isClosed.measurableSet fun x hx ↦ by
      have := hTL_pos x (hΩL_sub hx); positivity
  have hIS_nn : 0 ≤ ∫ x in ΩS, aS * ‖gradient TS x‖ ^ 2 / (TS x) ^ 4 :=
    setIntegral_nonneg hΩS.isClosed.measurableSet fun x hx ↦ by
      have := hTS_pos x (hΩS_sub hx); positivity
  obtain ⟨T0L, hTL_cl⟩ := isConst_on_compactDomain_of_integral_zero hΩL hconnL hWL hΩL_sub
    hTL_cd hTL_pos haL (by linarith)
  obtain ⟨T0S, hTS_cl⟩ := isConst_on_compactDomain_of_integral_zero hΩS hconnS hWS hΩS_sub
    hTS_cd hTS_pos haS (by linarith)
  obtain ⟨x₀, hx₀⟩ := hSigma2_ne
  have hx₀L : x₀ ∈ ΩL := hΩL.frontier_subset (hSigma2_subL hx₀)
  have hx₀S : x₀ ∈ ΩS := hΩS.frontier_subset (hSigma2_subS hx₀)
  have hT_eq : T0L = T0S := by rw [← hTL_cl x₀ hx₀L, ← hTS_cl x₀ hx₀S, hT_cont x₀ hx₀]
  have hT0L_pos : 0 < T0L := by rw [← hTL_cl x₀ hx₀L]; exact hTL_pos x₀ (hΩL_sub hx₀L)
  exact ⟨T0L, hT0L_pos, hTL_cl, fun x hx ↦ hT_eq ▸ hTS_cl x hx⟩

/-- Variant of `isothermal_transmission_eq_const` taking `IsConnected ΩL` and `IsConnected ΩS`
directly via `IsCompactSmoothDomain.isConnected_interior_iff`. -/
theorem isothermal_transmission_eq_const_of_isConnected
    {ΩL ΩS Sigma2 WL WS : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL) (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    (hconnL : IsConnected ΩL) (hconnS : IsConnected ΩS) (hSigma2_meas : MeasurableSet Sigma2)
    (hSigma2_ne : Sigma2.Nonempty) (hSigma2_subL : Sigma2 ⊆ frontier ΩL)
    (hSigma2_subS : Sigma2 ⊆ frontier ΩS)
    (hn_opp : ∀ x ∈ Sigma2,
      TauCeti.PDE.boundaryOutwardUnitNormal ΩL x = -TauCeti.PDE.boundaryOutwardUnitNormal ΩS x)
    (hWL : IsOpen WL) (hΩL_sub : ΩL ⊆ WL) (hWS : IsOpen WS) (hΩS_sub : ΩS ⊆ WS)
    {TL TS : EuclideanSpace ℝ (Fin 3) → ℝ} (hTL_cd : ContDiffOn ℝ 2 TL WL)
    (hTS_cd : ContDiffOn ℝ 2 TS WS) (hTL_pos : ∀ x ∈ WL, 0 < TL x) (hTS_pos : ∀ x ∈ WS, 0 < TS x)
    {aL aS : ℝ} (haL : 0 < aL) (haS : 0 < aS)
    (hL_harm : IsNonlinearHeatHarmonicOn TL (interior ΩL))
    (hS_harm : IsNonlinearHeatHarmonicOn TS (interior ΩS)) (hT_cont : ∀ x ∈ Sigma2, TL x = TS x)
    (hflux_cont : ∀ x ∈ Sigma2,
      aL * ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        aS * ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ)
    (hLG_bc : ∀ x ∈ frontier ΩL \ Sigma2,
      ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ = 0)
    (hGS_bc : ∀ x ∈ frontier ΩS \ Sigma2,
      ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ = 0) :
    ∃ T0 > 0, (∀ x ∈ ΩL, TL x = T0) ∧ (∀ x ∈ ΩS, TS x = T0) :=
  isothermal_transmission_eq_const hΩL hΩS (hΩL.isConnected_interior_iff.mpr hconnL)
    (hΩS.isConnected_interior_iff.mpr hconnS) hSigma2_meas hSigma2_ne hSigma2_subL hSigma2_subS
    hn_opp hWL hΩL_sub hWS hΩS_sub hTL_cd hTS_cd hTL_pos hTS_pos haL haS hL_harm hS_harm
    hT_cont hflux_cont hLG_bc hGS_bc

end NonlinearHeatTransmission

/-! ### 4. Concrete 3D Spherical-Shell Non-Vacuity and Sharpness Witnesses -/

section SphericalNonVacuityWitness

/-- Connectedness of the open spherical shell `interior (closedBall c r₂ \ ball c r₁)` in
`ℝⁿ` for `n ≥ 2` and `0 < r₁ < r₂`. -/
theorem isConnected_interior_annulus {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsConnected (interior (Metric.closedBall c r₂ \ Metric.ball c r₁)) := by
  rw [TauCeti.PDE.interior_annulus c hr₁ hr]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have hprod : IsConnected (Ioo r₁ r₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (isConnected_Ioo hr).prod (isConnected_sphere hrank 0 zero_le_one)
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p ↦ c + p.1 • p.2
  have hΦ : Continuous Φ := continuous_const.add (continuous_fst.smul continuous_snd)
  have him : Φ '' (Ioo r₁ r₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Metric.ball c r₂ \ Metric.closedBall c r₁ := by
    ext x
    simp only [Φ, mem_image, mem_prod, mem_Ioo, mem_sphere, dist_eq_norm, sub_zero, Prod.exists,
      Set.mem_sdiff, mem_ball, mem_closedBall, not_le]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, u, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      have hnorm : ‖c + r • u - c‖ = r := by
        rw [add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (hr₁.trans hr1).le]
      exact ⟨hnorm.symm ▸ hr2, hnorm.symm ▸ hr1⟩
    · rintro ⟨hx2, hx1⟩
      have hx_pos : 0 < ‖x - c‖ := hr₁.trans hx1
      refine ⟨‖x - c‖, ‖x - c‖⁻¹ • (x - c), ⟨⟨hx1, hx2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      · rw [smul_inv_smul₀ hx_pos.ne', add_sub_cancel]
  rw [← him]; exact hprod.image Φ hΦ.continuousOn

/-- **Concrete 3D non-vacuity geometric witness**: the unit ball `closedBall 0 1` and concentric
spherical shell `closedBall 0 2 \ ball 0 1` sharing the unit sphere `sphere 0 1` satisfy all
geometric, topological, and opposite-normal hypotheses of `isothermal_transmission_eq_const`. -/
theorem exists_spherical_isothermal_transmission_domain :
    ∃ ΩL ΩS Sigma2 : Set (EuclideanSpace ℝ (Fin 3)),
      TauCeti.PDE.IsCompactSmoothDomain ΩL ∧ TauCeti.PDE.IsCompactSmoothDomain ΩS ∧
      IsConnected (interior ΩL) ∧ IsConnected (interior ΩS) ∧
      MeasurableSet Sigma2 ∧ Sigma2.Nonempty ∧ Sigma2 ⊆ frontier ΩL ∧ Sigma2 ⊆ frontier ΩS ∧
      ∀ x ∈ Sigma2,
        TauCeti.PDE.boundaryOutwardUnitNormal ΩL x = -TauCeti.PDE.boundaryOutwardUnitNormal ΩS x :=
  by
  refine ⟨Metric.closedBall 0 1, Metric.closedBall 0 2 \ Metric.ball 0 1, Metric.sphere 0 1,
    TauCeti.PDE.isCompactSmoothDomain_closedBall 0 zero_lt_one,
    TauCeti.PDE.isCompactSmoothDomain_annulus 0 zero_lt_one one_lt_two,
    ?_, isConnected_interior_annulus (by omega) 0 zero_lt_one one_lt_two,
    Metric.isClosed_sphere.measurableSet, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.PDE.interior_closedBall_eq_ball (by omega) 0 zero_lt_one]
    exact Metric.isConnected_ball zero_lt_one
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; norm_num
  · rw [TauCeti.PDE.frontier_closedBall_eq_sphere (by omega) 0 zero_lt_one]
  · rw [TauCeti.PDE.frontier_annulus 0 zero_lt_one one_lt_two]; exact subset_union_right
  · intro x hx
    rw [TauCeti.PDE.boundaryOutwardUnitNormal_closedBall (by omega) zero_lt_one hx,
      TauCeti.PDE.boundaryOutwardUnitNormal_annulus_inner (by omega) zero_lt_one one_lt_two hx,
      neg_neg]

/-- **Full joint PDE witness on the 3D ball and spherical shell**: for any reference temperature
`T0 > 0` and conductivities `aL, aS : ℝ`, the uniform configuration `TL ≡ T0, TS ≡ T0`
simultaneously inhabits every geometric, regularity, PDE, and interface condition of
`isothermal_transmission_eq_const`. -/
theorem exists_spherical_isothermal_transmission_solution {T0 : ℝ} (hT0 : 0 < T0) (aL aS : ℝ) :
    ∃ (ΩL ΩS Sigma2 WL WS : Set (EuclideanSpace ℝ (Fin 3))) (TL TS : EuclideanSpace ℝ (Fin 3) → ℝ),
      TauCeti.PDE.IsCompactSmoothDomain ΩL ∧ TauCeti.PDE.IsCompactSmoothDomain ΩS ∧
      IsConnected (interior ΩL) ∧ IsConnected (interior ΩS) ∧
      MeasurableSet Sigma2 ∧ Sigma2.Nonempty ∧ Sigma2 ⊆ frontier ΩL ∧ Sigma2 ⊆ frontier ΩS ∧
      (∀ x ∈ Sigma2,
        TauCeti.PDE.boundaryOutwardUnitNormal ΩL x = -TauCeti.PDE.boundaryOutwardUnitNormal ΩS x) ∧
      IsOpen WL ∧ ΩL ⊆ WL ∧ IsOpen WS ∧ ΩS ⊆ WS ∧
      ContDiffOn ℝ 2 TL WL ∧ ContDiffOn ℝ 2 TS WS ∧
      (∀ x ∈ WL, 0 < TL x) ∧ (∀ x ∈ WS, 0 < TS x) ∧
      IsNonlinearHeatHarmonicOn TL (interior ΩL) ∧ IsNonlinearHeatHarmonicOn TS (interior ΩS) ∧
      (∀ x ∈ Sigma2, TL x = TS x) ∧
      (∀ x ∈ Sigma2, aL * ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        aS * ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ) ∧
      (∀ x ∈ frontier ΩL \ Sigma2,
        ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ = 0) ∧
      (∀ x ∈ frontier ΩS \ Sigma2,
        ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ = 0) ∧
      (∀ x ∈ ΩL, TL x = T0) ∧ (∀ x ∈ ΩS, TS x = T0) := by
  obtain ⟨ΩL, ΩS, Sigma2, hΩL, hΩS, hconnL, hconnS, hS_meas, hS_ne, hS_subL, hS_subS, hn_opp⟩ :=
    exists_spherical_isothermal_transmission_domain
  have hgrad0 : ∀ x, gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ T0) x = 0 := fun x ↦ by
    rw [gradient, (hasFDerivAt_const T0 x).fderiv, map_zero]
  have hharm : IsNonlinearHeatHarmonicOn (fun _ ↦ T0) univ := fun x _ ↦ by
    simp only [hgrad0, smul_zero]
    rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const _)]; simp
  refine ⟨ΩL, ΩS, Sigma2, univ, univ, (fun _ ↦ T0), (fun _ ↦ T0),
    hΩL, hΩS, hconnL, hconnS, hS_meas, hS_ne, hS_subL, hS_subS, hn_opp,
    isOpen_univ, subset_univ _, isOpen_univ, subset_univ _,
    contDiffOn_const, contDiffOn_const, fun _ _ ↦ hT0, fun _ _ ↦ hT0,
    fun x _ ↦ hharm x (mem_univ x), fun x _ ↦ hharm x (mem_univ x),
    fun _ _ ↦ rfl, fun x _ ↦ by simp [hgrad0 x], fun x _ ↦ by simp [hgrad0 x],
    fun x _ ↦ by simp [hgrad0 x], fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Boundary-condition sharpness witness**: on the 3D shell `ΩS = closedBall 0 2 \ ball 0 1`,
the positive radial profile `T(x) = (1 + (2 ‖x‖)⁻¹)⁻¹` is `C²`, satisfies
`IsNonlinearHeatHarmonicOn T (interior ΩS)`, and is non-constant (`T(x₁) ≠ T(x₂)`), showing that
the homogeneous outer-boundary Neumann condition cannot be dropped. -/
theorem exists_nonconstant_radial_nonlinearHeatHarmonicOn :
    ∃ (ΩS W : Set (EuclideanSpace ℝ (Fin 3))) (T : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen W ∧ ΩS ⊆ W ∧ ContDiffOn ℝ 2 T W ∧ (∀ x ∈ W, 0 < T x) ∧
      IsNonlinearHeatHarmonicOn T (interior ΩS) ∧ ∃ x₁ ∈ ΩS, ∃ x₂ ∈ ΩS, T x₁ ≠ T x₂ := by
  let ΩS : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 2 \ Metric.ball 0 1
  let W : Set (EuclideanSpace ℝ (Fin 3)) := {x | (0 : ℝ) < ‖x‖}
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 + (2 * Real.sqrt (‖x‖ ^ 2))⁻¹
  let T : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (φ x)⁻¹
  have hW : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hΩS_W : ΩS ⊆ W := fun x hx ↦ zero_lt_one.trans_le
    (by have := hx.2; rwa [mem_ball, dist_zero_right, not_lt] at this)
  have hsqrt_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖x‖ ^ 2)) W :=
    (((contDiff_norm_sq ℝ (n := 2)).contDiffOn).mono (subset_univ W)).sqrt
      fun x hx ↦ pow_ne_zero 2 (ne_of_gt (hx : 0 < ‖x‖))
  have hφ_pos : ∀ x ∈ W, 0 < φ x := fun x hx ↦ by
    change 0 < 1 + (2 * Real.sqrt (‖x‖ ^ 2))⁻¹
    rw [Real.sqrt_sq (norm_nonneg x)]; have : 0 < ‖x‖ := hx; positivity
  have hφ_cd : ContDiffOn ℝ 2 φ W :=
    contDiffOn_const.add ((contDiffOn_const.mul hsqrt_cd).inv fun x hx ↦ by
      rw [Real.sqrt_sq (norm_nonneg x)]
      exact mul_ne_zero two_ne_zero (ne_of_gt (hx : 0 < ‖x‖)))
  have hT_cd : ContDiffOn ℝ 2 T W := hφ_cd.inv fun x hx ↦ (hφ_pos x hx).ne'
  have hT_pos : ∀ x ∈ W, 0 < T x := fun x hx ↦ inv_pos.mpr (hφ_pos x hx)
  have hsq_fd : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
        (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • x)) x := fun x ↦
    (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp [InnerProductSpace.toDual_apply_apply])
  have hφ_grad : ∀ x ∈ W, gradient φ x = (-(2 * ‖x‖ ^ 3)⁻¹) • x := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := hx
    have h1d : HasDerivAt (fun u : ℝ ↦ 1 + (2 * Real.sqrt u)⁻¹)
        (-(4 * (‖x‖ ^ 2) * ‖x‖)⁻¹) (‖x‖ ^ 2) := by
      have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hx_pos.ne')).const_mul 2
      have hi := (hasDerivAt_inv (mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (pow_pos hx_pos 2)).ne')).comp (‖x‖ ^ 2) hs
      refine ((hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).add hi).congr_deriv ?_
      rw [Real.sqrt_sq hx_pos.le]; field_simp [hx_pos.ne']; ring
    have hg : HasGradientAt φ ((-(2 * ‖x‖ ^ 3)⁻¹) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (h1d.comp_hasFDerivAt x (hsq_fd x)).congr_fderiv ?_
      rw [map_smul, smul_smul, map_smul]; congr 2; field_simp [hx_pos.ne']; ring
    exact hg.gradient
  have hflux_eq : ∀ x ∈ W, ((T x) ^ 2)⁻¹ • gradient T x = ((2 * ‖x‖ ^ 3)⁻¹) • x := fun x hx ↦ by
    have hφx_pos : 0 < φ x := hφ_pos x hx
    have hT_fd : HasFDerivAt T (-((φ x) ^ 2)⁻¹ • fderiv ℝ φ x) x :=
      (hasDerivAt_inv hφx_pos.ne').comp_hasFDerivAt x
        ((hφ_cd.contDiffAt (hW.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hT_gr : gradient T x = -((φ x) ^ 2)⁻¹ • gradient φ x := by
      rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective.eq_iff,
        toDual_gradient, hT_fd.fderiv, map_smul, toDual_gradient]
    rw [hT_gr, hφ_grad x hx, smul_smul, smul_smul]; congr 1
    dsimp only [T]; field_simp [hφx_pos.ne']
  have hharm : IsNonlinearHeatHarmonicOn T (interior ΩS) := fun x hx ↦ by
    have hxW : x ∈ W := hΩS_W (interior_subset hx)
    have hx_pos : 0 < ‖x‖ := hxW
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (2 * Real.sqrt (‖y‖ ^ 2) ^ 3)⁻¹
    have hev : (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) =ᶠ[𝓝 x] fun y ↦ g y • id y := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      dsimp only [g]; rw [Real.sqrt_sq (norm_nonneg y)]; exact hflux_eq y hy
    have h1d : HasDerivAt (fun u : ℝ ↦ (2 * Real.sqrt u ^ 3)⁻¹)
        (-(3 / (4 * ‖x‖ ^ 5))) (‖x‖ ^ 2) := by
      have hp := ((Real.hasDerivAt_sqrt (pow_ne_zero 2 hx_pos.ne')).pow 3).const_mul (2 : ℝ)
      have hi := (hasDerivAt_inv (mul_ne_zero two_ne_zero
        (pow_ne_zero 3 (Real.sqrt_pos.mpr (pow_pos hx_pos 2)).ne'))).comp (‖x‖ ^ 2) hp
      refine hi.congr_deriv ?_; rw [Real.sqrt_sq hx_pos.le]; field_simp [hx_pos.ne']; ring
    have hg_at : HasGradientAt g (-(3 / (2 * ‖x‖ ^ 5)) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (h1d.comp_hasFDerivAt x (hsq_fd x)).congr_fderiv ?_
      rw [map_smul, smul_smul, map_smul]; congr 2; field_simp [hx_pos.ne']; ring
    have hF1 : DifferentiableAt ℝ (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x :=
      ((contDiffOn_invSq_smul_gradient hW hT_cd hT_pos).contDiffAt
        (hW.mem_nhds hxW)).differentiableAt one_ne_zero
    have hF2 : DifferentiableAt ℝ (fun y ↦ g y • id y) x :=
      hg_at.differentiableAt.fun_smul (differentiableAt_id (x := x))
    have hdiv_congr : TauCeti.PDE.divVec (fun y ↦ ((T y) ^ 2)⁻¹ • gradient T y) x =
        TauCeti.PDE.divVec (fun y ↦ g y • id y) x := by
      rw [TauCeti.PDE.divVec_eq_sum_single hF1, TauCeti.PDE.divVec_eq_sum_single hF2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun y ↦ (((T y) ^ 2)⁻¹ • gradient T y) i) =ᶠ[𝓝 x]
          fun y ↦ (g y • id y) i :=
        hev.mono fun y hy ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hy
      rw [hev_i.fderiv_eq]
    have hid_div : TauCeti.PDE.divVec (id : EuclideanSpace ℝ (Fin 3) → _) x = 3 := by
      rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_id (x := x))]
      have hterm (i : Fin 3) :
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x (EuclideanSpace.single i 1) = 1 := by
        let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) i).comp eLp3'.toContinuousLinearMap
        have hL : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) = L := rfl
        rw [hL, L.hasFDerivAt.fderiv]; simp [L, eLp3'_single]
      change ∑ i : Fin 3,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x (EuclideanSpace.single i 1) = 3
      simp_rw [hterm]; simp
    rw [hdiv_congr, TauCeti.PDE.divVec_smul_fun hg_at.differentiableAt
      (differentiableAt_id (x := x)), hg_at.gradient, id_eq, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hid_div]
    change -(3 / (2 * ‖x‖ ^ 5)) * ‖x‖ ^ 2 + (2 * Real.sqrt (‖x‖ ^ 2) ^ 3)⁻¹ * 3 = 0
    rw [Real.sqrt_sq hx_pos.le]; field_simp [hx_pos.ne']; ring
  refine ⟨ΩS, W, T, hW, hΩS_W, hT_cd, hT_pos, hharm,
    EuclideanSpace.single 0 (1 : ℝ), by simp [ΩS, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right],
    EuclideanSpace.single 0 (2 : ℝ), by simp [ΩS, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right], fun heq ↦ ?_⟩
  have h1 := inv_injective heq
  dsimp only [φ] at h1
  simp only [PiLp.norm_single, Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg zero_le_two,
    one_pow, Real.sqrt_one] at h1
  rw [Real.sqrt_sq zero_le_two] at h1; norm_num at h1

end SphericalNonVacuityWitness

end Papers.arxiv_2112_12406
