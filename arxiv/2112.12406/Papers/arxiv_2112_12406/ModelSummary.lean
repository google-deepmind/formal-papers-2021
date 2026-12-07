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

public import Papers.arxiv_2112_12406.ContactLineConstitutive
public import Papers.arxiv_2112_12406.ThinFilmAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.4 Summary System, §2.1–§2.3 Synthesis, and 3D-to-2D Planar Bridge

This capstone module formalizes Section 2.4 of Ghosh, Niethammer, and Velázquez
(`arXiv:2112.12406v4`, equations `(2.92)`–`(2.95c)`), synthesizes the isothermal moving
contact-line system directly from Sections 2.1–2.3 and the three-dimensional elliptic isothermal
limit (`Papers.arxiv_2112_12406.IsothermalLimit`), establishes the exact planar
translation-invariant 3D-to-2D embedding connecting `(2.92)`–`(2.95c)` to the thin-film scaling of
Section 3.1 (`Papers.arxiv_2112_12406.ThinFilmScaling` and `ThinFilmAsymptotics`), and proves joint
non-vacuity on curved spherical-patch and 3D ball–shell domains under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_12406.isothermalDynamicViscosity`,
  `Papers.arxiv_2112_12406.isothermalSlipCoeff`,
  `Papers.arxiv_2112_12406.isothermalSurfaceMobility`,
  `Papers.arxiv_2112_12406.IsShikhmurzaevBulkSummary`,
  `Papers.arxiv_2112_12406.IsShikhmurzaevLiquidGasSummary`,
  `Papers.arxiv_2112_12406.IsShikhmurzaevLiquidSolidSummary`,
  `Papers.arxiv_2112_12406.IsShikhmurzaevTripleJunctionSummary`: isothermal parameter renamings
  and the complete §2.4 system `(2.92)`–`(2.95c)`.
* `Papers.arxiv_2112_12406.shikhmurzaevBulkSummary_of_constitutive`,
  `Papers.arxiv_2112_12406.shikhmurzaevLiquidGasSummary_of_constitutive`,
  `Papers.arxiv_2112_12406.shikhmurzaevLiquidSolidSummary_of_constitutive`,
  `Papers.arxiv_2112_12406.shikhmurzaevTripleJunctionSummary_of_constitutive`,
  `Papers.arxiv_2112_12406.shikhmurzaev_isothermal_summary_of_constitutive`: derivations from
  conservation laws, Onsager constitutive equations, ideal-interface reductions, and the
  three-dimensional isothermal transmission theorem `isothermal_transmission_eq_const`.
* `Papers.arxiv_2112_12406.planarLiftPt`, `Papers.arxiv_2112_12406.planarLiftVec2D`,
  `Papers.arxiv_2112_12406.planarLiftScalar2D`, `Papers.arxiv_2112_12406.planarVec3`,
  `Papers.arxiv_2112_12406.shikhmurzaevBulkSummary_planar_iff`,
  `Papers.arxiv_2112_12406.shikhmurzaevBulkSummary_planar_rescaled_iff`,
  `Papers.arxiv_2112_12406.planar_summary_to_smallSlipThinFilm`: planar translation-invariant
  3D-to-2D equivalence bridging `(2.92)` and interfacial traction operators into the dimensional
  and rescaled thin-film PDEs of Section 3.1.
* `Papers.arxiv_2112_12406.exists_nonvacuous_shikhmurzaev_summary_model`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_constitutive_to_summary_domain`: joint non-vacuity
  witnesses across curved spherical patches, moving contact lines, acute Young angles, and coupled
  3D ball–shell transmission domains.

## Source correspondence

* `Revision_new.tex`, Section 2.4 (lines 962–1007), equations `(2.92)`, `(2.93a)`–`(2.93g)`,
  `(2.94a)`–`(2.94f)`, and `(2.95a)`–`(2.95c)`.
* `Revision_new.tex`, Section 3.1 (lines 1014–1048) and Section 3.1.1
  (lines 1099–1235): reduction from the three-dimensional isothermal system `(2.92)`–`(2.95c)` to
  two-dimensional planar thin-film coordinates.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

/-! ### 1. Isothermal Constant Renamings and Section 2.4 Summary System (`(2.92)`–`(2.95c)`) -/

section SummaryDefinitions

/-- Dynamic viscosity `μ = b^L / (2 T₀)` defined at uniform positive temperature `T₀` (`(2.92)`,
line 963). -/
def isothermalDynamicViscosity (bL T0 : ℝ) : ℝ := bL / (2 * T0)
theorem isothermalDynamicViscosity_def (bL T0 : ℝ) :
    isothermalDynamicViscosity bL T0 = bL / (2 * T0) := by rfl
@[simp, grind =] theorem isothermalDynamicViscosity_apply (bL T0 : ℝ) :
    isothermalDynamicViscosity bL T0 = bL / (2 * T0) := by rfl

/-- Rescaled isothermal friction/slip coefficient `β_i' = β_i / T₀` (line 963). -/
def isothermalSlipCoeff (β T0 : ℝ) : ℝ := β / T0
theorem isothermalSlipCoeff_def (β T0 : ℝ) : isothermalSlipCoeff β T0 = β / T0 := by rfl
@[simp, grind =] theorem isothermalSlipCoeff_apply (β T0 : ℝ) :
    isothermalSlipCoeff β T0 = β / T0 := by rfl

/-- Rescaled isothermal surface mobility `α_i' = α_i * T₀` (line 963). -/
def isothermalSurfaceMobility (α T0 : ℝ) : ℝ := α * T0
theorem isothermalSurfaceMobility_def (α T0 : ℝ) :
    isothermalSurfaceMobility α T0 = α * T0 := by rfl
@[simp, grind =] theorem isothermalSurfaceMobility_apply (α T0 : ℝ) :
    isothermalSurfaceMobility α T0 = α * T0 := by rfl

theorem two_mul_isothermalDynamicViscosity {bL T0 : ℝ} (hT0 : T0 ≠ 0) :
    2 * isothermalDynamicViscosity bL T0 = bL / T0 := by
  rw [isothermalDynamicViscosity_def]; field_simp [hT0]

theorem isothermalSurfaceMobility_mul_slipCoeff {α β T0 : ℝ} (hT0 : T0 ≠ 0) :
    isothermalSurfaceMobility α T0 * isothermalSlipCoeff β T0 = α * β := by
  rw [isothermalSurfaceMobility_def, isothermalSlipCoeff_def]; field_simp [hT0]

/-- **Section 2.4 Bulk Liquid Equations (`(2.92)`, line 969)**:
`div v^L = 0` and `ρ^L (∂_t v^L + (v^L · ∇_x) v^L) = μ Δv^L - ∇_x p^L`. -/
def IsShikhmurzaevBulkSummary (ρL μ : ℝ) (dtvL : Fin 3 → ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (pL : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ambientDivVec vL x = 0 ∧
    ρL • (dtvL + convectiveDerivVec vL x) = μ • ambientLaplacianVec vL x - ambientGrad pL x
theorem isShikhmurzaevBulkSummary_def (ρL μ : ℝ) (dtvL : Fin 3 → ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (pL : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    IsShikhmurzaevBulkSummary ρL μ dtvL vL pL x ↔
      ambientDivVec vL x = 0 ∧
        ρL • (dtvL + convectiveDerivVec vL x) =
          μ • ambientLaplacianVec vL x - ambientGrad pL x := Iff.rfl
@[simp, grind =] theorem isShikhmurzaevBulkSummary_iff (ρL μ : ℝ) (dtvL : Fin 3 → ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (pL : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    IsShikhmurzaevBulkSummary ρL μ dtvL vL pL x ↔
      ambientDivVec vL x = 0 ∧
        ρL • (dtvL + convectiveDerivVec vL x) =
          μ • ambientLaplacianVec vL x - ambientGrad pL x := Iff.rfl

section LiquidGasSummaryDef
variable (nField1 : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (Vn dtSigmaρs1 vLn ρL pG pL μ τ1 α1' β1' γ1 ρ1e ρs10 : ℝ)
  (ρs1 ps1 : (Fin 3 → ℝ) → ℝ) (vs1 vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)

/-- **Section 2.4 Liquid–Gas Interface System (`(2.93a)`–`(2.93g)`, lines 975–986)** along `Σ₁`
at `x`. -/
def IsShikhmurzaevLiquidGasSummary : Prop :=
  Vn = dotProduct (vs1 x) (nField1 x) ∧
    dtSigmaρs1 +
        vecSurfaceDiv (nField1 x) (fun y ↦ ρs1 y • tangentialComp (vs1 y) (nField1 y)) x +
        meanCurvature nField1 x * ρs1 x * dotProduct (vs1 x) (nField1 x) =
      -(ρs1 x - ρ1e) / τ1 ∧
    ρL * (vLn - dotProduct (vs1 x) (nField1 x)) = (ρs1 x - ρ1e) / τ1 ∧
    (pG - pL) + 2 * μ * dotProduct (symmGradVec vL x *ᵥ nField1 x) (nField1 x) +
        ps1 x * meanCurvature nField1 x = 0 ∧
    (2 * μ) • tangentialComp (symmGradVec vL x *ᵥ nField1 x) (nField1 x) -
        scalarTangentialGrad (nField1 x) ps1 x = 0 ∧
    -(1 + 4 * α1' * β1') • scalarTangentialGrad (nField1 x) ps1 x =
      (4 * β1') • tangentialComp (vs1 x - vL x) (nField1 x) ∧
    ps1 x = barotropicSurfacePressure γ1 ρs10 (ρs1 x)

theorem isShikhmurzaevLiquidGasSummary_def :
    IsShikhmurzaevLiquidGasSummary nField1 Vn dtSigmaρs1 vLn ρL pG pL μ τ1 α1' β1' γ1 ρ1e
        ρs10 ρs1 ps1 vs1 vL x ↔
      Vn = dotProduct (vs1 x) (nField1 x) ∧
        dtSigmaρs1 +
            vecSurfaceDiv (nField1 x) (fun y ↦ ρs1 y • tangentialComp (vs1 y) (nField1 y)) x +
            meanCurvature nField1 x * ρs1 x * dotProduct (vs1 x) (nField1 x) =
          -(ρs1 x - ρ1e) / τ1 ∧
        ρL * (vLn - dotProduct (vs1 x) (nField1 x)) = (ρs1 x - ρ1e) / τ1 ∧
        (pG - pL) + 2 * μ * dotProduct (symmGradVec vL x *ᵥ nField1 x) (nField1 x) +
            ps1 x * meanCurvature nField1 x = 0 ∧
        (2 * μ) • tangentialComp (symmGradVec vL x *ᵥ nField1 x) (nField1 x) -
            scalarTangentialGrad (nField1 x) ps1 x = 0 ∧
        -(1 + 4 * α1' * β1') • scalarTangentialGrad (nField1 x) ps1 x =
          (4 * β1') • tangentialComp (vs1 x - vL x) (nField1 x) ∧
        ps1 x = barotropicSurfacePressure γ1 ρs10 (ρs1 x) := Iff.rfl

@[simp, grind =] theorem isShikhmurzaevLiquidGasSummary_iff :
    IsShikhmurzaevLiquidGasSummary nField1 Vn dtSigmaρs1 vLn ρL pG pL μ τ1 α1' β1' γ1 ρ1e
        ρs10 ρs1 ps1 vs1 vL x ↔
      Vn = dotProduct (vs1 x) (nField1 x) ∧
        dtSigmaρs1 +
            vecSurfaceDiv (nField1 x) (fun y ↦ ρs1 y • tangentialComp (vs1 y) (nField1 y)) x +
            meanCurvature nField1 x * ρs1 x * dotProduct (vs1 x) (nField1 x) =
          -(ρs1 x - ρ1e) / τ1 ∧
        ρL * (vLn - dotProduct (vs1 x) (nField1 x)) = (ρs1 x - ρ1e) / τ1 ∧
        (pG - pL) + 2 * μ * dotProduct (symmGradVec vL x *ᵥ nField1 x) (nField1 x) +
            ps1 x * meanCurvature nField1 x = 0 ∧
        (2 * μ) • tangentialComp (symmGradVec vL x *ᵥ nField1 x) (nField1 x) -
            scalarTangentialGrad (nField1 x) ps1 x = 0 ∧
        -(1 + 4 * α1' * β1') • scalarTangentialGrad (nField1 x) ps1 x =
          (4 * β1') • tangentialComp (vs1 x - vL x) (nField1 x) ∧
        ps1 x = barotropicSurfacePressure γ1 ρs10 (ρs1 x) := Iff.rfl
end LiquidGasSummaryDef

section LiquidSolidSummaryDef
variable (nField2 : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (dtSigmaρs2 vLn ρL μ τ2 α2' β2' γ2 ρ2e ρs20 : ℝ)
  (ρs2 ps2 : (Fin 3 → ℝ) → ℝ) (vs2 vL : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (vS x : Fin 3 → ℝ)

/-- **Section 2.4 Liquid–Solid Interface System (`(2.94a)`–`(2.94f)`, lines 990–998)**
along `Σ₂` at `x`. -/
def IsShikhmurzaevLiquidSolidSummary : Prop :=
  dtSigmaρs2 +
      vecSurfaceDiv (nField2 x) (fun y ↦ ρs2 y • tangentialComp (vs2 y) (nField2 y)) x +
      meanCurvature nField2 x * ρs2 x * dotProduct (vs2 x) (nField2 x) =
    -(ρs2 x - ρ2e) / τ2 ∧
  ρL * (vLn - dotProduct (vs2 x) (nField2 x)) = (ρs2 x - ρ2e) / τ2 ∧
  (2 * μ) • tangentialComp (symmGradVec vL x *ᵥ nField2 x) (nField2 x) -
      (2 : ℝ)⁻¹ • scalarTangentialGrad (nField2 x) ps2 x =
    β2' • tangentialComp (vL x - vS) (nField2 x) ∧
  IsSolidInterfaceNoFlux (vs2 x) vS (nField2 x) ∧
  tangentialComp (vs2 x) (nField2 x) =
    (2 : ℝ)⁻¹ • tangentialComp (vL x + vS) (nField2 x) -
      α2' • scalarTangentialGrad (nField2 x) ps2 x ∧
  ps2 x = barotropicSurfacePressure γ2 ρs20 (ρs2 x)

theorem isShikhmurzaevLiquidSolidSummary_def :
    IsShikhmurzaevLiquidSolidSummary nField2 dtSigmaρs2 vLn ρL μ τ2 α2' β2' γ2 ρ2e ρs20 ρs2
        ps2 vs2 vL vS x ↔
      dtSigmaρs2 +
          vecSurfaceDiv (nField2 x) (fun y ↦ ρs2 y • tangentialComp (vs2 y) (nField2 y)) x +
          meanCurvature nField2 x * ρs2 x * dotProduct (vs2 x) (nField2 x) =
        -(ρs2 x - ρ2e) / τ2 ∧
      ρL * (vLn - dotProduct (vs2 x) (nField2 x)) = (ρs2 x - ρ2e) / τ2 ∧
      (2 * μ) • tangentialComp (symmGradVec vL x *ᵥ nField2 x) (nField2 x) -
          (2 : ℝ)⁻¹ • scalarTangentialGrad (nField2 x) ps2 x =
        β2' • tangentialComp (vL x - vS) (nField2 x) ∧
      IsSolidInterfaceNoFlux (vs2 x) vS (nField2 x) ∧
      tangentialComp (vs2 x) (nField2 x) =
        (2 : ℝ)⁻¹ • tangentialComp (vL x + vS) (nField2 x) -
          α2' • scalarTangentialGrad (nField2 x) ps2 x ∧
      ps2 x = barotropicSurfacePressure γ2 ρs20 (ρs2 x) := Iff.rfl

@[simp, grind =] theorem isShikhmurzaevLiquidSolidSummary_iff :
    IsShikhmurzaevLiquidSolidSummary nField2 dtSigmaρs2 vLn ρL μ τ2 α2' β2' γ2 ρ2e ρs20 ρs2
        ps2 vs2 vL vS x ↔
      dtSigmaρs2 +
          vecSurfaceDiv (nField2 x) (fun y ↦ ρs2 y • tangentialComp (vs2 y) (nField2 y)) x +
          meanCurvature nField2 x * ρs2 x * dotProduct (vs2 x) (nField2 x) =
        -(ρs2 x - ρ2e) / τ2 ∧
      ρL * (vLn - dotProduct (vs2 x) (nField2 x)) = (ρs2 x - ρ2e) / τ2 ∧
      (2 * μ) • tangentialComp (symmGradVec vL x *ᵥ nField2 x) (nField2 x) -
          (2 : ℝ)⁻¹ • scalarTangentialGrad (nField2 x) ps2 x =
        β2' • tangentialComp (vL x - vS) (nField2 x) ∧
      IsSolidInterfaceNoFlux (vs2 x) vS (nField2 x) ∧
      tangentialComp (vs2 x) (nField2 x) =
        (2 : ℝ)⁻¹ • tangentialComp (vL x + vS) (nField2 x) -
          α2' • scalarTangentialGrad (nField2 x) ps2 x ∧
      ps2 x = barotropicSurfacePressure γ2 ρs20 (ρs2 x) := Iff.rfl
end LiquidSolidSummaryDef

/-- **Section 2.4 Triple-Junction Equations (`(2.95a)`–`(2.95c)`, lines 1002–1007)** along the
contact line `C`. -/
def IsShikhmurzaevTripleJunctionSummary (ρs ps : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) (θ m1 m2 ρ1e ρ2e : ℝ) : Prop :=
  (ρs 0 * dotProduct (vτ 0 - vc) (ν 0) + ρs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0) ∧
    IsYoungsLaw (ps 0) (ps 1) (ps 2) θ ∧
    IsContactLineMissingCondition m1 m2 (ρs 0) ρ1e (ρs 1) ρ2e
theorem isShikhmurzaevTripleJunctionSummary_def (ρs ps : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) (θ m1 m2 ρ1e ρ2e : ℝ) :
    IsShikhmurzaevTripleJunctionSummary ρs ps vτ vc ν θ m1 m2 ρ1e ρ2e ↔
      (ρs 0 * dotProduct (vτ 0 - vc) (ν 0) + ρs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0) ∧
        IsYoungsLaw (ps 0) (ps 1) (ps 2) θ ∧
        IsContactLineMissingCondition m1 m2 (ρs 0) ρ1e (ρs 1) ρ2e := Iff.rfl
@[simp, grind =] theorem isShikhmurzaevTripleJunctionSummary_iff (ρs ps : Fin 3 → ℝ)
    (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) (θ m1 m2 ρ1e ρ2e : ℝ) :
    IsShikhmurzaevTripleJunctionSummary ρs ps vτ vc ν θ m1 m2 ρ1e ρ2e ↔
      (ρs 0 * dotProduct (vτ 0 - vc) (ν 0) + ρs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0) ∧
        IsYoungsLaw (ps 0) (ps 1) (ps 2) θ ∧
        IsContactLineMissingCondition m1 m2 (ρs 0) ρ1e (ρs 1) ρ2e := Iff.rfl

end SummaryDefinitions

/-! ### 2. End-to-End Synthesis from Sections 2.1–2.3 and the Isothermal Limit -/

section SummaryDerivations

/-- Derivation of `(2.92)` from bulk incompressibility, momentum conservation, and
Newtonian constitutive stress `(2.52)` at uniform temperature `T₀ ≠ 0`. -/
theorem shikhmurzaevBulkSummary_of_constitutive {ρL bL T0 : ℝ} {dtvL x : Fin 3 → ℝ}
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {pL : (Fin 3 → ℝ) → ℝ} (hT0 : T0 ≠ 0)
    (hpL_diff : DifferentiableAt ℝ pL x) (hvL_c2 : ContDiffAt ℝ 2 vL x)
    (hdiv : ∀ᶠ y in 𝓝 x, ambientDivVec vL y = 0)
    (hmom : bulkMomentumResidual ρL dtvL vL
      (fun y ↦ liquidNewtonianStress (pL y) bL T0 vL y) x = 0) :
    IsShikhmurzaevBulkSummary ρL (isothermalDynamicViscosity bL T0) dtvL vL pL x := by
  have hdiv_x : ambientDivVec vL x = 0 := hdiv.self_of_nhds
  have hvL_diff : DifferentiableAt ℝ vL x := hvL_c2.differentiableAt (by norm_num)
  have hPL_c : DifferentiableAt ℝ (fun y ↦ liquidNewtonianStress (pL y) bL T0 vL y) x := by
    have hP_d : DifferentiableAt ℝ (fun y ↦ -pL y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x := by
      have h1 : (fun y ↦ -pL y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
          fun y ↦ (-pL y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
      rw [h1]; exact hpL_diff.neg.smul_const _
    have hvk (k : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ vL y k) x :=
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).contDiffAt).comp x hvL_c2
    have hdg (k j : Fin 3) :
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ vL z k) y (Pi.single j 1)) x :=
      differentiableAt_pi.mp (differentiableAt_ambientGrad_of_contDiffAt_two (hvk k)) j
    have hD_d : DifferentiableAt ℝ (fun y ↦ (bL / T0) • symmGradVec vL y) x := by
      have hsym : DifferentiableAt ℝ (symmGradVec vL) x := by
        have hsum : symmGradVec vL = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            symmGradVec vL y i j • Matrix.single i j (1 : ℝ) := by
          funext y; ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
        rw [hsum]
        refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
        have hS_ij : DifferentiableAt ℝ (fun y ↦ symmGradVec vL y i j) x := by
          simp only [symmGradVec_apply, ambientJacobian_apply]
          exact ((hdg i j).add (hdg j i)).const_mul (2 : ℝ)⁻¹
        exact hS_ij.smul_const _
      exact hsym.const_smul (bL / T0)
    have hSL_eq : (fun y ↦ liquidNewtonianStress (pL y) bL T0 vL y) =
        fun y ↦ -pL y • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (bL / T0) • symmGradVec vL y :=
      funext fun y ↦ liquidNewtonianStress_def (pL y) bL T0 vL y
    rw [hSL_eq]; exact hP_d.add hD_d
  have hmom' := bulkMomentumResidual_of_div_eq_zero (ρ := ρL) (dtv := dtvL) hvL_diff hPL_c hdiv_x
  rw [hmom] at hmom'
  have hdivT := ambientDivTensor_liquidNewtonianStress_of_div_eq_zero (bL := bL)
    (μ := isothermalDynamicViscosity bL T0) hpL_diff hvL_c2 hdiv
    (two_mul_isothermalDynamicViscosity hT0).symm
  rw [isShikhmurzaevBulkSummary_iff]
  refine ⟨hdiv_x, ?_⟩
  rw [sub_eq_neg_add, ← hdivT]; exact eq_of_sub_eq_zero hmom'.symm

/-- Derivation of the liquid–gas interface summary `(2.93a)`–`(2.93g)` from conservation,
Onsager laws, capillary balance, and barotropic closure at uniform temperature `T₀ ≠ 0`. -/
theorem shikhmurzaevLiquidGasSummary_of_constitutive
    {nField1 vs1 vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs1 ps1 μs1 : (Fin 3 → ℝ) → ℝ}
    {Vn dtSigmaρs1 vLn ρL pG pL bL T0 k1 m1 α1 β1 γ1 ρ1e ρs10 μ1e μL : ℝ}
    {vGx x : Fin 3 → ℝ} {SL : Matrix (Fin 3) (Fin 3) ℝ}
    (hn1_unit : IsUnitNormal (nField1 x)) (hn1_diff : DifferentiableAt ℝ nField1 x)
    (hps1_diff : DifferentiableAt ℝ ps1 x) (hT0 : T0 ≠ 0)
    (hVn : Vn = dotProduct (vs1 x) (nField1 x))
    (hmass_res : surfaceMassResidual nField1 dtSigmaρs1 ρs1
      (fun y ↦ tangentialComp (vs1 y) (nField1 y)) (dotProduct (vs1 x) (nField1 x)) ρL vLn x = 0)
    (hmass_ons : IsOnsagerMassTransferLaw ρL vLn (dotProduct (vs1 x) (nField1 x)) k1 T0
      (μs1 x) μL pL SL (nField1 x))
    (hneg_hydro :
      dotProduct (nField1 x) ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField1 x) = 0)
    (heq_chem : μ1e = μL) (hlin_chem : μs1 x = linearizedSurfaceChemPotential μ1e m1 ρ1e (ρs1 x))
    (hcap : IsCapillaryMomentumBalance nField1 ps1 SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
    (hSL : SL = liquidNewtonianStress pL bL T0 vL x)
    (hslip : IsOnsagerTangentialSlipLaw SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (vL x) vGx (nField1 x) β1 T0)
    (hvel : IsOnsagerSurfaceTangentialVelLaw (vs1 x) SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (vL x) vGx (nField1 x) α1 T0)
    (hbaro : ps1 x = barotropicSurfacePressure γ1 ρs10 (ρs1 x)) :
    IsShikhmurzaevLiquidGasSummary nField1 Vn dtSigmaρs1 vLn ρL pG pL
      (isothermalDynamicViscosity bL T0) (interfacialRelaxationTime k1 T0 m1)
      (isothermalSurfaceMobility α1 T0) (isothermalSlipCoeff β1 T0) γ1 ρ1e ρs10
      ρs1 ps1 vs1 vL x := by
  have hrel := isRelaxationMassTransfer_of_onsager hmass_ons hneg_hydro heq_chem hlin_chem
  have hsurf := (surfaceMassResidual_relaxation_iff hrel).mp hmass_res
  have hSg :
      dotProduct (nField1 x) ((-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField1 x) = -pG := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hn1_unit.dotProduct_self, mul_one]
  have hnorm := normal_capillaryMomentum_eq hn1_unit hn1_diff hps1_diff hcap hSL hSg
  have hmar := liquidGas_marangoni_eq hn1_unit hn1_diff hps1_diff hcap hSL
  have htv := liquidGas_tangentialVelocity_eq hn1_unit hn1_diff hps1_diff hT0 hcap hslip hvel
  have hμ : 2 * isothermalDynamicViscosity bL T0 = bL / T0 := two_mul_isothermalDynamicViscosity hT0
  rw [isShikhmurzaevLiquidGasSummary_iff]
  refine ⟨hVn, hsurf, (isRelaxationMassTransfer_iff _ _ _ _ _ _).mp hrel, ?_, ?_, ?_, hbaro⟩
  · rw [dotProduct_comm (nField1 x)] at hnorm; rwa [← hμ] at hnorm
  · rwa [← hμ] at hmar
  · have hscale := congrArg (T0⁻¹ • ·) htv
    have hc1 : T0⁻¹ * (T0 * (1 + 4 * α1 * β1)) =
        1 + 4 * isothermalSurfaceMobility α1 T0 * isothermalSlipCoeff β1 T0 := by
      rw [isothermalSurfaceMobility_def, isothermalSlipCoeff_def]; field_simp [hT0]
    have hc2 : T0⁻¹ * (4 * β1) = 4 * isothermalSlipCoeff β1 T0 := by
      rw [isothermalSlipCoeff_def]; ring
    rw [smul_add, smul_smul, smul_smul, smul_zero, hc1, hc2] at hscale
    ext i
    have hi := congrFun hscale i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      tangentialComp_def, mulVec_sub] at hi ⊢
    linarith

/-- Derivation of the liquid–solid interface summary `(2.94a)`–`(2.94f)` from conservation,
Onsager laws, capillary balance, solid no-flux, and barotropic closure at `T₀ ≠ 0`. -/
theorem shikhmurzaevLiquidSolidSummary_of_constitutive
    {nField2 vs2 vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs2 ps2 μs2 : (Fin 3 → ℝ) → ℝ}
    {dtSigmaρs2 vLn ρL pL bL T0 k2 m2 α2 β2 γ2 ρ2e ρs20 μ2e μL : ℝ}
    {vS x : Fin 3 → ℝ} {SL SS : Matrix (Fin 3) (Fin 3) ℝ}
    (hn2_unit : IsUnitNormal (nField2 x)) (hn2_diff : DifferentiableAt ℝ nField2 x)
    (hps2_diff : DifferentiableAt ℝ ps2 x) (hT0 : T0 ≠ 0)
    (hmass_res : surfaceMassResidual nField2 dtSigmaρs2 ρs2
      (fun y ↦ tangentialComp (vs2 y) (nField2 y)) (dotProduct (vs2 x) (nField2 x)) ρL vLn x = 0)
    (hmass_ons : IsOnsagerMassTransferLaw ρL vLn (dotProduct (vs2 x) (nField2 x)) k2 T0
      (μs2 x) μL pL SL (nField2 x))
    (hneg_hydro :
      dotProduct (nField2 x) ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField2 x) = 0)
    (heq_chem : μ2e = μL) (hlin_chem : μs2 x = linearizedSurfaceChemPotential μ2e m2 ρ2e (ρs2 x))
    (hcap : IsCapillaryMomentumBalance nField2 ps2 SL SS x)
    (hSL : SL = liquidNewtonianStress pL bL T0 vL x)
    (hslip : IsOnsagerTangentialSlipLaw SL SS (vL x) vS (nField2 x) β2 T0)
    (hnoflux : IsSolidInterfaceNoFlux (vs2 x) vS (nField2 x))
    (hvel : IsOnsagerSurfaceTangentialVelLaw (vs2 x) SL SS (vL x) vS (nField2 x) α2 T0)
    (hbaro : ps2 x = barotropicSurfacePressure γ2 ρs20 (ρs2 x)) :
    IsShikhmurzaevLiquidSolidSummary nField2 dtSigmaρs2 vLn ρL
      (isothermalDynamicViscosity bL T0) (interfacialRelaxationTime k2 T0 m2)
      (isothermalSurfaceMobility α2 T0) (isothermalSlipCoeff β2 T0) γ2 ρ2e ρs20
      ρs2 ps2 vs2 vL vS x := by
  have hrel := isRelaxationMassTransfer_of_onsager hmass_ons hneg_hydro heq_chem hlin_chem
  have hsurf := (surfaceMassResidual_relaxation_iff hrel).mp hmass_res
  have hnav := generalized_navier_slip_liquidSolid hn2_unit hn2_diff hps2_diff hcap hSL hslip
  have htv := liquidSolid_surfaceTangentialVel_eq hn2_unit hn2_diff hps2_diff hcap hvel
  have hμ : 2 * isothermalDynamicViscosity bL T0 = bL / T0 := two_mul_isothermalDynamicViscosity hT0
  rw [isShikhmurzaevLiquidSolidSummary_iff]
  refine ⟨hsurf, (isRelaxationMassTransfer_iff _ _ _ _ _ _).mp hrel, ?_, hnoflux, ?_, hbaro⟩
  · rwa [← hμ, ← isothermalSlipCoeff_def] at hnav
  · rwa [← isothermalSurfaceMobility_def] at htv

/-- Derivation of the triple-junction system `(2.95a)`–`(2.95c)` from contact-line balance laws,
capillary equilibrium (`θ₂ = π`), and linearized surface chemical potentials. -/
theorem shikhmurzaevTripleJunctionSummary_of_constitutive
    {ρs ss us es μs ps : Fin 3 → ℝ} {vs vτ Jqs Jss ν n : Fin 3 → Fin 3 → ℝ}
    {vc : Fin 3 → ℝ} {Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {T0 μLe m1 m2 ρ1e ρ2e θ : ℝ}
    (hT0 : T0 ≠ 0) (hm2 : m2 ≠ 0) (hρ1 : ρs 0 ≠ 0) (hρ3 : ρs 2 = 0)
    (hv1 : dotProduct (vτ 0 - vc) (ν 0) ≠ 0)
    (hunit : ∀ i, IsUnitNormal (n i)) (htang : ∀ i, IsTangentialVec (n i) (ν i))
    (hν1 : dotProduct (ν 1) (ν 1) = 1) (hθ1 : dotProduct (ν 0) (ν 1) = Real.cos θ)
    (hθ2 : dotProduct (ν 1) (ν 2) = Real.cos Real.pi)
    (hmass : contactLineMassResidual ρs vτ vc ν = 0)
    (hcap_cl : IsCapillaryContactLineBalance n ps ν)
    (hmom_cl : contactLineMomentumResidual ρs vs vτ vc Ss ν = 0)
    (htot_cl : contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0)
    (hent_cl : contactLineEntropyResidual ρs ss vτ vc Jss ν = 0)
    (hJss : ∀ i, Jss i = surfaceEntropyFlux (Jqs i) T0)
    (heuler : ∀ i, ρs i * ss i = gibbsEulerEntropyDensity (us i) (ρs i) (μs i) (ps i) T0)
    (hSs : ∀ i, Ss i = idealSurfaceStress (n i) (ps i))
    (hvτ : ∀ i, vτ i = tangentialComp (vs i) (n i))
    (hes : ∀ i, es i = specificTotalEnergy (vs i) (us i))
    (hkin : ∑ i : Fin 3, ρs i * dotProduct (vτ i - vc) (ν i) *
      ((2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc)) = 0)
    (hμ1 : μs 0 = linearizedSurfaceChemPotential μLe m1 ρ1e (ρs 0))
    (hμ2 : μs 1 = linearizedSurfaceChemPotential μLe m2 ρ2e (ρs 1)) :
    IsShikhmurzaevTripleJunctionSummary ρs ps vτ vc ν θ m1 m2 ρ1e ρ2e := by
  have hm := (contactLineMassResidual_gasSolid_zero_iff hρ3).mp hmass
  have hy := youngs_law_of_capillaryContactLine hcap_cl htang hν1 hθ1 hθ2
  have hred := contactLineEntropy_eq_reducedResidual_of_totalEnergy hent_cl htot_cl hmass hmom_cl
    hJss heuler hSs hunit htang hvτ hes
  have hj := contactLine_chemJump_of_entropy_neglect_kinetic hT0 hρ3 hred hkin
  have hmiss := contactLine_missing_condition_of_chemJump hρ3 hmass hj hμ1 hμ2 hm2 hρ1 hv1
  exact ⟨hm, hy, hmiss⟩

/-- **End-to-End §2.1–§2.4 Synthesis**: starting from the 3D two-domain nonlinear heat transmission
problem (`IsothermalLimit.isothermal_transmission_eq_const`), temperature in `ΩL` and `ΩS` reduces
to a single constant `T₀ > 0`, yielding the complete Section 2.4 summary `(2.92)`–`(2.95c)` at `T₀`.
-/
theorem shikhmurzaev_isothermal_summary_of_constitutive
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
      ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ = 0)
    {xL x1 x2 : Fin 3 → ℝ}
    (hxL : toEuclidean3 xL ∈ interior ΩL) (hx1 : toEuclidean3 x1 ∈ ΩL) (hx2 : toEuclidean3 x2 ∈ ΩL)
    {ρL bL : ℝ} {dtvL : Fin 3 → ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {pL : (Fin 3 → ℝ) → ℝ}
    (hpL_diff : DifferentiableAt ℝ pL xL) (hvL_c2 : ContDiffAt ℝ 2 vL xL)
    (hdiv : ∀ᶠ y in 𝓝 xL, ambientDivVec vL y = 0)
    (hmom_L : bulkMomentumResidual ρL dtvL vL
      (fun y ↦ liquidNewtonianStress (pL y) bL (TL (toEuclidean3 y)) vL y) xL = 0)
    {nField1 vs1 : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs1 ps1 μs1 : (Fin 3 → ℝ) → ℝ}
    {Vn dtSigmaρs1 vLn1 pG pL1 k1 m1 α1 β1 γ1 ρ1e ρs10 μ1e μL1 : ℝ}
    {vGx : Fin 3 → ℝ} {SL1 : Matrix (Fin 3) (Fin 3) ℝ}
    (hn1_unit : IsUnitNormal (nField1 x1)) (hn1_diff : DifferentiableAt ℝ nField1 x1)
    (hps1_diff : DifferentiableAt ℝ ps1 x1)
    (hVn : Vn = dotProduct (vs1 x1) (nField1 x1))
    (hmass1_res : surfaceMassResidual nField1 dtSigmaρs1 ρs1
      (fun y ↦ tangentialComp (vs1 y) (nField1 y)) (dotProduct (vs1 x1) (nField1 x1))
      ρL vLn1 x1 = 0)
    (hmass1_ons : IsOnsagerMassTransferLaw ρL vLn1 (dotProduct (vs1 x1) (nField1 x1)) k1
      (TL (toEuclidean3 x1)) (μs1 x1) μL1 pL1 SL1 (nField1 x1))
    (hneg_hydro1 :
      dotProduct (nField1 x1) ((SL1 + pL1 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField1 x1) = 0)
    (heq_chem1 : μ1e = μL1)
    (hlin_chem1 : μs1 x1 = linearizedSurfaceChemPotential μ1e m1 ρ1e (ρs1 x1))
    (hcap1 : IsCapillaryMomentumBalance nField1 ps1 SL1 (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x1)
    (hSL1 : SL1 = liquidNewtonianStress pL1 bL (TL (toEuclidean3 x1)) vL x1)
    (hslip1 : IsOnsagerTangentialSlipLaw SL1 (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (vL x1) vGx (nField1 x1) β1 (TL (toEuclidean3 x1)))
    (hvel1 : IsOnsagerSurfaceTangentialVelLaw (vs1 x1) SL1 (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (vL x1) vGx (nField1 x1) α1 (TL (toEuclidean3 x1)))
    (hbaro1 : ps1 x1 = barotropicSurfacePressure γ1 ρs10 (ρs1 x1))
    {nField2 vs2 : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs2 ps2 μs2 : (Fin 3 → ℝ) → ℝ}
    {dtSigmaρs2 vLn2 pL2 k2 m2 α2 β2 γ2 ρ2e ρs20 μ2e μL2 : ℝ}
    {vS : Fin 3 → ℝ} {SL2 SS2 : Matrix (Fin 3) (Fin 3) ℝ}
    (hn2_unit : IsUnitNormal (nField2 x2)) (hn2_diff : DifferentiableAt ℝ nField2 x2)
    (hps2_diff : DifferentiableAt ℝ ps2 x2)
    (hmass2_res : surfaceMassResidual nField2 dtSigmaρs2 ρs2
      (fun y ↦ tangentialComp (vs2 y) (nField2 y)) (dotProduct (vs2 x2) (nField2 x2))
      ρL vLn2 x2 = 0)
    (hmass2_ons : IsOnsagerMassTransferLaw ρL vLn2 (dotProduct (vs2 x2) (nField2 x2)) k2
      (TL (toEuclidean3 x2)) (μs2 x2) μL2 pL2 SL2 (nField2 x2))
    (hneg_hydro2 :
      dotProduct (nField2 x2) ((SL2 + pL2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField2 x2) = 0)
    (heq_chem2 : μ2e = μL2)
    (hlin_chem2 : μs2 x2 = linearizedSurfaceChemPotential μ2e m2 ρ2e (ρs2 x2))
    (hcap2 : IsCapillaryMomentumBalance nField2 ps2 SL2 SS2 x2)
    (hSL2 : SL2 = liquidNewtonianStress pL2 bL (TL (toEuclidean3 x2)) vL x2)
    (hslip2 : IsOnsagerTangentialSlipLaw SL2 SS2 (vL x2) vS (nField2 x2) β2
      (TL (toEuclidean3 x2)))
    (hnoflux2 : IsSolidInterfaceNoFlux (vs2 x2) vS (nField2 x2))
    (hvel2 : IsOnsagerSurfaceTangentialVelLaw (vs2 x2) SL2 SS2 (vL x2) vS (nField2 x2) α2
      (TL (toEuclidean3 x2)))
    (hbaro2 : ps2 x2 = barotropicSurfacePressure γ2 ρs20 (ρs2 x2))
    {ρs_cl ss_cl us_cl es_cl μs_cl ps_cl : Fin 3 → ℝ}
    {vs_cl vτ_cl Jqs_cl Jss_cl ν_cl n_cl : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ}
    {Ss_cl : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {μLe_cl θ : ℝ} {xc : Fin 3 → ℝ}
    (hxc : toEuclidean3 xc ∈ ΩL)
    (hm2_cl : m2 ≠ 0) (hρ1_cl : ρs_cl 0 ≠ 0) (hρ3_cl : ρs_cl 2 = 0)
    (hv1_cl : dotProduct (vτ_cl 0 - vc) (ν_cl 0) ≠ 0)
    (hunit_cl : ∀ i, IsUnitNormal (n_cl i)) (htang_cl : ∀ i, IsTangentialVec (n_cl i) (ν_cl i))
    (hν1_cl : dotProduct (ν_cl 1) (ν_cl 1) = 1) (hθ1_cl : dotProduct (ν_cl 0) (ν_cl 1) = Real.cos θ)
    (hθ2_cl : dotProduct (ν_cl 1) (ν_cl 2) = Real.cos Real.pi)
    (hmass_cl : contactLineMassResidual ρs_cl vτ_cl vc ν_cl = 0)
    (hcap_cl : IsCapillaryContactLineBalance n_cl ps_cl ν_cl)
    (hmom_cl : contactLineMomentumResidual ρs_cl vs_cl vτ_cl vc Ss_cl ν_cl = 0)
    (htot_cl : contactLineTotalEnergyResidual ρs_cl es_cl vs_cl vτ_cl vc Ss_cl Jqs_cl ν_cl = 0)
    (hent_cl : contactLineEntropyResidual ρs_cl ss_cl vτ_cl vc Jss_cl ν_cl = 0)
    (hJss_cl : ∀ i, Jss_cl i = surfaceEntropyFlux (Jqs_cl i) (TL (toEuclidean3 xc)))
    (heuler_cl : ∀ i,
      ρs_cl i * ss_cl i =
        gibbsEulerEntropyDensity (us_cl i) (ρs_cl i) (μs_cl i) (ps_cl i) (TL (toEuclidean3 xc)))
    (hSs_cl : ∀ i, Ss_cl i = idealSurfaceStress (n_cl i) (ps_cl i))
    (hvτ_cl : ∀ i, vτ_cl i = tangentialComp (vs_cl i) (n_cl i))
    (hes_cl : ∀ i, es_cl i = specificTotalEnergy (vs_cl i) (us_cl i))
    (hkin_cl : ∑ i : Fin 3, ρs_cl i * dotProduct (vτ_cl i - vc) (ν_cl i) *
      ((2 : ℝ)⁻¹ * dotProduct (vs_cl i - vc) (vs_cl i - vc)) = 0)
    (hμ1_cl : μs_cl 0 = linearizedSurfaceChemPotential μLe_cl m1 ρ1e (ρs_cl 0))
    (hμ2_cl : μs_cl 1 = linearizedSurfaceChemPotential μLe_cl m2 ρ2e (ρs_cl 1)) :
    ∃ T0 > 0, (∀ y ∈ ΩL, TL y = T0) ∧ (∀ y ∈ ΩS, TS y = T0) ∧
      IsShikhmurzaevBulkSummary ρL (isothermalDynamicViscosity bL T0) dtvL vL pL xL ∧
      IsShikhmurzaevLiquidGasSummary nField1 Vn dtSigmaρs1 vLn1 ρL pG pL1
        (isothermalDynamicViscosity bL T0) (interfacialRelaxationTime k1 T0 m1)
        (isothermalSurfaceMobility α1 T0) (isothermalSlipCoeff β1 T0) γ1 ρ1e ρs10
        ρs1 ps1 vs1 vL x1 ∧
      IsShikhmurzaevLiquidSolidSummary nField2 dtSigmaρs2 vLn2 ρL
        (isothermalDynamicViscosity bL T0) (interfacialRelaxationTime k2 T0 m2)
        (isothermalSurfaceMobility α2 T0) (isothermalSlipCoeff β2 T0) γ2 ρ2e ρs20
        ρs2 ps2 vs2 vL vS x2 ∧
      IsShikhmurzaevTripleJunctionSummary ρs_cl ps_cl vτ_cl vc ν_cl θ m1 m2 ρ1e ρ2e := by
  obtain ⟨T0, hT0, hTL_const, hTS_const⟩ := isothermal_transmission_eq_const hΩL hΩS hconnL hconnS
    hSigma2_meas hSigma2_ne hSigma2_subL hSigma2_subS hn_opp hWL hΩL_sub hWS hΩS_sub hTL_cd hTS_cd
    hTL_pos hTS_pos haL haS hL_harm hS_harm hT_cont hflux_cont hLG_bc hGS_bc
  have hTL_nhd : ∀ᶠ y in 𝓝 xL, TL (toEuclidean3 y) = T0 := by
    have hcont : Continuous (fun y : Fin 3 → ℝ ↦ toEuclidean3 y) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    have hmem : {y : Fin 3 → ℝ | toEuclidean3 y ∈ interior ΩL} ∈ 𝓝 xL :=
      (isOpen_interior.preimage hcont).mem_nhds hxL
    filter_upwards [hmem] with y hy
    exact hTL_const _ (interior_subset hy)
  have hmom_L' : bulkMomentumResidual ρL dtvL vL
      (fun y ↦ liquidNewtonianStress (pL y) bL T0 vL y) xL = 0 := by
    rw [bulkMomentumResidual_def] at hmom_L ⊢
    ext i
    have hdiv_eq : ambientDivTensor
        (fun y ↦ bulkMomentumFlux ρL (vL y)
          (liquidNewtonianStress (pL y) bL (TL (toEuclidean3 y)) vL y)) xL i =
        ambientDivTensor
          (fun y ↦ bulkMomentumFlux ρL (vL y) (liquidNewtonianStress (pL y) bL T0 vL y)) xL i := by
      simp only [ambientDivTensor_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : (fun y ↦ bulkMomentumFlux ρL (vL y)
            (liquidNewtonianStress (pL y) bL (TL (toEuclidean3 y)) vL y) i j) =ᶠ[𝓝 xL]
          fun y ↦ bulkMomentumFlux ρL (vL y) (liquidNewtonianStress (pL y) bL T0 vL y) i j := by
        filter_upwards [hTL_nhd] with y hy; rw [hy]
      rw [hev.fderiv_eq]
    have hmi := congrFun hmom_L i
    simp only [Pi.add_apply] at hmi ⊢
    rw [← hdiv_eq]
    exact hmi
  have hTL_x1 : TL (toEuclidean3 x1) = T0 := hTL_const _ hx1
  have hTL_x2 : TL (toEuclidean3 x2) = T0 := hTL_const _ hx2
  have hTL_xc : TL (toEuclidean3 xc) = T0 := hTL_const _ hxc
  rw [hTL_x1] at hmass1_ons hSL1 hslip1 hvel1
  rw [hTL_x2] at hmass2_ons hSL2 hslip2 hvel2
  rw [hTL_xc] at hJss_cl heuler_cl
  exact ⟨T0, hT0, hTL_const, hTS_const,
    shikhmurzaevBulkSummary_of_constitutive hT0.ne' hpL_diff hvL_c2 hdiv hmom_L',
    shikhmurzaevLiquidGasSummary_of_constitutive hn1_unit hn1_diff hps1_diff hT0.ne' hVn
      hmass1_res hmass1_ons hneg_hydro1 heq_chem1 hlin_chem1 hcap1 hSL1 hslip1 hvel1 hbaro1,
    shikhmurzaevLiquidSolidSummary_of_constitutive hn2_unit hn2_diff hps2_diff hT0.ne'
      hmass2_res hmass2_ons hneg_hydro2 heq_chem2 hlin_chem2 hcap2 hSL2 hslip2 hnoflux2 hvel2
      hbaro2,
    shikhmurzaevTripleJunctionSummary_of_constitutive hT0.ne' hm2_cl hρ1_cl hρ3_cl hv1_cl
      hunit_cl htang_cl hν1_cl hθ1_cl hθ2_cl hmass_cl hcap_cl hmom_cl htot_cl hent_cl hJss_cl
      heuler_cl hSs_cl hvτ_cl hes_cl hkin_cl hμ1_cl hμ2_cl⟩

end SummaryDerivations

/-! ### 3. Planar 3D-to-2D Translation-Invariant Bridge (`§2.4 → §3.1`) -/

section PlanarBridge

/-- Lift a planar point `(x, y)` into three-dimensional ambient space as `![x, y, 0]`. -/
def planarLiftPt (x y : ℝ) : Fin 3 → ℝ := ![x, y, 0]
theorem planarLiftPt_def (x y : ℝ) : planarLiftPt x y = ![x, y, 0] := by rfl
@[simp, grind =] theorem planarLiftPt_apply (x y : ℝ) (i : Fin 3) :
    planarLiftPt x y i = (![x, y, 0] : Fin 3 → ℝ) i := by rfl

/-- Lift a planar 2D vector `(w₀, w₁)` to `Fin 3 → ℝ` as `![w 0, w 1, 0]`. -/
def planarVec3 (w : Fin 2 → ℝ) : Fin 3 → ℝ := ![w 0, w 1, 0]
theorem planarVec3_def (w : Fin 2 → ℝ) : planarVec3 w = ![w 0, w 1, 0] := by rfl
@[simp, grind =] theorem planarVec3_apply (w : Fin 2 → ℝ) (i : Fin 3) :
    planarVec3 w i = (![w 0, w 1, 0] : Fin 3 → ℝ) i := by rfl

/-- Translation-invariant 3D lift of a 2D scalar field `f(x, y, t)`. -/
def planarLiftScalar2D (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ) : ℝ := f (X 0) (X 1) t
theorem planarLiftScalar2D_def (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ) :
    planarLiftScalar2D f t X = f (X 0) (X 1) t := by rfl
@[simp, grind =] theorem planarLiftScalar2D_apply (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ) :
    planarLiftScalar2D f t X = f (X 0) (X 1) t := by rfl

/-- Translation-invariant 3D lift of a 2D velocity field `(u(x, y, t), v(x, y, t))`. -/
def planarLiftVec2D (u v : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u (X 0) (X 1) t, v (X 0) (X 1) t, 0]
theorem planarLiftVec2D_def (u v : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ) :
    planarLiftVec2D u v t X = ![u (X 0) (X 1) t, v (X 0) (X 1) t, 0] := by rfl
@[simp, grind =] theorem planarLiftVec2D_apply (u v : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (X : Fin 3 → ℝ) (i : Fin 3) :
    planarLiftVec2D u v t X i = (![u (X 0) (X 1) t, v (X 0) (X 1) t, 0] : Fin 3 → ℝ) i := by rfl

private def coord01CLM : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).prod
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3))

private lemma coord01CLM_planarLiftPt (x y : ℝ) : coord01CLM (planarLiftPt x y) = (x, y) := rfl

private lemma coord01CLM_single (j : Fin 3) :
    coord01CLM (Pi.single j (1 : ℝ)) =
      if j = 0 then (1, 0) else if j = 1 then (0, 1) else (0, 0) := by
  fin_cases j <;> simp [coord01CLM]

private lemma fderiv_coord01_apply {G : ℝ × ℝ → ℝ} {X : Fin 3 → ℝ}
    (hG : DifferentiableAt ℝ G (coord01CLM X)) (j : Fin 3) :
    fderiv ℝ (fun Y ↦ G (coord01CLM Y)) X (Pi.single j 1) =
      fderiv ℝ G (coord01CLM X) (coord01CLM (Pi.single j 1)) := by
  have hcomp := (hG.hasFDerivAt.comp X coord01CLM.hasFDerivAt).fderiv
  change fderiv ℝ (G ∘ coord01CLM) X (Pi.single j 1) = _; rw [hcomp]; rfl

private lemma fderiv_coord01_e0 {F : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y)) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y) (1, 0) = bx1 F x y t := by
  have hc : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have hd := HasFDerivAt.comp_hasDerivAt x hF.hasFDerivAt hc
  rw [bx1_def]; exact hd.deriv.symm

private lemma fderiv_coord01_e1 {F : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y)) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y) (0, 1) = by1 F x y t := by
  have hc : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hd := HasFDerivAt.comp_hasDerivAt y hF.hasFDerivAt hc
  rw [by1_def]; exact hd.deriv.symm

private lemma ambientGrad_planarLiftScalar2D {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 t) (x, y)) :
    ambientGrad (planarLiftScalar2D f t) (planarLiftPt x y) = ![bx1 f x y t, by1 f x y t, 0] := by
  ext j
  rw [ambientGrad_apply]
  change fderiv ℝ (fun Y ↦ (fun p : ℝ × ℝ ↦ f p.1 p.2 t) (coord01CLM Y)) (planarLiftPt x y)
    (Pi.single j 1) = _
  rw [fderiv_coord01_apply (X := planarLiftPt x y) hf j, coord01CLM_planarLiftPt]
  fin_cases j
  · rw [coord01CLM_single]; simp [fderiv_coord01_e0 hf]
  · rw [coord01CLM_single]; simp [fderiv_coord01_e1 hf]
  · rw [coord01CLM_single]; simp [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl]

private lemma ambientJacobian_planarLiftVec2D {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2 t) (x, y))
    (hv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2 t) (x, y)) :
    ambientJacobian (planarLiftVec2D u v t) (planarLiftPt x y) = Matrix.of ![
      ![bx1 u x y t, by1 u x y t, 0],
      ![bx1 v x y t, by1 v x y t, 0],
      ![0, 0, 0]] := by
  ext i j
  rw [ambientJacobian_apply]
  have hzero : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
  fin_cases i
  · change fderiv ℝ (fun Y ↦ (fun p : ℝ × ℝ ↦ u p.1 p.2 t) (coord01CLM Y)) (planarLiftPt x y)
      (Pi.single j 1) = _
    rw [fderiv_coord01_apply (X := planarLiftPt x y) hu j, coord01CLM_planarLiftPt]
    fin_cases j <;> simp [coord01CLM_single, fderiv_coord01_e0 hu, fderiv_coord01_e1 hu, hzero]
  · change fderiv ℝ (fun Y ↦ (fun p : ℝ × ℝ ↦ v p.1 p.2 t) (coord01CLM Y)) (planarLiftPt x y)
      (Pi.single j 1) = _
    rw [fderiv_coord01_apply (X := planarLiftPt x y) hv j, coord01CLM_planarLiftPt]
    fin_cases j <;> simp [coord01CLM_single, fderiv_coord01_e0 hv, fderiv_coord01_e1 hv, hzero]
  · fin_cases j <;> simp [planarLiftVec2D_apply]

private lemma ambientLaplacian_planar_coord {F : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y))
    (hx_eq : ∀ᶠ x' in 𝓝 x,
      bx1 F x' y t = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x', y) (1, 0))
    (hy_eq : ∀ᶠ y' in 𝓝 y,
      by1 F x y' t = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y') (0, 1)) :
    Matrix.trace (ambientHessian (planarLiftScalar2D F t) (planarLiftPt x y)) =
      bx2 F x y t + by2 F x y t := by
  let G : ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2 t
  let X := planarLiftPt x y
  have hGd : ContDiffAt ℝ 1 (fderiv ℝ G) (x, y) := hF.fderiv_right (m := 1) (by norm_num)
  have hG_ev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ G p :=
    (hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hX_ev : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ G (coord01CLM Y) :=
    coord01CLM.continuous.continuousAt.tendsto.eventually hG_ev
  have h_eq : planarLiftScalar2D F t = fun Y ↦ G (coord01CLM Y) := rfl
  have hzero : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
  have hev0 : (fun Y ↦ fderiv ℝ (planarLiftScalar2D F t) Y (Pi.single 0 1)) =ᶠ[𝓝 X]
      fun Y ↦ fderiv ℝ G (coord01CLM Y) (1, 0) := by
    filter_upwards [hX_ev] with Y hY
    rw [h_eq, fderiv_coord01_apply hY 0, coord01CLM_single]; simp
  have hev1 : (fun Y ↦ fderiv ℝ (planarLiftScalar2D F t) Y (Pi.single 1 1)) =ᶠ[𝓝 X]
      fun Y ↦ fderiv ℝ G (coord01CLM Y) (0, 1) := by
    filter_upwards [hX_ev] with Y hY
    rw [h_eq, fderiv_coord01_apply hY 1, coord01CLM_single]; simp
  have hev2 : (fun Y ↦ fderiv ℝ (planarLiftScalar2D F t) Y (Pi.single 2 1)) =ᶠ[𝓝 X]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hX_ev] with Y hY
    rw [h_eq, fderiv_coord01_apply hY 2, coord01CLM_single]; simp [hzero]
  have hDF0 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ G p (1, 0)) (x, y) :=
    (hGd.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hDF1 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ G p (0, 1)) (x, y) :=
    (hGd.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hterm0 : ambientHessian (planarLiftScalar2D F t) X 0 0 = bx2 F x y t := by
    rw [ambientHessian_apply, hev0.fderiv_eq, fderiv_coord01_apply (X := X) hDF0 0,
      coord01CLM_planarLiftPt, coord01CLM_single]
    simp only [↓reduceIte]
    have hc : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have hd := (HasFDerivAt.comp_hasDerivAt x hDF0.hasFDerivAt hc).deriv
    have hd' : deriv (fun x' ↦ fderiv ℝ G (x', y) (1, 0)) x =
        fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) (x, y) (1, 0) := hd
    have hderiv_eq : deriv (fun x' ↦ fderiv ℝ G (x', y) (1, 0)) x = bx2 F x y t := by
      rw [← Filter.EventuallyEq.deriv_eq hx_eq, bx2_def]; simp only [bx1_def]
    rw [← hd', hderiv_eq]
  have hterm1 : ambientHessian (planarLiftScalar2D F t) X 1 1 = by2 F x y t := by
    rw [ambientHessian_apply, hev1.fderiv_eq, fderiv_coord01_apply (X := X) hDF1 1,
      coord01CLM_planarLiftPt, coord01CLM_single]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hc : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    have hd := (HasFDerivAt.comp_hasDerivAt y hDF1.hasFDerivAt hc).deriv
    have hd' : deriv (fun y' ↦ fderiv ℝ G (x, y') (0, 1)) y =
        fderiv ℝ (fun p ↦ fderiv ℝ G p (0, 1)) (x, y) (0, 1) := hd
    have hderiv_eq : deriv (fun y' ↦ fderiv ℝ G (x, y') (0, 1)) y = by2 F x y t := by
      rw [← Filter.EventuallyEq.deriv_eq hy_eq, by2_def]; simp only [by1_def]
    rw [← hd', hderiv_eq]
  have hterm2 : ambientHessian (planarLiftScalar2D F t) X 2 2 = 0 := by
    rw [ambientHessian_apply, hev2.fderiv_eq]; simp
  rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply,
    hterm0, hterm1, hterm2, add_zero]

private lemma deriv_eq_fderiv_x_eventually {F : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y)) :
    ∀ᶠ x' in 𝓝 x, bx1 F x' y t = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x', y) (1, 0) := by
  have h_ev := (hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have h_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x', y) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually h_ev : _)
  filter_upwards [h_x] with x' hx'; exact (fderiv_coord01_e0 hx').symm

private lemma deriv_eq_fderiv_y_eventually {F : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y)) :
    ∀ᶠ y' in 𝓝 y, by1 F x y' t = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y') (0, 1) := by
  have h_ev := (hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have h_y : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 t) (x, y') :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually h_ev : _)
  filter_upwards [h_y] with y' hy'; exact (fderiv_coord01_e1 hy').symm

/-- Exact planar 3D-to-2D divergence identity:
`ambientDivVec (planarLiftVec2D u v t) ![x, y, 0] = ∂_x u + ∂_y v`. -/
theorem ambientDivVec_planarLiftVec2D {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2 t) (x, y))
    (hv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2 t) (x, y)) :
    ambientDivVec (planarLiftVec2D u v t) (planarLiftPt x y) = bx1 u x y t + by1 v x y t := by
  rw [ambientDivVec_def, ambientJacobian_planarLiftVec2D hu hv, Matrix.trace, Fin.sum_univ_three]
  simp [Matrix.diag_apply]

/-- Exact planar 3D-to-2D symmetric gradient matching `ThinFilmScaling.symmGrad2D`. -/
theorem symmGradVec_planarLiftVec2D {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2 t) (x, y))
    (hv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2 t) (x, y)) (i j : Fin 2) :
    symmGradVec (planarLiftVec2D u v t) (planarLiftPt x y) i.castSucc j.castSucc =
      symmGrad2D u v x y t i j := by
  rw [symmGradVec_apply, symmGrad2D_apply, ambientJacobian_planarLiftVec2D hu hv]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **3D-to-2D Summary Equivalence (`(2.92)` ↔ 2D Navier–Stokes)**: for planar translation-invariant
velocity `(u, v)` and pressure `p`, `IsShikhmurzaevBulkSummary` at `![x, y, 0]` is equivalent to
the 2D incompressibility condition `bx1 u + by1 v = 0` and vanishing `physNavierStokesXResidual`
and `physNavierStokesYResidual`. -/
theorem shikhmurzaevBulkSummary_planar_iff {ρL μ x y t : ℝ} {u v p : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y))
    (hv : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ v q.1 q.2 t) (x, y))
    (hp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ p q.1 q.2 t) (x, y)) :
    IsShikhmurzaevBulkSummary ρL μ ![bt1 u x y t, bt1 v x y t, 0]
        (planarLiftVec2D u v t) (planarLiftScalar2D p t) (planarLiftPt x y) ↔
      (bx1 u x y t + by1 v x y t = 0 ∧
        physNavierStokesXResidual ρL μ u v p x y t = 0 ∧
        physNavierStokesYResidual ρL μ u v p x y t = 0) := by
  have hu1 := hu.differentiableAt (by norm_num)
  have hv1 := hv.differentiableAt (by norm_num)
  have hdiv := ambientDivVec_planarLiftVec2D hu1 hv1
  have hgrad := ambientGrad_planarLiftScalar2D hp
  have hjac := ambientJacobian_planarLiftVec2D hu1 hv1
  have hconv : convectiveDerivVec (planarLiftVec2D u v t) (planarLiftPt x y) =
      ![u x y t * bx1 u x y t + v x y t * by1 u x y t,
        u x y t * bx1 v x y t + v x y t * by1 v x y t, 0] := by
    rw [convectiveDerivVec_def, hjac, planarLiftVec2D_def, planarLiftPt_def]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hlap : ambientLaplacianVec (planarLiftVec2D u v t) (planarLiftPt x y) =
      ![bx2 u x y t + by2 u x y t, bx2 v x y t + by2 v x y t, 0] := by
    ext i; rw [ambientLaplacianVec_apply]
    fin_cases i
    · exact ambientLaplacian_planar_coord hu
        (deriv_eq_fderiv_x_eventually hu) (deriv_eq_fderiv_y_eventually hu)
    · exact ambientLaplacian_planar_coord hv
        (deriv_eq_fderiv_x_eventually hv) (deriv_eq_fderiv_y_eventually hv)
    · change Matrix.trace (ambientHessian (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) _) = 0
      simp [Matrix.trace, ambientHessian_apply]
  rw [isShikhmurzaevBulkSummary_iff, hdiv, hconv, hlap, hgrad,
    physNavierStokesXResidual_def, physNavierStokesYResidual_def]
  refine and_congr Iff.rfl ?_
  constructor
  · intro heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    ext i; fin_cases i
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; dsimp; linarith
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; dsimp; linarith
    · simp

/-- Exact planar normal and tangential traction correspondence between 3D `symmGradVec` along
`planarVec3 n2D` and 2D `symmGrad2D` (`ThinFilmScaling`). -/
theorem symmGradVec_planar_contractions {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 t) (x, y))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ v q.1 q.2 t) (x, y))
    (n2D τ2D : Fin 2 → ℝ) (hn : dotProduct n2D n2D = 1) (hnt : dotProduct n2D τ2D = 0) :
    let D3 := symmGradVec (planarLiftVec2D u v t) (planarLiftPt x y)
    let D2 := symmGrad2D u v x y t
    dotProduct (D3 *ᵥ planarVec3 n2D) (planarVec3 n2D) = dotProduct (D2 *ᵥ n2D) n2D ∧
      dotProduct (tangentialComp (D3 *ᵥ planarVec3 n2D) (planarVec3 n2D)) (planarVec3 τ2D) =
        dotProduct (D2 *ᵥ n2D) τ2D := by
  intro D3 D2
  have hjac := ambientJacobian_planarLiftVec2D hu hv
  have h00 : D3 0 0 = D2 0 0 := symmGradVec_planarLiftVec2D hu hv 0 0
  have h01 : D3 0 1 = D2 0 1 := symmGradVec_planarLiftVec2D hu hv 0 1
  have h10 : D3 1 0 = D2 1 0 := symmGradVec_planarLiftVec2D hu hv 1 0
  have h11 : D3 1 1 = D2 1 1 := symmGradVec_planarLiftVec2D hu hv 1 1
  have h02 : D3 0 2 = 0 := by dsimp [D3]; rw [symmGradVec_apply, hjac]; simp
  have h12 : D3 1 2 = 0 := by dsimp [D3]; rw [symmGradVec_apply, hjac]; simp
  have h20 : D3 2 0 = 0 := by dsimp [D3]; rw [symmGradVec_apply, hjac]; simp
  have h21 : D3 2 1 = 0 := by dsimp [D3]; rw [symmGradVec_apply, hjac]; simp
  have h3 (i : Fin 3) : (D3 *ᵥ planarVec3 n2D) i =
      if i = 2 then 0 else if i = 0 then (D2 *ᵥ n2D) 0 else (D2 *ᵥ n2D) 1 := by
    fin_cases i
    · dsimp [mulVec, dotProduct]; rw [Fin.sum_univ_three, Fin.sum_univ_two, h00, h01, h02]; simp
    · dsimp [mulVec, dotProduct]; rw [Fin.sum_univ_three, Fin.sum_univ_two, h10, h11, h12]; simp
    · dsimp [mulVec, dotProduct]; rw [Fin.sum_univ_three, h20, h21]; simp
  have hD_norm :
      dotProduct (D3 *ᵥ planarVec3 n2D) (planarVec3 n2D) = dotProduct (D2 *ᵥ n2D) n2D := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, h3, planarVec3_apply]
    simp
  have h_nu : IsUnitNormal (planarVec3 n2D) := by
    rw [isUnitNormal_def]
    simpa [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, planarVec3_apply] using hn
  have h_orth : dotProduct (planarVec3 n2D) (planarVec3 τ2D) = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, planarVec3_apply] using hnt
  have h_tan : dotProduct (tangentialComp (D3 *ᵥ planarVec3 n2D) (planarVec3 n2D))
      (planarVec3 τ2D) = dotProduct (D3 *ᵥ planarVec3 n2D) (planarVec3 τ2D) := by
    rw [tangentialComp_def, tangentProj_mulVec, dotProduct_comm (planarVec3 n2D), sub_dotProduct,
      smul_dotProduct, smul_eq_mul, h_orth, mul_zero, sub_zero]
  have hD_tan :
      dotProduct (D3 *ᵥ planarVec3 n2D) (planarVec3 τ2D) = dotProduct (D2 *ᵥ n2D) τ2D := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, h3, planarVec3_apply]
    simp
  exact ⟨hD_norm, h_tan.trans hD_tan⟩

/-- **Full Section 2.4 → Section 3.1 Bulk Rescaling Equivalence**: under the thin-film physical
reconstruction maps `thinFilmPhysU`, `thinFilmPhysV`, `thinFilmPhysP`, planar `(2.92)` reduces
equivalently to rescaled incompressibility and `rescaledNavierStokes{X,Y}Residual = 0`. -/
theorem shikhmurzaevBulkSummary_planar_rescaled_iff {ρL ε σ1e L μ xBar yBar tBar : ℝ}
    (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0)
    {uBar vBar pBar : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      thinFilmPhysU ε σ1e L μ uBar q.1 q.2 (thinFilmPhysT ε σ1e L μ tBar))
      (thinFilmPhysX L xBar, thinFilmPhysY ε L yBar))
    (hv : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      thinFilmPhysV ε σ1e L μ vBar q.1 q.2 (thinFilmPhysT ε σ1e L μ tBar))
      (thinFilmPhysX L xBar, thinFilmPhysY ε L yBar))
    (hp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
      thinFilmPhysP ε σ1e L μ pBar q.1 q.2 (thinFilmPhysT ε σ1e L μ tBar))
      (thinFilmPhysX L xBar, thinFilmPhysY ε L yBar)) :
    let u := thinFilmPhysU ε σ1e L μ uBar
    let v := thinFilmPhysV ε σ1e L μ vBar
    let p := thinFilmPhysP ε σ1e L μ pBar
    let x := thinFilmPhysX L xBar
    let y := thinFilmPhysY ε L yBar
    let t := thinFilmPhysT ε σ1e L μ tBar
    IsShikhmurzaevBulkSummary ρL μ ![bt1 u x y t, bt1 v x y t, 0]
        (planarLiftVec2D u v t) (planarLiftScalar2D p t) (planarLiftPt x y) ↔
      (bx1 uBar xBar yBar tBar + by1 vBar xBar yBar tBar = 0 ∧
        rescaledNavierStokesXResidual (thinFilmReynoldsDerived ρL ε σ1e L μ) ε
          uBar vBar pBar xBar yBar tBar = 0 ∧
        rescaledNavierStokesYResidual (thinFilmReynoldsDerived ρL ε σ1e L μ) ε
          uBar vBar pBar xBar yBar tBar = 0) := by
  intro u v p x y t
  have hinc := phys_incompressibility_iff_rescaled hε hσ1e hL hμ uBar vBar xBar yBar tBar
  dsimp only at hinc
  rw [shikhmurzaevBulkSummary_planar_iff hu hv hp, hinc]
  have hns := physNavierStokes_iff_rescaled (ρL := ρL) hε hσ1e hL hμ uBar vBar pBar xBar yBar tBar
  dsimp only at hns
  have hx_ne : -(L ^ 2 / (ε * σ1e)) ≠ 0 := by
    intro h0; exact neg_eq_zero.mp h0 |> (div_eq_zero_iff.mp · |>.elim
      (pow_ne_zero 2 hL) (mul_ne_zero hε hσ1e))
  have hy_ne : L ^ 2 / σ1e ≠ 0 := div_ne_zero (pow_ne_zero 2 hL) hσ1e
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro hx; rw [← hns.1, hx, mul_zero]
    · intro hx; rw [← hns.1] at hx; exact (mul_eq_zero.mp hx).resolve_left hx_ne
  · constructor
    · intro hy; rw [← hns.2, hy, mul_zero]
    · intro hy; rw [← hns.2] at hy; exact (mul_eq_zero.mp hy).resolve_left hy_ne

/-- **End-to-End 3D → Thin-Film Pipeline (`§2.4 → §3.1.2`)**: combines the planar `(2.92)`–`(2.95c)`
$\varepsilon \to 0^+$ asymptotic system (`IsRescaledLubricationAsymptoticZero`) with the
small-slip lubrication reduction (`ThinFilmAsymptotics.rescaledLubrication_to_smallSlipThinFilm`),
producing `IsSmallSlipThinFilmPDE` and `IsSmallSlipContactBC`. -/
theorem planar_summary_to_smallSlipThinFilm
    {ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
      rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ}
    {L μ m lam1₀ lam2₀ d1₀ d2₀ a₀ b₀ β₀ ρ1e₀ ρ2e₀ g q tBar : ℝ}
    {hBar : ℝ → ℝ → ℝ} {uBar vBar pBar : ℝ → ℝ → ℝ → ℝ}
    {us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ} {Λ1Bar Λ2Bar : ℝ → ℝ}
    (hβ_ne : β₀ ≠ 0) (hlam1_ne : lam1₀ ≠ 0) (hg : g ≠ 0) (hρ2e_ne : ρ2e₀ ≠ 0)
    (hlam2_eq : lam2₀ = g * lam1₀) (hq : q = ρ1e₀ / ρ2e₀)
    (hσ1e : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), σ1e ε ≠ 0)
    (hbal : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      IsEquilibriumSurfaceTensionBalance (σ1e ε) (σ2e ε) (σ3e ε))
    (hRe : Tendsto (fun ε ↦ ε ^ 2 * thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hpG : Tendsto (fun ε ↦ (L / (ε * σ1e ε)) * pG ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlam1 : Tendsto lam1 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam1₀))
    (hlam2 : Tendsto lam2 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam2₀))
    (hd1 : Tendsto d1 (nhdsWithin 0 (Set.Ioi 0)) (nhds d1₀))
    (hd2 : Tendsto d2 (nhdsWithin 0 (Set.Ioi 0)) (nhds d2₀))
    (ha : Tendsto a (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀))
    (hb : Tendsto (fun ε ↦ thinFilmB (σ1e ε) (σ3e ε) (σ3bar ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀))
    (hβ : Tendsto β (nhdsWithin 0 (Set.Ioi 0)) (nhds β₀))
    (hρ1e : Tendsto ρ1e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ1e₀))
    (hρ2e : Tendsto ρ2e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ2e₀))
    (hrho1 : Tendsto rhoScale1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hrho2 : Tendsto rhoScale2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hrhoTJ : Tendsto rhoScaleTJ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk1 : Tendsto bulkRatio1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk2 : Tendsto bulkRatio2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hasymp : IsRescaledLubricationAsymptoticZero ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β
      ρ1e ρ2e rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 L μ m
      hBar uBar vBar pBar us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar tBar)
    (hus1_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ us1Bar x' tBar) xBar)
    (hus2_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ us2Bar x' tBar) xBar)
    (hΛ_lt : Λ1Bar tBar < Λ2Bar tBar)
    (hh_pos : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), 0 < hBar x tBar)
    (hh_c4 : ∀ x ∈ Set.Icc (Λ1Bar tBar) (Λ2Bar tBar), ContDiffAt ℝ 4 (fun x' ↦ hBar x' tBar) x)
    (hζ1_c2 : ∀ x ∈ Set.Icc (Λ1Bar tBar) (Λ2Bar tBar), ContDiffAt ℝ 2 (fun x' ↦ ζ1Bar x' tBar) x)
    (hζ2_c2 : ∀ x ∈ Set.Icc (Λ1Bar tBar) (Λ2Bar tBar), ContDiffAt ℝ 2 (fun x' ↦ ζ2Bar x' tBar) x)
    (hus1_cont : ContinuousOn (fun x' ↦ us1Bar x' tBar) (Set.Icc (Λ1Bar tBar) (Λ2Bar tBar)))
    (hus2_cont : ContinuousOn (fun x' ↦ us2Bar x' tBar) (Set.Icc (Λ1Bar tBar) (Λ2Bar tBar)))
    (hdt_cont : ContinuousOn (fun x' ↦ dt1 hBar x' tBar) (Set.Icc (Λ1Bar tBar) (Λ2Bar tBar)))
    (hp_diff : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      DifferentiableAt ℝ (fun y' ↦ pBar x y' tBar) y)
    (hu_c1 : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ uBar q.1 q.2 tBar) (x, y))
    (hu_y2 : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      HasDerivAt (fun y' ↦ by1 uBar x y' tBar) (by2 uBar x y tBar) y)
    (hv_cont : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      ContinuousOn (fun y ↦ vBar x y tBar) (Set.Icc 0 (hBar x tBar)))
    (hv_diff : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Ioo 0 (hBar x tBar),
      DifferentiableAt ℝ (fun y' ↦ vBar x y' tBar) y)
    (hhΛ1_zero : ∀ᶠ t' in nhds tBar, hBar (Λ1Bar t') t' = 0)
    (hhΛ2_zero : ∀ᶠ t' in nhds tBar, hBar (Λ2Bar t') t' = 0)
    (hh_st1 : DifferentiableAt ℝ (Function.uncurry hBar) (Λ1Bar tBar, tBar))
    (hh_st2 : DifferentiableAt ℝ (Function.uncurry hBar) (Λ2Bar tBar, tBar))
    (hΛ1_diff : DifferentiableAt ℝ Λ1Bar tBar) (hΛ2_diff : DifferentiableAt ℝ Λ2Bar tBar)
    (hslope1 : dx1 hBar (Λ1Bar tBar) tBar ≠ 0) (hslope2 : dx1 hBar (Λ2Bar tBar) tBar ≠ 0) :
    (∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      pBar x y tBar = -dx2 hBar x tBar ∧
      uBar x y tBar = poiseuilleMarangoniVel (hBar x tBar) (dx3 hBar x tBar)
        (dx1 ζ1Bar x tBar) (dx1 ζ2Bar x tBar) a₀ β₀ y) ∧
    (∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      IsSmallSlipThinFilmPDE hBar ζ1Bar ζ2Bar lam1₀ g a₀ β₀ d1₀ (thinFilmB1 a₀ β₀ d2₀) x tBar) ∧
    IsSmallSlipContactBC hBar ζ1Bar ζ2Bar a₀ b₀ m (thinFilmC1 β₀ d1₀ q)
      (thinFilmC2 a₀ β₀ d2₀) (Λ1Bar tBar) tBar ∧
    IsSmallSlipContactBC hBar ζ1Bar ζ2Bar a₀ b₀ m (thinFilmC1 β₀ d1₀ q)
      (thinFilmC2 a₀ β₀ d2₀) (Λ2Bar tBar) tBar :=
  rescaledLubrication_to_smallSlipThinFilm hβ_ne hlam1_ne hg hρ2e_ne hlam2_eq hq hσ1e hbal hRe hpG
    hlam1 hlam2 hd1 hd2 ha hb hβ hρ1e hρ2e hrho1 hrho2 hrhoTJ hbulk1 hbulk2 hasymp
    hus1_diff hus2_diff hΛ_lt hh_pos hh_c4 hζ1_c2 hζ2_c2 hus1_cont hus2_cont hdt_cont
    hp_diff hu_c1 hu_y2 hv_cont hv_diff hhΛ1_zero hhΛ2_zero hh_st1 hh_st2 hΛ1_diff hΛ2_diff
    hslope1 hslope2

end PlanarBridge

/-! ### 4. Joint Non-Vacuity Witnesses on Curved Interfaces and 3D Ball–Shell Domains -/

section JointNonVacuityWitness

private def projSummary (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

private lemma fderiv_coord_add_const {x₀ : Fin 3 → ℝ} (c a : ℝ) (k : Fin 3) :
    fderiv ℝ (fun y : Fin 3 → ℝ ↦ c * y k + a) x₀ = c • projSummary k := by
  have hfn : (fun y : Fin 3 → ℝ ↦ c * y k + a) =
      fun y ↦ (c • projSummary k) y + a := by funext y; simp [projSummary]
  rw [hfn, fderiv_add_const, ContinuousLinearMap.fderiv]

/-- **Joint Non-Vacuity Witness for the Full Section 2.4 Summary System**: exhibits positive
parameters (`ρL, μ, T₀, τ₁, τ₂, α₁', β₁', α₂', β₂', γ₁, γ₂, m₁/m₂ > 0`), a non-degenerate curved
upper-sphere patch (`κ = 2` with `pG - pL = 2 ≠ 0` and nonzero Marangoni shear flow), moving solid
velocity `vS ≠ 0`, nonzero moving contact-line velocity `vc ≠ 0`, and acute Young contact angle
`θ = π / 3` jointly satisfying all four systems `(2.92)`–`(2.95c)`. -/
theorem exists_nonvacuous_shikhmurzaev_summary_model :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField1 nBdry nField2 : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (xL x1 x2 : Fin 3 → ℝ) (dtvL vS : Fin 3 → ℝ)
      (vL vs1 vs2 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (pL ρs1 ps1 ρs2 ps2 : (Fin 3 → ℝ) → ℝ)
      (Vn dtSigmaρs1 vLn1 dtSigmaρs2 vLn2 : ℝ)
      (ρL μ pG τ1 α1' β1' γ1 ρ1e ρs10 τ2 α2' β2' γ2 ρ2e ρs20 : ℝ)
      (ρs_cl ps_cl : Fin 3 → ℝ) (vτ_cl ν_cl : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
      (θ m1 m2 : ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField1 nBdry ∧ x1 ∈ Γ ∧ meanCurvature nField1 x1 ≠ 0 ∧
      0 < ρL ∧ 0 < μ ∧ 0 < τ1 ∧ 0 < α1' ∧ 0 < β1' ∧ 0 < γ1 ∧
      0 < τ2 ∧ 0 < α2' ∧ 0 < β2' ∧ 0 < γ2 ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      0 < m1 / m2 ∧ vL xL ≠ 0 ∧ vS ≠ 0 ∧ vc ≠ 0 ∧ pG - pL x1 ≠ 0 ∧
      IsShikhmurzaevBulkSummary ρL μ dtvL vL pL xL ∧
      IsShikhmurzaevLiquidGasSummary nField1 Vn dtSigmaρs1 vLn1 ρL pG (pL x1) μ τ1 α1' β1' γ1
        ρ1e ρs10 ρs1 ps1 vs1 vL x1 ∧
      IsShikhmurzaevLiquidSolidSummary nField2 dtSigmaρs2 vLn2 ρL μ τ2 α2' β2' γ2 ρ2e ρs20
        ρs2 ps2 vs2 vL vS x2 ∧
      IsShikhmurzaevTripleJunctionSummary ρs_cl ps_cl vτ_cl vc ν_cl θ m1 m2 ρ1e ρ2e := by
  let a : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hlt : ∀ α : Fin 2, a α < b α := fun α ↦ by fin_cases α <;> norm_num [a, b]
  have hdisk : ∀ ξ ∈ closedParamBox a b, ξ 0 ^ 2 + ξ 1 ^ 2 < 1 := by
    rintro ξ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u; nlinarith
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hx0_u : IsUnitNormal x₀ := by
    rw [isUnitNormal_def]; simp [x₀, dotProduct, Fin.sum_univ_three]
  have hmem : x₀ ∈ WithLp.ofLp '' (upperSphereGraphChart '' closedParamBox a b) := by
    refine ⟨upperSphereGraphChart (WithLp.toLp 2 ![0, 0]),
      ⟨WithLp.toLp 2 ![0, 0], (TangentialCalculus.mem_closedParamBox_iff a b _).mpr
        ⟨⟨by dsimp [a]; norm_num, by simp [b]⟩, ⟨by dsimp [a]; norm_num, by simp [b]⟩⟩, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [x₀, upperSphereGraphChart_def, mongeGraphChart_def,
      upperSphereHeight_def]
  have hκ : meanCurvature sphereUnitNormal x₀ = 2 :=
    meanCurvature_sphereUnitNormal_of_isUnitNormal hx0_u
  have hn1_x0 : sphereUnitNormal x₀ = ![0, 0, 1] := sphereUnitNormal_eq_self hx0_u
  let vL : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![y 2, 0, 0]
  let pL : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let ps1 : (Fin 3 → ℝ) → ℝ := fun y ↦ (1 : ℝ) * y 0 + (-1)
  let ρs1 : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 + 1
  let vs1 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![-1 / 4, 0, 1]
  let ps2 : (Fin 3 → ℝ) → ℝ := fun y ↦ (4 : ℝ) * y 0 + (-1)
  let ρs2 : (Fin 3 → ℝ) → ℝ := fun y ↦ 4 * y 0 + 1
  let vs2 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![-7 / 2, 0, 0]
  let vS : Fin 3 → ℝ := ![1, 0, 0]
  let x₂ : Fin 3 → ℝ := 0
  have hvL_fd0 : ∀ y, fderiv ℝ (fun z : Fin 3 → ℝ ↦ vL z 0) y = projSummary 2 := fun y ↦ by
    have heq : (fun z : Fin 3 → ℝ ↦ vL z 0) = projSummary 2 := rfl
    rw [heq, ContinuousLinearMap.fderiv]
  have hvL_div : ∀ y, ambientDivVec vL y = 0 := fun y ↦ by
    rw [ambientDivVec_apply, Fin.sum_univ_three]
    have h0 : fderiv ℝ (fun z ↦ vL z 0) y (Pi.single 0 1) = 0 := by
      rw [hvL_fd0]; simp [projSummary]
    have h1 : fderiv ℝ (fun z ↦ vL z 1) y (Pi.single 1 1) = 0 := by
      change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) y _ = 0; simp
    have h2 : fderiv ℝ (fun z ↦ vL z 2) y (Pi.single 2 1) = 0 := by
      change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) y _ = 0; simp
    rw [h0, h1, h2]; ring
  have hvL_jac : ∀ y, ambientJacobian vL y = Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] :=
    fun y ↦ by
    ext i j; rw [ambientJacobian_apply]
    fin_cases i
    · change fderiv ℝ (fun z ↦ vL z 0) y (Pi.single j 1) = _
      rw [hvL_fd0]; fin_cases j <;> simp [projSummary]
    · fin_cases j <;> simp [vL]
    · fin_cases j <;> simp [vL]
  have hvL_conv : convectiveDerivVec vL x₀ = 0 := by
    rw [convectiveDerivVec_def, hvL_jac x₀]; ext i; fin_cases i <;>
      simp [vL, x₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hvL_lap : ambientLaplacianVec vL x₀ = 0 := by
    ext i; rw [ambientLaplacianVec_apply]; fin_cases i
    · simp only [ambientHessian_apply, Matrix.trace, Matrix.diag_apply]
      have hz (j : Fin 3) : fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ vL w 0) z (Pi.single j 1)) x₀
          (Pi.single j 1) = 0 := by
        have hc : (fun z ↦ fderiv ℝ (fun w ↦ vL w 0) z (Pi.single j 1)) =
            fun _ ↦ projSummary 2 (Pi.single j 1) := by funext z; rw [hvL_fd0]
        rw [hc]; simp
      rw [Fin.sum_univ_three]; simp [hz]
    · change Matrix.trace (ambientHessian (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) x₀) = 0
      simp [Matrix.trace, ambientHessian_apply]
    · change Matrix.trace (ambientHessian (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) x₀) = 0
      simp [Matrix.trace, ambientHessian_apply]
  have hvL_symm_mat (y) :
      symmGradVec vL y = Matrix.of ![![0, 0, 1 / 2], ![0, 0, 0], ![1 / 2, 0, 0]] := by
    ext i j; rw [symmGradVec_apply, hvL_jac y]
    fin_cases i <;> fin_cases j <;> simp
  have hvL_symm : ∀ y, symmGradVec vL y *ᵥ ![0, 0, 1] = ![1 / 2, 0, 0] := fun y ↦ by
    rw [hvL_symm_mat y]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have htp_x0 : tangentProj (sphereUnitNormal x₀) = Matrix.diagonal ![1, 1, 0] := by
    rw [hn1_x0, ← planeNormal_def x₀, tangentProj_planeNormal]
  have htp_vec : tangentProj (![0, 0, 1] : Fin 3 → ℝ) = Matrix.diagonal ![1, 1, 0] := by
    rw [← planeNormal_def x₀, tangentProj_planeNormal]
  have hgrad_ps1 : scalarTangentialGrad (sphereUnitNormal x₀) ps1 x₀ = ![1, 0, 0] := by
    rw [scalarTangentialGrad_def, htp_x0]
    have hfd : fderiv ℝ ps1 x₀ = (1 : ℝ) • projSummary 0 := fderiv_coord_add_const 1 (-1) 0
    have hag : ambientGrad ps1 x₀ = ![1, 0, 0] := by
      ext i; rw [ambientGrad_apply, hfd]; fin_cases i <;> simp [projSummary]
    rw [hag]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hgrad_ps1' : scalarTangentialGrad (![0, 0, 1] : Fin 3 → ℝ) ps1 x₀ = ![1, 0, 0] := by
    rwa [← hn1_x0]
  have hgrad_ps2 : scalarTangentialGrad (planeNormal x₂) ps2 x₂ = ![4, 0, 0] := by
    rw [scalarTangentialGrad_def, tangentProj_planeNormal]
    have hfd : fderiv ℝ ps2 x₂ = (4 : ℝ) • projSummary 0 := fderiv_coord_add_const 4 (-1) 0
    have hag : ambientGrad ps2 x₂ = ![4, 0, 0] := by
      ext i; rw [ambientGrad_apply, hfd]; fin_cases i <;> simp [projSummary]
    rw [hag]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hgrad_ps2' : scalarTangentialGrad (![0, 0, 1] : Fin 3 → ℝ) ps2 x₂ = ![4, 0, 0] := by
    rwa [← planeNormal_def x₂]
  have hdiv2 : vecSurfaceDiv (planeNormal x₂)
      (fun y ↦ ρs2 y • tangentialComp (vs2 y) (planeNormal y)) x₂ = -14 := by
    have hfun : (fun y ↦ ρs2 y • tangentialComp (vs2 y) (planeNormal y)) =
        fun y ↦ ![-14 * y 0 + (-7 / 2), 0, 0] := funext fun y ↦ by
      rw [tangentialComp_def, tangentProj_planeNormal]
      ext i; fin_cases i <;> simp [ρs2, vs2, mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hfun, vecSurfaceDiv_def, dirVecSurfaceGrad_def, tangentProj_planeNormal]
    have hJ00 :
        ambientJacobian (fun y : Fin 3 → ℝ ↦ ![-14 * y 0 + (-7 / 2), 0, 0]) x₂ 0 0 = -14 := by
      rw [ambientJacobian_apply]
      change fderiv ℝ (fun y : Fin 3 → ℝ ↦ (-14 : ℝ) * y 0 + (-7 / 2)) x₂ (Pi.single 0 1) = -14
      rw [fderiv_coord_add_const (-14) (-7 / 2) 0]; simp [projSummary]
    have hJ11 :
        ambientJacobian (fun y : Fin 3 → ℝ ↦ ![-14 * y 0 + (-7 / 2), 0, 0]) x₂ 1 1 = 0 := by
      simp [ambientJacobian_apply]
    have hdiag0 : (ambientJacobian (fun y : Fin 3 → ℝ ↦ ![-14 * y 0 + (-7 / 2), 0, 0]) x₂ *
        Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ)) 0 0 = -14 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, hJ00]; simp
    have hdiag1 : (ambientJacobian (fun y : Fin 3 → ℝ ↦ ![-14 * y 0 + (-7 / 2), 0, 0]) x₂ *
        Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ)) 1 1 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, hJ11]; simp
    have hdiag2 : (ambientJacobian (fun y : Fin 3 → ℝ ↦ ![-14 * y 0 + (-7 / 2), 0, 0]) x₂ *
        Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ)) 2 2 = 0 := by
      simp [Matrix.mul_apply]
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply,
      hdiag0, hdiag1, hdiag2]; norm_num
  have hbulk : IsShikhmurzaevBulkSummary 1 1 0 vL pL x₀ := by
    have hgpL : ambientGrad pL x₀ = 0 := ambientGrad_const 1 x₀
    rw [isShikhmurzaevBulkSummary_iff, hvL_div, hvL_conv, hvL_lap, hgpL]
    refine ⟨rfl, ?_⟩
    ext i; fin_cases i <;> simp
  have hlg : IsShikhmurzaevLiquidGasSummary sphereUnitNormal 1
      (-(ρs1 x₀ - 2) / 1 - vecSurfaceDiv (sphereUnitNormal x₀)
          (fun y ↦ ρs1 y • tangentialComp (vs1 y) (sphereUnitNormal y)) x₀ -
        meanCurvature sphereUnitNormal x₀ * ρs1 x₀ * dotProduct (vs1 x₀) (sphereUnitNormal x₀))
      0 1 3 (pL x₀) 1 1 1 1 1 2 2 ρs1 ps1 vs1 vL x₀ := by
    rw [isShikhmurzaevLiquidGasSummary_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hn1_x0]; simp [vs1, dotProduct, Fin.sum_univ_three]
    · ring
    · rw [hn1_x0]; simp [vs1, ρs1, x₀, dotProduct, Fin.sum_univ_three]; norm_num
    · rw [hn1_x0, hvL_symm, hκ]; simp [pL, ps1, x₀, dotProduct, Fin.sum_univ_three]; norm_num
    · rw [hn1_x0, hvL_symm, hgrad_ps1']
      ext i; fin_cases i <;> simp [tangentialComp_def, htp_vec, mulVec,
        dotProduct, Fin.sum_univ_three]
    · rw [hn1_x0, hgrad_ps1']
      ext i; fin_cases i <;> simp [vs1, vL, x₀, tangentialComp_def, htp_vec,
        mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · rw [barotropicSurfacePressure_def]; simp [ps1, ρs1, x₀]; norm_num
  have hls : IsShikhmurzaevLiquidSolidSummary planeNormal 15 (-1) 1 1 1 1 1 1 2 2
      ρs2 ps2 vs2 vL vS x₂ := by
    rw [isShikhmurzaevLiquidSolidSummary_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdiv2, meanCurvature_planeNormal_eq_zero, planeNormal_def]
      simp [vs2, ρs2, x₂, dotProduct, Fin.sum_univ_three]; norm_num
    · rw [planeNormal_def]; simp [vs2, ρs2, x₂, dotProduct, Fin.sum_univ_three]; norm_num
    · rw [planeNormal_def, hvL_symm, hgrad_ps2']
      ext i; fin_cases i <;> simp [vL, vS, x₂, tangentialComp_def, htp_vec,
        mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · rw [isSolidInterfaceNoFlux_iff, planeNormal_def]
      simp [vs2, vS, dotProduct, Fin.sum_univ_three]
    · rw [planeNormal_def, hgrad_ps2']
      ext i; fin_cases i <;> simp [vs2, vL, vS, x₂, tangentialComp_def, htp_vec,
        mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · rw [barotropicSurfacePressure_def]; simp [ps2, ρs2, x₂]; norm_num
  let ρs_cl : Fin 3 → ℝ := ![1, 1, 0]
  let ps_cl : Fin 3 → ℝ := ![-2, -1, -2]
  let ν_cl : Fin 3 → Fin 3 → ℝ := ![ ![1 / 2, Real.sqrt 3 / 2, 0], ![1, 0, 0], ![-1, 0, 0] ]
  let vτ_cl : Fin 3 → Fin 3 → ℝ := ![ ![1, Real.sqrt 3, 0], ![-5, 0, 0], 0 ]
  let vc : Fin 3 → ℝ := ![-2, 0, 0]
  have htj : IsShikhmurzaevTripleJunctionSummary ρs_cl ps_cl vτ_cl vc ν_cl (Real.pi / 3)
      1 1 2 2 := by
    rw [isShikhmurzaevTripleJunctionSummary_iff, isYoungsLaw_iff, isContactLineMissingCondition_iff,
      Real.cos_pi_div_three]
    refine ⟨?_, by simp [ps_cl]; norm_num, by simp [ρs_cl]⟩
    have hsq : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    simp [ρs_cl, vτ_cl, vc, ν_cl, dotProduct, Fin.sum_univ_three]; linarith [hsq]
  refine ⟨_, _, sphereUnitNormal, mongeGraphBdryConormal upperSphereHeight a b, planeNormal,
    x₀, x₀, x₂, 0, vS, vL, vs1, vs2, pL, ρs1, ps1, ρs2, ps2,
    1, -(ρs1 x₀ - 2) / 1 - vecSurfaceDiv (sphereUnitNormal x₀)
      (fun y ↦ ρs1 y • tangentialComp (vs1 y) (sphereUnitNormal y)) x₀ -
      meanCurvature sphereUnitNormal x₀ * ρs1 x₀ * dotProduct (vs1 x₀) (sphereUnitNormal x₀),
    0, 15, (-1),
    1, 1, 3, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2,
    ρs_cl, ps_cl, vτ_cl, ν_cl, vc, Real.pi / 3, 1, 1,
    isCompactOrientedC2Surface_upperSpherePatch hlt hdisk, hmem, by rw [hκ]; norm_num,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
    one_pos, one_pos, one_pos, one_pos, by positivity, by linarith [Real.pi_pos],
    by norm_num, fun h ↦ by simpa [vL, x₀] using congrFun h 0,
    fun h ↦ by simpa [vS] using congrFun h 0, fun h ↦ by simpa [vc] using congrFun h 0,
    by simp [pL]; norm_num, hbulk, hlg, hls, htj⟩

/-- **Joint Non-Vacuity Witness for the End-to-End Theorem**: instantiates every hypothesis of
`shikhmurzaev_isothermal_summary_of_constitutive` on the 3D ball–shell transmission domain
(`ΩL = closedBall 0 1`, `ΩS = closedBall 0 2 \ ball 0 1`, `TL = TS ≡ 1`), acute contact angle
`θ = π / 3`, and curved `Σ₁` spherical patch. -/
theorem exists_nonvacuous_constitutive_to_summary_domain :
    ∃ (ΩL ΩS Sigma2 WL WS : Set (EuclideanSpace ℝ (Fin 3)))
      (TL TS : EuclideanSpace ℝ (Fin 3) → ℝ) (T0 : ℝ),
      0 < T0 ∧ (∀ y ∈ ΩL, TL y = T0) ∧ (∀ y ∈ ΩS, TS y = T0) ∧
      TauCeti.PDE.IsCompactSmoothDomain ΩL ∧ TauCeti.PDE.IsCompactSmoothDomain ΩS ∧
      IsConnected (interior ΩL) ∧ IsConnected (interior ΩS) ∧
      MeasurableSet Sigma2 ∧ Sigma2.Nonempty ∧ Sigma2 ⊆ frontier ΩL ∧ Sigma2 ⊆ frontier ΩS ∧
      (∀ x ∈ Sigma2,
        TauCeti.PDE.boundaryOutwardUnitNormal ΩL x = -TauCeti.PDE.boundaryOutwardUnitNormal ΩS x) ∧
      IsOpen WL ∧ ΩL ⊆ WL ∧ IsOpen WS ∧ ΩS ⊆ WS ∧ ContDiffOn ℝ 2 TL WL ∧ ContDiffOn ℝ 2 TS WS ∧
      (∀ x ∈ WL, 0 < TL x) ∧ (∀ x ∈ WS, 0 < TS x) ∧
      IsNonlinearHeatHarmonicOn TL (interior ΩL) ∧ IsNonlinearHeatHarmonicOn TS (interior ΩS) ∧
      (∀ x ∈ Sigma2, TL x = TS x) ∧
      (∀ x ∈ Sigma2, ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ) ∧
      (∀ x ∈ frontier ΩL \ Sigma2,
        ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ = 0) ∧
      (∀ x ∈ frontier ΩS \ Sigma2,
        ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ = 0) ∧
      IsShikhmurzaevBulkSummary 1 (isothermalDynamicViscosity 2 T0) 0 (fun _ ↦ 0) (fun _ ↦ 1) 0 ∧
      IsShikhmurzaevTripleJunctionSummary ![1, 1, 0] ![-2, -1, -2]
        ![ ![1, Real.sqrt 3, 0], ![-5, 0, 0], 0 ] ![-2, 0, 0]
        ![ ![1 / 2, Real.sqrt 3 / 2, 0], ![1, 0, 0], ![-1, 0, 0] ] (Real.pi / 3) 1 1 2 2 := by
  obtain ⟨ΩL, ΩS, Sigma2, WL, WS, TL, TS, hΩL, hΩS, hconnL, hconnS, hSm, hSne, hSL, hSS, hn_opp,
    hWL, hΩL_W, hWS, hΩS_W, hTL_cd, hTS_cd, hTL_pos, hTS_pos, hLh, hSh, hTc, hfl, hLG, hGS,
    hTL1, hTS1⟩ := exists_spherical_isothermal_transmission_solution one_pos 1 1
  have hflux : ∀ x ∈ Sigma2,
      ⟪gradient TL x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ =
        ⟪gradient TS x, TauCeti.PDE.boundaryOutwardUnitNormal ΩS x⟫_ℝ := by
    intro x hx; simpa using hfl x hx
  have hbulk : IsShikhmurzaevBulkSummary 1 (isothermalDynamicViscosity 2 1) 0 (fun _ ↦ 0)
      (fun _ ↦ 1) 0 := by
    refine shikhmurzaevBulkSummary_of_constitutive one_ne_zero (differentiableAt_const 1)
      contDiffAt_const (Eventually.of_forall fun _ ↦ ambientDivVec_const 0 _) ?_
    have hSL_pt (y : Fin 3 → ℝ) :
        liquidNewtonianStress 1 2 1 (fun _ : Fin 3 → ℝ ↦ (0 : Fin 3 → ℝ)) y =
          -(1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [liquidNewtonianStress_def, symmGradVec_def, ambientJacobian_const]; simp [smul_zero]
    have hflux_c : (fun y ↦ bulkMomentumFlux 1 (0 : Fin 3 → ℝ)
        (liquidNewtonianStress 1 2 1 (fun _ ↦ 0) y)) =
        fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      funext fun y ↦ by rw [hSL_pt y, bulkMomentumFlux_def]; simp
    rw [bulkMomentumResidual_def, hflux_c]
    ext i; simp [ambientDivTensor_apply]
  have htj : IsShikhmurzaevTripleJunctionSummary ![1, 1, 0] ![-2, -1, -2]
      ![ ![1, Real.sqrt 3, 0], ![-5, 0, 0], 0 ] ![-2, 0, 0]
      ![ ![1 / 2, Real.sqrt 3 / 2, 0], ![1, 0, 0], ![-1, 0, 0] ] (Real.pi / 3) 1 1 2 2 := by
    rw [isShikhmurzaevTripleJunctionSummary_iff, isYoungsLaw_iff, isContactLineMissingCondition_iff,
      Real.cos_pi_div_three]
    refine ⟨?_, by norm_num, by norm_num⟩
    have hsq : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    simp [dotProduct, Fin.sum_univ_three]; linarith [hsq]
  exact ⟨ΩL, ΩS, Sigma2, WL, WS, TL, TS, 1, one_pos, hTL1, hTS1, hΩL, hΩS, hconnL, hconnS, hSm,
    hSne, hSL, hSS, hn_opp, hWL, hΩL_W, hWS, hΩS_W, hTL_cd, hTS_cd, hTL_pos, hTS_pos, hLh, hSh,
    hTc, hflux, hLG, hGS, hbulk, htj⟩

end JointNonVacuityWitness

end Papers.arxiv_2112_12406

end
