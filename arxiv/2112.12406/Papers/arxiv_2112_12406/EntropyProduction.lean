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

public import Papers.arxiv_2112_12406.EnergyLaws
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Three-Phase Entropy Balance, Gibbs Relations, and Bulk Entropy Production

Entropy fluxes, spatial distributional entropy pairings, strong bulk, gas-phase, interfacial, and
contact-line entropy balance residuals, Gibbs–Euler and potential derivative identities, bulk
liquid, rigid-solid, and zero-density gas entropy production derivations, and bulk/spherical-patch
non-vacuity and source-errata counterexamples for Shikhmurzaev's contact-line model
(`arXiv:2112.12406v4`, Section 2.3.1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_12406.bulkEntropyFlux`,
  `Papers.arxiv_2112_12406.surfaceEntropyFlux`,
  `Papers.arxiv_2112_12406.spatialEntropyPairing`,
  `Papers.arxiv_2112_12406.spatialEntropyFluxPairing`: entropy fluxes `J_q / T` and spatial
  distributional entropy pairings.
* `Papers.arxiv_2112_12406.bulkEntropyResidual`,
  `Papers.arxiv_2112_12406.gasEntropyProduction`,
  `Papers.arxiv_2112_12406.liquidInterfaceEntropyResidual`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyResidual`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyResidualSource`,
  `Papers.arxiv_2112_12406.contactLineEntropyResidual`: strong entropy balance residuals across
  bulk phases, interfaces, and the contact line, distinguishing the corrected `ρ^s_3 s^s_3` term on
  `Σ₃` from the source typo `ρ^s_1 s^s_3`.
* `Papers.arxiv_2112_12406.gibbsEulerEntropyDensity`,
  `Papers.arxiv_2112_12406.gibbsEulerIncomp`,
  `Papers.arxiv_2112_12406.bulk_gibbs_deriv_time`,
  `Papers.arxiv_2112_12406.surface_gibbs_normalTimeDeriv`: Gibbs–Euler relation and potential
  chain-rule derivatives.
* `Papers.arxiv_2112_12406.bulk_liquid_entropy_production_eq`,
  `Papers.arxiv_2112_12406.bulk_solid_entropy_production_eq`,
  `Papers.arxiv_2112_12406.bulk_gas_entropy_production_derived_eq`: bulk liquid, rigid-solid,
  and zero-density gas entropy production derivations, with source discrepancy for
  `(p^G / T) div v`.

## Source correspondence

* `Revision_new.tex`, Section 2.3.1 (lines 506–617).

## Formalization Notes

* Equation `(2.39)` (line 548) writes `κ_Σ ρ^s_1 s^s_3 v^s_{3,n}` on `Σ₃` instead
  of `κ_Σ ρ^s_3 s^s_3 v^s_{3,n}`.
* Equation `(2.49)` (line 617) writes an extra `(p^G / T) div_x v^G` term that
  does not follow from zero-density gas balances `(2.22)`, `(2.27)`, `(2.37)`, and `(2.41)`.
-/
public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

/-! ### 1. Entropy Fluxes, Distributional Pairings, and Strong Entropy Residuals -/

section FluxesAndResiduals

/-- Bulk entropy flux `J_s^ξ = T⁻¹ • J_q^ξ`. -/
def bulkEntropyFlux (Jq : Fin 3 → ℝ) (T : ℝ) : Fin 3 → ℝ := (T⁻¹) • Jq

theorem bulkEntropyFlux_def (Jq : Fin 3 → ℝ) (T : ℝ) : bulkEntropyFlux Jq T = (T⁻¹) • Jq := by
  rfl

@[simp, grind =] theorem bulkEntropyFlux_apply (Jq : Fin 3 → ℝ) (T : ℝ) (i : Fin 3) :
    bulkEntropyFlux Jq T i = T⁻¹ * Jq i := by rfl

/-- Interfacial entropy flux `J_{s,i}^s = T⁻¹ • J_{q,i}^s`. -/
def surfaceEntropyFlux (Jqs : Fin 3 → ℝ) (T : ℝ) : Fin 3 → ℝ := (T⁻¹) • Jqs

theorem surfaceEntropyFlux_def (Jqs : Fin 3 → ℝ) (T : ℝ) :
    surfaceEntropyFlux Jqs T = (T⁻¹) • Jqs := by rfl

@[simp, grind =] theorem surfaceEntropyFlux_apply (Jqs : Fin 3 → ℝ) (T : ℝ) (i : Fin 3) :
    surfaceEntropyFlux Jqs T i = T⁻¹ * Jqs i := by rfl

section SpatialEntropyPairings
variable (ΩL ΩS ΩG : Set (EuclideanSpace ℝ (Fin 3))) (S_face : Fin 3 → Set (Fin 3 → ℝ))
  (ρL ρS : ℝ) (sL sS : (Fin 3 → ℝ) → ℝ) (vL vS : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (JsL JsS JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρs ss : Fin 3 → (Fin 3 → ℝ) → ℝ)
  (vs Jss : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ)

/-- Spatial-slice distributional entropy pairing `⟨s̃, φ⟩` over `ΩL, ΩS` and `S_face`. -/
def spatialEntropyPairing : ℝ :=
  (∫ x in ΩL, ρL * sL (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
    (∫ x in ΩS, ρS * sS (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
    ∑ i : Fin 3, ∫ x in S_face i, ρs i x * ss i x * φ x ∂euclideanSurfaceMeasure

theorem spatialEntropyPairing_def :
    spatialEntropyPairing ΩL ΩS S_face ρL ρS sL sS ρs ss φ =
      (∫ x in ΩL, ρL * sL (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
        (∫ x in ΩS, ρS * sS (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
        ∑ i : Fin 3, ∫ x in S_face i, ρs i x * ss i x * φ x ∂euclideanSurfaceMeasure := by rfl

@[simp, grind =] theorem spatialEntropyPairing_apply :
    spatialEntropyPairing ΩL ΩS S_face ρL ρS sL sS ρs ss φ =
      (∫ x in ΩL, ρL * sL (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
        (∫ x in ΩS, ρS * sS (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
        ∑ i : Fin 3, ∫ x in S_face i, ρs i x * ss i x * φ x ∂euclideanSurfaceMeasure := by rfl

/-- Spatial-slice distributional entropy-flux pairing `⟨s̃ v + J_s, ∇_x φ⟩` over
`ΩL, ΩS, ΩG` and `S_face`. -/
def spatialEntropyFluxPairing : ℝ :=
  (∫ x in ΩL, dotProduct ((ρL * sL (ofEuclidean3 x)) • vL (ofEuclidean3 x) + JsL (ofEuclidean3 x))
      (ambientGrad φ (ofEuclidean3 x))) +
    (∫ x in ΩS, dotProduct ((ρS * sS (ofEuclidean3 x)) • vS (ofEuclidean3 x) + JsS (ofEuclidean3 x))
      (ambientGrad φ (ofEuclidean3 x))) +
    (∫ x in ΩG, dotProduct (JsG (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
    ∑ i : Fin 3, ∫ x in S_face i,
      dotProduct ((ρs i x * ss i x) • vs i x + Jss i x) (ambientGrad φ x)
      ∂euclideanSurfaceMeasure

theorem spatialEntropyFluxPairing_def :
    spatialEntropyFluxPairing ΩL ΩS ΩG S_face ρL ρS sL sS vL vS JsL JsS JsG ρs ss vs Jss φ =
      (∫ x in ΩL, dotProduct ((ρL * sL (ofEuclidean3 x)) • vL (ofEuclidean3 x) +
          JsL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩS, dotProduct ((ρS * sS (ofEuclidean3 x)) • vS (ofEuclidean3 x) +
          JsS (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩG, dotProduct (JsG (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        ∑ i : Fin 3, ∫ x in S_face i,
          dotProduct ((ρs i x * ss i x) • vs i x + Jss i x) (ambientGrad φ x)
          ∂euclideanSurfaceMeasure := by rfl

@[simp, grind =] theorem spatialEntropyFluxPairing_apply :
    spatialEntropyFluxPairing ΩL ΩS ΩG S_face ρL ρS sL sS vL vS JsL JsS JsG ρs ss vs Jss φ =
      (∫ x in ΩL, dotProduct ((ρL * sL (ofEuclidean3 x)) • vL (ofEuclidean3 x) +
          JsL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩS, dotProduct ((ρS * sS (ofEuclidean3 x)) • vS (ofEuclidean3 x) +
          JsS (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩG, dotProduct (JsG (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        ∑ i : Fin 3, ∫ x in S_face i,
          dotProduct ((ρs i x * ss i x) • vs i x + Jss i x) (ambientGrad φ x)
          ∂euclideanSurfaceMeasure := by rfl
end SpatialEntropyPairings

/-- Strong bulk entropy production LHS `ρ ∂_t s + div_x (ρ s v + J_s)`. -/
def bulkEntropyResidual (ρ dts : ℝ) (s : (Fin 3 → ℝ) → ℝ) (v Js : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : ℝ :=
  ρ * dts + ambientDivVec (fun y ↦ (ρ * s y) • v y + Js y) x

theorem bulkEntropyResidual_def (ρ dts : ℝ) (s : (Fin 3 → ℝ) → ℝ)
    (v Js : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    bulkEntropyResidual ρ dts s v Js x =
      ρ * dts + ambientDivVec (fun y ↦ (ρ * s y) • v y + Js y) x := by rfl

@[simp, grind =] theorem bulkEntropyResidual_apply (ρ dts : ℝ) (s : (Fin 3 → ℝ) → ℝ)
    (v Js : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    bulkEntropyResidual ρ dts s v Js x =
      ρ * dts + ambientDivVec (fun y ↦ (ρ * s y) • v y + Js y) x := by rfl

/-- Zero-density gas-phase entropy production `div_x J_s^G`. -/
def gasEntropyProduction (JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ambientDivVec JsG x

theorem gasEntropyProduction_def (JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    gasEntropyProduction JsG x = ambientDivVec JsG x := by rfl

@[simp, grind =] theorem gasEntropyProduction_apply (JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : gasEntropyProduction JsG x = ambientDivVec JsG x := by rfl

section InterfaceEntropyDefs
variable (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigmaS : ℝ)
  (ρs1 ρs ss : (Fin 3 → ℝ) → ℝ) (vτ Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (vsn ρL sL vLn : ℝ) (JsL Jsξ JsG JsS : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Strong interfacial entropy production LHS on liquid-adjacent interfaces `Σ₁, Σ₂`. -/
def liquidInterfaceEntropyResidual : ℝ :=
  dtSigmaS + TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
    TangentialCalculus.meanCurvature nField x * ρs x * ss x * vsn + ρL * sL * (vLn - vsn) +
    dotProduct (JsL - Jsξ) (nField x)

theorem liquidInterfaceEntropyResidual_def :
    liquidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn ρL sL vLn JsL Jsξ x =
      dtSigmaS +
        TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
        TangentialCalculus.meanCurvature nField x * ρs x * ss x * vsn + ρL * sL * (vLn - vsn) +
        dotProduct (JsL - Jsξ) (nField x) := by rfl

@[simp, grind =] theorem liquidInterfaceEntropyResidual_apply :
    liquidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn ρL sL vLn JsL Jsξ x =
      dtSigmaS +
        TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
        TangentialCalculus.meanCurvature nField x * ρs x * ss x * vsn + ρL * sL * (vLn - vsn) +
        dotProduct (JsL - Jsξ) (nField x) := by rfl

/-- Corrected strong interfacial entropy production LHS on the gas–solid interface `Σ₃`
(using `κ_Σ ρ^s_3 s^s_3 v^s_{3,n}`). -/
def gasSolidInterfaceEntropyResidual : ℝ :=
  dtSigmaS + TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
    TangentialCalculus.meanCurvature nField x * ρs x * ss x * vsn +
    dotProduct (JsG - JsS) (nField x)

theorem gasSolidInterfaceEntropyResidual_def :
    gasSolidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn JsG JsS x =
      dtSigmaS +
        TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
        TangentialCalculus.meanCurvature nField x * ρs x * ss x * vsn +
        dotProduct (JsG - JsS) (nField x) := by rfl

@[simp, grind =] theorem gasSolidInterfaceEntropyResidual_apply :
    gasSolidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn JsG JsS x =
      dtSigmaS +
        TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
        TangentialCalculus.meanCurvature nField x * ρs x * ss x * vsn +
        dotProduct (JsG - JsS) (nField x) := by rfl

/-- `gasSolidInterfaceEntropyResidual` equals `liquidInterfaceEntropyResidual` at `ρL = 0`. -/
theorem gasSolidInterfaceEntropyResidual_eq_liquidInterfaceEntropyResidual_zero (sL vLn : ℝ) :
    gasSolidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn JsG JsS x =
      liquidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn 0 sL vLn JsG JsS x := by
  rw [gasSolidInterfaceEntropyResidual_def, liquidInterfaceEntropyResidual_def]
  simp only [zero_mul, add_zero]

/-- Exact source text of `(2.39)` (line 548) containing the typo
`κ_Σ ρ^s_1 s^s_3 v^s_{3,n}` in place of `κ_Σ ρ^s_3 s^s_3 v^s_{3,n}`. -/
def gasSolidInterfaceEntropyResidualSource : ℝ :=
  dtSigmaS + TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
    TangentialCalculus.meanCurvature nField x * ρs1 x * ss x * vsn +
    dotProduct (JsG - JsS) (nField x)

theorem gasSolidInterfaceEntropyResidualSource_def :
    gasSolidInterfaceEntropyResidualSource nField dtSigmaS ρs1 ρs ss vτ Jss vsn JsG JsS x =
      dtSigmaS +
        TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
        TangentialCalculus.meanCurvature nField x * ρs1 x * ss x * vsn +
        dotProduct (JsG - JsS) (nField x) := by rfl

@[simp, grind =] theorem gasSolidInterfaceEntropyResidualSource_apply :
    gasSolidInterfaceEntropyResidualSource nField dtSigmaS ρs1 ρs ss vτ Jss vsn JsG JsS x =
      dtSigmaS +
        TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * ss y) • vτ y + Jss y) x +
        TangentialCalculus.meanCurvature nField x * ρs1 x * ss x * vsn +
        dotProduct (JsG - JsS) (nField x) := by rfl

/-- Exact discrepancy between the source `(2.39)` typo and the corrected `Σ₃` entropy residual. -/
theorem gasSolidInterfaceEntropyResidualSource_sub_corrected :
    gasSolidInterfaceEntropyResidualSource nField dtSigmaS ρs1 ρs ss vτ Jss vsn JsG JsS x -
        gasSolidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn JsG JsS x =
      TangentialCalculus.meanCurvature nField x * (ρs1 x - ρs x) * ss x * vsn := by
  rw [gasSolidInterfaceEntropyResidualSource_def, gasSolidInterfaceEntropyResidual_def]; ring

/-- Whenever `κ ≠ 0`, `ρs3 = 0`, `ρs1 ≠ 0`, `ss3 ≠ 0`, and `vs3n ≠ 0`, the source `(2.39)`
formula differs from the corrected `Σ₃` entropy residual. -/
theorem gasSolidInterfaceEntropyResidualSource_ne_corrected
    (hκ : TangentialCalculus.meanCurvature nField x ≠ 0) (hρ3 : ρs x = 0) (hρ1 : ρs1 x ≠ 0)
    (hss : ss x ≠ 0) (hv : vsn ≠ 0) :
    gasSolidInterfaceEntropyResidualSource nField dtSigmaS ρs1 ρs ss vτ Jss vsn JsG JsS x ≠
      gasSolidInterfaceEntropyResidual nField dtSigmaS ρs ss vτ Jss vsn JsG JsS x := by
  intro heq
  have hsub := gasSolidInterfaceEntropyResidualSource_sub_corrected nField dtSigmaS ρs1 ρs ss vτ
    Jss vsn JsG JsS x
  rw [heq, sub_self, hρ3, sub_zero] at hsub
  have hmul : TangentialCalculus.meanCurvature nField x * ρs1 x * ss x * vsn = 0 := hsub.symm
  simp only [mul_eq_zero] at hmul
  rcases hmul with ((h1 | h2) | h3) | h4
  · exact hκ h1
  · exact hρ1 h2
  · exact hss h3
  · exact hv h4
end InterfaceEntropyDefs

/-- Strong contact-line entropy balance residual
`∑_{i=1}^3 (ρ^s_i s^s_i (v^s_{i,τ} - v^c) + J^s_{s,i}) ⬝ᵥ ν_i`. -/
def contactLineEntropyResidual (ρs ss : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
    (Jss ν : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, dotProduct ((ρs i * ss i) • (vτ i - vc) + Jss i) (ν i)

theorem contactLineEntropyResidual_def (ρs ss : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (Jss ν : Fin 3 → Fin 3 → ℝ) :
    contactLineEntropyResidual ρs ss vτ vc Jss ν =
      ∑ i : Fin 3, dotProduct ((ρs i * ss i) • (vτ i - vc) + Jss i) (ν i) := by rfl

@[simp, grind =] theorem contactLineEntropyResidual_apply (ρs ss : Fin 3 → ℝ)
    (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ) (Jss ν : Fin 3 → Fin 3 → ℝ) :
    contactLineEntropyResidual ρs ss vτ vc Jss ν =
      ∑ i : Fin 3, dotProduct ((ρs i * ss i) • (vτ i - vc) + Jss i) (ν i) := by rfl

end FluxesAndResiduals

/-! ### 2. Gibbs–Euler Relations and Potential Derivatives (`(2.42)`–`(2.46)`) -/

section GibbsRelations

/-- General Gibbs–Euler entropy density `ρ s = T⁻¹ (ρ u - ρ μ + p)`. -/
def gibbsEulerEntropyDensity (u ρ μ p T : ℝ) : ℝ := T⁻¹ * (ρ * u - ρ * μ + p)

theorem gibbsEulerEntropyDensity_def (u ρ μ p T : ℝ) :
    gibbsEulerEntropyDensity u ρ μ p T = T⁻¹ * (ρ * u - ρ * μ + p) := by rfl

@[simp, grind =] theorem gibbsEulerEntropyDensity_apply (u ρ μ p T : ℝ) :
    gibbsEulerEntropyDensity u ρ μ p T = T⁻¹ * (ρ * u - ρ * μ + p) := by rfl

/-- Specific Gibbs–Euler entropy `s = T⁻¹ (u - μ + p / ρ)` for constant nonzero bulk density
(`(2.44)`). -/
def gibbsEulerIncomp (u μ p ρ T : ℝ) : ℝ := T⁻¹ * (u - μ + p / ρ)

theorem gibbsEulerIncomp_def (u μ p ρ T : ℝ) :
    gibbsEulerIncomp u μ p ρ T = T⁻¹ * (u - μ + p / ρ) := by rfl

@[simp, grind =] theorem gibbsEulerIncomp_apply (u μ p ρ T : ℝ) :
    gibbsEulerIncomp u μ p ρ T = T⁻¹ * (u - μ + p / ρ) := by rfl

/-- Multiplying `gibbsEulerIncomp` by nonzero `ρ` recovers `gibbsEulerEntropyDensity`. -/
theorem mul_gibbsEulerIncomp {u μ p ρ T : ℝ} (hρ : ρ ≠ 0) :
    ρ * gibbsEulerIncomp u μ p ρ T = gibbsEulerEntropyDensity u ρ μ p T := by
  rw [gibbsEulerIncomp_def, gibbsEulerEntropyDensity_def]; field_simp [hρ]

/-- Equivalence `gibbsEulerIncomp u μ p ρ T = gibbsEulerEntropyDensity u ρ μ p T / ρ`
for `ρ ≠ 0`. -/
theorem gibbsEulerIncomp_eq_div {u μ p ρ T : ℝ} (hρ : ρ ≠ 0) :
    gibbsEulerIncomp u μ p ρ T = gibbsEulerEntropyDensity u ρ μ p T / ρ := by
  rw [← mul_gibbsEulerIncomp hρ]; field_simp [hρ]

/-- Bulk time derivative from the Gibbs potential `ρ s = h(ρ u)` with `h'(ρ u) = T⁻¹`. -/
theorem bulk_gibbs_deriv_time {ρ t₀ T0 : ℝ} {ut st : ℝ → ℝ} {h : ℝ → ℝ}
    (hut : DifferentiableAt ℝ ut t₀) (hst : DifferentiableAt ℝ st t₀)
    (hh : DifferentiableAt ℝ h (ρ * ut t₀)) (hhd : deriv h (ρ * ut t₀) = T0⁻¹)
    (hpot : ∀ᶠ t in 𝓝 t₀, ρ * st t = h (ρ * ut t)) :
    ρ * deriv st t₀ = T0⁻¹ * (ρ * deriv ut t₀) := by
  have hcomp : HasDerivAt (fun t ↦ h (ρ * ut t)) (T0⁻¹ * (ρ * deriv ut t₀)) t₀ := by
    rw [← hhd]
    exact hh.hasDerivAt.comp t₀ ((hasDerivAt_const t₀ ρ).mul hut.hasDerivAt |>.congr_deriv
      (by simp))
  have hlhs : HasDerivAt (fun t ↦ ρ * st t) (ρ * deriv st t₀) t₀ :=
    ((hasDerivAt_const t₀ ρ).mul hst.hasDerivAt).congr_deriv (by simp)
  exact hlhs.deriv.symm.trans (hcomp.congr_of_eventuallyEq hpot).deriv

/-- Specific-entropy bulk Gibbs differential `(2.42)`: `∂_t s = T⁻¹ ∂_t u` when `ρ ≠ 0`. -/
theorem bulk_gibbs_specific_deriv_time {ρ t₀ T0 : ℝ} {ut st : ℝ → ℝ} {h : ℝ → ℝ}
    (hρ : ρ ≠ 0) (hut : DifferentiableAt ℝ ut t₀) (hst : DifferentiableAt ℝ st t₀)
    (hh : DifferentiableAt ℝ h (ρ * ut t₀)) (hhd : deriv h (ρ * ut t₀) = T0⁻¹)
    (hpot : ∀ᶠ t in 𝓝 t₀, ρ * st t = h (ρ * ut t)) :
    deriv st t₀ = T0⁻¹ * deriv ut t₀ := by
  have h1 := bulk_gibbs_deriv_time hut hst hh hhd hpot
  exact mul_left_cancel₀ hρ (by linarith)

/-- Bulk spatial gradient from the Gibbs potential `ρ s = h(ρ u)` with `h'(ρ u(x)) = T(x)⁻¹`. -/
theorem bulk_gibbs_ambientGrad {ρ : ℝ} {u s : (Fin 3 → ℝ) → ℝ} {h : ℝ → ℝ} {x : Fin 3 → ℝ}
    {T0 : ℝ} (hu : DifferentiableAt ℝ u x) (hh : DifferentiableAt ℝ h (ρ * u x))
    (hhd : deriv h (ρ * u x) = T0⁻¹) (hpot : ∀ᶠ y in 𝓝 x, ρ * s y = h (ρ * u y)) :
    ambientGrad (fun y ↦ ρ * s y) x = T0⁻¹ • ambientGrad (fun y ↦ ρ * u y) x := by
  have hru : DifferentiableAt ℝ (fun y ↦ ρ * u y) x := (differentiableAt_const ρ).fun_mul hu
  have hcomp : HasFDerivAt (fun y ↦ h (ρ * u y)) (T0⁻¹ • fderiv ℝ (fun y ↦ ρ * u y) x) x := by
    rw [← hhd]
    exact hh.hasDerivAt.comp_hasFDerivAt x hru.hasFDerivAt
  rw [ambientGrad_eq_of_eventuallyEq hpot]
  ext i; simp [ambientGrad_apply, hcomp.fderiv]

/-- Surface normal time derivative `(2.43)` from the 2-argument Gibbs potential
`ρ^s s^s = h^s(ρ^s u^s, ρ^s)`. -/
theorem surface_gibbs_normalTimeDeriv {σ : ℝ → (Fin 3 → ℝ)} {ρs us ss : (Fin 3 → ℝ) → ℝ → ℝ}
    {hs : ℝ × ℝ → ℝ} {t₀ T0 μ0 : ℝ}
    (hρs : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hus : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hhs : DifferentiableAt ℝ hs (ρs (σ t₀) t₀ * us (σ t₀) t₀, ρs (σ t₀) t₀))
    (hdu : fderiv ℝ hs (ρs (σ t₀) t₀ * us (σ t₀) t₀, ρs (σ t₀) t₀) (1, 0) = T0⁻¹)
    (hdρ : fderiv ℝ hs (ρs (σ t₀) t₀ * us (σ t₀) t₀, ρs (σ t₀) t₀) (0, 1) = -(μ0 / T0))
    (hpot : ∀ᶠ t in 𝓝 t₀,
      ρs (σ t) t * ss (σ t) t = hs (ρs (σ t) t * us (σ t) t, ρs (σ t) t)) :
    deriv (fun t ↦ ρs (σ t) t * ss (σ t) t) t₀ =
      T0⁻¹ * deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀ -
        (μ0 / T0) * deriv (fun t ↦ ρs (σ t) t) t₀ := by
  let U := fun t ↦ ρs (σ t) t * us (σ t) t
  let R := fun t ↦ ρs (σ t) t
  have hU : DifferentiableAt ℝ U t₀ := hρs.fun_mul hus
  have hcomp : HasDerivAt (fun t ↦ hs (U t, R t))
      (fderiv ℝ hs (U t₀, R t₀) (deriv U t₀, deriv R t₀)) t₀ :=
    hhs.hasFDerivAt.comp_hasDerivAt t₀ (hU.hasDerivAt.prodMk hρs.hasDerivAt)
  have hsplit : (deriv U t₀, deriv R t₀) =
      deriv U t₀ • ((1 : ℝ), (0 : ℝ)) + deriv R t₀ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ hs (U t₀, R t₀) (deriv U t₀, deriv R t₀) =
      T0⁻¹ * deriv U t₀ - (μ0 / T0) * deriv R t₀ := by
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hdu, hdρ]; ring
  exact (Filter.EventuallyEq.deriv_eq hpot).trans (hval ▸ hcomp).deriv

/-- Surface tangential gradient `(2.43)` from the 2-argument Gibbs potential
`ρ^s s^s = h^s(ρ^s u^s, ρ^s)`. -/
theorem surface_gibbs_scalarTangentialGrad (n : Fin 3 → ℝ) {ρs us ss : (Fin 3 → ℝ) → ℝ}
    {hs : ℝ × ℝ → ℝ} {x : Fin 3 → ℝ} {T0 μ0 : ℝ}
    (hρs : DifferentiableAt ℝ ρs x) (hus : DifferentiableAt ℝ us x)
    (hhs : DifferentiableAt ℝ hs (ρs x * us x, ρs x))
    (hdu : fderiv ℝ hs (ρs x * us x, ρs x) (1, 0) = T0⁻¹)
    (hdρ : fderiv ℝ hs (ρs x * us x, ρs x) (0, 1) = -(μ0 / T0))
    (hpot : ∀ᶠ y in 𝓝 x, ρs y * ss y = hs (ρs y * us y, ρs y)) :
    TangentialCalculus.scalarTangentialGrad n (fun y ↦ ρs y * ss y) x =
      T0⁻¹ • TangentialCalculus.scalarTangentialGrad n (fun y ↦ ρs y * us y) x -
        (μ0 / T0) • TangentialCalculus.scalarTangentialGrad n ρs x := by
  let U := fun y ↦ ρs y * us y
  have hU : DifferentiableAt ℝ U x := hρs.fun_mul hus
  have hpair : HasFDerivAt (fun y ↦ (U y, ρs y))
      ((fderiv ℝ U x).prod (fderiv ℝ ρs x)) x :=
    hU.hasFDerivAt.prodMk hρs.hasFDerivAt
  have hcomp := hhs.hasFDerivAt.comp x hpair
  have hgrad : ambientGrad (fun y ↦ ρs y * ss y) x =
      T0⁻¹ • ambientGrad U x - (μ0 / T0) • ambientGrad ρs x := by
    rw [ambientGrad_eq_of_eventuallyEq hpot]
    ext i
    rw [ambientGrad_apply]
    change (fderiv ℝ (hs ∘ fun y ↦ (U y, ρs y)) x) (Pi.single i 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    have hsplit : (fderiv ℝ U x (Pi.single i 1), fderiv ℝ ρs x (Pi.single i 1)) =
        fderiv ℝ U x (Pi.single i 1) • ((1 : ℝ), (0 : ℝ)) +
          fderiv ℝ ρs x (Pi.single i 1) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hdu, hdρ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ambientGrad_apply]; ring
  rw [TangentialCalculus.scalarTangentialGrad_def, hgrad, mulVec_sub, mulVec_smul, mulVec_smul]
  rfl

end GibbsRelations

/-! ### 3. Bulk Entropy Production Derivations (`(2.47)`–`(2.49)`) -/

section BulkEntropyProduction

/-- Bulk liquid entropy production expression
`J_q ⬝ᵥ ∇_x(T⁻¹) + ⟪S̃, T⁻¹ • Dv⟫_ℝ`. -/
def bulkEntropyProductionExpr (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (Jq x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
    ⟪bulkTracelessStress S, (T x)⁻¹ • symmGradVec v x⟫_ℝ

theorem bulkEntropyProductionExpr_def (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    bulkEntropyProductionExpr Jq S v T x =
      dotProduct (Jq x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪bulkTracelessStress S, (T x)⁻¹ • symmGradVec v x⟫_ℝ := by rfl

@[simp, grind =] theorem bulkEntropyProductionExpr_apply (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    bulkEntropyProductionExpr Jq S v T x =
      dotProduct (Jq x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪bulkTracelessStress S, (T x)⁻¹ • symmGradVec v x⟫_ℝ := by rfl

/-- Rigid-solid bulk entropy production expression `J_q^S ⬝ᵥ ∇_x(T⁻¹)`. -/
def solidEntropyProductionExpr (JqS : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (JqS x) (ambientGrad (fun y ↦ (T y)⁻¹) x)

theorem solidEntropyProductionExpr_def (JqS : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    solidEntropyProductionExpr JqS T x =
      dotProduct (JqS x) (ambientGrad (fun y ↦ (T y)⁻¹) x) := by rfl

@[simp, grind =] theorem solidEntropyProductionExpr_apply (JqS : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    solidEntropyProductionExpr JqS T x =
      dotProduct (JqS x) (ambientGrad (fun y ↦ (T y)⁻¹) x) := by rfl

/-- True zero-density gas entropy production derived from `IsGasMomentumBalance`,
`IsGasEnergyBalance`, and `J_s^G = T⁻¹ • J_q^G`:
`J_q^G ⬝ᵥ ∇_x(T⁻¹) + ⟪S̃^G, T⁻¹ • Dv^G⟫_ℝ - P^G * T⁻¹ * div_x v^G`. -/
def gasEntropyProductionDerived (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
    ⟪bulkTracelessStress SG, (T x)⁻¹ • symmGradVec vG x⟫_ℝ -
    bulkMechPressure SG * (T x)⁻¹ * ambientDivVec vG x

theorem gasEntropyProductionDerived_def (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    gasEntropyProductionDerived JqG SG vG T x =
      dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪bulkTracelessStress SG, (T x)⁻¹ • symmGradVec vG x⟫_ℝ -
        bulkMechPressure SG * (T x)⁻¹ * ambientDivVec vG x := by rfl

@[simp, grind =] theorem gasEntropyProductionDerived_apply (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    gasEntropyProductionDerived JqG SG vG T x =
      dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪bulkTracelessStress SG, (T x)⁻¹ • symmGradVec vG x⟫_ℝ -
        bulkMechPressure SG * (T x)⁻¹ * ambientDivVec vG x := by rfl

/-- Exact source text of `(2.49)` (line 617), adding `(p^G - P^G) T⁻¹ div_x v^G`.
-/
def gasEntropyProductionSource (pG : ℝ) (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
    ⟪bulkTracelessStress SG, (T x)⁻¹ • symmGradVec vG x⟫_ℝ +
    (pG - bulkMechPressure SG) * (T x)⁻¹ * ambientDivVec vG x

theorem gasEntropyProductionSource_def (pG : ℝ) (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    gasEntropyProductionSource pG JqG SG vG T x =
      dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪bulkTracelessStress SG, (T x)⁻¹ • symmGradVec vG x⟫_ℝ +
        (pG - bulkMechPressure SG) * (T x)⁻¹ * ambientDivVec vG x := by rfl

@[simp, grind =] theorem gasEntropyProductionSource_apply (pG : ℝ)
    (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SG : Matrix (Fin 3) (Fin 3) ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    gasEntropyProductionSource pG JqG SG vG T x =
      dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪bulkTracelessStress SG, (T x)⁻¹ • symmGradVec vG x⟫_ℝ +
        (pG - bulkMechPressure SG) * (T x)⁻¹ * ambientDivVec vG x := by rfl

private lemma frobenius_smul_right_ep (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm]; simp

/-- Exact pointwise subtraction of `T⁻¹ * bulkInternalEnergyGenResidual` from `bulkEntropyResidual`
using the bulk Gibbs potential `h`. -/
theorem bulkEntropyResidual_sub_invTemp_mul_internalEnergy {ρ t₀ : ℝ}
    {st ut : (Fin 3 → ℝ) → ℝ → ℝ} {v Jq Js : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {T : (Fin 3 → ℝ) → ℝ}
    {h : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hut_t : DifferentiableAt ℝ (ut x) t₀) (hst_t : DifferentiableAt ℝ (st x) t₀)
    (hut_x : DifferentiableAt ℝ (fun y ↦ ut y t₀) x)
    (hst_x : DifferentiableAt ℝ (fun y ↦ st y t₀) x)
    (hv : DifferentiableAt ℝ v x) (hJq : DifferentiableAt ℝ Jq x)
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hh : DifferentiableAt ℝ h (ρ * ut x t₀)) (hhd : deriv h (ρ * ut x t₀) = (T x)⁻¹)
    (hpot_t : ∀ᶠ t in 𝓝 t₀, ρ * st x t = h (ρ * ut x t))
    (hpot_x : ∀ᶠ y in 𝓝 x, ρ * st y t₀ = h (ρ * ut y t₀))
    (hJs : ∀ᶠ y in 𝓝 x, Js y = bulkEntropyFlux (Jq y) (T y)) (hS_symm : (S x)ᵀ = S x) :
    bulkEntropyResidual ρ (deriv (st x) t₀) (fun y ↦ st y t₀) v Js x -
        (T x)⁻¹ * bulkInternalEnergyGenResidual ρ (deriv (ut x) t₀) (fun y ↦ ut y t₀) v Jq S x =
      bulkEntropyProductionExpr Jq (S x) v T x +
        (ρ * st x t₀ - (T x)⁻¹ * (ρ * ut x t₀) - (T x)⁻¹ * bulkMechPressure (S x)) *
          ambientDivVec v x := by
  have hTinv : DifferentiableAt ℝ (fun y ↦ (T y)⁻¹) x := hT.inv hT0
  have hρs_x : DifferentiableAt ℝ (fun y ↦ ρ * st y t₀) x :=
    (differentiableAt_const ρ).fun_mul hst_x
  have hρu_x : DifferentiableAt ℝ (fun y ↦ ρ * ut y t₀) x :=
    (differentiableAt_const ρ).fun_mul hut_x
  have hJs_eq : Js =ᶠ[𝓝 x] fun y ↦ (T y)⁻¹ • Jq y :=
    hJs.mono fun y hy ↦ by rw [hy, bulkEntropyFlux_def]
  have hJs_diff : DifferentiableAt ℝ Js x := (hTinv.fun_smul hJq).congr_of_eventuallyEq hJs_eq
  have hJs_div : ambientDivVec Js x =
      (T x)⁻¹ * ambientDivVec Jq x + dotProduct (Jq x) (ambientGrad (fun y ↦ (T y)⁻¹) x) := by
    have hdiv_eq : ambientDivVec Js x = ambientDivVec (fun y ↦ (T y)⁻¹ • Jq y) x := by
      rw [ambientDivVec_apply, ambientDivVec_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Filter.EventuallyEq.fderiv_eq (hJs_eq.mono fun y hy ↦ congrFun hy i)]
    rw [hdiv_eq, ambientDivVec_smul hTinv hJq]
  have hst_div : ambientDivVec (fun y ↦ (ρ * st y t₀) • v y + Js y) x =
      ambientDivVec (fun y ↦ (ρ * st y t₀) • v y) x + ambientDivVec Js x :=
    ambientDivVec_add (hρs_x.fun_smul hv) hJs_diff
  have hut_div : ambientDivVec (fun y ↦ (ρ * ut y t₀) • v y + Jq y) x =
      ambientDivVec (fun y ↦ (ρ * ut y t₀) • v y) x + ambientDivVec Jq x :=
    ambientDivVec_add (hρu_x.fun_smul hv) hJq
  have hdt := bulk_gibbs_deriv_time hut_t hst_t hh hhd hpot_t
  have hgrad := bulk_gibbs_ambientGrad hut_x hh hhd hpot_x
  have hpow := frobenius_inner_ambientJacobian_eq_traceless hS_symm v x
  rw [bulkEntropyResidual_def, bulkInternalEnergyGenResidual_def, bulkEntropyProductionExpr_def,
    hst_div, hut_div, ambientDivVec_smul hρs_x hv, ambientDivVec_smul hρu_x hv, hJs_div, hdt,
    hgrad, dotProduct_smul, smul_eq_mul, hpow, frobenius_smul_right_ep]
  ring

/-- **Bulk Liquid Entropy Production**: for incompressible liquid velocity
(`div_x v^L = 0`) and symmetric stress `S^L` satisfying `bulkInternalEnergyGenResidual = 0` and
the bulk Gibbs potential `ρ^L s^L = h^L(ρ^L u^L)`,
`bulkEntropyResidual = J_q^L ⬝ᵥ ∇_x(T⁻¹) + ⟪S̃^L, T⁻¹ • Dv^L⟫_ℝ`. -/
theorem bulk_liquid_entropy_production_eq {ρL t₀ : ℝ}
    {sL uL : (Fin 3 → ℝ) → ℝ → ℝ} {vL JqL JsL : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SL : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {T : (Fin 3 → ℝ) → ℝ}
    {hL : ℝ → ℝ} {x : Fin 3 → ℝ}
    (huL_t : DifferentiableAt ℝ (uL x) t₀) (hsL_t : DifferentiableAt ℝ (sL x) t₀)
    (huL_x : DifferentiableAt ℝ (fun y ↦ uL y t₀) x)
    (hsL_x : DifferentiableAt ℝ (fun y ↦ sL y t₀) x)
    (hvL : DifferentiableAt ℝ vL x) (hJqL : DifferentiableAt ℝ JqL x)
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hhL : DifferentiableAt ℝ hL (ρL * uL x t₀)) (hhLd : deriv hL (ρL * uL x t₀) = (T x)⁻¹)
    (hpot_t : ∀ᶠ t in 𝓝 t₀, ρL * sL x t = hL (ρL * uL x t))
    (hpot_x : ∀ᶠ y in 𝓝 x, ρL * sL y t₀ = hL (ρL * uL y t₀))
    (hJsL : ∀ᶠ y in 𝓝 x, JsL y = bulkEntropyFlux (JqL y) (T y))
    (hSL_symm : (SL x)ᵀ = SL x) (hdiv : ambientDivVec vL x = 0)
    (hen : bulkInternalEnergyGenResidual ρL (deriv (uL x) t₀) (fun y ↦ uL y t₀) vL JqL SL x = 0) :
    bulkEntropyResidual ρL (deriv (sL x) t₀) (fun y ↦ sL y t₀) vL JsL x =
      bulkEntropyProductionExpr JqL (SL x) vL T x := by
  have hsub := bulkEntropyResidual_sub_invTemp_mul_internalEnergy huL_t hsL_t huL_x hsL_x hvL hJqL
    hT hT0 hhL hhLd hpot_t hpot_x hJsL hSL_symm
  rw [hen, mul_zero, sub_zero, hdiv, mul_zero, add_zero] at hsub
  exact hsub

/-- **Bulk Rigid-Solid Entropy Production**: along rigid-body motion
`v^S(y) = U(t₀) + ω(t₀) × y`, both `div_x v^S = 0` and `Dv^S = 0`, so
`bulkEntropyResidual = J_q^S ⬝ᵥ ∇_x(T⁻¹)`. -/
theorem bulk_solid_entropy_production_eq {ρS t₀ : ℝ} {U ω : ℝ → (Fin 3 → ℝ)}
    {sS uS : (Fin 3 → ℝ) → ℝ → ℝ} {JqS JsS : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SS : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {T : (Fin 3 → ℝ) → ℝ}
    {hS : ℝ → ℝ} {x : Fin 3 → ℝ}
    (huS_t : DifferentiableAt ℝ (uS x) t₀) (hsS_t : DifferentiableAt ℝ (sS x) t₀)
    (huS_x : DifferentiableAt ℝ (fun y ↦ uS y t₀) x)
    (hsS_x : DifferentiableAt ℝ (fun y ↦ sS y t₀) x)
    (hJqS : DifferentiableAt ℝ JqS x) (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hhS : DifferentiableAt ℝ hS (ρS * uS x t₀)) (hhSd : deriv hS (ρS * uS x t₀) = (T x)⁻¹)
    (hpot_t : ∀ᶠ t in 𝓝 t₀, ρS * sS x t = hS (ρS * uS x t))
    (hpot_x : ∀ᶠ y in 𝓝 x, ρS * sS y t₀ = hS (ρS * uS y t₀))
    (hJsS : ∀ᶠ y in 𝓝 x, JsS y = bulkEntropyFlux (JqS y) (T y))
    (hSS_symm : (SS x)ᵀ = SS x)
    (hen : bulkInternalEnergyGenResidual ρS (deriv (uS x) t₀) (fun y ↦ uS y t₀)
      (fun y ↦ rigidVelocity U ω y t₀) JqS SS x = 0) :
    bulkEntropyResidual ρS (deriv (sS x) t₀) (fun y ↦ sS y t₀)
        (fun y ↦ rigidVelocity U ω y t₀) JsS x =
      solidEntropyProductionExpr JqS T x := by
  have hvS : DifferentiableAt ℝ (fun y ↦ rigidVelocity U ω y t₀) x :=
    (contDiff_rigidVelocity U ω t₀ (n := 1)).differentiable one_ne_zero x
  have hliq := bulk_liquid_entropy_production_eq huS_t hsS_t huS_x hsS_x hvS hJqS hT hT0 hhS hhSd
    hpot_t hpot_x hJsS hSS_symm (ambientDivVec_rigidVelocity_eq_zero U ω x t₀) hen
  rw [hliq, bulkEntropyProductionExpr_def, symmGradVec_rigidVelocity_eq_zero, smul_zero,
    inner_zero_right, add_zero, solidEntropyProductionExpr_def]

/-- **Derived Zero-Density Gas Entropy Production**: from `IsGasMomentumBalance`,
`IsGasEnergyBalance`, symmetric `S^G`, and `J_s^G = T⁻¹ • J_q^G`,
`div_x J_s^G = J_q^G ⬝ᵥ ∇_x(T⁻¹) + ⟪S̃^G, T⁻¹ • Dv^G⟫_ℝ - P^G * T⁻¹ * div_x v^G`
(without the `(p^G / T) * div_x v^G` term printed in `(2.49)`). -/
theorem bulk_gas_entropy_production_derived_eq {vG JqG JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {T : (Fin 3 → ℝ) → ℝ}
    {ΩG : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : x ∈ ΩG)
    (hmom : IsGasMomentumBalance SG ΩG) (hen : IsGasEnergyBalance vG JqG SG ΩG)
    (hSG_symm : ∀ y, (SG y)ᵀ = SG y) (hvG : DifferentiableAt ℝ vG x)
    (hSG : DifferentiableAt ℝ SG x) (hJqG : DifferentiableAt ℝ JqG x)
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hJsG : ∀ᶠ y in 𝓝 x, JsG y = bulkEntropyFlux (JqG y) (T y)) :
    gasEntropyProduction JsG x = gasEntropyProductionDerived JqG (SG x) vG T x := by
  have hTinv : DifferentiableAt ℝ (fun y ↦ (T y)⁻¹) x := hT.inv hT0
  have hJs_eq : JsG =ᶠ[𝓝 x] fun y ↦ (T y)⁻¹ • JqG y :=
    hJsG.mono fun y hy ↦ by rw [hy, bulkEntropyFlux_def]
  have hJs_div : ambientDivVec JsG x =
      (T x)⁻¹ * ambientDivVec JqG x + dotProduct (JqG x) (ambientGrad (fun y ↦ (T y)⁻¹) x) := by
    have hdiv_eq : ambientDivVec JsG x = ambientDivVec (fun y ↦ (T y)⁻¹ • JqG y) x := by
      rw [ambientDivVec_apply, ambientDivVec_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Filter.EventuallyEq.fderiv_eq (hJs_eq.mono fun y hy ↦ congrFun hy i)]
    rw [hdiv_eq, ambientDivVec_smul hTinv hJqG]
  have hen_pt := (isGasEnergyBalance_iff vG JqG SG ΩG).mp hen x hx
  have hmom_pt := (isGasMomentumBalance_iff SG ΩG).mp hmom x hx
  rw [ambientDivVec_mulVec_of_isSymm hSG hvG hSG_symm, hmom_pt, zero_dotProduct, zero_add] at hen_pt
  rw [gasEntropyProduction_def, hJs_div, hen_pt,
    frobenius_inner_ambientJacobian_eq_traceless (hSG_symm x) vG x,
    gasEntropyProductionDerived_def, frobenius_smul_right_ep]; ring

/-- Exact discrepancy between source `(2.49)` and the zero-density derived gas entropy production:
`gasEntropyProductionSource - gasEntropyProductionDerived = (p^G / T) * div_x v^G`. -/
theorem gasEntropyProductionSource_sub_derived (pG : ℝ) (JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    gasEntropyProductionSource pG JqG SG vG T x - gasEntropyProductionDerived JqG SG vG T x =
      (pG / T x) * ambientDivVec vG x := by
  rw [gasEntropyProductionSource_def, gasEntropyProductionDerived_def, div_eq_mul_inv]; ring

/-- Whenever `p^G ≠ 0`, `T(x) ≠ 0`, and `div_x v^G(x) ≠ 0`, source `(2.49)` differs from
`gasEntropyProductionDerived`. -/
theorem gasEntropyProductionSource_ne_derived {pG : ℝ} {JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {SG : Matrix (Fin 3) (Fin 3) ℝ} {vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hp : pG ≠ 0) (hT : T x ≠ 0)
    (hdiv : ambientDivVec vG x ≠ 0) :
    gasEntropyProductionSource pG JqG SG vG T x ≠ gasEntropyProductionDerived JqG SG vG T x := by
  intro heq
  have hsub := gasEntropyProductionSource_sub_derived pG JqG SG vG T x
  rw [heq, sub_self] at hsub
  have hmul : (pG / T x) * ambientDivVec vG x = 0 := hsub.symm
  exact (mul_ne_zero (div_ne_zero hp hT) hdiv) hmul

end BulkEntropyProduction

/-! ### 4. Bulk and Spherical-Patch Non-Vacuity and Source-Errata Witnesses -/

section BulkNonVacuityAndCounterexamples
private lemma ambientDivTensor_const_ep (C : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor (fun _ ↦ C) x = 0 := by ext i; simp [ambientDivTensor_apply]

private def proj_ep (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

private lemma differentiableAt_const_matrix_ep (C : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun _ : Fin 3 → ℝ ↦ C) x := differentiableAt_const C

/-- Non-vacuity witness for bulk liquid (`(2.47)`) and rigid-solid (`(2.48)`) entropy production
with non-vanishing temperature gradient `∇_x(T⁻¹)` and viscous dissipation `⟪S̃^L, T⁻¹ Dv^L⟫`. -/
theorem exists_nonvacuous_bulkLiquidAndSolidEntropyProduction :
    (∃ (ρL t₀ : ℝ) (sL uL : (Fin 3 → ℝ) → ℝ → ℝ) (vL JqL JsL : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (SL : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ),
      ρL ≠ 0 ∧ T x ≠ 0 ∧
        DifferentiableAt ℝ (uL x) t₀ ∧ DifferentiableAt ℝ (sL x) t₀ ∧
        DifferentiableAt ℝ (fun y ↦ uL y t₀) x ∧ DifferentiableAt ℝ (fun y ↦ sL y t₀) x ∧
        DifferentiableAt ℝ vL x ∧ DifferentiableAt ℝ JqL x ∧ DifferentiableAt ℝ JsL x ∧
        DifferentiableAt ℝ SL x ∧ DifferentiableAt ℝ T x ∧
        dotProduct (JqL x) (ambientGrad (fun y ↦ (T y)⁻¹) x) ≠ 0 ∧
        ⟪bulkTracelessStress (SL x), (T x)⁻¹ • symmGradVec vL x⟫_ℝ ≠ 0 ∧
        ambientDivVec vL x = 0 ∧
        bulkInternalEnergyGenResidual ρL (deriv (uL x) t₀) (fun y ↦ uL y t₀) vL JqL SL x = 0 ∧
        bulkEntropyResidual ρL (deriv (sL x) t₀) (fun y ↦ sL y t₀) vL JsL x =
          bulkEntropyProductionExpr JqL (SL x) vL T x ∧
        bulkEntropyResidual ρL (deriv (sL x) t₀) (fun y ↦ sL y t₀) vL JsL x ≠ 0) ∧
    (∃ (ρS t₀ : ℝ) (U ω : ℝ → (Fin 3 → ℝ)) (sS uS : (Fin 3 → ℝ) → ℝ → ℝ)
      (JqS JsS : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SS : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ),
      ρS ≠ 0 ∧ T x ≠ 0 ∧
        DifferentiableAt ℝ (uS x) t₀ ∧ DifferentiableAt ℝ (sS x) t₀ ∧
        DifferentiableAt ℝ (fun y ↦ uS y t₀) x ∧ DifferentiableAt ℝ (fun y ↦ sS y t₀) x ∧
        DifferentiableAt ℝ JqS x ∧ DifferentiableAt ℝ JsS x ∧ DifferentiableAt ℝ SS x ∧
        DifferentiableAt ℝ T x ∧
        bulkInternalEnergyGenResidual ρS (deriv (uS x) t₀) (fun y ↦ uS y t₀)
          (fun y ↦ rigidVelocity U ω y t₀) JqS SS x = 0 ∧
        bulkEntropyResidual ρS (deriv (sS x) t₀) (fun y ↦ sS y t₀)
            (fun y ↦ rigidVelocity U ω y t₀) JsS x =
          solidEntropyProductionExpr JqS T x ∧
        solidEntropyProductionExpr JqS T x ≠ 0) := by
  let T : (Fin 3 → ℝ) → ℝ := fun y ↦ (1 + y 0)⁻¹
  let hP : ℝ → ℝ := id
  let x : Fin 3 → ℝ := 0
  let vL : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![y 1, 0, 0]
  let Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![1, 0, 0]
  let Js : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ bulkEntropyFlux (Jq y) (T y)
  let SL₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  let SL : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ SL₀
  let uL : (Fin 3 → ℝ) → ℝ → ℝ := fun _ t ↦ t
  have hT_d : DifferentiableAt ℝ T x :=
    ((differentiableAt_const (1 : ℝ)).fun_add (proj_ep 0).differentiableAt).inv
      (by simp [proj_ep, x])
  have hT0 : T x ≠ 0 := by simp [T, x]
  have hJs_d : DifferentiableAt ℝ Js x := (hT_d.inv hT0).smul (differentiableAt_const _)
  have hTinv_grad : ambientGrad (fun y ↦ (T y)⁻¹) x = ![1, 0, 0] := by
    have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 1 + y 0) (proj_ep 0) x := by
      simpa [zero_add, proj_ep] using
        (hasFDerivAt_const (1 : ℝ) x).fun_add (proj_ep 0).hasFDerivAt
    have heq : (fun y ↦ (T y)⁻¹) = fun y ↦ 1 + y 0 := funext fun y ↦ inv_inv (1 + y 0)
    rw [heq]; ext i; rw [ambientGrad_apply, hfd.fderiv]
    fin_cases i <;> simp [proj_ep]
  have hJq_T : dotProduct (Jq x) (ambientGrad (fun y ↦ (T y)⁻¹) x) = 1 := by
    rw [hTinv_grad]; simp [Jq, dotProduct, Fin.sum_univ_three]
  have hvL_d : DifferentiableAt ℝ vL x := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp [vL]
    · exact (proj_ep 1).differentiableAt
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
  have hJL : ambientJacobian vL x = Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j; rw [ambientJacobian_apply]; fin_cases i
    · have hp : (fun y : Fin 3 → ℝ ↦ vL y 0) = proj_ep 1 := by ext y; simp [vL, proj_ep]
      change (fderiv ℝ (fun y ↦ vL y 0) x) (Pi.single j 1) = _
      rw [hp, ContinuousLinearMap.fderiv]; fin_cases j <;> simp [proj_ep]
    · fin_cases j <;> simp [vL]
    · fin_cases j <;> simp [vL]
  have hdivL : ambientDivVec vL x = 0 := by
    rw [ambientDivVec_def, hJL]; simp [Matrix.trace, Fin.sum_univ_three]
  have hSL_symm : (SL x)ᵀ = SL x := by ext i j; fin_cases i <;> fin_cases j <;> simp [SL, SL₀]
  have hpowL : ⟪bulkTracelessStress (SL x), (T x)⁻¹ • symmGradVec vL x⟫_ℝ = 1 := by
    have hTinv1 : (T x)⁻¹ = 1 := by simp [T, x]
    have htr : Matrix.trace (SL x) = 0 := by simp [SL, SL₀, Matrix.trace, Fin.sum_univ_three]
    rw [hTinv1, one_smul, bulkTracelessStress_def, bulkMechPressure_def, htr, mul_zero,
      zero_smul, add_zero, frobenius_inner_symmGradVec_eq hSL_symm,
      Matrix.frobenius_real_inner_eq_sum_mul, hJL]
    simp [SL, SL₀, Fin.sum_univ_three]
  have henL : bulkInternalEnergyGenResidual 1 (deriv (uL x) 0) (fun y ↦ uL y 0) vL Jq SL x = 0 := by
    rw [bulkInternalEnergyGenResidual_def, show deriv (uL x) 0 = 1 from deriv_id (0 : ℝ),
      show (fun y ↦ (1 * uL y 0) • vL y + Jq y) = fun _ ↦ ![1, 0, 0] from
        funext fun y ↦ by simp [uL, Jq],
      ambientDivVec_const, Matrix.frobenius_real_inner_eq_sum_mul, hJL]
    simp [SL, SL₀, Fin.sum_univ_three]
  have hliq := bulk_liquid_entropy_production_eq differentiableAt_id differentiableAt_id
    (differentiableAt_const _) (differentiableAt_const _) hvL_d (differentiableAt_const _) hT_d
    hT0 differentiableAt_id (by simp [T, x]) (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl) hSL_symm hdivL henL
  have hliq_val : bulkEntropyProductionExpr Jq (SL x) vL T x = 2 := by
    rw [bulkEntropyProductionExpr_def, hJq_T, hpowL]; norm_num
  have henS : bulkInternalEnergyGenResidual 1 (deriv (fun _ : ℝ ↦ (0 : ℝ)) 0)
      (fun _ ↦ (0 : ℝ)) (fun y ↦ rigidVelocity (fun _ ↦ 0) (fun _ ↦ ![0, 0, 1]) y 0)
      Jq (fun _ ↦ 0) x = 0 := by
    have hfluxS : (fun y ↦ ((1 : ℝ) * 0) • rigidVelocity (fun _ ↦ 0) (fun _ ↦ ![0, 0, 1]) y 0 +
        Jq y) = fun _ ↦ ![1, 0, 0] := funext fun _ ↦ by simp [Jq]
    rw [bulkInternalEnergyGenResidual_def, hfluxS, deriv_const, mul_zero, zero_add,
      ambientDivVec_const]
    simp
  have hsol := bulk_solid_entropy_production_eq (ρS := 1) (t₀ := 0) (U := fun _ ↦ 0)
    (ω := fun _ ↦ ![0, 0, 1]) (sS := fun _ _ ↦ 0) (uS := fun _ _ ↦ 0) (JqS := Jq) (JsS := Js)
    (SS := fun _ ↦ 0) (T := T) (hS := hP) (x := x) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) hT_d hT0 differentiableAt_id (by simp [hP, T, x])
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ rfl) transpose_zero henS
  have hsol_val : solidEntropyProductionExpr Jq T x = 1 := by
    rw [solidEntropyProductionExpr_def, hJq_T]
  refine ⟨⟨1, 0, uL, uL, vL, Jq, Js, SL, T, x, one_ne_zero, hT0, differentiableAt_id,
      differentiableAt_id, differentiableAt_const _, differentiableAt_const _, hvL_d,
      differentiableAt_const _, hJs_d, differentiableAt_const _, hT_d, by rw [hJq_T]; norm_num,
      by rw [hpowL]; norm_num, hdivL, henL, hliq, by rw [hliq, hliq_val]; norm_num⟩,
    ⟨1, 0, fun _ ↦ 0, fun _ ↦ ![0, 0, 1], fun _ _ ↦ 0, fun _ _ ↦ 0, Jq, Js, fun _ ↦ 0, T, x,
      one_ne_zero, hT0, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, hJs_d,
      differentiableAt_const _, hT_d, henS, hsol, by rw [hsol_val]; norm_num⟩⟩

/-- Concrete witness demonstrating `IsGasMomentumBalance` and `IsGasEnergyBalance` while
`gasEntropyProduction = gasEntropyProductionDerived ≠ gasEntropyProductionSource`
(erratum `(2.49)`). -/
theorem exists_ne_gasEntropyProductionSource_derived :
    ∃ (pG : ℝ) (vG JqG JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (T : (Fin 3 → ℝ) → ℝ)
      (ΩG : Set (Fin 3 → ℝ)) (x : Fin 3 → ℝ),
      x ∈ ΩG ∧ pG ≠ 0 ∧ T x ≠ 0 ∧ ambientDivVec vG x ≠ 0 ∧
        IsGasMomentumBalance SG ΩG ∧ IsGasEnergyBalance vG JqG SG ΩG ∧
        gasEntropyProduction JsG x = gasEntropyProductionDerived JqG (SG x) vG T x ∧
        gasEntropyProductionSource pG JqG (SG x) vG T x ≠
          gasEntropyProductionDerived JqG (SG x) vG T x := by
  let SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ -(1 : Matrix (Fin 3) (Fin 3) ℝ)
  let vG : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ y
  let JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ -y
  let T : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let JsG : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ bulkEntropyFlux (JqG y) (T y)
  have hmom : IsGasMomentumBalance SG univ :=
    (isGasMomentumBalance_iff SG univ).mpr fun y _ ↦ ambientDivTensor_const_ep _ y
  have hen : IsGasEnergyBalance vG JqG SG univ :=
    (isGasEnergyBalance_iff vG JqG SG univ).mpr fun y _ ↦ by
      have heq : (fun z ↦ SG z *ᵥ vG z) = JqG :=
        funext fun z ↦ by ext i; simp [SG, vG, JqG, Matrix.neg_mulVec]
      rw [heq]
  have hdiv : ambientDivVec vG 0 = 3 := by
    rw [ambientDivVec_def, ambientJacobian_id]; simp [Matrix.trace]
  have hder := bulk_gas_entropy_production_derived_eq (x := 0) (mem_univ 0) hmom hen
    (fun _ ↦ by simp [SG]) differentiableAt_id (differentiableAt_const_matrix_ep _ 0)
    differentiableAt_id.neg (differentiableAt_const _) one_ne_zero
    (Eventually.of_forall fun _ ↦ rfl)
  have hne := gasEntropyProductionSource_ne_derived (pG := 1) (JqG := JqG) (SG := SG 0) (vG := vG)
    (T := T) (x := 0) one_ne_zero one_ne_zero (by rw [hdiv]; norm_num)
  exact ⟨1, vG, JqG, JsG, SG, T, univ, 0, mem_univ 0, one_ne_zero, one_ne_zero,
    by rw [hdiv]; norm_num, hmom, hen, hder, hne⟩

/-- Curved spherical-patch witness showing the `(2.39)` source typo `ρ^s_1 s^s_3` differs from the
corrected `ρ^s_3 s^s_3` residual on `Σ₃` under rigid solid motion and `IsSolidInterfaceNoFlux`. -/
theorem exists_curved_ne_gasSolidInterfaceEntropyResidualSource :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
      (U ω : ℝ → (Fin 3 → ℝ)) (vs3 : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (ρs1 ρs3 ss3 : (Fin 3 → ℝ) → ℝ) (vτ Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (dtSigmaS : ℝ) (JsG JsS : Fin 3 → ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField nBdry ∧ x ∈ Γ ∧
        IsSolidInterfaceNoFlux (vs3 x) (rigidVelocity U ω x 0) (nField x) ∧
        TangentialCalculus.meanCurvature nField x ≠ 0 ∧ ρs3 x = 0 ∧ ρs1 x ≠ 0 ∧
        ss3 x ≠ 0 ∧ dotProduct (vs3 x) (nField x) ≠ 0 ∧
        gasSolidInterfaceEntropyResidualSource nField dtSigmaS ρs1 ρs3 ss3 vτ Jss
            (dotProduct (vs3 x) (nField x)) JsG JsS x ≠
          gasSolidInterfaceEntropyResidual nField dtSigmaS ρs3 ss3 vτ Jss
            (dotProduct (vs3 x) (nField x)) JsG JsS x := by
  let a : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Γ : Set (Fin 3 → ℝ) := WithLp.ofLp '' (upperSphereGraphChart '' closedParamBox a b)
  let dΓ : Set (Fin 3 → ℝ) := WithLp.ofLp '' (upperSphereGraphChart '' closedParamBoxBdry a b)
  let x : Fin 3 → ℝ := ![0, 0, 1]
  let U : ℝ → (Fin 3 → ℝ) := fun _ ↦ ![0, 0, 1]
  let ω : ℝ → (Fin 3 → ℝ) := fun _ ↦ 0
  let vs3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ rigidVelocity U ω y 0
  have hlt : ∀ α : Fin 2, a α < b α := fun α ↦ by fin_cases α <;> norm_num [a, b]
  have hdisk : ∀ ξ ∈ closedParamBox a b, ξ 0 ^ 2 + ξ 1 ^ 2 < 1 := by
    intro ξ hξ
    rw [TangentialCalculus.mem_closedParamBox_iff] at hξ
    rcases hξ with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    dsimp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0a h0b h1a h1b
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  have hS : IsCompactOrientedC2Surface Γ dΓ sphereUnitNormal
      (mongeGraphBdryConormal upperSphereHeight a b) :=
    isCompactOrientedC2Surface_upperSpherePatch hlt hdisk
  have hmem : x ∈ Γ := by
    refine ⟨upperSphereGraphChart (WithLp.toLp 2 ![0, 0]),
      ⟨WithLp.toLp 2 ![0, 0], (TangentialCalculus.mem_closedParamBox_iff a b _).mpr
        ⟨⟨by dsimp [a]; norm_num, by simp [b]⟩,
         ⟨by dsimp [a]; norm_num, by simp [b]⟩⟩, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [x, upperSphereGraphChart_def, mongeGraphChart_def,
      upperSphereHeight_def]
  have hx_u : IsUnitNormal x := by rw [isUnitNormal_def]; simp [x, dotProduct, Fin.sum_univ_three]
  have hκ : TangentialCalculus.meanCurvature sphereUnitNormal x ≠ 0 := by
    rw [meanCurvature_sphereUnitNormal_of_isUnitNormal hx_u]; norm_num
  have hvs3_x : vs3 x = x := by
    ext i; fin_cases i <;> simp [vs3, U, ω, rigidVelocity_apply, x]
  have hvn : dotProduct (vs3 x) (sphereUnitNormal x) = 1 := by
    rw [hvs3_x, sphereUnitNormal_eq_self hx_u, hx_u.dotProduct_self]
  have hnoflux : IsSolidInterfaceNoFlux (vs3 x) (rigidVelocity U ω x 0) (sphereUnitNormal x) := by
    simp [isSolidInterfaceNoFlux_iff, vs3]
  exact ⟨Γ, dΓ, sphereUnitNormal, mongeGraphBdryConormal upperSphereHeight a b, x, U, ω, vs3,
    fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, 0, 0, 0, hS, hmem, hnoflux, hκ, rfl,
    one_ne_zero, one_ne_zero, by rw [hvn]; exact one_ne_zero,
    gasSolidInterfaceEntropyResidualSource_ne_corrected _ _ _ _ _ _ _ _ _ _ _ hκ rfl one_ne_zero
      one_ne_zero (by rw [hvn]; exact one_ne_zero)⟩

end BulkNonVacuityAndCounterexamples

end Papers.arxiv_2112_12406

end
