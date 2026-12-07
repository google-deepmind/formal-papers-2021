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

public import PaperLib.Geometry.SmoothBoundary.Stationarity
public import Papers.arxiv_2112_12406.SurfaceGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Distributional Conservation Primitives and Three-Phase Mass Conservation

This module formalizes the continuum distributional densities, momentum and energy fluxes, spatial
pairings, and the complete weak-to-strong conservation of mass across bulk liquid, rigid solid,
curved fluid-fluid and fluid-solid interfaces, and the moving contact line in Shikhmurzaev's
contact-line theory as revisited by Ghosh, Niethammer, and Velázquez (`arXiv:2112.12406v4`).

All results are proved under standard Lean axioms on canonical Euclidean smooth-boundary domains
(`TauCeti.PDE.IsCompactSmoothDomain`) and compact oriented `C²` surfaces with boundary
(`TangentialCalculus.IsCompactOrientedC2Surface`).

## Main declarations

* `Papers.arxiv_2112_12406.specificTotalEnergy`, `Papers.arxiv_2112_12406.bulkMomentumFlux`,
  `Papers.arxiv_2112_12406.surfaceMomentumFlux`, `Papers.arxiv_2112_12406.bulkEnergyFlux`,
  `Papers.arxiv_2112_12406.gasEnergyFlux`, `Papers.arxiv_2112_12406.surfaceEnergyFlux`:
  specific total energy, momentum fluxes, and total energy fluxes in the bulk phases, gas phase,
  and interfaces, together with spatial distributional pairings `spatialMassPairing`,
  `spatialMassFluxPairing`, `spatialMomentumPairing`, `spatialMomentumFluxPairing`,
  `spatialEnergyPairing`, and `spatialEnergyFluxPairing`.
* `Papers.arxiv_2112_12406.IsIncompressibleBulk`,
  `Papers.arxiv_2112_12406.IsSolidInterfaceNoFlux`,
  `Papers.arxiv_2112_12406.surfaceMassResidual`,
  `Papers.arxiv_2112_12406.contactLineMassResidual`,
  `Papers.arxiv_2112_12406.spatialMassFluxPairing_eq_ibp`,
  `Papers.arxiv_2112_12406.weakMassResidual_rearrangement`,
  `Papers.arxiv_2112_12406.weakMassResidualSpatial_eq_zero_of_strong`,
  `Papers.arxiv_2112_12406.strong_mass_of_weakMassResidualSpatial_eq_zero`,
  `Papers.arxiv_2112_12406.weakMassResidualSpatial_forall_eq_zero_iff_strong`: bulk
  incompressibility, solid-interface no-flux condition, interfacial and contact-line mass residuals,
  immiscible-fluid normal velocity continuity, spatial Gauss–Green and surface integration by parts,
  weak mass residual rearrangement, and two-way weak-to-strong Du Bois–Reymond localization across
  bulk, interfaces, and contact line.

## Source correspondence

* `Revision_new.tex`, Section 2.2 (lines 209–291): distributional mass,
  momentum, and energy densities and fluxes.
* `Revision_new.tex`, Section 2.2.1 (lines 292–368, including `(2.13)`): spatial integration by
  parts of the weak mass flux `II`, moving-interface transport rearrangement, strong
  bulk/interfacial/contact-line mass conservation, and immiscible normal-velocity specialization.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Interval Matrix Matrix.Norms.Frobenius NNReal
  Topology

noncomputable section

namespace Papers.arxiv_2112_12406

/-! ### 1. Specific Total Energy, Momentum and Energy Fluxes, and Distributional Pairings -/

section FluxPrimitivesAndPairings

/-- Specific total energy `e = (1/2) |v|² + u` per unit mass of a continuum element with velocity
`v` and specific internal energy `u`. -/
def specificTotalEnergy (v : Fin 3 → ℝ) (u : ℝ) : ℝ := (2 : ℝ)⁻¹ * dotProduct v v + u
theorem specificTotalEnergy_def (v : Fin 3 → ℝ) (u : ℝ) :
    specificTotalEnergy v u = (2 : ℝ)⁻¹ * dotProduct v v + u := by rfl
@[simp, grind =] theorem specificTotalEnergy_apply (v : Fin 3 → ℝ) (u : ℝ) :
    specificTotalEnergy v u = (2 : ℝ)⁻¹ * dotProduct v v + u := by rfl

/-- Linearized specific internal energy increment `δu = c_m δT` associated with specific heat
capacity `cm` and temperature increment `δT`. -/
def specificInternalEnergyIncrement (cm δT : ℝ) : ℝ := cm * δT
theorem specificInternalEnergyIncrement_def (cm δT : ℝ) :
    specificInternalEnergyIncrement cm δT = cm * δT := by rfl
@[simp, grind =] theorem specificInternalEnergyIncrement_apply (cm δT : ℝ) :
    specificInternalEnergyIncrement cm δT = cm * δT := by rfl

/-- Ratio of volumetric internal energy increments `(ρ^G δu^G) / (ρ^L δu^L)` at a common nonzero
temperature increment `δT`, factoring into density ratio times specific-heat ratio. -/
theorem volumetric_internalEnergyIncrement_ratio {ρG ρL cmG cmL δT : ℝ}
    (hρL : ρL ≠ 0) (hcmL : cmL ≠ 0) (hT : δT ≠ 0) :
    (ρG * specificInternalEnergyIncrement cmG δT) /
        (ρL * specificInternalEnergyIncrement cmL δT) =
      (ρG / ρL) * (cmG / cmL) := by
  rw [specificInternalEnergyIncrement_apply, specificInternalEnergyIncrement_apply]
  field_simp [hρL, hcmL, hT]

/-- Bulk momentum flux tensor `ρ (v ⊗ v) - S` combining convective momentum transport and the
Cauchy stress tensor `S`. -/
def bulkMomentumFlux (ρ : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := ρ • Matrix.vecMulVec v v - S
theorem bulkMomentumFlux_def (ρ : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    bulkMomentumFlux ρ v S = ρ • Matrix.vecMulVec v v - S := by rfl
@[simp, grind =] theorem bulkMomentumFlux_apply (ρ : ℝ) (v : Fin 3 → ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    bulkMomentumFlux ρ v S i j = ρ * (v i * v j) - S i j := by
  simp [bulkMomentumFlux_def, Matrix.vecMulVec_apply]

/-- Interfacial momentum flux tensor `ρ^s (v^s ⊗ v_τ) - S^s` combining surface momentum transport
by `v_τ` and the interfacial stress tensor `S^s`. -/
def surfaceMomentumFlux (ρs : ℝ) (vs vτ : Fin 3 → ℝ) (Ss : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := ρs • Matrix.vecMulVec vs vτ - Ss
theorem surfaceMomentumFlux_def (ρs : ℝ) (vs vτ : Fin 3 → ℝ) (Ss : Matrix (Fin 3) (Fin 3) ℝ) :
    surfaceMomentumFlux ρs vs vτ Ss = ρs • Matrix.vecMulVec vs vτ - Ss := by rfl
@[simp, grind =] theorem surfaceMomentumFlux_apply (ρs : ℝ) (vs vτ : Fin 3 → ℝ)
    (Ss : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    surfaceMomentumFlux ρs vs vτ Ss i j = ρs * (vs i * vτ j) - Ss i j := by
  simp [surfaceMomentumFlux_def, Matrix.vecMulVec_apply]

/-- Bulk total energy flux vector `(ρ e) v - S v + J_q` combining convective energy transport,
mechanical stress power `-S v`, and heat flux `Jq`. -/
def bulkEnergyFlux (ρ e : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (Jq : Fin 3 → ℝ) : Fin 3 → ℝ := (ρ * e) • v - S *ᵥ v + Jq
theorem bulkEnergyFlux_def (ρ e : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (Jq : Fin 3 → ℝ) : bulkEnergyFlux ρ e v S Jq = (ρ * e) • v - S *ᵥ v + Jq := by rfl
@[simp, grind =] theorem bulkEnergyFlux_apply (ρ e : ℝ) (v : Fin 3 → ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (Jq : Fin 3 → ℝ) (i : Fin 3) :
    bulkEnergyFlux ρ e v S Jq i = ρ * e * v i - (S *ᵥ v) i + Jq i := by rfl

/-- Gas-phase energy flux vector `-S^G v^G + J_q^G` in the zero-gas-density regime (`ρ^G = 0`). -/
def gasEnergyFlux (vG : Fin 3 → ℝ) (SG : Matrix (Fin 3) (Fin 3) ℝ) (JqG : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(SG *ᵥ vG) + JqG
theorem gasEnergyFlux_def (vG : Fin 3 → ℝ) (SG : Matrix (Fin 3) (Fin 3) ℝ) (JqG : Fin 3 → ℝ) :
    gasEnergyFlux vG SG JqG = -(SG *ᵥ vG) + JqG := by rfl
@[simp, grind =] theorem gasEnergyFlux_apply (vG : Fin 3 → ℝ) (SG : Matrix (Fin 3) (Fin 3) ℝ)
    (JqG : Fin 3 → ℝ) (i : Fin 3) : gasEnergyFlux vG SG JqG i = -(SG *ᵥ vG) i + JqG i := by rfl

/-- At vanishing bulk density `ρ = 0`, `bulkEnergyFlux` reduces to `gasEnergyFlux`. -/
@[simp] theorem bulkEnergyFlux_zero_density (e : ℝ) (vG : Fin 3 → ℝ)
    (SG : Matrix (Fin 3) (Fin 3) ℝ) (JqG : Fin 3 → ℝ) :
    bulkEnergyFlux 0 e vG SG JqG = gasEnergyFlux vG SG JqG := by
  ext i; simp [bulkEnergyFlux_apply, gasEnergyFlux_apply]

/-- Interfacial total energy flux vector `(ρ^s e^s) v_τ - S^s v^s + J_q^s`. -/
def surfaceEnergyFlux (ρs es : ℝ) (vs vτ : Fin 3 → ℝ) (Ss : Matrix (Fin 3) (Fin 3) ℝ)
    (Jqs : Fin 3 → ℝ) : Fin 3 → ℝ := (ρs * es) • vτ - Ss *ᵥ vs + Jqs
theorem surfaceEnergyFlux_def (ρs es : ℝ) (vs vτ : Fin 3 → ℝ) (Ss : Matrix (Fin 3) (Fin 3) ℝ)
    (Jqs : Fin 3 → ℝ) : surfaceEnergyFlux ρs es vs vτ Ss Jqs = (ρs * es) • vτ - Ss *ᵥ vs + Jqs := by
  rfl
@[simp, grind =] theorem surfaceEnergyFlux_apply (ρs es : ℝ) (vs vτ : Fin 3 → ℝ)
    (Ss : Matrix (Fin 3) (Fin 3) ℝ) (Jqs : Fin 3 → ℝ) (i : Fin 3) :
    surfaceEnergyFlux ρs es vs vτ Ss Jqs i = ρs * es * vτ i - (Ss *ᵥ vs) i + Jqs i := by rfl

section SpatialPairings
variable (ΩL ΩS ΩG : Set (EuclideanSpace ℝ (Fin 3))) (S_face : Fin 3 → Set (Fin 3 → ℝ))
  (ρL ρS : ℝ) (eL eS : (Fin 3 → ℝ) → ℝ) (vL vS vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (SL SS SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (JqL JqS JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (ρs es : Fin 3 → (Fin 3 → ℝ) → ℝ) (vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (Ss : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
  (Jqs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (φ : (Fin 3 → ℝ) → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ))

/-- Spatial-slice distributional mass pairing against `φ` over `ΩL, ΩS` and `S_face` (`ρ^G = 0`). -/
def spatialMassPairing : ℝ :=
  (∫ x in ΩL, ρL * φ (ofEuclidean3 x)) + (∫ x in ΩS, ρS * φ (ofEuclidean3 x)) +
    ∑ i : Fin 3, ∫ x in S_face i, ρs i x * φ x ∂euclideanSurfaceMeasure
theorem spatialMassPairing_def : spatialMassPairing ΩL ΩS S_face ρL ρS ρs φ =
    (∫ x in ΩL, ρL * φ (ofEuclidean3 x)) + (∫ x in ΩS, ρS * φ (ofEuclidean3 x)) +
      ∑ i : Fin 3, ∫ x in S_face i, ρs i x * φ x ∂euclideanSurfaceMeasure := by rfl
@[simp, grind =] theorem spatialMassPairing_apply : spatialMassPairing ΩL ΩS S_face ρL ρS ρs φ =
    (∫ x in ΩL, ρL * φ (ofEuclidean3 x)) + (∫ x in ΩS, ρS * φ (ofEuclidean3 x)) +
      ∑ i : Fin 3, ∫ x in S_face i, ρs i x * φ x ∂euclideanSurfaceMeasure := by rfl

/-- Spatial-slice distributional mass-flux pairing `⟨M, ∇_x φ⟩` across `ΩL, ΩS` and `S_face`. -/
def spatialMassFluxPairing : ℝ :=
  (∫ x in ΩL, ρL * dotProduct (vL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
    (∫ x in ΩS, ρS * dotProduct (vS (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
    ∑ i : Fin 3, ∫ x in S_face i, ρs i x * dotProduct (vs i x) (ambientGrad φ x)
      ∂euclideanSurfaceMeasure
theorem spatialMassFluxPairing_def : spatialMassFluxPairing ΩL ΩS S_face ρL ρS vL vS ρs vs φ =
    (∫ x in ΩL, ρL * dotProduct (vL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
      (∫ x in ΩS, ρS * dotProduct (vS (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
      ∑ i : Fin 3, ∫ x in S_face i, ρs i x * dotProduct (vs i x) (ambientGrad φ x)
        ∂euclideanSurfaceMeasure := by rfl
@[simp, grind =] theorem spatialMassFluxPairing_apply :
    spatialMassFluxPairing ΩL ΩS S_face ρL ρS vL vS ρs vs φ =
      (∫ x in ΩL, ρL * dotProduct (vL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩS, ρS * dotProduct (vS (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) +
        ∑ i : Fin 3, ∫ x in S_face i, ρs i x * dotProduct (vs i x) (ambientGrad φ x)
          ∂euclideanSurfaceMeasure := by rfl

/-- Spatial-slice distributional momentum pairing against `Ψ` over `ΩL, ΩS` and `S_face`. -/
def spatialMomentumPairing : ℝ :=
  (∫ x in ΩL, dotProduct (ρL • vL (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
    (∫ x in ΩS, dotProduct (ρS • vS (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
    ∑ i : Fin 3, ∫ x in S_face i, dotProduct (ρs i x • vs i x) (Ψ x) ∂euclideanSurfaceMeasure
theorem spatialMomentumPairing_def : spatialMomentumPairing ΩL ΩS S_face ρL ρS vL vS ρs vs Ψ =
    (∫ x in ΩL, dotProduct (ρL • vL (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
      (∫ x in ΩS, dotProduct (ρS • vS (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
      ∑ i : Fin 3, ∫ x in S_face i, dotProduct (ρs i x • vs i x) (Ψ x)
        ∂euclideanSurfaceMeasure := by rfl
@[simp, grind =] theorem spatialMomentumPairing_apply :
    spatialMomentumPairing ΩL ΩS S_face ρL ρS vL vS ρs vs Ψ =
      (∫ x in ΩL, dotProduct (ρL • vL (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        (∫ x in ΩS, dotProduct (ρS • vS (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        ∑ i : Fin 3, ∫ x in S_face i, dotProduct (ρs i x • vs i x) (Ψ x)
          ∂euclideanSurfaceMeasure := by rfl

/-- Spatial-slice distributional momentum-flux pairing `⟨J_M, ∇_x Ψ⟩` over `ΩL, ΩS, ΩG` and
`S_face`. -/
def spatialMomentumFluxPairing : ℝ :=
  (∫ x in ΩL, ⟪bulkMomentumFlux ρL (vL (ofEuclidean3 x)) (SL (ofEuclidean3 x)),
      ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
    (∫ x in ΩS, ⟪bulkMomentumFlux ρS (vS (ofEuclidean3 x)) (SS (ofEuclidean3 x)),
      ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
    (∫ x in ΩG, ⟪-SG (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
    ∑ i : Fin 3, ∫ x in S_face i,
      ⟪surfaceMomentumFlux (ρs i x) (vs i x) (vs i x) (Ss i x), ambientJacobian Ψ x⟫_ℝ
      ∂euclideanSurfaceMeasure
theorem spatialMomentumFluxPairing_def :
    spatialMomentumFluxPairing ΩL ΩS ΩG S_face ρL ρS vL vS SL SS SG ρs vs Ss Ψ =
      (∫ x in ΩL, ⟪bulkMomentumFlux ρL (vL (ofEuclidean3 x)) (SL (ofEuclidean3 x)),
          ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
        (∫ x in ΩS, ⟪bulkMomentumFlux ρS (vS (ofEuclidean3 x)) (SS (ofEuclidean3 x)),
          ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
        (∫ x in ΩG, ⟪-SG (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
        ∑ i : Fin 3, ∫ x in S_face i,
          ⟪surfaceMomentumFlux (ρs i x) (vs i x) (vs i x) (Ss i x), ambientJacobian Ψ x⟫_ℝ
          ∂euclideanSurfaceMeasure := by rfl
@[simp, grind =] theorem spatialMomentumFluxPairing_apply :
    spatialMomentumFluxPairing ΩL ΩS ΩG S_face ρL ρS vL vS SL SS SG ρs vs Ss Ψ =
      (∫ x in ΩL, ⟪bulkMomentumFlux ρL (vL (ofEuclidean3 x)) (SL (ofEuclidean3 x)),
          ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
        (∫ x in ΩS, ⟪bulkMomentumFlux ρS (vS (ofEuclidean3 x)) (SS (ofEuclidean3 x)),
          ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
        (∫ x in ΩG, ⟪-SG (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) +
        ∑ i : Fin 3, ∫ x in S_face i,
          ⟪surfaceMomentumFlux (ρs i x) (vs i x) (vs i x) (Ss i x), ambientJacobian Ψ x⟫_ℝ
          ∂euclideanSurfaceMeasure := by rfl

/-- Spatial-slice distributional total energy pairing against `φ` over `ΩL, ΩS` and `S_face`. -/
def spatialEnergyPairing : ℝ :=
  (∫ x in ΩL, ρL * eL (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
    (∫ x in ΩS, ρS * eS (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
    ∑ i : Fin 3, ∫ x in S_face i, ρs i x * es i x * φ x ∂euclideanSurfaceMeasure
theorem spatialEnergyPairing_def : spatialEnergyPairing ΩL ΩS S_face ρL ρS eL eS ρs es φ =
    (∫ x in ΩL, ρL * eL (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
      (∫ x in ΩS, ρS * eS (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
      ∑ i : Fin 3, ∫ x in S_face i, ρs i x * es i x * φ x ∂euclideanSurfaceMeasure := by rfl
@[simp, grind =] theorem spatialEnergyPairing_apply :
    spatialEnergyPairing ΩL ΩS S_face ρL ρS eL eS ρs es φ =
      (∫ x in ΩL, ρL * eL (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
        (∫ x in ΩS, ρS * eS (ofEuclidean3 x) * φ (ofEuclidean3 x)) +
        ∑ i : Fin 3, ∫ x in S_face i, ρs i x * es i x * φ x ∂euclideanSurfaceMeasure := by rfl

/-- Spatial-slice distributional total-energy-flux pairing `⟨J_E, ∇_x φ⟩` over `ΩL, ΩS, ΩG` and
`S_face`. -/
def spatialEnergyFluxPairing : ℝ :=
  (∫ x in ΩL, dotProduct (bulkEnergyFlux ρL (eL (ofEuclidean3 x)) (vL (ofEuclidean3 x))
      (SL (ofEuclidean3 x)) (JqL (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
    (∫ x in ΩS, dotProduct (bulkEnergyFlux ρS (eS (ofEuclidean3 x)) (vS (ofEuclidean3 x))
      (SS (ofEuclidean3 x)) (JqS (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
    (∫ x in ΩG, dotProduct (gasEnergyFlux (vG (ofEuclidean3 x)) (SG (ofEuclidean3 x))
      (JqG (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
    ∑ i : Fin 3, ∫ x in S_face i, dotProduct (surfaceEnergyFlux (ρs i x) (es i x) (vs i x)
      (vs i x) (Ss i x) (Jqs i x)) (ambientGrad φ x) ∂euclideanSurfaceMeasure
theorem spatialEnergyFluxPairing_def :
    spatialEnergyFluxPairing ΩL ΩS ΩG S_face ρL ρS eL eS vL vS vG SL SS SG JqL JqS JqG ρs es vs Ss
        Jqs φ =
      (∫ x in ΩL, dotProduct (bulkEnergyFlux ρL (eL (ofEuclidean3 x)) (vL (ofEuclidean3 x))
          (SL (ofEuclidean3 x)) (JqL (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩS, dotProduct (bulkEnergyFlux ρS (eS (ofEuclidean3 x)) (vS (ofEuclidean3 x))
          (SS (ofEuclidean3 x)) (JqS (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩG, dotProduct (gasEnergyFlux (vG (ofEuclidean3 x)) (SG (ofEuclidean3 x))
          (JqG (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
        ∑ i : Fin 3, ∫ x in S_face i, dotProduct (surfaceEnergyFlux (ρs i x) (es i x) (vs i x)
          (vs i x) (Ss i x) (Jqs i x)) (ambientGrad φ x) ∂euclideanSurfaceMeasure := by rfl
@[simp, grind =] theorem spatialEnergyFluxPairing_apply :
    spatialEnergyFluxPairing ΩL ΩS ΩG S_face ρL ρS eL eS vL vS vG SL SS SG JqL JqS JqG ρs es vs Ss
        Jqs φ =
      (∫ x in ΩL, dotProduct (bulkEnergyFlux ρL (eL (ofEuclidean3 x)) (vL (ofEuclidean3 x))
          (SL (ofEuclidean3 x)) (JqL (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩS, dotProduct (bulkEnergyFlux ρS (eS (ofEuclidean3 x)) (vS (ofEuclidean3 x))
          (SS (ofEuclidean3 x)) (JqS (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
        (∫ x in ΩG, dotProduct (gasEnergyFlux (vG (ofEuclidean3 x)) (SG (ofEuclidean3 x))
          (JqG (ofEuclidean3 x))) (ambientGrad φ (ofEuclidean3 x))) +
        ∑ i : Fin 3, ∫ x in S_face i, dotProduct (surfaceEnergyFlux (ρs i x) (es i x) (vs i x)
          (vs i x) (Ss i x) (Jqs i x)) (ambientGrad φ x) ∂euclideanSurfaceMeasure := by rfl
end SpatialPairings

end FluxPrimitivesAndPairings

/-! ### 2. Mass Conservation: Strong Equations, Spatial IBP, Weak Residual, and Localization -/

section MassConservation

/-- Bulk liquid incompressibility condition `div_x v^L = 0` throughout `ΩL`. -/
def IsIncompressibleBulk (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ΩL : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ ΩL, ambientDivVec vL x = 0

theorem isIncompressibleBulk_def (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ΩL : Set (Fin 3 → ℝ)) :
    IsIncompressibleBulk vL ΩL ↔ ∀ x ∈ ΩL, ambientDivVec vL x = 0 := Iff.rfl

@[simp, grind =] theorem isIncompressibleBulk_iff (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ΩL : Set (Fin 3 → ℝ)) :
    IsIncompressibleBulk vL ΩL ↔ ∀ x ∈ ΩL, ambientDivVec vL x = 0 := Iff.rfl

/-- Kinematic no-matter-flux condition `(v^s - v^S) ⬝ᵥ n = 0` across a solid-adjacent interface. -/
def IsSolidInterfaceNoFlux (vs vS n : Fin 3 → ℝ) : Prop :=
  dotProduct (vs - vS) n = 0

theorem isSolidInterfaceNoFlux_def (vs vS n : Fin 3 → ℝ) :
    IsSolidInterfaceNoFlux vs vS n ↔ dotProduct (vs - vS) n = 0 := Iff.rfl

@[simp, grind =] theorem isSolidInterfaceNoFlux_iff (vs vS n : Fin 3 → ℝ) :
    IsSolidInterfaceNoFlux vs vS n ↔ dotProduct (vs - vS) n = 0 := Iff.rfl

/-- Under `IsSolidInterfaceNoFlux vs vS n`, the normal components `vs ⬝ᵥ n` and `vS ⬝ᵥ n` agree. -/
theorem IsSolidInterfaceNoFlux.dotProduct_eq {vs vS n : Fin 3 → ℝ}
    (h : IsSolidInterfaceNoFlux vs vS n) :
    dotProduct vs n = dotProduct vS n :=
  sub_eq_zero.mp ((sub_dotProduct vs vS n).symm.trans h)

/-- Bulk liquid density factor `ρ^L (δ_{1,i} + δ_{2,i})` equal to `ρL` on the liquid-gas (`i = 0`)
and liquid-solid (`i = 1`) interfaces and `0` on the gas-solid interface (`i = 2`). -/
def liquidInterfaceFactor (ρL : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 ∨ i = 1 then ρL else 0

theorem liquidInterfaceFactor_def (ρL : ℝ) (i : Fin 3) :
    liquidInterfaceFactor ρL i = if i = 0 ∨ i = 1 then ρL else 0 := by rfl

@[simp, grind =] theorem liquidInterfaceFactor_apply (ρL : ℝ) (i : Fin 3) :
    liquidInterfaceFactor ρL i = if i = 0 ∨ i = 1 then ρL else 0 := by rfl

/-- Strong interfacial mass residual
`∂_t^Σ ρ^s + div_Σ(ρ^s v_τ) + κ_Σ ρ^s v^s_n + ρ^L_{bulk} (v^L_n - v^s_n)` at `x`. -/
def surfaceMassResidual (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigmaρs : ℝ)
    (ρs : (Fin 3 → ℝ) → ℝ) (vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (vsn ρLBulk vLn : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dtSigmaρs + vecSurfaceDiv (nField x) (fun y ↦ ρs y • vτ y) x +
    meanCurvature nField x * ρs x * vsn + ρLBulk * (vLn - vsn)

theorem surfaceMassResidual_def (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigmaρs : ℝ)
    (ρs : (Fin 3 → ℝ) → ℝ) (vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (vsn ρLBulk vLn : ℝ) (x : Fin 3 → ℝ) :
    surfaceMassResidual nField dtSigmaρs ρs vτ vsn ρLBulk vLn x =
      dtSigmaρs + vecSurfaceDiv (nField x) (fun y ↦ ρs y • vτ y) x +
        meanCurvature nField x * ρs x * vsn + ρLBulk * (vLn - vsn) := by rfl

@[simp, grind =] theorem surfaceMassResidual_apply (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (dtSigmaρs : ℝ) (ρs : (Fin 3 → ℝ) → ℝ) (vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (vsn ρLBulk vLn : ℝ) (x : Fin 3 → ℝ) :
    surfaceMassResidual nField dtSigmaρs ρs vτ vsn ρLBulk vLn x =
      dtSigmaρs + vecSurfaceDiv (nField x) (fun y ↦ ρs y • vτ y) x +
        meanCurvature nField x * ρs x * vsn + ρLBulk * (vLn - vsn) := by rfl

/-- Strong contact-line mass residual `∑_{i=1}^3 ρ^s_i (v^s_{i,τ} - v^c) ⬝ᵥ ν_i`. -/
def contactLineMassResidual (ρs : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
    (ν : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ρs i * dotProduct (vτ i - vc) (ν i)

theorem contactLineMassResidual_def (ρs : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
    (ν : Fin 3 → Fin 3 → ℝ) :
    contactLineMassResidual ρs vτ vc ν = ∑ i : Fin 3, ρs i * dotProduct (vτ i - vc) (ν i) := by rfl

@[simp, grind =] theorem contactLineMassResidual_apply (ρs : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) :
    contactLineMassResidual ρs vτ vc ν = ∑ i : Fin 3, ρs i * dotProduct (vτ i - vc) (ν i) := by rfl

/-- Immiscible liquid-solid boundary specialization: when the interfacial mass density `ρs` and its
normal time derivative vanish and `ρL ≠ 0`, vanishing of `surfaceMassResidual` together with
`IsSolidInterfaceNoFlux` implies `vLn = vsn` and `vsn = vS ⬝ᵥ n`. -/
theorem immiscible_normalVelocity_eq_of_surfaceMassResidual_eq_zero
    {nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs : (Fin 3 → ℝ) → ℝ}
    {vs vS : Fin 3 → ℝ} {ρL vLn : ℝ} {x : Fin 3 → ℝ}
    (hρs : ∀ y, ρs y = 0) (hρL : ρL ≠ 0)
    (hmass : surfaceMassResidual nField 0 ρs vτ (dotProduct vs (nField x)) ρL vLn x = 0)
    (hnoFlux : IsSolidInterfaceNoFlux vs vS (nField x)) :
    vLn = dotProduct vs (nField x) ∧ dotProduct vs (nField x) = dotProduct vS (nField x) := by
  have hflux0 : (fun y ↦ ρs y • vτ y) = fun _ ↦ (0 : Fin 3 → ℝ) := by
    funext y; simp [hρs y]
  rw [surfaceMassResidual_apply, hflux0, vecSurfaceDiv_const, hρs x] at hmass
  simp only [zero_add, mul_zero, zero_mul] at hmass
  have hv : vLn - dotProduct vs (nField x) = 0 := (mul_eq_zero.mp hmass).resolve_left hρL
  exact ⟨sub_eq_zero.mp hv, hnoFlux.dotProduct_eq⟩

private def eLp3 : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv

private lemma eLp3_apply (x : EuclideanSpace ℝ (Fin 3)) : eLp3 x = ofEuclidean3 x := by
  rw [ofEuclidean3_def]; rfl

private lemma eLp3_symm_apply (v : Fin 3 → ℝ) : eLp3.symm v = toEuclidean3 v := by
  rw [toEuclidean3_def]; rfl

private lemma eLp3_single (i : Fin 3) :
    eLp3 (EuclideanSpace.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  ext j; simp [eLp3, Pi.single_apply, eq_comm]

private lemma continuousOn_dotProduct3 {α : Type*} [TopologicalSpace α]
    {a b : α → (Fin 3 → ℝ)} {s : Set α} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x ↦ dotProduct (a x) (b x)) s := by
  have hfn : (fun x ↦ dotProduct (a x) (b x)) = fun x ↦ ∑ i : Fin 3, a x i * b x i := rfl
  rw [hfn]; simp_rw [Fin.sum_univ_three]
  exact (((continuousOn_pi.mp ha 0).mul (continuousOn_pi.mp hb 0)).add
    ((continuousOn_pi.mp ha 1).mul (continuousOn_pi.mp hb 1))).add
    ((continuousOn_pi.mp ha 2).mul (continuousOn_pi.mp hb 2))

private lemma divVec_toEuclidean3_comp {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u (ofEuclidean3 x)) :
    TauCeti.PDE.divVec (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) x =
      ambientDivVec u (ofEuclidean3 x) := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ eLp3.symm (u (eLp3 y))
  have hFeq : (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) = F := by
    funext y; simp [F, eLp3_apply, eLp3_symm_apply]
  have hu' : DifferentiableAt ℝ u (eLp3 x) := by rwa [eLp3_apply]
  have hF_diff : DifferentiableAt ℝ F x :=
    eLp3.symm.differentiableAt.comp x (hu'.comp x eLp3.differentiableAt)
  rw [hFeq, TauCeti.PDE.divVec_eq_sum_single hF_diff, ambientDivVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 3) ↦ F y i) = (fun z : Fin 3 → ℝ ↦ u z i) ∘ eLp3 :=
    rfl
  have hui : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ u z i) (eLp3 x) := differentiableAt_pi.mp hu' i
  have hcomp := (hui.hasFDerivAt.comp x eLp3.hasFDerivAt).fderiv
  rw [hcoord, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eLp3_single,
    eLp3_apply]

private lemma contDiffOn_tangentialComp {vs nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {W : Set (Fin 3 → ℝ)} (hvs : ContDiffOn ℝ 1 vs W) (hn : ContDiffOn ℝ 1 nField W) :
    ContDiffOn ℝ 1 (fun y ↦ tangentialComp (vs y) (nField y)) W := by
  have heq : (fun y ↦ tangentialComp (vs y) (nField y)) =
      fun y ↦ vs y - (∑ k : Fin 3, nField y k * vs y k) • nField y := by
    funext y; rw [tangentialComp_def, tangentProj_mulVec]; rfl
  rw [heq]
  have hdot : ContDiffOn ℝ 1 (fun y ↦ ∑ k : Fin 3, nField y k * vs y k) W := by
    simp_rw [Fin.sum_univ_three]
    exact (((contDiffOn_pi.mp hn 0).mul (contDiffOn_pi.mp hvs 0)).add
      ((contDiffOn_pi.mp hn 1).mul (contDiffOn_pi.mp hvs 1))).add
      ((contDiffOn_pi.mp hn 2).mul (contDiffOn_pi.mp hvs 2))
  exact hvs.sub (hdot.smul hn)

private lemma dotProduct_ambientGrad_decomp {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (w : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct w (ambientGrad φ x) =
      dotProduct (tangentialComp w n) (scalarTangentialGrad n φ x) +
        normalComp w n * dotProduct n (ambientGrad φ x) := by
  have hg : ambientGrad φ x =
      scalarTangentialGrad n φ x + dotProduct n (ambientGrad φ x) • n := by
    rw [scalarTangentialGrad_def, tangentProj_mulVec, sub_add_cancel]
  conv_lhs => rw [eq_tangentialComp_add_normalComp w n, hg]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_tangentialComp_normal hn, smul_zero, add_zero, smul_dotProduct,
    scalarTangentialGrad_def, dotProduct_self_tangentProj_mulVec hn, smul_zero, zero_add,
    ← scalarTangentialGrad_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    hn.dotProduct_self]
  ring

private lemma surfaceMeasure_eq_union_interfaces {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Γ₁ Γ₂ : Set (Fin 3 → ℝ)} (hΓ₂ : MeasurableSet Γ₂)
    (hfr : frontier Ω = ofEuclidean3 ⁻¹' (Γ₁ ∪ Γ₂))
    (hnull : euclideanSurfaceMeasure (Γ₁ ∩ Γ₂) = 0)
    {f : (Fin 3 → ℝ) → ℝ} (hf₁ : IntegrableOn f Γ₁ euclideanSurfaceMeasure)
    (hf₂ : IntegrableOn f Γ₂ euclideanSurfaceMeasure) :
    (∫ x, f (ofEuclidean3 x) ∂TauCeti.PDE.surfaceMeasure Ω) =
      (∫ y in Γ₁, f y ∂euclideanSurfaceMeasure) +
        ∫ y in Γ₂, f y ∂euclideanSurfaceMeasure := by
  have hdisj : AEDisjoint euclideanSurfaceMeasure Γ₁ Γ₂ := hnull
  have hunion := setIntegral_union₀ hdisj hΓ₂.nullMeasurableSet hf₁ hf₂
  rw [← hunion, setIntegral_euclideanSurfaceMeasure, TauCeti.PDE.surfaceMeasure_def]
  have hpre : (WithLp.ofLp ⁻¹' (Γ₁ ∪ Γ₂) : Set (EuclideanSpace ℝ (Fin 3))) = frontier Ω := by
    rw [hfr]; rfl
  rw [hpre]; rfl

private lemma curveIntegral_eq_of_zero_outside {dΓ C : Set (Fin 3 → ℝ)}
    (hdΓ : MeasurableSet dΓ) (hC : MeasurableSet C) (hsub : C ⊆ dΓ)
    {g φ : (Fin 3 → ℝ) → ℝ} (hφ0 : ∀ x ∈ dΓ \ C, φ x = 0) :
    (∫ x in dΓ, g x * φ x ∂euclideanCurveMeasure) =
      ∫ x in C, g x * φ x ∂euclideanCurveMeasure := by
  rw [← integral_indicator hdΓ, ← integral_indicator hC]
  congr 1; ext x
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem (hsub hxC), indicator_of_mem hxC]
  · rw [indicator_of_notMem hxC]
    by_cases hxd : x ∈ dΓ
    · rw [indicator_of_mem hxd, hφ0 x ⟨hxd, hxC⟩, mul_zero]
    · rw [indicator_of_notMem hxd]

private lemma continuousOn_ambientDivVec {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {W : Set (Fin 3 → ℝ)}
    (hW : IsOpen W) (hvL : ContDiffOn ℝ 1 vL W) : ContinuousOn (ambientDivVec vL) W := by
  have hc (i : Fin 3) : ContinuousOn (fun z ↦ fderiv ℝ (fun y ↦ vL y i) z (Pi.single i 1)) W :=
    (((contDiffOn_pi.mp hvL i).continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply
      continuousOn_const)
  rw [show ambientDivVec vL = fun z ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ vL y i) z (Pi.single i 1)
    from funext (ambientDivVec_apply vL)]
  simp_rw [Fin.sum_univ_three]; exact ((hc 0).add (hc 1)).add (hc 2)

/-- Bulk liquid spatial integration by parts on a compact smooth-boundary domain `ΩL ⊆ ℝ³` using
`TauCeti.PDE.gaussGreen_outward` (`2 ≤ 3`) and the liquid-inward unit normal
`boundaryInwardUnitNormal ΩL`. -/
theorem bulk_liquid_mass_ibp {ΩL : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL) {W : Set (Fin 3 → ℝ)}
    (hW : IsOpen W) (hsub : ΩL ⊆ ofEuclidean3 ⁻¹' W) (ρL : ℝ)
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {φ : (Fin 3 → ℝ) → ℝ}
    (hvL : ContDiffOn ℝ 1 vL W) (hφ : ContDiffOn ℝ 1 φ W) :
    (∫ x in ΩL, ρL * dotProduct (vL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) =
      -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
        ∫ x, ρL * dotProduct (vL (ofEuclidean3 x))
          (ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL x)) * φ (ofEuclidean3 x)
          ∂TauCeti.PDE.surfaceMeasure ΩL := by
  let u : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ (ρL * φ y) • vL y
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ eLp3.symm (u (eLp3 x))
  have hWE : IsOpen (ofEuclidean3 ⁻¹' W) := hW.preimage eLp3.continuous
  have hu_cd : ContDiffOn ℝ 1 u W := (contDiffOn_const.mul hφ).smul hvL
  have hF_cd : ContDiffOn ℝ 1 F (ofEuclidean3 ⁻¹' W) :=
    eLp3.symm.contDiff.comp_contDiffOn (hu_cd.comp eLp3.contDiff.contDiffOn fun _ h ↦ by
      rwa [eLp3_apply])
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩL hWE hsub hF_cd
  have hΩ_meas : MeasurableSet ΩL := hΩL.isClosed.measurableSet
  have hdiv_pt : ∀ x ∈ ΩL, TauCeti.PDE.divVec F x =
      ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x) +
        ρL * dotProduct (vL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x)) := fun x hx ↦ by
    have hxW : ofEuclidean3 x ∈ W := hsub hx
    have hφd := (hφ.contDiffAt (hW.mem_nhds hxW)).differentiableAt one_ne_zero
    have hvLd := (hvL.contDiffAt (hW.mem_nhds hxW)).differentiableAt one_ne_zero
    have hF_eq : F = fun y ↦ toEuclidean3 (u (ofEuclidean3 y)) := by
      funext y; simp [F, eLp3_apply, eLp3_symm_apply]
    let f : (Fin 3 → ℝ) → ℝ := fun y ↦ ρL * φ y
    have hfd : DifferentiableAt ℝ f (ofEuclidean3 x) := (differentiableAt_const ρL).fun_mul hφd
    have hucd : DifferentiableAt ℝ (fun y ↦ f y • vL y) (ofEuclidean3 x) := hfd.fun_smul hvLd
    have hd := divVec_toEuclidean3_comp (x := x) hucd
    change TauCeti.PDE.divVec (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) x = _ at hd
    rw [hF_eq, hd]
    change ambientDivVec (fun y ↦ f y • vL y) (ofEuclidean3 x) = _
    rw [ambientDivVec_smul hfd hvLd]
    have hgr : ambientGrad f (ofEuclidean3 x) = ρL • ambientGrad φ (ofEuclidean3 x) :=
      ambientGrad_smul ρL hφd
    simp only [f, hgr, dotProduct_smul, smul_eq_mul]; ring
  have hdiv_cont : ContinuousOn (fun x ↦ ambientDivVec vL (ofEuclidean3 x)) ΩL :=
    (continuousOn_ambientDivVec hW hvL).comp eLp3.continuous.continuousOn hsub
  have hgrad_cont : ContinuousOn (fun x ↦ ambientGrad φ (ofEuclidean3 x)) ΩL :=
    continuousOn_pi.mpr fun i ↦ ((hφ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply
      continuousOn_const).comp eLp3.continuous.continuousOn hsub
  have hint1 : IntegrableOn
      (fun x ↦ ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) ΩL :=
    ((continuousOn_const.mul hdiv_cont).mul
      (hφ.continuousOn.comp eLp3.continuous.continuousOn hsub)).integrableOn_compact hΩL.isCompact
  have hint2 : IntegrableOn
      (fun x ↦ ρL * dotProduct (vL (ofEuclidean3 x)) (ambientGrad φ (ofEuclidean3 x))) ΩL :=
    (continuousOn_const.mul (continuousOn_dotProduct3
      (hvL.continuousOn.comp eLp3.continuous.continuousOn hsub) hgrad_cont)).integrableOn_compact
      hΩL.isCompact
  rw [setIntegral_congr_fun hΩ_meas hdiv_pt, integral_add hint1 hint2] at hgg
  have hrhs : (∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ
      ∂TauCeti.PDE.surfaceMeasure ΩL) =
      -∫ x, ρL * dotProduct (vL (ofEuclidean3 x))
        (ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL x)) * φ (ofEuclidean3 x)
        ∂TauCeti.PDE.surfaceMeasure ΩL := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h1 : F x = toEuclidean3 ((ρL * φ (ofEuclidean3 x)) • vL (ofEuclidean3 x)) := by
      simp [F, u, eLp3_apply, eLp3_symm_apply, toEuclidean3_def]
    have hneg : ofEuclidean3 (-TauCeti.PDE.boundaryInwardUnitNormal ΩL x) =
        -ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL x) := rfl
    change ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal ΩL x⟫_ℝ = _
    rw [h1, ← toEuclidean3_ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩL x),
      inner_toEuclidean3_eq_dotProduct, TauCeti.PDE.boundaryOutwardUnitNormal_def, hneg,
      smul_dotProduct, dotProduct_neg, smul_eq_mul]; ring
  rw [hrhs] at hgg; linarith

/-- Rigid solid spatial integration by parts on `ΩS ⊆ ℝ³`: since `rigidVelocity U ω · t` is
divergence-free (`ambientDivVec_rigidVelocity_eq_zero`), only the outward boundary integral over
`surfaceMeasure ΩS` survives. -/
theorem solid_rigid_mass_ibp {ΩS : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS) {W : Set (Fin 3 → ℝ)}
    (hW : IsOpen W) (hsub : ΩS ⊆ ofEuclidean3 ⁻¹' W) (ρS : ℝ)
    (U ω : ℝ → (Fin 3 → ℝ)) (t : ℝ) {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ W) :
    (∫ x in ΩS, ρS * dotProduct (rigidVelocity U ω (ofEuclidean3 x) t)
        (ambientGrad φ (ofEuclidean3 x))) =
      ∫ x, ρS * dotProduct (rigidVelocity U ω (ofEuclidean3 x) t)
        (ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS x)) * φ (ofEuclidean3 x)
        ∂TauCeti.PDE.surfaceMeasure ΩS := by
  have hibp := bulk_liquid_mass_ibp hΩS hW hsub ρS (contDiff_rigidVelocity U ω t).contDiffOn hφ
  have hbulk0 : (∫ x in ΩS,
      ρS * ambientDivVec (fun y ↦ rigidVelocity U ω y t) (ofEuclidean3 x) * φ (ofEuclidean3 x)) =
      0 := setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
    rw [ambientDivVec_rigidVelocity_eq_zero, mul_zero, zero_mul]
  rw [hbulk0, neg_zero, zero_sub, ← integral_neg] at hibp
  refine hibp.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  have hneg : -ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩS x) =
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS x) := by
    rw [← TauCeti.PDE.neg_boundaryInwardUnitNormal ΩS x, ofEuclidean3_def, ofEuclidean3_def]; rfl
  change -(ρS * dotProduct (rigidVelocity U ω (ofEuclidean3 x) t)
      (ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩS x)) * φ (ofEuclidean3 x)) =
    ρS * dotProduct (rigidVelocity U ω (ofEuclidean3 x) t)
      (ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS x)) * φ (ofEuclidean3 x)
  rw [← hneg, dotProduct_neg]; ring

/-- Spatial integration by parts for the interfacial mass flux `∫_Γ ρ^s (v^s ⬝ᵥ ∇_x φ) dS` on a
compact oriented `C²` surface `(Γ, dΓ, nField, nBdry)`, decomposing `∇_x φ` into tangential and
normal parts and applying `surface_ibp_scalar_tangentialFlux`. -/
theorem interface_mass_ibp {Γ dΓ C : Set (Fin 3 → ℝ)}
    {nField nBdry vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs φ : (Fin 3 → ℝ) → ℝ}
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] (hΓW : Γ ⊆ W)
    (hC : MeasurableSet C) (hC_sub : C ⊆ dΓ) (hφ_bdry : ∀ x ∈ dΓ \ C, φ x = 0)
    (hn : ContDiffOn ℝ 1 nField W) (hρs : ContDiffOn ℝ 1 ρs W)
    (hvs : ContDiffOn ℝ 1 vs W) (hφ : ContDiffOn ℝ 1 φ W) :
    (∫ x in Γ, ρs x * dotProduct (vs x) (ambientGrad φ x) ∂euclideanSurfaceMeasure) =
      -(∫ x in Γ, vecSurfaceDiv (nField x)
          (fun y ↦ ρs y • tangentialComp (vs y) (nField y)) x * φ x ∂euclideanSurfaceMeasure) -
        (∫ x in C, ρs x * dotProduct (tangentialComp (vs x) (nField x)) (-nBdry x) * φ x
          ∂euclideanCurveMeasure) +
        ∫ x in Γ, ρs x * normalComp (vs x) (nField x) *
          dotProduct (nField x) (ambientGrad φ x) ∂euclideanSurfaceMeasure := by
  let vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ tangentialComp (vs y) (nField y)
  have hvτ : ContDiffOn ℝ 1 vτ W := contDiffOn_tangentialComp hvs hn
  have htan : ∀ x ∈ Γ, IsTangentialVec (nField x) (vτ x) := fun x hx ↦
    isTangentialVec_tangentialComp (hS.isUnitNormal_on_surface x hx) (vs x)
  have hΓ_meas := hS.measurableSet_surface
  have hdecomp : ∀ x ∈ Γ, ρs x * dotProduct (vs x) (ambientGrad φ x) =
      ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x) +
        ρs x * normalComp (vs x) (nField x) * dotProduct (nField x) (ambientGrad φ x) :=
    fun x hx ↦ by rw [dotProduct_ambientGrad_decomp (hS.isUnitNormal_on_surface x hx)]; ring
  have hgrad_cont : ContinuousOn (ambientGrad φ) Γ :=
    (continuousOn_pi.mpr fun i ↦
      (hφ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const).mono hΓW
  have hn_c := hn.continuousOn.mono hΓW
  have hvs_c := hvs.continuousOn.mono hΓW
  have hρ_c := hρs.continuousOn.mono hΓW
  have hint_tot : IntegrableOn (fun x ↦ ρs x * dotProduct (vs x) (ambientGrad φ x))
      Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn (hρ_c.mul (continuousOn_dotProduct3 hvs_c hgrad_cont))
  have hint_norm : IntegrableOn
      (fun x ↦ ρs x * normalComp (vs x) (nField x) * dotProduct (nField x) (ambientGrad φ x))
      Γ euclideanSurfaceMeasure := by
    have hnc : ContinuousOn (fun x ↦ normalComp (vs x) (nField x)) Γ := by
      have hfn : (fun x ↦ normalComp (vs x) (nField x)) =
          fun x ↦ dotProduct (vs x) (nField x) := funext fun x ↦ normalComp_apply _ _
      rw [hfn]; exact continuousOn_dotProduct3 hvs_c hn_c
    exact hS.integrableOn_surface_of_continuousOn
      ((hρ_c.mul hnc).mul (continuousOn_dotProduct3 hn_c hgrad_cont))
  have hint_tan : IntegrableOn
      (fun x ↦ ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x))
      Γ euclideanSurfaceMeasure :=
    (hint_tot.sub hint_norm).congr_fun (fun x hx ↦ by
      change ρs x * dotProduct (vs x) (ambientGrad φ x) -
          ρs x * normalComp (vs x) (nField x) * dotProduct (nField x) (ambientGrad φ x) =
        ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x)
      linarith [hdecomp x hx]) hΓ_meas
  rw [setIntegral_congr_fun hΓ_meas hdecomp, integral_add hint_tan hint_norm,
    surface_ibp_scalar_tangentialFlux (dΓ := dΓ) (nBdry := nBdry) hW hΓW hn hρs hvτ hφ htan,
    curveIntegral_eq_of_zero_outside hS.measurableSet_bdry hC hC_sub hφ_bdry]

/-- **Three-Phase Spatial Integration by Parts for the Weak Mass Flux `II`**: on compact smooth
domains `ΩL, ΩS ⊆ ℝ³` (`∂ΩL = S_face 0 ∪ S_face 1` with liquid-inward normal `nField`,
`∂ΩS = S_face 1 ∪ S_face 2` with solid-outward normal `nField` and rigid solid velocity
`rigidVelocity U ω · t`) and compact oriented `C²` interfaces `S_face` meeting along `C` with
inward conormal `ν_i = -nBdry_i`, `spatialMassFluxPairing` transforms into the bulk divergence,
interface normal-velocity, surface divergence, contact-line flux, and normal-derivative integrals.
-/
theorem spatialMassFluxPairing_eq_ibp
    {ΩL ΩS : Set (EuclideanSpace ℝ (Fin 3))} (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL)
    (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    {S_face dS_face : Fin 3 → Set (Fin 3 → ℝ)} {C : Set (Fin 3 → ℝ)}
    {nField nBdry vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs : Fin 3 → (Fin 3 → ℝ) → ℝ}
    [hSurf : ∀ i : Fin 3, IsCompactOrientedC2Surface (S_face i) (dS_face i) (nField i) (nBdry i)]
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hΩLW : ΩL ⊆ ofEuclidean3 ⁻¹' W) (hΩSW : ΩS ⊆ ofEuclidean3 ⁻¹' W)
    (hSW : ∀ i, S_face i ⊆ W)
    (hfrL : frontier ΩL = ofEuclidean3 ⁻¹' (S_face 0 ∪ S_face 1))
    (hfrS : frontier ΩS = ofEuclidean3 ⁻¹' (S_face 1 ∪ S_face 2))
    (hnullL : euclideanSurfaceMeasure (S_face 0 ∩ S_face 1) = 0)
    (hnullS : euclideanSurfaceMeasure (S_face 1 ∩ S_face 2) = 0)
    (hnL0 : ∀ x ∈ S_face 0,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField 0 x)
    (hnL1 : ∀ x ∈ S_face 1,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField 1 x)
    (hnS1 : ∀ x ∈ S_face 1,
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS (toEuclidean3 x)) = nField 1 x)
    (hnS2 : ∀ x ∈ S_face 2,
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS (toEuclidean3 x)) = nField 2 x)
    (hC : MeasurableSet C) (hC_sub : ∀ i, C ⊆ dS_face i)
    (ρL ρS : ℝ) (U ω : ℝ → (Fin 3 → ℝ)) (t : ℝ)
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {φ : (Fin 3 → ℝ) → ℝ}
    (hφ_bdry : ∀ i, ∀ x ∈ dS_face i \ C, φ x = 0)
    (hvL : ContDiffOn ℝ 1 vL W) (hφ : ContDiffOn ℝ 1 φ W)
    (hn : ∀ i, ContDiffOn ℝ 1 (nField i) W) (hρs : ∀ i, ContDiffOn ℝ 1 (ρs i) W)
    (hvs : ∀ i, ContDiffOn ℝ 1 (vs i) W) :
    let vS : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ rigidVelocity U ω y t
    spatialMassFluxPairing ΩL ΩS S_face ρL ρS vL vS ρs vs φ =
      -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
        ((∫ x in S_face 0, ρL * normalComp (vL x) (nField 0 x) * φ x ∂euclideanSurfaceMeasure) +
          ∫ x in S_face 1, ρL * normalComp (vL x) (nField 1 x) * φ x ∂euclideanSurfaceMeasure) +
        ((∫ x in S_face 1, ρS * normalComp (vS x) (nField 1 x) * φ x ∂euclideanSurfaceMeasure) +
          ∫ x in S_face 2, ρS * normalComp (vS x) (nField 2 x) * φ x ∂euclideanSurfaceMeasure) -
        ∑ i : Fin 3,
          ((∫ x in S_face i, vecSurfaceDiv (nField i x)
              (fun y ↦ ρs i y • tangentialComp (vs i y) (nField i y)) x * φ x
              ∂euclideanSurfaceMeasure) +
            (∫ x in C, ρs i x * dotProduct (tangentialComp (vs i x) (nField i x)) (-nBdry i x) *
              φ x ∂euclideanCurveMeasure) -
            ∫ x in S_face i, ρs i x * normalComp (vs i x) (nField i x) *
              dotProduct (nField i x) (ambientGrad φ x) ∂euclideanSurfaceMeasure) := by
  intro vS
  rw [spatialMassFluxPairing_apply, bulk_liquid_mass_ibp hΩL hW hΩLW ρL hvL hφ,
    solid_rigid_mass_ibp hΩS hW hΩSW ρS U ω t hφ]
  have hbdry_split (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (nB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (ρ : ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hv : ContDiffOn ℝ 1 v W)
      {i₁ i₂ : Fin 3} (hfr : frontier Ω = ofEuclidean3 ⁻¹' (S_face i₁ ∪ S_face i₂))
      (hnull : euclideanSurfaceMeasure (S_face i₁ ∩ S_face i₂) = 0)
      (hn₁ : ∀ x ∈ S_face i₁, ofEuclidean3 (nB (toEuclidean3 x)) = nField i₁ x)
      (hn₂ : ∀ x ∈ S_face i₂, ofEuclidean3 (nB (toEuclidean3 x)) = nField i₂ x) :
      (∫ x, ρ * dotProduct (v (ofEuclidean3 x)) (ofEuclidean3 (nB x)) * φ (ofEuclidean3 x)
          ∂TauCeti.PDE.surfaceMeasure Ω) =
        (∫ y in S_face i₁, ρ * normalComp (v y) (nField i₁ y) * φ y ∂euclideanSurfaceMeasure) +
          ∫ y in S_face i₂, ρ * normalComp (v y) (nField i₂ y) * φ y ∂euclideanSurfaceMeasure := by
    let f : (Fin 3 → ℝ) → ℝ :=
      fun y ↦ ρ * dotProduct (v y) (ofEuclidean3 (nB (toEuclidean3 y))) * φ y
    have hf_int (j : Fin 3)
        (hnj : ∀ x ∈ S_face j, ofEuclidean3 (nB (toEuclidean3 x)) = nField j x) :
        IntegrableOn f (S_face j) euclideanSurfaceMeasure :=
      ((hSurf j).integrableOn_surface_of_continuousOn
        (((continuousOn_const (c := ρ)).mul (continuousOn_dotProduct3
          (hv.continuousOn.mono (hSW j)) ((hn j).continuousOn.mono (hSW j)))).mul
          (hφ.continuousOn.mono (hSW j)))).congr_fun
        (fun y hy ↦ by
          dsimp only [Pi.mul_apply, f]; rw [hnj y hy]) (hSurf j).measurableSet_surface
    have h := surfaceMeasure_eq_union_interfaces (hSurf i₂).measurableSet_surface hfr hnull
      (hf_int i₁ hn₁) (hf_int i₂ hn₂)
    simp only [f, toEuclidean3_ofEuclidean3] at h
    rw [h]
    congr 1
    · exact setIntegral_congr_fun (hSurf i₁).measurableSet_surface fun y hy ↦ by
        simp only [hn₁ y hy, normalComp_apply]
    · exact setIntegral_congr_fun (hSurf i₂).measurableSet_surface fun y hy ↦ by
        simp only [hn₂ y hy, normalComp_apply]
  rw [hbdry_split ΩL (TauCeti.PDE.boundaryInwardUnitNormal ΩL) ρL vL hvL hfrL hnullL hnL0 hnL1,
    hbdry_split ΩS (TauCeti.PDE.boundaryOutwardUnitNormal ΩS) ρS
      (fun y ↦ rigidVelocity U ω y t) (contDiff_rigidVelocity U ω t).contDiffOn
      hfrS hnullS hnS1 hnS2]
  have hsurf_i (i : Fin 3) := interface_mass_ibp (dΓ := dS_face i) (nBdry := nBdry i)
    hW (hSW i) hC (hC_sub i) (hφ_bdry i) (hn i) (hρs i) (hvs i) hφ
  simp_rw [hsurf_i]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring

section WeakMassSpatial
variable (ΩL : Set (EuclideanSpace ℝ (Fin 3))) (S_face : Fin 3 → Set (Fin 3 → ℝ))
  (C : Set (Fin 3 → ℝ)) (nField ν : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρL : ℝ)
  (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigmaρs ρs : Fin 3 → (Fin 3 → ℝ) → ℝ)
  (vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (vc : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (φ : (Fin 3 → ℝ) → ℝ)

/-- Spatial-slice weak mass residual pairing combining the bulk liquid divergence on `ΩL`, the
three interfacial mass residuals on `S_face`, and the contact-line mass residual on `C`. -/
def weakMassResidualSpatial : ℝ :=
  -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
    (∑ i : Fin 3, ∫ x in S_face i,
      surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
        (fun y ↦ tangentialComp (vs i y) (nField i y))
        (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
        (normalComp (vL x) (nField i x)) x * φ x ∂euclideanSurfaceMeasure) -
    ∫ x in C, contactLineMassResidual (fun i ↦ ρs i x)
      (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) * φ x
      ∂euclideanCurveMeasure

theorem weakMassResidualSpatial_def :
    weakMassResidualSpatial ΩL S_face C nField ν ρL vL dtSigmaρs ρs vs vc φ =
      -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
        (∑ i : Fin 3, ∫ x in S_face i,
          surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
            (fun y ↦ tangentialComp (vs i y) (nField i y))
            (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
            (normalComp (vL x) (nField i x)) x * φ x ∂euclideanSurfaceMeasure) -
        ∫ x in C, contactLineMassResidual (fun i ↦ ρs i x)
          (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) * φ x
          ∂euclideanCurveMeasure := by rfl

@[simp, grind =] theorem weakMassResidualSpatial_apply :
    weakMassResidualSpatial ΩL S_face C nField ν ρL vL dtSigmaρs ρs vs vc φ =
      -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
        (∑ i : Fin 3, ∫ x in S_face i,
          surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
            (fun y ↦ tangentialComp (vs i y) (nField i y))
            (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
            (normalComp (vL x) (nField i x)) x * φ x ∂euclideanSurfaceMeasure) -
        ∫ x in C, contactLineMassResidual (fun i ↦ ρs i x)
          (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) * φ x
          ∂euclideanCurveMeasure := by rfl
end WeakMassSpatial

/-- **Exact Moving-Interface Weak Mass Residual Identity**: combining the spatial integration by
parts of `II` with the moving-domain boundary transport terms (`±∫_{∂Ω} ρ v^s_n φ`), the moving-
surface transport terms
(`-∫_{S_i} (∂_t^Σ ρ^s_i + κ_Σ ρ^s_i v^s_{i,n}) φ + ∫_C ρ^s_i (v^c ⬝ᵥ ν_i) φ`),
and `IsSolidInterfaceNoFlux` on `S_face 1, S_face 2` eliminates `ρ^S` and yields
`weakMassResidualSpatial`. -/
theorem weakMassResidual_rearrangement
    {ΩL ΩS : Set (EuclideanSpace ℝ (Fin 3))} (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL)
    (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    {S_face dS_face : Fin 3 → Set (Fin 3 → ℝ)} {C : Set (Fin 3 → ℝ)}
    {nField nBdry vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {dtSigmaρs ρs : Fin 3 → (Fin 3 → ℝ) → ℝ} {vc : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hSurf : ∀ i : Fin 3, IsCompactOrientedC2Surface (S_face i) (dS_face i) (nField i) (nBdry i)]
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hΩLW : ΩL ⊆ ofEuclidean3 ⁻¹' W) (hΩSW : ΩS ⊆ ofEuclidean3 ⁻¹' W)
    (hSW : ∀ i, S_face i ⊆ W)
    (hfrL : frontier ΩL = ofEuclidean3 ⁻¹' (S_face 0 ∪ S_face 1))
    (hfrS : frontier ΩS = ofEuclidean3 ⁻¹' (S_face 1 ∪ S_face 2))
    (hnullL : euclideanSurfaceMeasure (S_face 0 ∩ S_face 1) = 0)
    (hnullS : euclideanSurfaceMeasure (S_face 1 ∩ S_face 2) = 0)
    (hnL0 : ∀ x ∈ S_face 0,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField 0 x)
    (hnL1 : ∀ x ∈ S_face 1,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField 1 x)
    (hnS1 : ∀ x ∈ S_face 1,
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS (toEuclidean3 x)) = nField 1 x)
    (hnS2 : ∀ x ∈ S_face 2,
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS (toEuclidean3 x)) = nField 2 x)
    (hC : MeasurableSet C) (hC_sub : ∀ i, C ⊆ dS_face i)
    (ρL ρS : ℝ) (U ω : ℝ → (Fin 3 → ℝ)) (t : ℝ)
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {φ : (Fin 3 → ℝ) → ℝ}
    (hφ_bdry : ∀ i, ∀ x ∈ dS_face i \ C, φ x = 0)
    (hvL : ContDiffOn ℝ 1 vL W) (hφ : ContDiffOn ℝ 1 φ W)
    (hn : ∀ i, ContDiffOn ℝ 1 (nField i) W) (hρs : ∀ i, ContDiffOn ℝ 1 (ρs i) W)
    (hvs : ∀ i, ContDiffOn ℝ 1 (vs i) W)
    (hdt_cont : ∀ i, ContinuousOn (dtSigmaρs i) (S_face i)) (hvc_cont : ContinuousOn vc W)
    (hnoFlux1 : ∀ x ∈ S_face 1,
      IsSolidInterfaceNoFlux (vs 1 x) (rigidVelocity U ω x t) (nField 1 x))
    (hnoFlux2 : ∀ x ∈ S_face 2,
      IsSolidInterfaceNoFlux (vs 2 x) (rigidVelocity U ω x t) (nField 2 x)) :
    let vS : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ rigidVelocity U ω y t
    let ν : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun i x ↦ -nBdry i x
    ((∫ x in S_face 0, ρL * normalComp (vs 0 x) (nField 0 x) * φ x ∂euclideanSurfaceMeasure) +
      ∫ x in S_face 1, ρL * normalComp (vs 1 x) (nField 1 x) * φ x ∂euclideanSurfaceMeasure) -
      ((∫ x in S_face 1, ρS * normalComp (vs 1 x) (nField 1 x) * φ x ∂euclideanSurfaceMeasure) +
        ∫ x in S_face 2, ρS * normalComp (vs 2 x) (nField 2 x) * φ x ∂euclideanSurfaceMeasure) -
      (∑ i : Fin 3,
        ((∫ x in S_face i, (dtSigmaρs i x + meanCurvature (nField i) x * ρs i x *
            normalComp (vs i x) (nField i x)) * φ x ∂euclideanSurfaceMeasure) -
          (∫ x in C, ρs i x * dotProduct (vc x) (ν i x) * φ x ∂euclideanCurveMeasure) +
          ∫ x in S_face i, ρs i x * normalComp (vs i x) (nField i x) *
            dotProduct (nField i x) (ambientGrad φ x) ∂euclideanSurfaceMeasure)) +
      spatialMassFluxPairing ΩL ΩS S_face ρL ρS vL vS ρs vs φ =
      weakMassResidualSpatial ΩL S_face C nField ν ρL vL dtSigmaρs ρs vs vc φ := by
  intro vS ν
  rw [spatialMassFluxPairing_eq_ibp (dS_face := dS_face) (nBdry := nBdry)
    hΩL hΩS hW hΩLW hΩSW hSW hfrL hfrS hnullL hnullS
    hnL0 hnL1 hnS1 hnS2 hC hC_sub ρL ρS U ω t hφ_bdry hvL hφ hn hρs hvs]
  have hS1_eq :
      (∫ x in S_face 1, ρS * normalComp (vS x) (nField 1 x) * φ x ∂euclideanSurfaceMeasure) =
        ∫ x in S_face 1, ρS * normalComp (vs 1 x) (nField 1 x) * φ x ∂euclideanSurfaceMeasure :=
    setIntegral_congr_fun (hSurf 1).measurableSet_surface fun x hx ↦ by
      rw [normalComp_apply, normalComp_apply, (hnoFlux1 x hx).dotProduct_eq]
  have hS2_eq :
      (∫ x in S_face 2, ρS * normalComp (vS x) (nField 2 x) * φ x ∂euclideanSurfaceMeasure) =
        ∫ x in S_face 2, ρS * normalComp (vs 2 x) (nField 2 x) * φ x ∂euclideanSurfaceMeasure :=
    setIntegral_congr_fun (hSurf 2).measurableSet_surface fun x hx ↦ by
      rw [normalComp_apply, normalComp_apply, (hnoFlux2 x hx).dotProduct_eq]
  rw [hS1_eq, hS2_eq]
  have hφ_c (i : Fin 3) : ContinuousOn φ (S_face i) := hφ.continuousOn.mono (hSW i)
  have hvsn_c (i : Fin 3) : ContinuousOn (fun x ↦ normalComp (vs i x) (nField i x)) (S_face i) := by
    have hfn : (fun x ↦ normalComp (vs i x) (nField i x)) =
        fun x ↦ dotProduct (vs i x) (nField i x) := funext fun _ ↦ normalComp_apply _ _
    rw [hfn]
    exact continuousOn_dotProduct3 ((hvs i).continuousOn.mono (hSW i))
      ((hn i).continuousOn.mono (hSW i))
  have hvLn_c (i : Fin 3) : ContinuousOn (fun x ↦ normalComp (vL x) (nField i x)) (S_face i) := by
    have hfn : (fun x ↦ normalComp (vL x) (nField i x)) =
        fun x ↦ dotProduct (vL x) (nField i x) := funext fun _ ↦ normalComp_apply _ _
    rw [hfn]
    exact continuousOn_dotProduct3 (hvL.continuousOn.mono (hSW i))
      ((hn i).continuousOn.mono (hSW i))
  have hsurf_comb (i : Fin 3) :
      (∫ x in S_face i, (dtSigmaρs i x + meanCurvature (nField i) x * ρs i x *
          normalComp (vs i x) (nField i x)) * φ x ∂euclideanSurfaceMeasure) +
        (∫ x in S_face i, vecSurfaceDiv (nField i x)
          (fun y ↦ ρs i y • tangentialComp (vs i y) (nField i y)) x * φ x
          ∂euclideanSurfaceMeasure) +
        (∫ x in S_face i, liquidInterfaceFactor ρL i *
          (normalComp (vL x) (nField i x) - normalComp (vs i x) (nField i x)) * φ x
          ∂euclideanSurfaceMeasure) =
      ∫ x in S_face i, surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
        (fun y ↦ tangentialComp (vs i y) (nField i y))
        (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
        (normalComp (vL x) (nField i x)) x * φ x ∂euclideanSurfaceMeasure := by
    have hmc_c : ContinuousOn (meanCurvature (nField i)) (S_face i) := by
      rw [show meanCurvature (nField i) = fun x ↦ vecSurfaceDiv (nField i x) (nField i) x
        from funext (meanCurvature_eq_vecSurfaceDiv (nField i))]
      exact (continuousOn_vecSurfaceDiv_of_contDiffOn hW (hn i).continuousOn (hn i)).mono (hSW i)
    have hint1 : IntegrableOn (fun x ↦ (dtSigmaρs i x + meanCurvature (nField i) x * ρs i x *
        normalComp (vs i x) (nField i x)) * φ x) (S_face i) euclideanSurfaceMeasure :=
      (hSurf i).integrableOn_surface_of_continuousOn
        (((hdt_cont i).add ((hmc_c.mul ((hρs i).continuousOn.mono (hSW i))).mul
          (hvsn_c i))).mul (hφ_c i))
    have hint2 : IntegrableOn (fun x ↦ vecSurfaceDiv (nField i x)
        (fun y ↦ ρs i y • tangentialComp (vs i y) (nField i y)) x * φ x)
        (S_face i) euclideanSurfaceMeasure :=
      (hSurf i).integrableOn_surface_of_continuousOn
        (((continuousOn_vecSurfaceDiv_of_contDiffOn hW (hn i).continuousOn
          ((hρs i).smul (contDiffOn_tangentialComp (hvs i) (hn i)))).mono (hSW i)).mul (hφ_c i))
    have hint3 : IntegrableOn (fun x ↦ liquidInterfaceFactor ρL i *
        (normalComp (vL x) (nField i x) - normalComp (vs i x) (nField i x)) * φ x)
        (S_face i) euclideanSurfaceMeasure :=
      (hSurf i).integrableOn_surface_of_continuousOn
        ((continuousOn_const.mul ((hvLn_c i).sub (hvsn_c i))).mul (hφ_c i))
    rw [← integral_add hint1 hint2]
    exact (integral_add (hint1.add hint2) hint3).symm.trans (setIntegral_congr_fun
      (hSurf i).measurableSet_surface fun x _ ↦ by
        dsimp only [Pi.add_apply]; rw [surfaceMassResidual_apply]; ring)
  have hjump (i : Fin 3) (hfac : liquidInterfaceFactor ρL i = ρL) :
      (∫ x in S_face i, ρL * normalComp (vL x) (nField i x) * φ x ∂euclideanSurfaceMeasure) -
        (∫ x in S_face i, ρL * normalComp (vs i x) (nField i x) * φ x ∂euclideanSurfaceMeasure) =
      ∫ x in S_face i, liquidInterfaceFactor ρL i *
        (normalComp (vL x) (nField i x) - normalComp (vs i x) (nField i x)) * φ x
        ∂euclideanSurfaceMeasure := by
    have hiL : IntegrableOn (fun x ↦ ρL * normalComp (vL x) (nField i x) * φ x)
        (S_face i) euclideanSurfaceMeasure :=
      (hSurf i).integrableOn_surface_of_continuousOn
        ((continuousOn_const.mul (hvLn_c i)).mul (hφ_c i))
    have his : IntegrableOn (fun x ↦ ρL * normalComp (vs i x) (nField i x) * φ x)
        (S_face i) euclideanSurfaceMeasure :=
      (hSurf i).integrableOn_surface_of_continuousOn
        ((continuousOn_const.mul (hvsn_c i)).mul (hφ_c i))
    rw [← integral_sub hiL his, hfac]
    exact setIntegral_congr_fun (hSurf i).measurableSet_surface fun x _ ↦ by ring
  have hj0 := hjump 0 (by simp [liquidInterfaceFactor_apply])
  have hj1 := hjump 1 (by simp [liquidInterfaceFactor_apply])
  have hj2 : (∫ x in S_face 2, liquidInterfaceFactor ρL 2 *
      (normalComp (vL x) (nField 2 x) - normalComp (vs 2 x) (nField 2 x)) * φ x
      ∂euclideanSurfaceMeasure) = 0 := by simp [liquidInterfaceFactor_apply]
  have hcl_comb : (∑ i : Fin 3,
      ((∫ x in C, ρs i x * dotProduct (tangentialComp (vs i x) (nField i x)) (ν i x) * φ x
          ∂euclideanCurveMeasure) -
        ∫ x in C, ρs i x * dotProduct (vc x) (ν i x) * φ x ∂euclideanCurveMeasure)) =
      ∫ x in C, contactLineMassResidual (fun i ↦ ρs i x)
        (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) * φ x
        ∂euclideanCurveMeasure := by
    let g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x ↦
      ρs i x * dotProduct (tangentialComp (vs i x) (nField i x) - vc x) (ν i x) * φ x
    have hterm (i : Fin 3) : IntegrableOn (g i) C euclideanCurveMeasure ∧
        ((∫ x in C, ρs i x * dotProduct (tangentialComp (vs i x) (nField i x)) (ν i x) * φ x
            ∂euclideanCurveMeasure) -
          ∫ x in C, ρs i x * dotProduct (vc x) (ν i x) * φ x ∂euclideanCurveMeasure =
          ∫ x in C, g i x ∂euclideanCurveMeasure) := by
      have hi_bdry (w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hw : ContinuousOn w (S_face i)) :
          IntegrableOn (fun x ↦ ρs i x * dotProduct (w x) (ν i x) * φ x)
            C euclideanCurveMeasure :=
        ((hSurf i).integrableOn_bdry_dotProduct_conormal hC (hC_sub i)
          ((((hρs i).continuousOn.mono (hSW i)).mul (hφ_c i)).smul hw)).neg.congr_fun
          (fun x _ ↦ by
            change -(dotProduct ((ρs i x * φ x) • w x) (nBdry i x)) = _
            rw [smul_dotProduct, smul_eq_mul, ← neg_mul]; simp only [ν, dotProduct_neg]; ring) hC
      have hi1 := hi_bdry _ ((contDiffOn_tangentialComp (hvs i) (hn i)).continuousOn.mono (hSW i))
      have hi2 := hi_bdry vc (hvc_cont.mono (hSW i))
      refine ⟨(hi1.sub hi2).congr_fun (fun x _ ↦ by
        change ρs i x * dotProduct (tangentialComp (vs i x) (nField i x)) (ν i x) * φ x -
            ρs i x * dotProduct (vc x) (ν i x) * φ x = g i x
        dsimp only [g]; rw [sub_dotProduct]; ring) hC, ?_⟩
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun hC fun x _ ↦ by dsimp only [g]; rw [sub_dotProduct]; ring
    simp_rw [(hterm _).2]
    rw [Fin.sum_univ_three, ← integral_add (hterm 0).1 (hterm 1).1]
    exact (integral_add ((hterm 0).1.add (hterm 1).1) (hterm 2).1).symm.trans
      (setIntegral_congr_fun hC fun x _ ↦ by
        dsimp only [Pi.add_apply, g]; rw [contactLineMassResidual_apply, Fin.sum_univ_three]; ring)
  have hsum_surf := (hsurf_comb 0).symm
  have hsum_surf1 := (hsurf_comb 1).symm
  have hsum_surf2 := (hsurf_comb 2).symm
  rw [weakMassResidualSpatial_apply, ← hcl_comb]
  simp only [Fin.sum_univ_three] at hsum_surf hsum_surf1 hsum_surf2 ⊢
  linarith [hsum_surf, hsum_surf1, hsum_surf2, hj0, hj1, hj2]

/-- **Strong Mass Equations Imply Vanishing Weak Mass Residual**: whenever bulk liquid
incompressibility, all three interfacial mass balances, and the contact-line mass balance hold,
`weakMassResidualSpatial` vanishes identically for every test function `φ`. -/
theorem weakMassResidualSpatial_eq_zero_of_strong
    {ΩL : Set (EuclideanSpace ℝ (Fin 3))} {S_face : Fin 3 → Set (Fin 3 → ℝ)} {C : Set (Fin 3 → ℝ)}
    {nField ν : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρL : ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {dtSigmaρs ρs : Fin 3 → (Fin 3 → ℝ) → ℝ} {vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {vc : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΩL : IsIncompressibleBulk vL (ofEuclidean3 '' ΩL))
    (hSface : ∀ i : Fin 3, ∀ x ∈ S_face i,
      surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
        (fun y ↦ tangentialComp (vs i y) (nField i y))
        (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
        (normalComp (vL x) (nField i x)) x = 0)
    (hC : ∀ x ∈ C, contactLineMassResidual (fun i ↦ ρs i x)
      (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) = 0)
    (φ : (Fin 3 → ℝ) → ℝ) :
    weakMassResidualSpatial ΩL S_face C nField ν ρL vL dtSigmaρs ρs vs vc φ = 0 := by
  have hbulk : (∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [hΩL (ofEuclidean3 x) ⟨x, hx, rfl⟩, mul_zero, zero_mul]
  have hsurf (i : Fin 3) : (∫ x in S_face i,
      surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
        (fun y ↦ tangentialComp (vs i y) (nField i y))
        (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
        (normalComp (vL x) (nField i x)) x * φ x ∂euclideanSurfaceMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hSface i x hx, zero_mul]
  have hcl : (∫ x in C,
      contactLineMassResidual (fun i ↦ ρs i x)
        (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) * φ x
      ∂euclideanCurveMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hC x hx, zero_mul]
  rw [weakMassResidualSpatial_apply, hbulk, hcl]
  simp only [hsurf 0, hsurf 1, hsurf 2, Fin.sum_univ_three, add_zero, neg_zero, sub_self]

private lemma euclideanSurfaceMeasure_inter_ball_pos
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ Γ) {r : ℝ} (hr : 0 < r) :
    0 < euclideanSurfaceMeasure (Γ ∩ ofEuclidean3 '' ball (toEuclidean3 x₀) r) := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  have hx' : x₀ ∈ ⋃ i : A.ι,
      WithLp.ofLp '' (A.chart i '' closedParamBox (A.lower i) (A.upper i)) :=
    A.cover_surface ▸ hx₀
  rcases mem_iUnion.mp hx' with ⟨i, _, ⟨ξ₀, hξ₀, rfl⟩, rfl⟩
  have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
    (A.contDiffOn_chart i).of_le (by norm_num)
  let σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := A.chart i
  have hcont_at : ContinuousAt σ ξ₀ :=
    (hσ1.contDiffAt ((A.isOpen_openDom i).mem_nhds (A.closedBox_subset i hξ₀))).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_at r hr
  have hcl : ξ₀ ∈ closure (openParamBox (A.lower i) (A.upper i)) := by
    rwa [closure_openParamBox_eq_closedParamBox (A.lower_lt_upper i)]
  obtain ⟨ξ₁, hξ₁_box, _⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  have hbox_open : IsOpen (openParamBox (A.lower i) (A.upper i)) := isOpen_openParamBox _ _
  obtain ⟨ε₀, hε₀, hball_box⟩ := Metric.isOpen_iff.mp hbox_open ξ₁ hξ₁_box
  have hdist1 : dist ξ₁ ξ₀ < δ := by rwa [dist_comm]
  set ε : ℝ := min ε₀ (δ - dist ξ₁ ξ₀) / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ (sub_pos.mpr hdist1))
  let a' : Fin 2 → ℝ := fun α ↦ ξ₁ α - ε / 2
  let b' : Fin 2 → ℝ := fun α ↦ ξ₁ α + ε / 2
  have hlt' : ∀ α, a' α < b' α := fun α ↦ by dsimp only [a', b']; linarith
  have hbox_sub_ball : closedParamBox a' b' ⊆ ball ξ₁ (2 * ε) := fun ζ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ ↦ by
    dsimp only [a', b'] at h0l h0u h1l h1u
    have hs (k : Fin 2) (hk : |ζ k - ξ₁ k| ≤ ε / 2) : ‖(ζ - ξ₁) k‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq.mpr (by rw [abs_of_pos (half_pos hε)]; exact hk)
    have hsq : dist ζ ξ₁ ^ 2 ≤ ε ^ 2 / 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 := hs 0 (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h1 := hs 1 (abs_le.mpr ⟨by linarith, by linarith⟩); linarith
    exact mem_ball.mpr (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith))
  have hbox_cl : closedParamBox a' b' ⊆ openParamBox (A.lower i) (A.upper i) := fun ζ hζ ↦
    hball_box (mem_ball.mpr ((mem_ball.mp (hbox_sub_ball hζ)).trans_le
      (by dsimp only [ε]; linarith [min_le_left ε₀ (δ - dist ξ₁ ξ₀)])))
  have hbox_orig := (openParamBox_subset_closedParamBox a' b').trans hbox_cl
  have hbox_map : openParamBox a' b' ⊆ σ ⁻¹' ball (σ ξ₀) r := fun ζ hζ ↦
    hδ_ball ((dist_triangle ζ ξ₁ ξ₀).trans_lt (by
      have hd1 := mem_ball.mp (hbox_sub_ball (openParamBox_subset_closedParamBox a' b' hζ))
      have hd2 : 2 * ε ≤ δ - dist ξ₁ ξ₀ := by
        dsimp only [ε]; linarith [min_le_right ε₀ (δ - dist ξ₁ ξ₀)]
      linarith))
  have hsub_set : WithLp.ofLp '' (σ '' openParamBox a' b') ⊆
      Γ ∩ ofEuclidean3 '' ball (toEuclidean3 (ofEuclidean3 (σ ξ₀))) r := by
    rintro _ ⟨y, ⟨ζ, hζ, rfl⟩, rfl⟩
    refine ⟨?_, σ ζ, hbox_map hζ, rfl⟩
    rw [A.cover_surface]
    exact mem_iUnion.mpr
      ⟨i, σ ζ, ⟨ζ, openParamBox_subset_closedParamBox _ _ (hbox_orig hζ), rfl⟩, rfl⟩
  have hdiff : ∀ ζ ∈ openParamBox a' b', DifferentiableAt ℝ σ ζ := fun ζ hζ ↦
    (hσ1.contDiffAt ((A.isOpen_openDom i).mem_nhds (A.closedBox_subset i
      (openParamBox_subset_closedParamBox _ _ (hbox_orig hζ))))).differentiableAt one_ne_zero
  have hreg : ∀ ζ ∈ openParamBox a' b', ParametricSurface.surfaceAreaElement σ ζ ≠ 0 := fun ζ hζ ↦
    (ParametricSurface.surfaceAreaElement_ne_zero_iff σ ζ).mpr
      (A.normalCross_ne_zero i ζ (A.closedBox_subset i
        (openParamBox_subset_closedParamBox _ _ (hbox_orig hζ))))
  have hint_pos :
      0 < ∫ _ in WithLp.ofLp '' (σ '' openParamBox a' b'), (1 : ℝ) ∂euclideanSurfaceMeasure := by
    rw [setIntegral_euclideanSurfaceMeasure, preimage_image_eq _ (WithLp.ofLp_injective 2),
      ParametricSurface.integral_image_eq_integral_mul_surfaceAreaElement
        (measurableSet_openParamBox a' b') hdiff hreg ((A.injOn_openBox i).mono hbox_orig)]
    simp only [one_mul]
    have hpt (β : Fin 2) :
        ContinuousOn (fun ζ ↦ ParametricSurface.paramTangent σ ζ β) (closedParamBox a' b') :=
      ((hσ1.continuousOn_fderiv_of_isOpen (A.isOpen_openDom i) le_rfl).mono
        (hbox_cl.trans ((openParamBox_subset_closedParamBox _ _).trans
          (A.closedBox_subset i)))).clm_apply continuousOn_const
    have hI (γ δ : Fin 2) :
        ContinuousOn (fun ζ ↦ ParametricSurface.firstFundForm σ ζ γ δ) (closedParamBox a' b') :=
      (hpt γ).inner (hpt δ)
    have hdet : ContinuousOn (fun ζ ↦ (ParametricSurface.firstFundForm σ ζ).det)
        (closedParamBox a' b') := by
      simp_rw [Matrix.det_fin_two]; exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
    have harea : ContinuousOn (ParametricSurface.surfaceAreaElement σ) (closedParamBox a' b') := by
      rw [show ParametricSurface.surfaceAreaElement σ =
          fun ζ ↦ √((ParametricSurface.firstFundForm σ ζ).det) from
        funext (ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm σ)]
      exact Real.continuous_sqrt.comp_continuousOn hdet
    have hint_open : IntegrableOn (ParametricSurface.surfaceAreaElement σ) (openParamBox a' b') :=
      (harea.integrableOn_compact (isCompact_closedParamBox a' b')).mono_set
        (openParamBox_subset_closedParamBox a' b')
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ζ ↦ ParametricSurface.surfaceAreaElement_nonneg σ ζ) hint_open]
    exact lt_of_lt_of_le ((isOpen_openParamBox a' b').measure_pos volume
      (nonempty_openParamBox hlt')) (measure_mono fun ζ hζ ↦ ⟨hreg ζ hζ, hζ⟩)
  have hne : euclideanSurfaceMeasure (WithLp.ofLp '' (σ '' openParamBox a' b')) ≠ 0 := fun h0 ↦ by
    rw [setIntegral_measure_zero _ h0] at hint_pos; exact lt_irrefl 0 hint_pos
  have hsub' : WithLp.ofLp '' (σ '' openParamBox a' b') ⊆
      Γ ∩ ofEuclidean3 '' ball (toEuclidean3 (A.chart i ξ₀).ofLp) r := by
    simpa [σ, ofEuclidean3_def, toEuclidean3_def] using hsub_set
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono hsub')

private lemma mk_bump_testFn (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ s * bump (toEuclidean3 y)
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ofEuclidean3 '' closedBall x₀ r := by
  intro bump φ
  have hcd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (bump ∘ eLp3.symm) :=
      (bump.contDiff (n := (⊤ : ℕ∞))).comp (eLp3.symm.contDiff)
    simpa only [φ, Function.comp_def, eLp3_symm_apply] using contDiff_const.mul hcomp
  have hsupp : support φ ⊆ ofEuclidean3 '' closedBall x₀ r := fun y hy ↦ by
    refine ⟨toEuclidean3 y, ?_, rfl⟩
    by_contra hnot
    have h0 : bump (toEuclidean3 y) = 0 :=
      bump.zero_of_le_dist (by simpa [mem_closedBall] using (not_le.mp hnot).le)
    exact hy (by simp [φ, h0])
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall x₀ r).image eLp3.continuous) hsupp,
    closure_minimal hsupp ((isCompact_closedBall x₀ r).image eLp3.continuous).isClosed⟩

private lemma eq_zero_of_bump_setIntegral_eq_zero {μ : Measure (Fin 3 → ℝ)} {S : Set (Fin 3 → ℝ)}
    (hS_cpt : IsCompact S) (hS_meas : MeasurableSet S) (hS_lt : μ S < ⊤)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn g S) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ S)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hpos : ∀ r > 0, 0 < μ (S ∩ ofEuclidean3 '' ball (toEuclidean3 x₀) r))
    (hloc : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ x in S, g x * φ x ∂μ) = 0) :
    g x₀ = 0 := by
  by_contra hne
  set s : ℝ := if g x₀ < 0 then 1 else -1
  have hsg : s * g x₀ < 0 := by
    by_cases h : g x₀ < 0
    · simp [s, h]
    · simp [s, h, lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)]
  have hs_abs : |s| = 1 := by by_cases h : g x₀ < 0 <;> simp [s, h]
  set c : ℝ := -(s * g x₀) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp (hU.preimage eLp3.continuous) (toEuclidean3 x₀)
    (by simpa [eLp3_apply] using hx₀U)
  obtain ⟨r₂, hr₂, hclose⟩ := Metric.continuousOn_iff.mp hg x₀ hx₀ c hc
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  let bump : ContDiffBump (toEuclidean3 x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ s * bump (toEuclidean3 y)
  obtain ⟨hφ_cd, hφ_cs, hφ_ts⟩ := mk_bump_testFn (toEuclidean3 x₀) hr s
  have hts_U : tsupport φ ⊆ U := hφ_ts.trans fun y ⟨z, hz, hy⟩ ↦ by
    rw [← hy, ← eLp3_apply]
    exact hsub₁ ((mem_closedBall.mp hz).trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le
      (min_le_left _ _)))
  have hint_eq : (∫ x in S, s * g x * bump (toEuclidean3 x) ∂μ) = 0 := by
    rw [show (fun x ↦ s * g x * bump (toEuclidean3 x)) = fun x ↦ g x * φ x from
      funext fun x ↦ by simp [φ]; ring]
    exact hloc φ hφ_cd hφ_cs hts_U
  have hg_int : IntegrableOn (fun x ↦ s * g x * bump (toEuclidean3 x)) S μ :=
    ((continuousOn_const.mul hg).mul
      (bump.continuous.comp eLp3.symm.continuous).continuousOn).integrableOn_of_subset_isCompact
      hS_cpt hS_meas Subset.rfl hS_lt.ne
  let S₀ : Set (Fin 3 → ℝ) := S ∩ ofEuclidean3 '' ball (toEuclidean3 x₀) (r / 2)
  have hS₀_meas : MeasurableSet S₀ := hS_meas.inter
    (eLp3.toHomeomorph.isOpenMap _ Metric.isOpen_ball).measurableSet
  let ind : (Fin 3 → ℝ) → ℝ := S₀.indicator fun _ ↦ -c
  have hle : (fun x ↦ s * g x * bump (toEuclidean3 x)) ≤ᵐ[μ.restrict S] ind := by
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hle_pt : dist (toEuclidean3 x) (toEuclidean3 x₀) < r → s * g x ≤ -c := fun hd ↦ by
      have hd_pi : dist x x₀ < r := by
        have hle1 : dist x x₀ ≤ dist (toEuclidean3 x) (toEuclidean3 x₀) := by
          rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro k; simpa [toEuclidean3_def] using PiLp.norm_apply_le (toEuclidean3 (x - x₀)) k
        exact hle1.trans_lt hd
      have h1 := hclose x hx (hd_pi.trans ((half_lt_self (lt_min hr₁ hr₂)).trans_le
        (min_le_right _ _)))
      rw [Real.dist_eq] at h1
      have h2 : |s * g x - s * g x₀| < c := by rw [← mul_sub, abs_mul, hs_abs, one_mul]; exact h1
      dsimp only [c] at h2 ⊢; linarith [(abs_lt.mp h2).2]
    dsimp only [ind]
    by_cases hxh : x ∈ S₀
    · have hb : toEuclidean3 x ∈ ball (toEuclidean3 x₀) (r / 2) := by
        rcases hxh.2 with ⟨z, hz, hzx⟩; rwa [← hzx, toEuclidean3_ofEuclidean3]
      rw [indicator_of_mem hxh, bump.one_of_mem_closedBall (ball_subset_closedBall hb), mul_one]
      exact hle_pt ((mem_ball.mp hb).trans (half_lt_self hr))
    · rw [indicator_of_notMem hxh]
      by_cases hxr : dist (toEuclidean3 x) (toEuclidean3 x₀) < r
      · exact mul_nonpos_of_nonpos_of_nonneg ((hle_pt hxr).trans (by linarith)) bump.nonneg
      · rw [bump.zero_of_le_dist (not_lt.mp hxr), mul_zero]
  have hint_ind : (∫ x in S, ind x ∂μ) = -c * (μ S₀).toReal := by
    dsimp only [ind]; rw [setIntegral_indicator hS₀_meas,
      inter_eq_self_of_subset_right inter_subset_left, setIntegral_const, smul_eq_mul,
      measureReal_def, mul_comm]
  have hS₀_pos : 0 < (μ S₀).toReal :=
    ENNReal.toReal_pos (hpos (r / 2) (half_pos hr)).ne'
      ((measure_mono inter_subset_left).trans_lt hS_lt).ne
  have hint_ind_ok : IntegrableOn ind S μ :=
    ((integrableOn_const (C := -c) (s := S) (hs := hS_lt.ne)).indicator hS₀_meas).congr_fun
      (fun _ _ ↦ rfl) hS_meas
  exact ((integral_mono_ae hg_int hint_ind_ok hle).trans_lt
    (hint_ind.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hS₀_pos))).ne hint_eq

private lemma duBoisReymond_bulk
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn (fun x ↦ g (ofEuclidean3 x)) Ω)
    (hort : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ ofEuclidean3 '' interior Ω →
      (∫ x in Ω, g (ofEuclidean3 x) * φ (ofEuclidean3 x)) = 0) :
    ∀ x ∈ Ω, g (ofEuclidean3 x) = 0 := by
  let μΩ : Measure (Fin 3 → ℝ) := Measure.map eLp3 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hemb : MeasurableEmbedding eLp3 := eLp3.toHomeomorph.measurableEmbedding
  have hint : ∀ x₀ ∈ interior Ω, g (ofEuclidean3 x₀) = 0 := fun x₀ hx₀ ↦ by
    let S : Set (Fin 3 → ℝ) := ofEuclidean3 '' Ω
    have hS_eq : S = eLp3 '' Ω := rfl
    have hS_cpt : IsCompact S := hΩ.isCompact.image eLp3.continuous
    have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
    have hS_lt : μΩ S < ⊤ := by
      rw [Measure.map_apply hemb.measurable hS_meas, hS_eq, preimage_image_eq _ eLp3.injective]
      exact hΩ.isBounded.measure_lt_top
    have hg' : ContinuousOn g S := hg.comp eLp3.symm.continuous.continuousOn (by
      rintro _ ⟨z, hz, rfl⟩; change eLp3.symm (eLp3 z) ∈ Ω; rwa [eLp3.symm_apply_apply])
    have hU : IsOpen (ofEuclidean3 '' interior Ω) :=
      eLp3.toHomeomorph.isOpenMap _ isOpen_interior
    have hpos : ∀ r > 0, 0 < μΩ (S ∩ ofEuclidean3 '' ball (toEuclidean3 (ofEuclidean3 x₀)) r) := by
      intro r hr
      obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      have hsub_im : eLp3 '' ball x₀ (min r r₁) ⊆
          S ∩ ofEuclidean3 '' ball (toEuclidean3 (ofEuclidean3 x₀)) r := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨y, interior_subset (hsub₁ ((mem_ball.mp hy).trans_le (min_le_right _ _))), rfl⟩,
          ⟨y, (mem_ball.mp hy).trans_le (min_le_left _ _), rfl⟩⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub_im)
      change 0 < (Measure.map (⇑eLp3) volume) (eLp3 '' ball x₀ (min r r₁))
      rw [hemb.map_apply, preimage_image_eq _ eLp3.injective]
      exact Metric.measure_ball_pos volume x₀ (lt_min hr hr₁)
    refine eq_zero_of_bump_setIntegral_eq_zero hS_cpt hS_meas hS_lt hg'
      ⟨x₀, interior_subset hx₀, rfl⟩ hU ⟨x₀, hx₀, rfl⟩ hpos fun φ hφ_cd hφ_cs hφ_ts ↦ ?_
    have him : (∫ y in S, g y * φ y ∂μΩ) = ∫ x in Ω, g (ofEuclidean3 x) * φ (ofEuclidean3 x) := by
      change (∫ y in S, g y * φ y ∂Measure.map (⇑eLp3) volume) = _
      rw [hemb.setIntegral_map, hS_eq, preimage_image_eq _ eLp3.injective]
      exact setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ rfl
    rw [him]; exact hort φ hφ_cd hφ_cs hφ_ts
  intro x hx; rw [← hΩ.closure_interior] at hx; by_contra hne
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hg x (hΩ.closure_interior ▸ hx))
    |g (ofEuclidean3 x)| (abs_pos.mpr hne)
  obtain ⟨y, hy_int, hy_dist⟩ := Metric.mem_closure_iff.mp hx δ hδ
  have h1 := hclose (interior_subset hy_int) (by rwa [dist_comm])
  rw [hint y hy_int, dist_zero_left] at h1; exact lt_irrefl _ h1

private lemma continuousOn_surfaceMassResidual {S W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hSW : S ⊆ W) {nField vL vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {dtSigmaρs ρs : (Fin 3 → ℝ) → ℝ}
    {ρL : ℝ} {i : Fin 3} (hvL : ContDiffOn ℝ 1 vL W) (hn : ContDiffOn ℝ 1 nField W)
    (hρs : ContDiffOn ℝ 1 ρs W) (hvs : ContDiffOn ℝ 1 vs W) (hdt : ContinuousOn dtSigmaρs S) :
    ContinuousOn (fun x ↦ surfaceMassResidual nField (dtSigmaρs x) ρs
      (fun y ↦ tangentialComp (vs y) (nField y)) (normalComp (vs x) (nField x))
      (liquidInterfaceFactor ρL i) (normalComp (vL x) (nField x)) x) S := by
  have hflux_c1 : ContDiffOn ℝ 1 (fun y ↦ ρs y • tangentialComp (vs y) (nField y)) W :=
    hρs.smul (contDiffOn_tangentialComp hvs hn)
  have hdiv_c' : ContinuousOn (fun x ↦ vecSurfaceDiv (nField x)
      (fun y ↦ ρs y • tangentialComp (vs y) (nField y)) x) S :=
    (continuousOn_vecSurfaceDiv_of_contDiffOn hW hn.continuousOn hflux_c1).mono hSW
  have hmc_c : ContinuousOn (meanCurvature nField) S := by
    have hfn : meanCurvature nField = fun x ↦ vecSurfaceDiv (nField x) nField x :=
      funext (meanCurvature_eq_vecSurfaceDiv nField)
    rw [hfn]; exact (continuousOn_vecSurfaceDiv_of_contDiffOn hW hn.continuousOn hn).mono hSW
  have hvsn_c : ContinuousOn (fun x ↦ normalComp (vs x) (nField x)) S := by
    have hfn : (fun x ↦ normalComp (vs x) (nField x)) = fun x ↦ dotProduct (vs x) (nField x) :=
      funext fun _ ↦ normalComp_apply _ _
    rw [hfn]; exact continuousOn_dotProduct3 (hvs.continuousOn.mono hSW) (hn.continuousOn.mono hSW)
  have hvLn_c : ContinuousOn (fun x ↦ normalComp (vL x) (nField x)) S := by
    have hfn : (fun x ↦ normalComp (vL x) (nField x)) = fun x ↦ dotProduct (vL x) (nField x) :=
      funext fun _ ↦ normalComp_apply _ _
    rw [hfn]; exact continuousOn_dotProduct3 (hvL.continuousOn.mono hSW) (hn.continuousOn.mono hSW)
  have hfn : (fun x ↦ surfaceMassResidual nField (dtSigmaρs x) ρs
      (fun y ↦ tangentialComp (vs y) (nField y)) (normalComp (vs x) (nField x))
      (liquidInterfaceFactor ρL i) (normalComp (vL x) (nField x)) x) =
      fun x ↦ dtSigmaρs x + vecSurfaceDiv (nField x)
        (fun y ↦ ρs y • tangentialComp (vs y) (nField y)) x +
        meanCurvature nField x * ρs x * normalComp (vs x) (nField x) +
        liquidInterfaceFactor ρL i *
          (normalComp (vL x) (nField x) - normalComp (vs x) (nField x)) :=
    funext fun x ↦ surfaceMassResidual_apply _ _ _ _ _ _ _ x
  rw [hfn]
  exact ((hdt.add hdiv_c').add ((hmc_c.mul (hρs.continuousOn.mono hSW)).mul hvsn_c)).add
    (continuousOn_const.mul (hvLn_c.sub hvsn_c))

/-- **Converse Weak-to-Strong Mass Localization (Du Bois–Reymond)**: if `weakMassResidualSpatial`
vanishes for all smooth compactly supported test functions `φ`, then bulk liquid incompressibility
holds throughout `ΩL`, all three interfacial mass residuals vanish everywhere on `S_face i`, and
the contact-line mass residual vanishes everywhere on `C`. -/
theorem strong_mass_of_weakMassResidualSpatial_eq_zero
    {ΩL : Set (EuclideanSpace ℝ (Fin 3))} (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL)
    {S_face dS_face : Fin 3 → Set (Fin 3 → ℝ)} {C : Set (Fin 3 → ℝ)}
    {nField ν : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hSurf : ∀ i : Fin 3,
      IsCompactOrientedC2Surface (S_face i) (dS_face i) (nField i) (fun x ↦ -ν i x)]
    {ρL : ℝ} (hρL : ρL ≠ 0) {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {dtSigmaρs ρs : Fin 3 → (Fin 3 → ℝ) → ℝ}
    {vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {vc : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hΩLW : ΩL ⊆ ofEuclidean3 ⁻¹' W) (hSW : ∀ i, S_face i ⊆ W)
    (hnull_inter : ∀ i j, i ≠ j → euclideanSurfaceMeasure (S_face i ∩ S_face j) = 0)
    (hC : MeasurableSet C) (hC_bdry : ∀ i, C ⊆ dS_face i) (hC_closed : IsClosed C)
    (hC_pos : ∀ x₀ ∈ C, ∀ r > 0,
      0 < euclideanCurveMeasure (C ∩ ofEuclidean3 '' ball (toEuclidean3 x₀) r))
    (hdisj_L : ∀ i : Fin 3, Disjoint (ofEuclidean3 '' interior ΩL) (S_face i))
    (hdisj_LC : Disjoint (ofEuclidean3 '' interior ΩL) C)
    (hvL_c1 : ContDiffOn ℝ 1 vL W) (hn_c1 : ∀ i, ContDiffOn ℝ 1 (nField i) W)
    (hρs_c1 : ∀ i, ContDiffOn ℝ 1 (ρs i) W) (hvs_c1 : ∀ i, ContDiffOn ℝ 1 (vs i) W)
    (hdt_cont : ∀ i, ContinuousOn (dtSigmaρs i) (S_face i))
    (hν_cont : ∀ i, ContinuousOn (ν i) C) (hvc_cont : ContinuousOn vc C)
    (hweak : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      weakMassResidualSpatial ΩL S_face C nField ν ρL vL dtSigmaρs ρs vs vc φ = 0) :
    IsIncompressibleBulk vL (ofEuclidean3 '' ΩL) ∧
      (∀ i : Fin 3, ∀ x ∈ S_face i,
        surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
          (fun y ↦ tangentialComp (vs i y) (nField i y))
          (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
          (normalComp (vL x) (nField i x)) x = 0) ∧
      (∀ x ∈ C, contactLineMassResidual (fun i ↦ ρs i x)
        (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) = 0) := by
  have hC_sub : ∀ i, C ⊆ S_face i := fun i ↦ (hC_bdry i).trans (hSurf i).bdry_subset_surface
  have hC_cpt : IsCompact C := (hSurf 0).isCompact_surface.of_isClosed_subset hC_closed (hC_sub 0)
  have hC_lt : euclideanCurveMeasure C < ⊤ :=
    (measure_mono (hC_bdry 0)).trans_lt (hSurf 0).euclideanCurveMeasure_lt_top
  have hC_surf_null : euclideanSurfaceMeasure C = 0 := by
    have h1 : (μH[1] : Measure (EuclideanSpace ℝ (Fin 3))) (WithLp.ofLp ⁻¹' C) ≠ ∞ := by
      have hlt := hC_lt
      rw [euclideanCurveMeasure_apply, Measure.euclideanHausdorffMeasure_one] at hlt
      exact hlt.ne
    rw [euclideanSurfaceMeasure_apply, Measure.euclideanHausdorffMeasure_eq_zero_iff, Nat.cast_two]
    exact (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2)
      (WithLp.ofLp ⁻¹' C)).resolve_right h1
  let gBulk : (Fin 3 → ℝ) → ℝ := fun z ↦ ρL * ambientDivVec vL z
  have hdiv_c : ContinuousOn (fun x ↦ gBulk (ofEuclidean3 x)) ΩL :=
    continuousOn_const.mul ((continuousOn_ambientDivVec hW hvL_c1).comp
      eLp3.continuous.continuousOn hΩLW)
  let resS (i : Fin 3) (x : (Fin 3 → ℝ)) : ℝ :=
    surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
      (fun y ↦ tangentialComp (vs i y) (nField i y))
      (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
      (normalComp (vL x) (nField i x)) x
  have hres_cont (i : Fin 3) : ContinuousOn (resS i) (S_face i) :=
    continuousOn_surfaceMassResidual hW (hSW i) hvL_c1 (hn_c1 i) (hρs_c1 i) (hvs_c1 i)
      (hdt_cont i)
  have hsurf_ts (i : Fin 3) {φ : (Fin 3 → ℝ) → ℝ} (hφ : ∀ x ∈ S_face i, x ∉ tsupport φ) :
      (∫ x in S_face i, resS i x * φ x ∂euclideanSurfaceMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hφ x hx), mul_zero]
  have hcl_ts {φ : (Fin 3 → ℝ) → ℝ} (hφ : ∀ x ∈ C, x ∉ tsupport φ) :
      (∫ x in C, contactLineMassResidual (fun i ↦ ρs i x)
        (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) * φ x
        ∂euclideanCurveMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hφ x hx), mul_zero]
  have hbulk_zero : ∀ x ∈ ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) = 0 :=
    duBoisReymond_bulk hΩL hdiv_c fun φ hφ_cd hφ_cs hφ_ts ↦ by
      have hw := hweak φ hφ_cd hφ_cs
      have hs (i : Fin 3) := hsurf_ts i fun x hx htx ↦ (hdisj_L i).le_bot ⟨hφ_ts htx, hx⟩
      have hc := hcl_ts fun x hx htx ↦ hdisj_LC.le_bot ⟨hφ_ts htx, hx⟩
      change -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
          (∑ i : Fin 3, ∫ x in S_face i, resS i x * φ x ∂euclideanSurfaceMeasure) - _ = 0 at hw
      rw [hc, Finset.sum_eq_zero (fun i _ ↦ hs i), sub_zero, sub_zero, neg_eq_zero] at hw
      exact hw
  have hbulk_incomp : IsIncompressibleBulk vL (ofEuclidean3 '' ΩL) := by
    rintro _ ⟨x, hx, rfl⟩; exact (mul_eq_zero.mp (hbulk_zero x hx)).resolve_left hρL
  have hbulk_drop (φ : (Fin 3 → ℝ) → ℝ) :
      (∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbulk_zero x hx, zero_mul]
  have hsurf_int_zero : ∀ i : Fin 3,
      ∀ x ∈ S_face i \ ((⋃ j ∈ Finset.univ.erase i, S_face j) ∪ C), resS i x = 0 := fun i x₀ hx₀ ↦
    eq_zero_of_bump_setIntegral_eq_zero (hSurf i).isCompact_surface
      (hSurf i).measurableSet_surface (hSurf i).euclideanSurfaceMeasure_lt_top (hres_cont i) hx₀.1
      ((isClosed_biUnion_finset fun j _ ↦ (hSurf j).isCompact_surface.isClosed).union
        hC_closed).isOpen_compl hx₀.2
      (fun r hr ↦ euclideanSurfaceMeasure_inter_ball_pos (hS := hSurf i) hx₀.1 hr)
      fun φ hφ_cd hφ_cs hφ_ts ↦ by
        have hw := hweak φ hφ_cd hφ_cs
        have hother (j : Fin 3) (hji : j ≠ i) := hsurf_ts j fun x hx htx ↦
          (hφ_ts htx) (Or.inl (mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hx))
        have hc := hcl_ts fun x hx htx ↦ (hφ_ts htx) (Or.inr hx)
        change -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
            (∑ j : Fin 3, ∫ x in S_face j, resS j x * φ x ∂euclideanSurfaceMeasure) - _ = 0 at hw
        rw [hbulk_drop, hc, neg_zero, zero_sub, sub_zero, neg_eq_zero,
          Finset.sum_eq_single i (fun j _ hji ↦ hother j hji)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hw
        exact hw
  have hsurf_ae (i : Fin 3) : ∀ᵐ x ∂euclideanSurfaceMeasure, x ∈ S_face i → resS i x = 0 := by
    have hnull_bad :
        euclideanSurfaceMeasure ((⋃ j ∈ Finset.univ.erase i, S_face i ∩ S_face j) ∪ C) = 0 :=
      measure_union_null ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj ↦
        hnull_inter i j (Finset.ne_of_mem_erase hj).symm) hC_surf_null
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull_bad
    push Not at hx
    by_cases hxC : x ∈ C
    · exact Or.inr hxC
    · by_cases hxj : ∃ j ∈ Finset.univ.erase i, x ∈ S_face j
      · rcases hxj with ⟨j, hj, hxj⟩; exact Or.inl (mem_biUnion hj ⟨hx.1, hxj⟩)
      · push Not at hxj
        exact absurd (hsurf_int_zero i x ⟨hx.1, fun hmem ↦ hmem.elim (fun h1 ↦ by
          rcases mem_iUnion₂.mp h1 with ⟨j, hj, hxj'⟩; exact hxj j hj hxj') hxC⟩) hx.2
  have hsurf_all : ∀ i : Fin 3, ∀ x ∈ S_face i, resS i x = 0 := fun i x₀ hx₀ ↦
    eq_zero_of_bump_setIntegral_eq_zero (hSurf i).isCompact_surface
      (hSurf i).measurableSet_surface (hSurf i).euclideanSurfaceMeasure_lt_top
      (hres_cont i) hx₀ isOpen_univ (mem_univ x₀)
      (fun r hr ↦ euclideanSurfaceMeasure_inter_ball_pos (hS := hSurf i) hx₀ hr)
      fun φ _ _ _ ↦ setIntegral_eq_zero_of_ae_eq_zero <| by
        filter_upwards [hsurf_ae i] with x hx hxi; rw [hx hxi, zero_mul]
  refine ⟨hbulk_incomp, hsurf_all, fun x₀ hx₀ ↦ ?_⟩
  let gcl : (Fin 3 → ℝ) → ℝ := fun x ↦ contactLineMassResidual (fun i ↦ ρs i x)
    (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x)
  have hcont_cl : ContinuousOn gcl C := by
    have hρ_c (i : Fin 3) := ((hρs_c1 i).continuousOn.mono (hSW i)).mono (hC_sub i)
    have hvτ_c (i : Fin 3) :=
      ((contDiffOn_tangentialComp (hvs_c1 i) (hn_c1 i)).continuousOn.mono (hSW i)).mono (hC_sub i)
    have hdot_c (i : Fin 3) := continuousOn_dotProduct3 ((hvτ_c i).sub hvc_cont) (hν_cont i)
    rw [show gcl = fun x ↦ ∑ i : Fin 3, ρs i x *
        dotProduct (tangentialComp (vs i x) (nField i x) - vc x) (ν i x) from rfl]
    simp_rw [Fin.sum_univ_three]
    exact (((hρ_c 0).mul (hdot_c 0)).add ((hρ_c 1).mul (hdot_c 1))).add ((hρ_c 2).mul (hdot_c 2))
  refine eq_zero_of_bump_setIntegral_eq_zero hC_cpt hC hC_lt hcont_cl hx₀ isOpen_univ
    (mem_univ x₀) (hC_pos x₀ hx₀) fun φ hφ_cd hφ_cs _ ↦ ?_
  have hw := hweak φ hφ_cd hφ_cs
  have hsurf_drop (i : Fin 3) : (∫ x in S_face i, resS i x * φ x ∂euclideanSurfaceMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hsurf_all i x hx, zero_mul]
  change -(∫ x in ΩL, ρL * ambientDivVec vL (ofEuclidean3 x) * φ (ofEuclidean3 x)) -
      (∑ i : Fin 3, ∫ x in S_face i, resS i x * φ x ∂euclideanSurfaceMeasure) - _ = 0 at hw
  rw [hbulk_drop, Finset.sum_eq_zero (fun i _ ↦ hsurf_drop i), neg_zero, sub_zero,
    zero_sub, neg_eq_zero] at hw
  exact hw

/-- **Weak–Strong Mass Conservation Equivalence**: under the standing geometric and `C¹`
regularity hypotheses, `weakMassResidualSpatial` vanishes for all `φ ∈ C_c^∞(ℝ³)` if and only if
the strong bulk, interfacial, and contact-line mass conservation equations hold everywhere on `ΩL`,
`S_face i`, and `C`. -/
theorem weakMassResidualSpatial_forall_eq_zero_iff_strong
    {ΩL : Set (EuclideanSpace ℝ (Fin 3))} (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL)
    {S_face dS_face : Fin 3 → Set (Fin 3 → ℝ)} {C : Set (Fin 3 → ℝ)}
    {nField ν : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hSurf : ∀ i : Fin 3,
      IsCompactOrientedC2Surface (S_face i) (dS_face i) (nField i) (fun x ↦ -ν i x)]
    {ρL : ℝ} (hρL : ρL ≠ 0) {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {dtSigmaρs ρs : Fin 3 → (Fin 3 → ℝ) → ℝ}
    {vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {vc : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hΩLW : ΩL ⊆ ofEuclidean3 ⁻¹' W) (hSW : ∀ i, S_face i ⊆ W)
    (hnull_inter : ∀ i j, i ≠ j → euclideanSurfaceMeasure (S_face i ∩ S_face j) = 0)
    (hC : MeasurableSet C) (hC_bdry : ∀ i, C ⊆ dS_face i) (hC_closed : IsClosed C)
    (hC_pos : ∀ x₀ ∈ C, ∀ r > 0,
      0 < euclideanCurveMeasure (C ∩ ofEuclidean3 '' ball (toEuclidean3 x₀) r))
    (hdisj_L : ∀ i : Fin 3, Disjoint (ofEuclidean3 '' interior ΩL) (S_face i))
    (hdisj_LC : Disjoint (ofEuclidean3 '' interior ΩL) C)
    (hvL_c1 : ContDiffOn ℝ 1 vL W) (hn_c1 : ∀ i, ContDiffOn ℝ 1 (nField i) W)
    (hρs_c1 : ∀ i, ContDiffOn ℝ 1 (ρs i) W) (hvs_c1 : ∀ i, ContDiffOn ℝ 1 (vs i) W)
    (hdt_cont : ∀ i, ContinuousOn (dtSigmaρs i) (S_face i))
    (hν_cont : ∀ i, ContinuousOn (ν i) C) (hvc_cont : ContinuousOn vc C) :
    (∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      weakMassResidualSpatial ΩL S_face C nField ν ρL vL dtSigmaρs ρs vs vc φ = 0) ↔
    (IsIncompressibleBulk vL (ofEuclidean3 '' ΩL) ∧
      (∀ i : Fin 3, ∀ x ∈ S_face i,
        surfaceMassResidual (nField i) (dtSigmaρs i x) (ρs i)
          (fun y ↦ tangentialComp (vs i y) (nField i y))
          (normalComp (vs i x) (nField i x)) (liquidInterfaceFactor ρL i)
          (normalComp (vL x) (nField i x)) x = 0) ∧
      (∀ x ∈ C, contactLineMassResidual (fun i ↦ ρs i x)
        (fun i ↦ tangentialComp (vs i x) (nField i x)) (vc x) (fun i ↦ ν i x) = 0)) :=
  ⟨strong_mass_of_weakMassResidualSpatial_eq_zero hΩL hρL hW hΩLW hSW hnull_inter hC hC_bdry
    hC_closed hC_pos hdisj_L hdisj_LC hvL_c1 hn_c1 hρs_c1 hvs_c1 hdt_cont hν_cont hvc_cont,
    fun ⟨h1, h2, h3⟩ φ _ _ ↦ weakMassResidualSpatial_eq_zero_of_strong h1 h2 h3 φ⟩

end MassConservation

end Papers.arxiv_2112_12406
