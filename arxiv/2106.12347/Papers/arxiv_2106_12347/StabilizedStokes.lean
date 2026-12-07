module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Immersed Nitsche–Ghost–Skeleton Stokes Flow for Carotid Arteries

Continuum PDE, mass conservation, Nitsche consistency/erratum analysis, and analytical Poiseuille
benchmarks for Sections 5.2.1 and 5.2.2 (`2Dstokes.tex` and `3Dstokes.tex`) of `arXiv:2106.12347`.
See `Papers.arxiv_2106_12347.StokesStabilization` for the discrete Hilbert-space stabilization
forms, coercivity above `4 * C_tr < β`, coarse-kernel well-posedness, and the equal-order `k = 2`
`C¹`-spline finite-element witness.

## Main declarations

- `StabilizedStokes.stokesViscousStress`, `StabilizedStokes.stokesCauchyStress`,
  `StabilizedStokes.immersedDirichletWall`, `StabilizedStokes.IsStrongCarotidStokesOn`,
  `StabilizedStokes.stokesBoundaryFlux`, `StabilizedStokes.stokesOutflowFlux_eq_neg_inflowFlux`,
  `StabilizedStokes.stokesOutflowFlux_twoBranch_eq_neg_inflowFlux`.
- `StabilizedStokes.stokesNitscheContA`, `StabilizedStokes.stokesPaperContB`,
  `StabilizedStokes.stokesNitscheContB`, `StabilizedStokes.stokesContL`,
  `StabilizedStokes.outerNormal_eq_of_forall_inner_lt`,
  `StabilizedStokes.stokesNitscheCont_consistent`,
  `StabilizedStokes.not_stokesPaperCont_consistent_unitSquare`,
  `StabilizedStokes.stokesNitscheCont_consistent_unitSquare`,
  `StabilizedStokes.stokesNitscheCont_pureDirichlet_singular_component`.
- `StabilizedStokes.poiseuille2DVelocity`, `StabilizedStokes.poiseuille2DPressure`,
  `StabilizedStokes.poiseuille2D_strongStokes`, `StabilizedStokes.poiseuille2D_flux`,
  `StabilizedStokes.hagenPoiseuille3DVelocity`, `StabilizedStokes.hagenPoiseuille3DPressure`,
  `StabilizedStokes.hagenPoiseuille3D_strongStokes`, `StabilizedStokes.hagenPoiseuille3D_flux`,
  `StabilizedStokes.hagenPoiseuille3D_stenotic_flux_bounds`.

## Source correspondence

Corresponds to `chapters/2Dstokes.tex`,
`chapters/3Dstokes.tex`, and shared notation in
`chapters/immersogeometric_formulation.tex`.
The strong boundary conditions on `\partial \mathcal{A}_0` and `\partial \mathcal{A}_{\bar{p}}`
denote the active outflow and inflow parts of `\partial \Omega \cap \partial \mathcal{A}`, modeled
by disjoint boundary subsets `Γ0` and `ΓpBar`. In the stenotic Hagen–Poiseuille comparison, the
cylindrical pipe formula yields `Q = π R⁴ Δp / (8 μ L) ≈ 199.1 mm³/s` (matching `≈ 200 mm³/s`),
while `≈ 1.3 m/s` refers to the mean velocity over the wider segmented stenotic cross-section.

## Formalization notes

- **Nitsche pressure boundary coupling in the weak formulation (`2Dstokes.tex`)**: the printed
  coupling form `b(p^h, v^h) = -(p^h, div v^h)` omits the Nitsche boundary traction term
  `+ ⟨p^h, v^h · n⟩_{Γ_D}` (and its symmetric counterpart in the continuity equation). When trial
  and test velocity fields do not vanish identically on `Γ_D`, exact strong solutions fail the
  printed weak momentum equation (`not_stokesPaperCont_consistent_unitSquare`), whereas augmenting
  `b` with `⟨p, v · n⟩_{Γ_D}` (`stokesNitscheContB`) restores exact variational consistency
  (`stokesNitscheCont_consistent`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_12347.StabilizedStokes

open ContinuousLinearMap Elasticity Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
  PaperLib.Analysis.PDE PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Topology

/-! ### 1. Strong Carotid Stokes BVP, Stress Tensors, and Mass Conservation -/

section StrongStokes

variable {d : ℕ}

/-- Viscous fluid stress tensor `2 μ ∇^s u(x)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def stokesViscousStress (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * μ) • symmGrad u x

/-- Definitional unfolding of `StabilizedStokes.stokesViscousStress`. -/
theorem stokesViscousStress_def (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    stokesViscousStress μ u x = (2 * μ) • symmGrad u x := rfl

/-- Entrywise evaluation formula for `StabilizedStokes.stokesViscousStress`. -/
@[simp, grind =]
theorem stokesViscousStress_apply (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    stokesViscousStress μ u x i j = (2 * μ) * symmGrad u x i j := rfl

/-- Symmetry of the viscous fluid stress tensor `stokesViscousStress`. -/
theorem isSymm_stokesViscousStress (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (stokesViscousStress μ u x).IsSymm :=
  (isSymm_symmGrad u x).smul (2 * μ)

/-- Trace of the viscous fluid stress tensor: `tr(2 μ ∇^s u) = 2 μ (div u)`. -/
@[simp, grind =]
theorem trace_stokesViscousStress (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (stokesViscousStress μ u x).trace = (2 * μ) * spatialDiv u x := by
  rw [stokesViscousStress_def, trace_smul, smul_eq_mul, trace_symmGrad]

/-- Fluid Cauchy stress tensor `σ_f(u, p)(x) = 2 μ ∇^s u(x) - p(x) I`. -/
@[expose] def stokesCauchyStress (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  stokesViscousStress μ u x - p x • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `StabilizedStokes.stokesCauchyStress`. -/
theorem stokesCauchyStress_def (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stokesCauchyStress μ u p x =
      stokesViscousStress μ u x - p x • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Entrywise evaluation formula for `StabilizedStokes.stokesCauchyStress`. -/
@[simp, grind =]
theorem stokesCauchyStress_apply (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    stokesCauchyStress μ u p x i j =
      stokesViscousStress μ u x i j - p x * (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

/-- Identification of `stokesCauchyStress` with `Elasticity.biotStressField 0 μ 1`. -/
theorem stokesCauchyStress_eq_biotStressField (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stokesCauchyStress μ u p x = biotStressField 0 μ 1 u p x := by
  ext i j
  simp only [stokesCauchyStress_apply, stokesViscousStress_apply, biotStressField_apply,
    hookeStressField_apply, zero_mul, add_zero, one_mul]

/-- Symmetry of the fluid Cauchy stress tensor `stokesCauchyStress`. -/
theorem isSymm_stokesCauchyStress (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (stokesCauchyStress μ u p x).IsSymm := by
  rw [stokesCauchyStress_eq_biotStressField]
  exact isSymm_biotStressField 0 μ 1 u p x

/-- Pointwise divergence of the fluid Cauchy stress:
`div(2 μ ∇^s u - p I) = div(2 μ ∇^s u) - ∇ p`. -/
theorem divMatrix_stokesCauchyStress (μ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ stokesViscousStress μ u y i j) x)
    (hp : DifferentiableAt ℝ p x) :
    divMatrix (stokesCauchyStress μ u p) x =
      divMatrix (stokesViscousStress μ u) x - spatialGrad p x := by
  have hst : stokesCauchyStress μ u p = biotStressField 0 μ 1 u p :=
    funext fun y ↦ stokesCauchyStress_eq_biotStressField μ u p y
  have hhk : hookeStressField 0 μ u = stokesViscousStress μ u := by
    funext y; ext i j; simp [hookeStressField_apply, stokesViscousStress_apply]
  rw [hst, divMatrix_biotStressField 0 μ 1 (fun i j ↦ by simpa [hhk] using hu i j) hp,
    hhk, one_smul]

/-- For a `C²` locally divergence-free velocity field `u`, `div(2 μ ∇^s u) = μ • Δ u`. -/
theorem divMatrix_stokesViscousStress_of_spatialDiv_eq_zero (μ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x)
    (hdiv : spatialDiv u =ᶠ[𝓝 x] 0) :
    divMatrix (stokesViscousStress μ u) x = μ • Δ u x := by
  have hdiff_symm : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ symmGrad u y i j) x := fun i j ↦ by
    have hui := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu
    have huj := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hu
    have hd1 := (hui.partialDeriv (m := 1) (by norm_num) j).differentiableAt (by norm_num)
    have hd2 := (huj.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num)
    have hfun : (fun y ↦ symmGrad u y i j) = fun y ↦
        (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ u z i) y +
          partialDeriv i (fun z ↦ u z j) y) := funext fun y ↦ symmGrad_apply u y i j
    rw [hfun]; exact (hd1.add hd2).const_mul _
  have hdiv_scaled :
      divMatrix (stokesViscousStress μ u) x = (2 * μ) • divMatrix (symmGrad u) x := by
    ext i
    rw [divMatrix_apply, PiLp.smul_apply, divMatrix_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun y ↦ stokesViscousStress μ u y i j) = fun y ↦ (2 * μ) • symmGrad u y i j := rfl
    rw [hfun, partialDeriv_const_smul j (2 * μ) (hdiff_symm i j), smul_eq_mul]
  have hgrad_div : spatialGrad (spatialDiv u) x = 0 := by
    ext i
    rw [spatialGrad_apply, partialDeriv_congr_nhds i hdiv, partialDeriv_zero, PiLp.zero_apply]
  have h2 := two_smul_divMatrix_symmGrad hu
  rw [hgrad_div, add_zero] at h2
  calc divMatrix (stokesViscousStress μ u) x
      = μ • ((2 : ℝ) • divMatrix (symmGrad u) x) := by rw [hdiv_scaled, smul_smul]; ring_nf
    _ = μ • Δ u x := by rw [h2]

/-- Immersed Dirichlet wall `Γ_D = ∂ Ω \ ∂ 𝒜` of a physical domain `Ω` embedded in `𝒜`. -/
@[expose] def immersedDirichletWall (Ω 𝒜 : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  frontier Ω \ frontier 𝒜

/-- Definitional unfolding of `StabilizedStokes.immersedDirichletWall`. -/
theorem immersedDirichletWall_def (Ω 𝒜 : Set (EuclideanSpace ℝ (Fin d))) :
    immersedDirichletWall Ω 𝒜 = frontier Ω \ frontier 𝒜 := rfl

/-- Membership characterization for `StabilizedStokes.immersedDirichletWall`. -/
@[simp, grind =]
theorem mem_immersedDirichletWall_iff {Ω 𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ immersedDirichletWall Ω 𝒜 ↔ y ∈ frontier Ω ∧ y ∉ frontier 𝒜 := Iff.rfl

/-- Strong Stokes boundary-value formulation on an open domain `Ω ⊆ ℝ^d` with wall Dirichlet
boundary `ΓD`, zero-traction outflow boundary `Γ0`, and inflow pressure boundary `ΓpBar`. -/
@[expose] def IsStrongCarotidStokesOn (μ pBar : ℝ)
    (Ω ΓD Γ0 ΓpBar : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, -divMatrix (stokesViscousStress μ u) x + spatialGrad p x = 0) ∧
    (∀ x ∈ Ω, spatialDiv u x = 0) ∧
    (∀ y ∈ ΓD, u y = 0) ∧
    (∀ y ∈ Γ0, (stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y) = 0) ∧
    (∀ y ∈ ΓpBar, (stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y) =
      (-pBar) • outerNormal volume ⊤ Ω y)

/-- Definitional unfolding of `StabilizedStokes.IsStrongCarotidStokesOn`. -/
theorem isStrongCarotidStokesOn_def (μ pBar : ℝ)
    (Ω ΓD Γ0 ΓpBar : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongCarotidStokesOn μ pBar Ω ΓD Γ0 ΓpBar u p =
      ((∀ x ∈ Ω, -divMatrix (stokesViscousStress μ u) x + spatialGrad p x = 0) ∧
        (∀ x ∈ Ω, spatialDiv u x = 0) ∧
        (∀ y ∈ ΓD, u y = 0) ∧
        (∀ y ∈ Γ0,
          (stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y) = 0) ∧
        (∀ y ∈ ΓpBar,
          (stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y) =
            (-pBar) • outerNormal volume ⊤ Ω y)) := rfl

/-- Characterization of `StabilizedStokes.IsStrongCarotidStokesOn`. -/
@[simp, grind =]
theorem isStrongCarotidStokesOn_iff (μ pBar : ℝ)
    (Ω ΓD Γ0 ΓpBar : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongCarotidStokesOn μ pBar Ω ΓD Γ0 ΓpBar u p ↔
      (∀ x ∈ Ω, -divMatrix (stokesViscousStress μ u) x + spatialGrad p x = 0) ∧
        (∀ x ∈ Ω, spatialDiv u x = 0) ∧
        (∀ y ∈ ΓD, u y = 0) ∧
        (∀ y ∈ Γ0,
          (stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y) = 0) ∧
        (∀ y ∈ ΓpBar,
          (stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y) =
            (-pBar) • outerNormal volume ⊤ Ω y) := Iff.rfl

/-- Outward volumetric flow rate `∫_{∂*Ω ∩ Γ} ⟨u, ν_Ω⟩ dℋ^{d-1}` across a boundary subset `Γ`. -/
@[expose] def stokesBoundaryFlux (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in reducedBoundary volume ⊤ Ω ∩ Γ,
    ⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1]

/-- Definitional unfolding of `StabilizedStokes.stokesBoundaryFlux`. -/
theorem stokesBoundaryFlux_def (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stokesBoundaryFlux Ω Γ u =
      ∫ y in reducedBoundary volume ⊤ Ω ∩ Γ,
        ⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := rfl

private lemma reducedBoundary_measure_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) :
    μHE[d - 1] (reducedBoundary volume ⊤ Ω) < (⊤ : ℝ≥0∞) := by
  have hsub : reducedBoundary volume ⊤ Ω ⊆ reducedBoundary volume ⊤ Ω ∩ closure Ω :=
    fun y hy ↦ ⟨hy, (reducedBoundary_subset_frontier hy).1⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  simpa only [finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (E := EuclideanSpace ℝ (Fin d))
      (Ω := ⊤) Ω hΩ_bdd.isCompact_closure (subset_univ _)

private lemma integrableOn_reducedBoundary_inner
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ U) :
    IntegrableOn (fun y ↦ ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ)
      (reducedBoundary volume ⊤ Ω) μHE[d - 1] := by
  obtain ⟨M, hM⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn (hφ.mono hsub)
  have hfin := reducedBoundary_measure_lt_top hΩ_bdd
  have hφ_m : AEStronglyMeasurable φ (μHE[d - 1].restrict (reducedBoundary volume ⊤ Ω)) :=
    (hφ.aestronglyMeasurable hU.measurableSet).mono_measure
      (Measure.restrict_mono (fun _ hy ↦ hsub (reducedBoundary_subset_frontier hy).1) le_rfl)
  have hν_m : AEStronglyMeasurable (outerNormal volume ⊤ Ω)
      (μHE[d - 1].restrict (reducedBoundary volume ⊤ Ω)) :=
    (measurable_outerNormalBorel (μ := volume)
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (s := Ω)).aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_reducedBoundary_measurability).mpr
        (Eventually.of_forall fun y hy ↦ outerNormalBorel_of_mem hy))
  refine IntegrableOn.of_bound hfin (continuous_inner.comp_aestronglyMeasurable (hφ_m.prodMk hν_m))
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  rw [Real.norm_eq_abs]
  calc |⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ|
      ≤ ‖φ y‖ * ‖outerNormal volume ⊤ Ω y‖ := abs_real_inner_le_norm _ _
    _ = ‖φ y‖ := by rw [norm_outerNormal hy, mul_one]
    _ ≤ M := hM y (reducedBoundary_subset_frontier hy).1

private lemma setIntegral_reducedBoundary_partition
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ΓD Γ0 ΓpBar : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ0 : MeasurableSet Γ0) (hΓp : MeasurableSet ΓpBar)
    (hdD0 : Disjoint ΓD Γ0) (hdDp : Disjoint ΓD ΓpBar) (hd0p : Disjoint Γ0 ΓpBar)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ Γ0 ∪ ΓpBar)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (reducedBoundary volume ⊤ Ω) μHE[d - 1]) :
    (∫ y in reducedBoundary volume ⊤ Ω, f y ∂μHE[d - 1]) =
      (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD, f y ∂μHE[d - 1]) +
      (∫ y in reducedBoundary volume ⊤ Ω ∩ Γ0, f y ∂μHE[d - 1]) +
      (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓpBar, f y ∂μHE[d - 1]) := by
  let R := reducedBoundary volume ⊤ Ω
  have hR_eq : R = (R ∩ ΓD ∪ R ∩ Γ0) ∪ (R ∩ ΓpBar) := by
    ext y; constructor
    · intro hy; rcases hcov hy with (h | h) | h
      · exact Or.inl (Or.inl ⟨hy, h⟩)
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inr ⟨hy, h⟩
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
  have h1 := setIntegral_union
    (Disjoint.union_left (hdDp.mono inter_subset_right inter_subset_right)
      (hd0p.mono inter_subset_right inter_subset_right))
    (measurableSet_reducedBoundary_measurability.inter hΓp)
    (hf.mono_set (Set.union_subset inter_subset_left inter_subset_left))
    (hf.mono_set inter_subset_left)
  have h2 := setIntegral_union (hdD0.mono inter_subset_right inter_subset_right)
    (measurableSet_reducedBoundary_measurability.inter hΓ0)
    (hf.mono_set inter_subset_left) (hf.mono_set inter_subset_left)
  rw [← hR_eq] at h1; linarith [h1, h2]

/-- **Stokes Mass Conservation via De Giorgi–Gauss–Green**: if `u` is `C¹` on an open neighborhood
`U` of `closure Ω`, `div u = 0` on `Ω`, `u = 0` on `ΓD`, and `reducedBoundary volume ⊤ Ω` is covered
by the pairwise-disjoint partition `ΓD ∪ Γ0 ∪ ΓpBar` with measurable `Γ0, ΓpBar`, then outflow
flux across `Γ0` equals minus the flux across `ΓpBar`. -/
theorem stokesOutflowFlux_eq_neg_inflowFlux
    {Ω U ΓD Γ0 ΓpBar : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (hΓ0 : MeasurableSet Γ0) (hΓp : MeasurableSet ΓpBar)
    (hdD0 : Disjoint ΓD Γ0) (hdDp : Disjoint ΓD ΓpBar) (hd0p : Disjoint Γ0 ΓpBar)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ Γ0 ∪ ΓpBar)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 1 u U)
    (hdiv : ∀ x ∈ Ω, spatialDiv u x = 0) (huD : ∀ y ∈ ΓD, u y = 0) :
    stokesBoundaryFlux Ω Γ0 u = -stokesBoundaryFlux Ω ΓpBar u := by
  have hsm : NullMeasurableSet Ω volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hΩ.nullMeasurableSet_restrict
  have hGG := integral_spatialDiv_eq_integral_inner_outerNormal hΩ hΩ_bdd hU hsub hu
  have hzero_vol : ∫ x in Ω, spatialDiv u x = 0 := by
    rw [setIntegral_congr_fun₀ hsm hdiv, integral_zero]
  have hsplit := setIntegral_reducedBoundary_partition hΓ0 hΓp hdD0 hdDp hd0p hcov
    (integrableOn_reducedBoundary_inner hΩ_bdd hU hsub hu.continuousOn)
  have hD_zero : ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
      ⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [huD y hy.2, inner_zero_left]
  rw [stokesBoundaryFlux_def, stokesBoundaryFlux_def]; linarith

/-- **Two-Branch Carotid Outflow Conservation**: when `Γ0 = Γ01 ∪ Γ02` splits into two disjoint
measurable outflow branches, `Q_{01} + Q_{02} = -Q_{\bar{p}}`. -/
theorem stokesOutflowFlux_twoBranch_eq_neg_inflowFlux
    {Ω U ΓD Γ01 Γ02 ΓpBar : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (hΓ01 : MeasurableSet Γ01) (hΓ02 : MeasurableSet Γ02) (hΓp : MeasurableSet ΓpBar)
    (hdD01 : Disjoint ΓD Γ01) (hdD02 : Disjoint ΓD Γ02) (hdDp : Disjoint ΓD ΓpBar)
    (hd012 : Disjoint Γ01 Γ02) (hd01p : Disjoint Γ01 ΓpBar) (hd02p : Disjoint Γ02 ΓpBar)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ (Γ01 ∪ Γ02) ∪ ΓpBar)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 1 u U)
    (hdiv : ∀ x ∈ Ω, spatialDiv u x = 0) (huD : ∀ y ∈ ΓD, u y = 0) :
    stokesBoundaryFlux Ω Γ01 u + stokesBoundaryFlux Ω Γ02 u =
      -stokesBoundaryFlux Ω ΓpBar u := by
  have hcons := stokesOutflowFlux_eq_neg_inflowFlux hΩ hΩ_bdd hU hsub
    (hΓ01.union hΓ02) hΓp (Disjoint.union_right hdD01 hdD02) hdDp
    (Disjoint.union_left hd01p hd02p) hcov hu hdiv huD
  have hint := integrableOn_reducedBoundary_inner hΩ_bdd hU hsub hu.continuousOn
  let R := reducedBoundary volume ⊤ Ω
  have hR_eq : R ∩ (Γ01 ∪ Γ02) = (R ∩ Γ01) ∪ (R ∩ Γ02) := inter_union_distrib_left R Γ01 Γ02
  rw [stokesBoundaryFlux_def, hR_eq, setIntegral_union
    (hd012.mono inter_subset_right inter_subset_right)
    (measurableSet_reducedBoundary_measurability.inter hΓ02)
    (hint.mono_set inter_subset_left) (hint.mono_set inter_subset_left)] at hcons
  simpa only [stokesBoundaryFlux_def] using hcons

end StrongStokes

/-! ### 2. Continuum Nitsche Weak Formulation, Boundary Geometry, and Consistency Erratum -/

section ContinuumNitsche

variable {d : ℕ}

/-- Continuum Nitsche primal bilinear form on `Ω` with Dirichlet wall `ΓD`. -/
@[expose] def stokesNitscheContA (μ β h : ℝ) (Ω ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * μ * (∫ x in Ω, ⟪symmGrad u x, symmGrad v x⟫_ℝ) -
    2 * μ * ((∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
      ⟪(symmGrad u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1]) +
      (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
        ⟪(symmGrad v y).toEuclideanLin (outerNormal volume ⊤ Ω y), u y⟫_ℝ ∂μHE[d - 1])) +
    (μ * β / h) * (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD, ⟪u y, v y⟫_ℝ ∂μHE[d - 1])

/-- Definitional unfolding of `StabilizedStokes.stokesNitscheContA`. -/
theorem stokesNitscheContA_def (μ β h : ℝ) (Ω ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stokesNitscheContA μ β h Ω ΓD u v =
      2 * μ * (∫ x in Ω, ⟪symmGrad u x, symmGrad v x⟫_ℝ) -
        2 * μ * ((∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
          ⟪(symmGrad u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1]) +
          (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
            ⟪(symmGrad v y).toEuclideanLin (outerNormal volume ⊤ Ω y), u y⟫_ℝ ∂μHE[d - 1])) +
        (μ * β / h) *
          (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD, ⟪u y, v y⟫_ℝ ∂μHE[d - 1]) := rfl

/-- Symmetry of `StabilizedStokes.stokesNitscheContA`. -/
theorem stokesNitscheContA_symm (μ β h : ℝ) (Ω ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stokesNitscheContA μ β h Ω ΓD u v = stokesNitscheContA μ β h Ω ΓD v u := by
  have h1 : (∫ x in Ω, ⟪symmGrad u x, symmGrad v x⟫_ℝ) =
      ∫ x in Ω, ⟪symmGrad v x, symmGrad u x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have h2 : (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD, ⟪u y, v y⟫_ℝ ∂μHE[d - 1]) =
      ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD, ⟪v y, u y⟫_ℝ ∂μHE[d - 1] :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [stokesNitscheContA_def, stokesNitscheContA_def, h1, h2]; ring

/-- Unaugmented volume pressure–velocity coupling form `b(p, v) = -∫_Ω p (div v)` (without the
Nitsche boundary traction term on `Γ_D`). -/
@[expose] def stokesPaperContB (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∫ x in Ω, p x * spatialDiv v x)

/-- Definitional unfolding of `StabilizedStokes.stokesPaperContB`. -/
theorem stokesPaperContB_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stokesPaperContB Ω p v = -(∫ x in Ω, p x * spatialDiv v x) := rfl

/-- Nitsche-consistent pressure–velocity coupling form
`b_Nitsche(p, v) = -∫_Ω p (div v) + ∫_{Γ_D} p ⟨v, ν_Ω⟩ dℋ^{d-1}`. -/
@[expose] def stokesNitscheContB (Ω ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∫ x in Ω, p x * spatialDiv v x) +
    ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
      p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1]

/-- Definitional unfolding of `StabilizedStokes.stokesNitscheContB`. -/
theorem stokesNitscheContB_def (Ω ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stokesNitscheContB Ω ΓD p v =
      -(∫ x in Ω, p x * spatialDiv v x) +
        ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
          p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := rfl

/-- Continuum inflow pressure forcing functional `l(v) = -pBar ∫_{Γ_{\bar{p}}} ⟨v, ν_Ω⟩`. -/
@[expose] def stokesContL (pBar : ℝ) (Ω ΓpBar : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -pBar * ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓpBar,
    ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1]

/-- Definitional unfolding of `StabilizedStokes.stokesContL`. -/
theorem stokesContL_def (pBar : ℝ) (Ω ΓpBar : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stokesContL pBar Ω ΓpBar v =
      -pBar * ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓpBar,
        ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := rfl

/-- **Supporting-Halfspace Normal Rigidity**: if `2 ≤ d`, `y ∈ ∂* Ω`, and `Ω` lies strictly on the
negative side of the hyperplane through `y` with unit normal `w`, then `ν_Ω(y) = w`. -/
theorem outerNormal_eq_of_forall_inner_lt (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {y w : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ reducedBoundary volume ⊤ Ω) (hw : ‖w‖ = 1)
    (hsub : ∀ x ∈ Ω, ⟪x - y, w⟫_ℝ < 0) :
    outerNormal volume ⊤ Ω y = w := by
  let ν := outerNormal volume ⊤ Ω y
  have hν : ‖ν‖ = 1 := norm_outerNormal hy
  by_contra hne
  have hnorm_sq : 0 < ‖w - ν‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hinner_lt : ⟪w, ν⟫_ℝ < 1 := by
    have hsq := norm_sub_sq_real w ν; rw [hw, hν] at hsq; linarith
  let z₀ : EuclideanSpace ℝ (Fin d) := w - ν
  have hz₀_ν : ⟪z₀, ν⟫_ℝ < 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hν]; linarith
  have hz₀_w : 0 < ⟪z₀, w⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hw]; linarith [real_inner_comm w ν]
  let C : Set (EuclideanSpace ℝ (Fin d)) := {z | ⟪z, ν⟫_ℝ < 0 ∧ 0 < ⟪z, w⟫_ℝ}
  have hcont_ν : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, ν⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hcont_w : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, w⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hC_open : IsOpen C :=
    (isOpen_lt hcont_ν continuous_const).inter (isOpen_lt continuous_const hcont_w)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hC_open z₀ ⟨hz₀_ν, hz₀_w⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := closedBall z₀ (r₀ / 2)
  have hK_sub : K ⊆ C := fun z hz ↦ hball (closedBall_subset_ball (by linarith) hz)
  have hblow : Tendsto (fun r : ℝ ↦
      volume ((symmDiff ((fun u ↦ y + r • u) ⁻¹' Ω) {u | ⟪u, ν⟫_ℝ < 0}) ∩ K))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [finrank_euclideanSpace_fin] using
      tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
        (μ := volume) (Ω := ⊤) (by simpa only [finrank_euclideanSpace_fin] using hd) hy
        (isCompact_closedBall z₀ (r₀ / 2))
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume K ≤ volume ((symmDiff ((fun u ↦ y + r • u) ⁻¹' Ω) {u | ⟪u, ν⟫_ℝ < 0}) ∩ K) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine measure_mono fun z hzK ↦ ⟨Or.inr ⟨(hK_sub hzK).1, fun hmem ↦ ?_⟩, hzK⟩
    have hneg := hsub (y + r • z) hmem
    have hpos : 0 < ⟪(y + r • z) - y, w⟫_ℝ := by
      rw [add_sub_cancel_left, real_inner_smul_left]; exact mul_pos hr (hK_sub hzK).2
    linarith
  exact (le_of_tendsto_of_tendsto tendsto_const_nhds hblow hle).not_gt
    (measure_closedBall_pos volume z₀ (by positivity))

private lemma integrableOn_reducedBoundary_stress_inner
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hσ : ContinuousOn σ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContinuousOn v U) :
    IntegrableOn (fun y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ)
      (reducedBoundary volume ⊤ Ω) μHE[d - 1] := by
  let toPi : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M i j ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let L : (Fin d → Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Matrix.of M).toEuclideanLin.toContinuousLinearMap
        map_add' := fun M N ↦ by
          ext w i
          change ((Matrix.of M + Matrix.of N).mulVec (WithLp.ofLp w)) i =
            ((Matrix.of M).mulVec (WithLp.ofLp w)) i + ((Matrix.of N).mulVec (WithLp.ofLp w)) i
          rw [Matrix.add_mulVec, Pi.add_apply]
        map_smul' := fun c M ↦ by
          ext w i
          change ((c • Matrix.of M).mulVec (WithLp.ofLp w)) i =
            c * ((Matrix.of M).mulVec (WithLp.ofLp w)) i
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] }
  obtain ⟨Mσ, hMσ⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    ((toPi.continuous.comp_continuousOn hσ).mono hsub)
  obtain ⟨Mv, hMv⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn (hv.mono hsub)
  have hfin := reducedBoundary_measure_lt_top hΩ_bdd
  have hσ_m : AEStronglyMeasurable (fun y ↦ toPi (σ y))
      (μHE[d - 1].restrict (reducedBoundary volume ⊤ Ω)) :=
    ((toPi.continuous.comp_continuousOn hσ).aestronglyMeasurable hU.measurableSet).mono_measure
      (Measure.restrict_mono (fun _ hy ↦ hsub (reducedBoundary_subset_frontier hy).1) le_rfl)
  have hv_m : AEStronglyMeasurable v (μHE[d - 1].restrict (reducedBoundary volume ⊤ Ω)) :=
    (hv.aestronglyMeasurable hU.measurableSet).mono_measure
      (Measure.restrict_mono (fun _ hy ↦ hsub (reducedBoundary_subset_frontier hy).1) le_rfl)
  have hν_m : AEStronglyMeasurable (outerNormal volume ⊤ Ω)
      (μHE[d - 1].restrict (reducedBoundary volume ⊤ Ω)) :=
    (measurable_outerNormalBorel (μ := volume)
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (s := Ω)).aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_reducedBoundary_measurability).mpr
        (Eventually.of_forall fun y hy ↦ outerNormalBorel_of_mem hy))
  have hm := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).comp_aestronglyMeasurable
    ((L.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable (hσ_m.prodMk hν_m)).prodMk hv_m)
  refine IntegrableOn.of_bound hfin hm (‖L‖ * max Mσ 0 * max Mv 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  rw [Real.norm_eq_abs]
  have hσ_le := (hMσ y (reducedBoundary_subset_frontier hy).1).trans (le_max_left Mσ 0)
  have hv_le := (hMv y (reducedBoundary_subset_frontier hy).1).trans (le_max_left Mv 0)
  have hL_le : ‖(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y)‖ ≤ ‖L‖ * max Mσ 0 := by
    change ‖(L (toPi (σ y))) (outerNormal volume ⊤ Ω y)‖ ≤ _
    calc ‖(L (toPi (σ y))) (outerNormal volume ⊤ Ω y)‖
        ≤ ‖L (toPi (σ y))‖ * ‖outerNormal volume ⊤ Ω y‖ := (L (toPi (σ y))).le_opNorm _
      _ = ‖L (toPi (σ y))‖ := by rw [norm_outerNormal hy, mul_one]
      _ ≤ ‖L‖ * ‖toPi (σ y)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * max Mσ 0 := mul_le_mul_of_nonneg_left hσ_le (norm_nonneg L)
  calc |⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ|
      ≤ ‖(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y)‖ * ‖v y‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖L‖ * max Mσ 0) * max Mv 0 := by gcongr
    _ = ‖L‖ * max Mσ 0 * max Mv 0 := rfl

private lemma contDiffOn_symmGrad_of_two {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (symmGrad u) U := by
  let fromPi : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpi : ContDiffOn ℝ 1 (fun y i j ↦ symmGrad u y i j) U :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu
        (mapsTo_univ _ _)).partialDeriv hU (m := 1) (by norm_num) j
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hu
        (mapsTo_univ _ _)).partialDeriv hU (m := 1) (by norm_num) i
      have hfun : (fun y ↦ symmGrad u y i j) = fun y ↦
          (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ u z i) y +
            partialDeriv i (fun z ↦ u z j) y) := funext fun y ↦ symmGrad_apply u y i j
      rw [hfun]; exact contDiffOn_const.mul (h1.add h2)
  exact fromPi.contDiff.contDiffOn.comp hpi (mapsTo_univ _ _)

/-- **Exact Variational Consistency of the Nitsche-Consistent Stokes Formulation**:
for any `C² × C¹` strong solution `(u, p)` of `IsStrongCarotidStokesOn μ pBar Ω ΓD Γ0 ΓpBar u p`
on a bounded domain `Ω` of locally finite perimeter whose reduced boundary is covered by the
pairwise-disjoint partition `ΓD ∪ Γ0 ∪ ΓpBar` with measurable `Γ0, ΓpBar`, every `C¹` test pair
`(v, q)` on an open neighborhood `U ⊇ closure Ω` satisfies both the Nitsche momentum equation and
the boundary-augmented continuity equation. -/
theorem stokesNitscheCont_consistent (μ β h pBar : ℝ)
    {Ω U ΓD Γ0 ΓpBar : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (hΓ0 : MeasurableSet Γ0) (hΓp : MeasurableSet ΓpBar)
    (hdD0 : Disjoint ΓD Γ0) (hdDp : Disjoint ΓD ΓpBar) (hd0p : Disjoint Γ0 ΓpBar)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ Γ0 ∪ ΓpBar)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hp : ContDiffOn ℝ 1 p U)
    (hsol : IsStrongCarotidStokesOn μ pBar Ω ΓD Γ0 ΓpBar u p)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiffOn ℝ 1 v U) :
    (stokesNitscheContA μ β h Ω ΓD u v + stokesNitscheContB Ω ΓD p v =
      stokesContL pBar Ω ΓpBar v) ∧
      stokesNitscheContB Ω ΓD q u = 0 := by
  have hsm : NullMeasurableSet Ω volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hΩ.nullMeasurableSet_restrict
  obtain ⟨hmom, hdiv, huD, htr0, htrp⟩ := hsol
  have hsymm_cd1 := contDiffOn_symmGrad_of_two hU hu
  let σ := stokesCauchyStress μ u p
  have hσ_cd1 : ContDiffOn ℝ 1 σ U :=
    (hsymm_cd1.const_smul (2 * μ)).sub
      (hp.smul (contDiffOn_const (c := (1 : Matrix (Fin d) (Fin d) ℝ))))
  have hIBP := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad hΩ hΩ_bdd hU hsub
    hσ_cd1 hv (fun y _ ↦ isSymm_stokesCauchyStress μ u p y)
  have hlhs_zero : -(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) = 0 := by
    have hpt : ∀ x ∈ Ω, ⟪divMatrix σ x, v x⟫_ℝ = 0 := fun x hx ↦ by
      have hxU := hsub (subset_closure hx)
      have hvisc_d : ∀ i j, DifferentiableAt ℝ (fun y ↦ stokesViscousStress μ u y i j) x :=
        fun i j ↦ by
          let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
            { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          exact ((ev.contDiff.contDiffAt.comp x (hsymm_cd1.contDiffAt (hU.mem_nhds hxU)))
            |>.differentiableAt one_ne_zero).const_smul (2 * μ)
      have hdiv_eq := divMatrix_stokesCauchyStress μ hvisc_d
        ((hp.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      have h0 : divMatrix σ x = 0 := by
        change divMatrix (stokesCauchyStress μ u p) x = 0
        rw [hdiv_eq]
        calc divMatrix (stokesViscousStress μ u) x - spatialGrad p x
            = -(-divMatrix (stokesViscousStress μ u) x + spatialGrad p x) := by abel
          _ = 0 := by rw [hmom x hx, neg_zero]
      rw [h0, inner_zero_left]
    rw [setIntegral_congr_fun₀ hsm hpt, integral_zero, neg_zero]
  have hsymm_v_cont : ContinuousOn (symmGrad v) U := by
    let fromPi : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine fromPi.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      continuousOn_pi.mpr fun j ↦ ?_)
    have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv
      (mapsTo_univ _ _)).partialDeriv hU (m := 0) (by norm_num) j).continuousOn
    have h2 := (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hv
      (mapsTo_univ _ _)).partialDeriv hU (m := 0) (by norm_num) i).continuousOn
    have hfun : (fun y ↦ symmGrad v y i j) = fun y ↦ (1 / 2 : ℝ) *
        (partialDeriv j (fun z ↦ v z i) y + partialDeriv i (fun z ↦ v z j) y) :=
      funext fun y ↦ symmGrad_apply v y i j
    change ContinuousOn (fun y ↦ symmGrad v y i j) U
    rw [hfun]; exact continuousOn_const.mul (h1.add h2)
  have hdiv_v_cont : ContinuousOn (spatialDiv v) U :=
    (ContDiffOn.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv
      (mapsTo_univ _ _)).partialDeriv hU (m := 0) (by norm_num) i).continuousOn
  have hK := hΩ_bdd.isCompact_closure
  have hint_visc : IntegrableOn (fun x ↦ 2 * μ * ⟪symmGrad u x, symmGrad v x⟫_ℝ) Ω volume :=
    ((((hsymm_cd1.continuousOn.mono hsub).inner (hsymm_v_cont.mono hsub)).const_mul
      (2 * μ)).integrableOn_compact hK).mono_set subset_closure
  have hint_pres : IntegrableOn (fun x ↦ p x * spatialDiv v x) Ω volume :=
    (((hp.continuousOn.mono hsub).mul (hdiv_v_cont.mono hsub)).integrableOn_compact
      hK).mono_set subset_closure
  have hvol_split : (∫ x in Ω, ⟪σ x, symmGrad v x⟫_ℝ) =
      2 * μ * (∫ x in Ω, ⟪symmGrad u x, symmGrad v x⟫_ℝ) -
        ∫ x in Ω, p x * spatialDiv v x := by
    have hpt : ∀ x ∈ Ω, ⟪σ x, symmGrad v x⟫_ℝ =
        2 * μ * ⟪symmGrad u x, symmGrad v x⟫_ℝ - p x * spatialDiv v x := fun x _ ↦ by
      have hone : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), symmGrad v x⟫_ℝ = spatialDiv v x := by
        rw [frobenius_real_inner_eq_sum_mul]
        calc ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * symmGrad v x i j
            = ∑ i : Fin d, symmGrad v x i i := Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [Ne.symm hji]
                · intro hi; exact absurd (Finset.mem_univ i) hi
          _ = spatialDiv v x := trace_symmGrad v x
      change ⟪(2 * μ) • symmGrad u x - p x • (1 : Matrix (Fin d) (Fin d) ℝ),
        symmGrad v x⟫_ℝ = _
      rw [inner_sub_left, frobenius_inner_smul_left, frobenius_inner_smul_left]
      simp [hone]
    rw [setIntegral_congr_fun₀ hsm hpt, integral_sub hint_visc hint_pres, integral_const_mul]
  have hbdy_split := setIntegral_reducedBoundary_partition hΓ0 hΓp hdD0 hdDp hd0p hcov
    (integrableOn_reducedBoundary_stress_inner hΩ_bdd hU hsub hσ_cd1.continuousOn hv.continuousOn)
  have hΓ0_zero : ∫ y in reducedBoundary volume ⊤ Ω ∩ Γ0,
      ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      change ⟪(stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ = 0
      rw [htr0 y hy.2, inner_zero_left]
  have hΓp_eq : (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓpBar,
      ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1]) =
      -pBar * ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓpBar,
        ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
    have hpt : ∀ y ∈ reducedBoundary volume ⊤ Ω ∩ ΓpBar,
        ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ =
          (-pBar) * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ := fun y hy ↦ by
      change ⟪(stokesCauchyStress μ u p y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ = _
      rw [htrp y hy.2, real_inner_smul_left, real_inner_comm]
    rw [setIntegral_congr_fun (measurableSet_reducedBoundary_measurability.inter hΓp) hpt,
      integral_const_mul]
  have hΓD_eq : (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
      ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1]) =
      2 * μ * (∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
        ⟪(symmGrad u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1]) -
      ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
        p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
    have hint1 := ((integrableOn_reducedBoundary_stress_inner hΩ_bdd hU hsub
      hsymm_cd1.continuousOn hv.continuousOn).mono_set
        (inter_subset_left (t := ΓD))).const_mul (2 * μ)
    have hint2 : IntegrableOn (fun y ↦ p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ)
        (reducedBoundary volume ⊤ Ω ∩ ΓD) μHE[d - 1] := by
      have hfn : (fun y ↦ p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ) =
          fun y ↦ ⟪p y • v y, outerNormal volume ⊤ Ω y⟫_ℝ :=
        funext fun y ↦ (real_inner_smul_left _ _ _).symm
      rw [hfn]
      exact (integrableOn_reducedBoundary_inner hΩ_bdd hU hsub
        (hp.continuousOn.smul hv.continuousOn)).mono_set inter_subset_left
    have hfn : (fun y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ) =
        fun y ↦ 2 * μ * ⟪(symmGrad u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ -
          p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ := funext fun y ↦ by
      have hlin : (σ y).toEuclideanLin (outerNormal volume ⊤ Ω y) =
          (2 * μ) • (symmGrad u y).toEuclideanLin (outerNormal volume ⊤ Ω y) -
            p y • outerNormal volume ⊤ Ω y := by
        ext i
        change ((stokesCauchyStress μ u p y).mulVec
          (WithLp.ofLp (outerNormal volume ⊤ Ω y))) i = _
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change (∑ j : Fin d, ((2 * μ) * symmGrad u y i j -
          p y * (1 : Matrix (Fin d) (Fin d) ℝ) i j) * outerNormal volume ⊤ Ω y j) = _
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hlin, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (outerNormal volume ⊤ Ω y) (v y)]
    rw [hfn, integral_sub hint1 hint2, integral_const_mul]
  have huD_sym : ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
      ⟪(symmGrad v y).toEuclideanLin (outerNormal volume ⊤ Ω y), u y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [huD y hy.2, inner_zero_right]
  have huD_pen : ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD, ⟪u y, v y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [huD y hy.2, inner_zero_left]
  refine ⟨?_, ?_⟩
  · rw [stokesNitscheContA_def, stokesNitscheContB_def, stokesContL_def, huD_sym, huD_pen,
      add_zero, mul_zero, add_zero]
    rw [hlhs_zero, hvol_split, hbdy_split, hΓ0_zero, hΓp_eq, hΓD_eq] at hIBP
    linarith
  · rw [stokesNitscheContB_def]
    have hdiv_zero : ∫ x in Ω, q x * spatialDiv u x = 0 := by
      rw [setIntegral_congr_fun₀ hsm (fun x hx ↦ by rw [hdiv x hx, mul_zero]), integral_zero]
    have htr_zero : ∫ y in reducedBoundary volume ⊤ Ω ∩ ΓD,
        q y * ⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [huD y hy.2, inner_zero_left, mul_zero]
    rw [hdiv_zero, htr_zero, neg_zero, add_zero]

/-- Unit square `(0, 1)²` in `EuclideanSpace ℝ (Fin 2)` modeled as `interior (euclideanBox 0 1)`. -/
@[expose] def stokesUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 1])

/-- Definitional unfolding of `StabilizedStokes.stokesUnitSquare`. -/
theorem stokesUnitSquare_def :
    stokesUnitSquare =
      interior (euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 1]) := rfl

private lemma convex_euclideanBox (a b : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (euclideanBox a b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_euclideanBox_iff] at hx hy ⊢
  intro i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx i).1 hu
  have h2 := mul_le_mul_of_nonneg_left (hy i).1 hv
  have h3 := mul_le_mul_of_nonneg_left (hx i).2 hu
  have h4 := mul_le_mul_of_nonneg_left (hy i).2 hv
  have ha : (u + v) * a i = a i := by rw [huv, one_mul]
  have hb : (u + v) * b i = b i := by rw [huv, one_mul]
  constructor <;> linarith

/-- Every open rectangular box `interior (euclideanBox a b)` has locally finite perimeter. -/
theorem hasLocallyFinitePerimeterOn_interior_euclideanBox
    (a b : EuclideanSpace ℝ (Fin d)) :
    HasLocallyFinitePerimeterOn volume ⊤ (interior (euclideanBox a b)) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    isOpen_interior.measurableSet.nullMeasurableSet
    ((convex_euclideanBox a b).interior.perimeter_lt_top
      ((isCompact_euclideanBox a b).isBounded.subset interior_subset)).ne

/-- Inconsistency of the unaugmented pressure coupling `stokesPaperContB` and consistency of
`stokesNitscheContB` on `stokesUnitSquare`: embedding `stokesUnitSquare ⊆ 𝒜 = (0, 2) × (-1, 2)`
yields boundary sets `ΓD = immersedDirichletWall stokesUnitSquare 𝒜` and
`ΓpBar = frontier stokesUnitSquare ∩ frontier 𝒜`. With `μ = 1`, `pBar = 1`, `β = 100`,
`h = 1 / 32`, the hydrostatic strong solution `(0, fun _ ↦ 1)` fails the unaugmented weak momentum
equation `stokesNitscheContA + stokesPaperContB = stokesContL` at `v(x) = e₀` (`0 ≠ 1`), while
satisfying the Nitsche-consistent equation `stokesNitscheContA + stokesNitscheContB = stokesContL`
(`1 = 1`). -/
theorem not_stokesPaperCont_consistent_unitSquare :
    let 𝒜 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 2}
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := immersedDirichletWall stokesUnitSquare 𝒜
    let ΓpBar : Set (EuclideanSpace ℝ (Fin 2)) := frontier stokesUnitSquare ∩ frontier 𝒜
    let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    stokesUnitSquare ⊆ 𝒜 ∧
      IsStrongCarotidStokesOn 1 1 stokesUnitSquare ΓD ∅ ΓpBar u₀ p₀ ∧
      stokesNitscheContA 1 100 (1 / 32) stokesUnitSquare ΓD u₀ v +
        stokesPaperContB stokesUnitSquare p₀ v = 0 ∧
      stokesContL 1 stokesUnitSquare ΓpBar v = 1 ∧
      stokesNitscheContA 1 100 (1 / 32) stokesUnitSquare ΓD u₀ v +
        stokesNitscheContB stokesUnitSquare ΓD p₀ v =
        stokesContL 1 stokesUnitSquare ΓpBar v := by
  intro 𝒜 ΓD ΓpBar u₀ p₀ v
  have hbox_lt : ∀ i : Fin 2,
      ((0 : EuclideanSpace ℝ (Fin 2)) i) < (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hΩ_perim : HasLocallyFinitePerimeterOn volume ⊤ stokesUnitSquare := by
    rw [stokesUnitSquare_def]; exact hasLocallyFinitePerimeterOn_interior_euclideanBox _ _
  have hΩ_bdd : Bornology.IsBounded stokesUnitSquare := by
    rw [stokesUnitSquare_def]; exact (isCompact_euclideanBox _ _).isBounded.subset interior_subset
  have hclosure : closure stokesUnitSquare =
      euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 1] := by
    rw [stokesUnitSquare_def]; exact closure_interior_euclideanBox hbox_lt
  have hmem_sq : ∀ x ∈ stokesUnitSquare, ∀ i : Fin 2, (0 : ℝ) < x i ∧ x i < 1 := fun x hx i ↦ by
    rw [stokesUnitSquare_def, interior_euclideanBox] at hx
    have hi := hx i
    fin_cases i <;> simpa using hi
  have hsub_A : stokesUnitSquare ⊆ 𝒜 := fun x hx ↦
    ⟨(hmem_sq x hx 0).1, (hmem_sq x hx 0).2.trans (by norm_num),
      by linarith [(hmem_sq x hx 1).1], (hmem_sq x hx 1).2.trans (by norm_num)⟩
  let a₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  let b₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  have hA_eq : 𝒜 = interior (euclideanBox a₀ b₀) := by
    ext x
    rw [interior_euclideanBox]
    change (0 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 2) ↔ ∀ i : Fin 2, a₀ i < x i ∧ x i < b₀ i
    simp only [Fin.forall_fin_two, a₀, b₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, and_assoc]
  have hA_cl : closure 𝒜 = euclideanBox a₀ b₀ := by
    rw [hA_eq]
    refine closure_interior_euclideanBox fun i ↦ ?_
    fin_cases i <;> simp [a₀, b₀]; norm_num
  have hΓp_eq : ∀ y ∈ frontier stokesUnitSquare, y ∈ frontier 𝒜 ↔ y 0 = 0 := by
    intro y hy
    have hycl : y ∈ euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 1] := by
      rw [← hclosure]; exact hy.1
    rw [mem_euclideanBox_iff] at hycl
    have hy0 := hycl 0
    have hy1 := hycl 1
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hy0 hy1
    constructor
    · intro hyA
      by_contra hy0ne
      have hyA_int : y ∈ 𝒜 :=
        ⟨lt_of_le_of_ne hy0.1 (Ne.symm hy0ne), hy0.2.trans_lt (by norm_num),
          by linarith [hy1.1], hy1.2.trans_lt (by norm_num)⟩
      have hopenA : IsOpen 𝒜 := by rw [hA_eq]; exact isOpen_interior
      exact hyA.2 (by rwa [interior_eq_iff_isOpen.mpr hopenA])
    · intro hy0eq
      refine ⟨?_, fun hyA_int ↦ ?_⟩
      · rw [hA_cl, mem_euclideanBox_iff]
        intro i; fin_cases i
        · simp [a₀, b₀, hy0eq]
        · simp [a₀, b₀]; constructor <;> linarith [hy1.1, hy1.2]
      · have hyA : y ∈ 𝒜 := by
          have : interior 𝒜 = 𝒜 := interior_eq_iff_isOpen.mpr
            (by rw [hA_eq]; exact isOpen_interior)
          rwa [this] at hyA_int
        linarith [hyA.1]
  have hfront_char : ∀ y ∈ reducedBoundary volume ⊤ stokesUnitSquare,
      y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1 := by
    intro y hy
    have hfr := reducedBoundary_subset_frontier hy
    have hcl : y ∈ euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 1] := by
      rw [← hclosure]; exact hfr.1
    have hnot : y ∉ stokesUnitSquare := by
      have h2 := hfr.2; rwa [stokesUnitSquare_def, interior_interior] at h2
    rw [mem_euclideanBox_iff] at hcl
    rw [stokesUnitSquare_def, interior_euclideanBox] at hnot
    simp only [Set.mem_ofPred_eq, not_forall, not_and] at hnot
    obtain ⟨i, hi⟩ := hnot
    fin_cases i
    · have h0 := hcl 0
      simp only [PiLp.zero_apply, Matrix.cons_val_zero] at h0 hi
      rcases lt_or_eq_of_le h0.1 with hlt | heq
      · exact Or.inr (Or.inl (le_antisymm h0.2 (le_of_not_gt (hi hlt))))
      · exact Or.inl heq.symm
    · have h1 := hcl 1
      simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 hi
      rcases lt_or_eq_of_le h1.1 with hlt | heq
      · exact Or.inr (Or.inr (Or.inr (le_antisymm h1.2 (le_of_not_gt (hi hlt)))))
      · exact Or.inr (Or.inr (Or.inl heq.symm))
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      ext i; simp [EuclideanSpace.basisFun_apply]
    rw [h0]; exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have he1_norm : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
    have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext i; simp [EuclideanSpace.basisFun_apply]
    rw [h1]; exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
  have houter_bot : ∀ y ∈ reducedBoundary volume ⊤ stokesUnitSquare, y 1 = 0 →
      outerNormal volume ⊤ stokesUnitSquare y = -EuclideanSpace.single (1 : Fin 2) 1 :=
    fun y hy hy1 ↦ outerNormal_eq_of_forall_inner_lt (by norm_num) hy (by rw [norm_neg, he1_norm])
      fun x hx ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hlt : 0 < x 1 := (hmem_sq x hx 1).1
        simp only [Fin.isValue, WithLp.ofLp_neg, PiLp.ofLp_single, WithLp.ofLp_sub, star_trivial,
          dotProduct_sub, neg_dotProduct, single_dotProduct, one_mul, sub_neg_eq_add, add_zero,
          hy1]
        linarith
  have houter_top : ∀ y ∈ reducedBoundary volume ⊤ stokesUnitSquare, y 1 = 1 →
      outerNormal volume ⊤ stokesUnitSquare y = EuclideanSpace.single (1 : Fin 2) 1 :=
    fun y hy hy1 ↦ outerNormal_eq_of_forall_inner_lt (by norm_num) hy he1_norm fun x hx ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hlt : x 1 < 1 := (hmem_sq x hx 1).2
      simp only [Fin.isValue, PiLp.ofLp_single, WithLp.ofLp_sub, star_trivial, dotProduct_sub,
        single_dotProduct, one_mul, hy1]
      linarith
  have hstrong : IsStrongCarotidStokesOn 1 1 stokesUnitSquare ΓD ∅ ΓpBar u₀ p₀ := by
    rw [isStrongCarotidStokesOn_iff]
    refine ⟨?_, ?_, fun _ _ ↦ rfl, fun _ hy ↦ False.elim hy, fun y _ ↦ ?_⟩
    · intro x _
      have hvisc : stokesViscousStress 1 u₀ = 0 := by
        funext z; ext i j; simp [stokesViscousStress_apply, symmGrad_apply, u₀]
      have hgrad : spatialGrad p₀ x = 0 := by ext i; simp [spatialGrad_apply, p₀]
      rw [hvisc, hgrad, add_zero]; ext i; simp [divMatrix_apply]
    · intro x _; simp [spatialDiv_apply, u₀]
    · ext i
      have hvisc : stokesViscousStress 1 u₀ y = 0 := by
        ext r c; simp [stokesViscousStress_apply, symmGrad_apply, u₀]
      have hst : stokesCauchyStress 1 u₀ p₀ y = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [stokesCauchyStress_def, hvisc, zero_sub]; simp [p₀]
      change ((stokesCauchyStress 1 u₀ p₀ y).mulVec
        (WithLp.ofLp (outerNormal volume ⊤ stokesUnitSquare y))) i = _
      rw [hst, Matrix.neg_mulVec, Matrix.one_mulVec]; simp
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (1 - x 0) • EuclideanSpace.single 0 1
  have hφ_cd : ContDiffOn ℝ 1 φ Set.univ :=
    (contDiff_const.sub
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).smul
      contDiff_const |>.contDiffOn
  have hφ_div : ∀ x, spatialDiv φ x = -1 := fun x ↦ by
    rw [spatialDiv_apply, Fin.sum_univ_two]
    have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y 0) = fun y ↦ 1 - y 0 := by
      funext y; simp [φ]
    have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y 1) = fun _ ↦ (0 : ℝ) := by
      funext y; simp [φ]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - y 0) (-p0) x := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - y 0) = fun y ↦ 1 - p0 y := rfl
      rw [hfn]
      refine ((hasFDerivAt_const (1 : ℝ) x).sub p0.hasFDerivAt).congr_fderiv ?_
      ext w; simp
    rw [h0, h1, partialDeriv_apply, hd0.fderiv]
    simp [p0]
  have hvol_sq : volume.real stokesUnitSquare = 1 := by
    have hpre : stokesUnitSquare =
        WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
      ext x; rw [stokesUnitSquare_def, interior_euclideanBox]
      simp only [Set.mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_Ioo,
        Fin.forall_fin_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    rw [measureReal_def, hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
    simp
  have hΓp_meas : MeasurableSet ΓpBar :=
    isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
  have hΓD_disj : Disjoint ΓD ΓpBar := disjoint_sdiff_self_left.mono_right inter_subset_right
  have hcov_R : reducedBoundary volume ⊤ stokesUnitSquare ⊆ ΓD ∪ ∅ ∪ ΓpBar := fun y hy ↦ by
    have hfr := reducedBoundary_subset_frontier hy
    by_cases hyA : y ∈ frontier 𝒜
    · exact Or.inr ⟨hfr, hyA⟩
    · exact Or.inl (Or.inl ⟨hfr, hyA⟩)
  have hGG_φ := integral_spatialDiv_eq_integral_inner_outerNormal hΩ_perim hΩ_bdd isOpen_univ
    (subset_univ _) hφ_cd
  have hlhs_φ : ∫ x in stokesUnitSquare, spatialDiv φ x = -1 := by
    simp_rw [hφ_div, setIntegral_const, smul_eq_mul, hvol_sq, one_mul]
  have hsplit := setIntegral_reducedBoundary_partition MeasurableSet.empty hΓp_meas
    (disjoint_empty _) hΓD_disj (empty_disjoint _) hcov_R
    (integrableOn_reducedBoundary_inner hΩ_bdd isOpen_univ (subset_univ _) hφ_cd.continuousOn)
  have hD_zero : ∫ y in reducedBoundary volume ⊤ stokesUnitSquare ∩ ΓD,
      ⟪φ y, outerNormal volume ⊤ stokesUnitSquare y⟫_ℝ ∂μHE[1] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y ⟨hyR, hyD⟩ ↦ ?_
    have hy0ne : y 0 ≠ 0 := fun h0 ↦ hyD.2 ((hΓp_eq y hyD.1).mpr h0)
    rcases hfront_char y hyR with h0 | h1 | h2 | h3
    · exact absurd h0 hy0ne
    · simp [φ, h1]
    · rw [houter_bot y hyR h2, inner_neg_right, real_inner_smul_left,
        EuclideanSpace.inner_single_right]; simp
    · rw [houter_top y hyR h3, real_inner_smul_left, EuclideanSpace.inner_single_right]; simp
  have hp_eq : (∫ y in reducedBoundary volume ⊤ stokesUnitSquare ∩ ΓpBar,
      ⟪φ y, outerNormal volume ⊤ stokesUnitSquare y⟫_ℝ ∂μHE[1]) =
      ∫ y in reducedBoundary volume ⊤ stokesUnitSquare ∩ ΓpBar,
        ⟪v y, outerNormal volume ⊤ stokesUnitSquare y⟫_ℝ ∂μHE[1] :=
    setIntegral_congr_fun (measurableSet_reducedBoundary_measurability.inter hΓp_meas)
      fun y ⟨_, hyp⟩ ↦ by
      simp [φ, v, (hΓp_eq y hyp.1).mp hyp.2]
  have hL_val : stokesContL 1 stokesUnitSquare ΓpBar v = 1 := by
    have h0 : (∫ y in reducedBoundary volume ⊤ stokesUnitSquare ∩ (∅ : Set _),
        ⟪φ y, outerNormal volume ⊤ stokesUnitSquare y⟫_ℝ ∂μHE[1]) = 0 := by simp
    have hflux : ∫ y in reducedBoundary volume ⊤ stokesUnitSquare ∩ ΓpBar,
        ⟪v y, outerNormal volume ⊤ stokesUnitSquare y⟫_ℝ ∂μHE[1] = -1 := by
      linarith [hGG_φ, hlhs_φ, hsplit, hD_zero, h0, hp_eq]
    rw [stokesContL_def, hflux]; ring
  have hA_val : stokesNitscheContA 1 100 (1 / 32) stokesUnitSquare ΓD u₀ v = 0 := by
    rw [stokesNitscheContA_def]
    have hsymm_u₀ : ∀ x, symmGrad u₀ x = 0 := fun x ↦ by ext i j; simp [symmGrad_apply, u₀]
    simp_rw [hsymm_u₀]; simp [u₀]
  have hB_paper_val : stokesPaperContB stokesUnitSquare p₀ v = 0 := by
    rw [stokesPaperContB_def]
    have hdiv_v : ∀ x, spatialDiv v x = 0 := fun x ↦ by simp [spatialDiv_apply, v]
    simp_rw [hdiv_v, mul_zero, integral_zero, neg_zero]
  have hcons := stokesNitscheCont_consistent 1 100 (1 / 32) 1 hΩ_perim hΩ_bdd isOpen_univ
    (subset_univ _) MeasurableSet.empty hΓp_meas (disjoint_empty _) hΓD_disj (empty_disjoint _)
    hcov_R contDiffOn_const contDiffOn_const hstrong (v := v) contDiffOn_const
    (q := fun _ ↦ (0 : ℝ))
  refine ⟨hsub_A, hstrong, ?_, hL_val, hcons.1⟩
  rw [hA_val, hB_paper_val, add_zero]

/-- Explicit consistency verification of `stokesNitscheContB` on the unit square with `μ = 1`,
`pBar = 1`, `β = 100`, `h = 1 / 32`. -/
theorem stokesNitscheCont_consistent_unitSquare :
    let 𝒜 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 2}
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := immersedDirichletWall stokesUnitSquare 𝒜
    let ΓpBar : Set (EuclideanSpace ℝ (Fin 2)) := frontier stokesUnitSquare ∩ frontier 𝒜
    let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    stokesNitscheContA 1 100 (1 / 32) stokesUnitSquare ΓD u₀ v +
      stokesNitscheContB stokesUnitSquare ΓD p₀ v = 1 ∧
      stokesContL 1 stokesUnitSquare ΓpBar v = 1 := by
  obtain ⟨_, _, _, hL, hcons⟩ := not_stokesPaperCont_consistent_unitSquare
  exact ⟨hcons.trans hL, hL⟩

/-- **Pure-Dirichlet Disconnected-Component Singularity**: on any bounded domain `Ω₂` of locally
finite perimeter whose entire reduced boundary carries Nitsche Dirichlet boundary conditions
(`reducedBoundary volume ⊤ Ω₂ ⊆ ΓD`), `(0, 1)` annihilates `stokesNitscheContA` and
`stokesNitscheContB` against every `C¹` test pair `(v, q)` on an open neighborhood of
`closure Ω₂`. -/
theorem stokesNitscheCont_pureDirichlet_singular_component (μ β h : ℝ)
    {Ω₂ U ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₂ : HasLocallyFinitePerimeterOn volume ⊤ Ω₂) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hU : IsOpen U) (hsub : closure Ω₂ ⊆ U)
    (hΓD : reducedBoundary volume ⊤ Ω₂ ⊆ ΓD)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiffOn ℝ 1 v U) :
    stokesNitscheContA μ β h Ω₂ ΓD 0 v = 0 ∧
      stokesNitscheContB Ω₂ ΓD (fun _ ↦ 1) v = 0 ∧
      stokesNitscheContB Ω₂ ΓD q 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stokesNitscheContA_def]
    have hsymm0 : ∀ x, symmGrad (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
      fun x ↦ by ext i j; simp [symmGrad_apply]
    simp only [hsymm0, LinearEquiv.map_zero, LinearMap.zero_apply, Pi.zero_apply,
      inner_zero_left, inner_zero_right, integral_zero, add_zero, sub_zero, mul_zero]
  · rw [stokesNitscheContB_def]
    have hGG := integral_spatialDiv_eq_integral_inner_outerNormal hΩ₂ hΩ₂_bdd hU hsub hv
    rw [inter_eq_left.mpr hΓD]; simp only [one_mul]; linarith [hGG]
  · rw [stokesNitscheContB_def]
    have hdiv0 : ∀ x, spatialDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
      fun x ↦ by simp [spatialDiv_apply]
    simp_rw [hdiv0, mul_zero, integral_zero, Pi.zero_apply, inner_zero_left, mul_zero,
      integral_zero, neg_zero, add_zero]

end ContinuumNitsche

/-! ### 3. Exact 2D Plane Poiseuille and 3D Cylindrical Hagen–Poiseuille Flows -/

section ExactFlows

private lemma hasDerivAt_term (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x := by
  simpa using ((hasDerivAt_id x).pow n).const_mul a

/-- 2D Plane Poiseuille velocity field `(Δp / (2 μ L) y (H - y), 0)`
in channel `[0, L] × [0, H]`. -/
@[expose] def poiseuille2DVelocity (μ dp L H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (dp / (2 * μ * L) * x 1 * (H - x 1)) • EuclideanSpace.single 0 1

/-- Definitional unfolding of `StabilizedStokes.poiseuille2DVelocity`. -/
theorem poiseuille2DVelocity_def (μ dp L H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuille2DVelocity μ dp L H x =
      (dp / (2 * μ * L) * x 1 * (H - x 1)) • EuclideanSpace.single 0 1 := rfl

/-- Coordinate evaluation of `StabilizedStokes.poiseuille2DVelocity`. -/
@[simp, grind =]
theorem poiseuille2DVelocity_apply (μ dp L H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    poiseuille2DVelocity μ dp L H x i =
      if i = 0 then dp / (2 * μ * L) * x 1 * (H - x 1) else 0 := by
  fin_cases i <;> simp [poiseuille2DVelocity_def]

/-- No-slip wall boundary condition for `poiseuille2DVelocity` at `y = 0` and `y = H`. -/
theorem poiseuille2DVelocity_wall (μ dp L H : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0 ∨ x 1 = H) : poiseuille2DVelocity μ dp L H x = 0 := by
  rcases hx with h0 | hH
  · ext i; simp [h0]
  · ext i; simp [hH]

/-- 2D Plane Poiseuille linear pressure drop `p(x, y) = Δp (1 - x / L)`. -/
@[expose] def poiseuille2DPressure (dp L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dp * (1 - x 0 / L)

/-- Definitional unfolding of `StabilizedStokes.poiseuille2DPressure`. -/
theorem poiseuille2DPressure_def (dp L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuille2DPressure dp L x = dp * (1 - x 0 / L) := rfl

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Exact 2D Plane Poiseuille Stokes Solution**: `(poiseuille2DVelocity, poiseuille2DPressure)`
satisfies `div u = 0` and `-div(2 μ ∇^s u) + ∇ p = 0` everywhere on `ℝ²`. -/
theorem poiseuille2D_strongStokes {μ dp L H : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (poiseuille2DVelocity μ dp L H) x = 0 ∧
      -divMatrix (stokesViscousStress μ (poiseuille2DVelocity μ dp L H)) x +
        spatialGrad (poiseuille2DPressure dp L) x = 0 := by
  let C : ℝ := dp / (2 * μ * L)
  let p2₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let p2₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hu0_f : ∀ z, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      poiseuille2DVelocity μ dp L H y 0) ((C * (H - 2 * z 1)) • p2₁) z := fun z ↦ by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ poiseuille2DVelocity μ dp L H y 0) =
        fun y ↦ C * p2₁ y * (H - p2₁ y) := funext fun y ↦ by simp [C, p2₁]
    rw [hfn]
    have hmul := (p2₁.hasFDerivAt.const_mul C).mul ((hasFDerivAt_const H z).sub p2₁.hasFDerivAt)
    convert hmul using 1
    ext w; simp [C, p2₁]; ring
  have hu1_f : (fun y : EuclideanSpace ℝ (Fin 2) ↦ poiseuille2DVelocity μ dp L H y 1) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp
  have hp_f : HasFDerivAt (poiseuille2DPressure dp L) ((-dp / L) • p2₀) x := by
    have hfn : poiseuille2DPressure dp L =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ dp - (dp / L) * p2₀ y :=
      funext fun y ↦ by rw [poiseuille2DPressure_def]; simp [p2₀]; ring
    rw [hfn]
    refine ((hasFDerivAt_const dp x).sub (p2₀.hasFDerivAt.const_mul (dp / L))).congr_fderiv ?_
    ext w; simp [p2₀]; ring
  have hdiv : spatialDiv (poiseuille2DVelocity μ dp L H) x = 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_two, partialDeriv_apply, (hu0_f x).fderiv,
      partialDeriv_apply, hu1_f, (hasFDerivAt_const (0 : ℝ) x).fderiv]
    simp [p2₁]
  let M2fn : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ := fun z i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then μ * C * (H - 2 * z 1) else 0
  let M2 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦ Matrix.of (M2fn z)
  have hvisc_eq : stokesViscousStress μ (poiseuille2DVelocity μ dp L H) = M2 := by
    funext z; ext i j
    simp only [stokesViscousStress_apply, symmGrad_apply, partialDeriv_apply, M2,
      Matrix.of_apply]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · rw [(hu0_f z).fderiv]; simp [p2₁, M2fn]
    · rw [(hu0_f z).fderiv, hu1_f, (hasFDerivAt_const (0 : ℝ) z).fderiv]
      simp [C, p2₁, M2fn]; ring
    · rw [(hu0_f z).fderiv, hu1_f, (hasFDerivAt_const (0 : ℝ) z).fderiv]
      simp [C, p2₁, M2fn]; ring
    · rw [hu1_f, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp [M2fn]
  have hmom : -divMatrix (stokesViscousStress μ (poiseuille2DVelocity μ dp L H)) x +
      spatialGrad (poiseuille2DPressure dp L) x = 0 := by
    rw [hvisc_eq]
    have hd01 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ μ * C * (H - 2 * z 1))
        ((-2 * μ * C) • p2₁) x := by
      have hsub := ((hasFDerivAt_const H x).sub (p2₁.hasFDerivAt.const_mul 2)).const_mul (μ * C)
      refine hsub.congr_fderiv ?_
      ext w; simp [p2₁]; ring
    ext i
    rw [PiLp.add_apply, PiLp.neg_apply, divMatrix_apply, spatialGrad_apply,
      partialDeriv_apply, hp_f.fderiv, Fin.sum_univ_two]
    rcases fin2_eq i with rfl | rfl
    · have hc0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ M2 z 0 0) = fun _ ↦ 0 := rfl
      have hc1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ M2 z 0 1) =
          fun z ↦ μ * C * (H - 2 * z 1) := rfl
      rw [partialDeriv_apply, partialDeriv_apply, hc0, hc1, (hasFDerivAt_const (0 : ℝ) x).fderiv,
        hd01.fderiv]
      simp [p2₁, p2₀]
      dsimp [C]; field_simp [hμ.ne', hL.ne']; ring
    · have hc0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ M2 z 1 0) =
          fun z ↦ μ * C * (H - 2 * z 1) := rfl
      have hc1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ M2 z 1 1) = fun _ ↦ 0 := rfl
      rw [partialDeriv_apply, partialDeriv_apply, hc0, hc1, hd01.fderiv,
        (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp [p2₁, p2₀]
  exact ⟨hdiv, hmom⟩

/-- Exact 2D plane Poiseuille volumetric flux `Q = Δp H³ / (12 μ L)` per unit span. -/
theorem poiseuille2D_flux {μ dp L H : ℝ} (hμ : 0 < μ) (hL : 0 < L) (x₀ : ℝ) :
    ∫ y in (0 : ℝ)..H, (poiseuille2DVelocity μ dp L H !₂[x₀, y]) 0 =
      dp * H ^ 3 / (12 * μ * L) := by
  have hfn : (fun y : ℝ ↦ (poiseuille2DVelocity μ dp L H !₂[x₀, y]) 0) =
      fun y ↦ (dp / (2 * μ * L)) * (H * y - y ^ 2) := funext fun y ↦ by
    simp [poiseuille2DVelocity_apply]; ring
  rw [hfn, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun y ↦ H * y ^ 2 / 2 - y ^ 3 / 3
  have hderiv : ∀ y ∈ Set.uIcc 0 H, HasDerivAt F (H * y - y ^ 2) y := fun y _ ↦ by
    convert (hasDerivAt_term (H / 2) 2 y).sub (hasDerivAt_term (1 / 3 : ℝ) 3 y) using 1
    · ext t; dsimp [F]; ring
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; field_simp [hμ.ne', hL.ne']; ring

/-- 3D cylindrical Hagen–Poiseuille velocity field `(Δp / (4 μ L) (R² - x² - y²)) e₂`. -/
@[expose] def hagenPoiseuille3DVelocity (μ dp L R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (dp / (4 * μ * L) * (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2))) • EuclideanSpace.single 2 1

/-- Definitional unfolding of `StabilizedStokes.hagenPoiseuille3DVelocity`. -/
theorem hagenPoiseuille3DVelocity_def (μ dp L R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hagenPoiseuille3DVelocity μ dp L R x =
      (dp / (4 * μ * L) * (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2))) • EuclideanSpace.single 2 1 := rfl

/-- Coordinate evaluation of `StabilizedStokes.hagenPoiseuille3DVelocity`. -/
@[simp, grind =]
theorem hagenPoiseuille3DVelocity_apply (μ dp L R : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    hagenPoiseuille3DVelocity μ dp L R x i =
      if i = 2 then dp / (4 * μ * L) * (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) else 0 := by
  fin_cases i <;> simp [hagenPoiseuille3DVelocity_def]

/-- No-slip wall boundary condition for `hagenPoiseuille3DVelocity`
on the cylinder `x² + y² = R²`. -/
theorem hagenPoiseuille3DVelocity_wall (μ dp L R : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 = R ^ 2) : hagenPoiseuille3DVelocity μ dp L R x = 0 := by
  ext i; simp [hx]

/-- 3D cylindrical Hagen–Poiseuille linear pressure drop `p(x, y, z) = Δp (1 - z / L)`. -/
@[expose] def hagenPoiseuille3DPressure (dp L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dp * (1 - x 2 / L)

/-- Definitional unfolding of `StabilizedStokes.hagenPoiseuille3DPressure`. -/
theorem hagenPoiseuille3DPressure_def (dp L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hagenPoiseuille3DPressure dp L x = dp * (1 - x 2 / L) := rfl

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **Exact 3D Cylindrical Hagen–Poiseuille Stokes Solution**:
`(hagenPoiseuille3DVelocity, hagenPoiseuille3DPressure)` satisfies `div u = 0` and
`-div(2 μ ∇^s u) + ∇ p = 0` everywhere on `ℝ³`. -/
theorem hagenPoiseuille3D_strongStokes {μ dp L R : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (hagenPoiseuille3DVelocity μ dp L R) x = 0 ∧
      -divMatrix (stokesViscousStress μ (hagenPoiseuille3DVelocity μ dp L R)) x +
        spatialGrad (hagenPoiseuille3DPressure dp L) x = 0 := by
  let C : ℝ := dp / (4 * μ * L)
  let p3₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p3₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let p3₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 2
  have hu0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ hagenPoiseuille3DVelocity μ dp L R y 0) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp
  have hu1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ hagenPoiseuille3DVelocity μ dp L R y 1) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp
  have hu2_f : ∀ z, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      hagenPoiseuille3DVelocity μ dp L R y 2)
      ((-2 * C * z 0) • p3₀ + (-2 * C * z 1) • p3₁) z := fun z ↦ by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ hagenPoiseuille3DVelocity μ dp L R y 2) =
        fun y ↦ C * (R ^ 2 - (p3₀ y * p3₀ y + p3₁ y * p3₁ y)) := funext fun y ↦ by
      simp [C, p3₀, p3₁, sq]
    rw [hfn]
    have hp0 := (p3₀.hasFDerivAt (x := z)).mul (p3₀.hasFDerivAt (x := z))
    have hp1 := (p3₁.hasFDerivAt (x := z)).mul (p3₁.hasFDerivAt (x := z))
    have hsub := ((hasFDerivAt_const (R ^ 2) z).sub (hp0.add hp1)).const_mul C
    refine hsub.congr_fderiv ?_
    ext w; simp [C, p3₀, p3₁]; ring
  have hp_f : HasFDerivAt (hagenPoiseuille3DPressure dp L) ((-dp / L) • p3₂) x := by
    have hfn : hagenPoiseuille3DPressure dp L =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ dp - (dp / L) * p3₂ y :=
      funext fun y ↦ by rw [hagenPoiseuille3DPressure_def]; simp [p3₂]; ring
    rw [hfn]
    refine ((hasFDerivAt_const dp x).sub (p3₂.hasFDerivAt.const_mul (dp / L))).congr_fderiv ?_
    ext w; simp [p3₂]; ring
  have hdiv : spatialDiv (hagenPoiseuille3DVelocity μ dp L R) x = 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_three, partialDeriv_apply, hu0,
      (hasFDerivAt_const (0 : ℝ) x).fderiv, partialDeriv_apply, hu1,
      (hasFDerivAt_const (0 : ℝ) x).fderiv, partialDeriv_apply, (hu2_f x).fderiv]
    simp [p3₀, p3₁]
  let M3fn : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ := fun z i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -2 * μ * C * z 0
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2 * μ * C * z 1
    else 0
  let M3 : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun z ↦ Matrix.of (M3fn z)
  have hvisc_eq : stokesViscousStress μ (hagenPoiseuille3DVelocity μ dp L R) = M3 := by
    funext z; ext i j
    simp only [stokesViscousStress_apply, symmGrad_apply, partialDeriv_apply, M3,
      Matrix.of_apply]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    · rw [hu0, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp [M3fn]
    · rw [hu0, hu1, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp [M3fn]
    · rw [hu0, (hasFDerivAt_const (0 : ℝ) z).fderiv, (hu2_f z).fderiv]
      simp [C, p3₀, p3₁, M3fn]; ring
    · rw [hu0, hu1, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp [M3fn]
    · rw [hu1, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp [M3fn]
    · rw [hu1, (hasFDerivAt_const (0 : ℝ) z).fderiv, (hu2_f z).fderiv]
      simp [C, p3₀, p3₁, M3fn]; ring
    · rw [hu0, (hasFDerivAt_const (0 : ℝ) z).fderiv, (hu2_f z).fderiv]
      simp [C, p3₀, p3₁, M3fn]; ring
    · rw [hu1, (hasFDerivAt_const (0 : ℝ) z).fderiv, (hu2_f z).fderiv]
      simp [C, p3₀, p3₁, M3fn]; ring
    · rw [(hu2_f z).fderiv]; simp [p3₀, p3₁, M3fn]
  have hmom : -divMatrix (stokesViscousStress μ (hagenPoiseuille3DVelocity μ dp L R)) x +
      spatialGrad (hagenPoiseuille3DPressure dp L) x = 0 := by
    rw [hvisc_eq]
    have hf0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ -2 * μ * C * z 0)
        ((-2 * μ * C) • p3₀) x :=
      p3₀.hasFDerivAt.const_mul (-2 * μ * C)
    have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ -2 * μ * C * z 1)
        ((-2 * μ * C) • p3₁) x :=
      p3₁.hasFDerivAt.const_mul (-2 * μ * C)
    ext i
    rw [PiLp.add_apply, PiLp.neg_apply, divMatrix_apply, spatialGrad_apply,
      partialDeriv_apply, hp_f.fderiv, Fin.sum_univ_three]
    rcases fin3_eq i with rfl | rfl | rfl
    · have h00 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 0 0) = fun _ ↦ 0 := rfl
      have h01 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 0 1) = fun _ ↦ 0 := rfl
      have h02 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 0 2) =
          fun z ↦ -2 * μ * C * z 0 := rfl
      rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, h00, h01, h02, hf0.fderiv,
        (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp [p3₀, p3₂]
    · have h10 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 1 0) = fun _ ↦ 0 := rfl
      have h11 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 1 1) = fun _ ↦ 0 := rfl
      have h12 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 1 2) =
          fun z ↦ -2 * μ * C * z 1 := rfl
      rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, h10, h11, h12, hf1.fderiv,
        (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp [p3₁, p3₂]
    · have h20 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 2 0) =
          fun z ↦ -2 * μ * C * z 0 := rfl
      have h21 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 2 1) =
          fun z ↦ -2 * μ * C * z 1 := rfl
      have h22 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ M3 z 2 2) = fun _ ↦ 0 := rfl
      rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, h20, h21, h22,
        hf0.fderiv, hf1.fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp [p3₀, p3₁, p3₂]
      dsimp [C]; field_simp [hμ.ne', hL.ne']; ring
  exact ⟨hdiv, hmom⟩

private lemma volume_toSphere_real_univ_fin2 :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ = 2 * Real.pi := by
  have h1 := integral_Ioo_pow_mul_toSphere_real_univ (E := EuclideanSpace ℝ (Fin 2))
    (μ := volume) (R := 1)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [hfin] at h1
  simp only [Nat.add_one_sub_one, pow_one] at h1
  have hIoo : ∫ s in Ioo (0 : ℝ) 1, s = 1 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s :=
      fun s _ ↦ by simpa using ((hasDerivAt_id s).pow 2).div_const 2
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [hIoo, hball] at h1
  linarith

/-- **Exact 3D Cylindrical Hagen–Poiseuille Flux Law** for cylindrical flow along the `e₂` axis:
`Q = π R⁴ Δp / (8 μ L)`. -/
theorem hagenPoiseuille3D_flux {μ dp L R : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hR : 0 < R) (z : ℝ) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      hagenPoiseuille3DVelocity μ dp L R !₂[y 0, y 1, z] 2 =
      Real.pi * R ^ 4 * dp / (8 * μ * L) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ dp / (4 * μ * L) * (R ^ 2 - ‖y‖ ^ 2)
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      hagenPoiseuille3DVelocity μ dp L R !₂[y 0, y 1, z] 2) = f := by
    funext y
    have hnorm : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [hagenPoiseuille3DVelocity_apply, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, f, hnorm]
  rw [hfn]
  have hf_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume :=
    (Continuous.continuousOn (by unfold f; fun_prop)).integrableOn_compact
      (isCompact_closedBall 0 R) |>.mono_set ball_subset_closedBall
  rw [setIntegral_ball_zero_eq_integral_Ioo hf_int, finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul]
  have hinner : ∀ s ∈ Ioo (0 : ℝ) R,
      s * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f (s • (θ : EuclideanSpace ℝ (Fin 2)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        (2 * Real.pi * (dp / (4 * μ * L))) * (R ^ 2 * s - s ^ 3) := by
    intro s hs
    have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f (s • (θ : EuclideanSpace ℝ (Fin 2))) = dp / (4 * μ * L) * (R ^ 2 - s ^ 2) := fun θ ↦ by
      dsimp [f]
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hconst, integral_const, smul_eq_mul, volume_toSphere_real_univ_fin2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun s ↦ R ^ 2 * s ^ 2 / 2 - s ^ 4 / 4
  have hderiv : ∀ s ∈ Set.uIcc 0 R, HasDerivAt F (R ^ 2 * s - s ^ 3) s := fun s _ ↦ by
    convert (hasDerivAt_term (R ^ 2 / 2) 2 s).sub (hasDerivAt_term (1 / 4 : ℝ) 4 s) using 1
    · ext t; dsimp [F]; ring
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; field_simp [hμ.ne', hL.ne']; ring

/-- **Stenotic Carotid Hagen–Poiseuille Flux Bounds**:
with `μ = 4 × 10⁻³`, `Δp = 1.73 × 10⁴`, `L = 8 × 10⁻³`, and `R = 1.75 × 10⁻⁴` (diameter
`2 R = 3.5 × 10⁻⁴`), the cylindrical pipe flux `Q = π R⁴ Δp / (8 μ L)` satisfies
`198 × 10⁻⁹ < Q < 200 × 10⁻⁹` (i.e. `198 < Q / 10⁻⁹ < 200` in cubic millimeters per second). -/
theorem hagenPoiseuille3D_stenotic_flux_bounds :
    let Q := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) (1.75e-4 : ℝ),
      hagenPoiseuille3DVelocity 4e-3 1.73e4 8e-3 1.75e-4 !₂[y 0, y 1, 0] 2
    (198e-9 : ℝ) < Q ∧ Q < 200e-9 := by
  intro Q
  have hQ : Q = Real.pi * ((1.75e-4 : ℝ) ^ 4 * 1.73e4 / (8 * 4e-3 * 8e-3)) := by
    dsimp only [Q]
    rw [hagenPoiseuille3D_flux (by norm_num) (by norm_num) (by norm_num) 0]; ring
  rw [hQ]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hcoeff_pos : (0 : ℝ) < (1.75e-4 : ℝ) ^ 4 * 1.73e4 / (8 * 4e-3 * 8e-3) := by norm_num
  have hlo : (198e-9 : ℝ) < 3.1415 * ((1.75e-4 : ℝ) ^ 4 * 1.73e4 / (8 * 4e-3 * 8e-3)) := by
    norm_num
  have hhi : 3.1416 * ((1.75e-4 : ℝ) ^ 4 * 1.73e4 / (8 * 4e-3 * 8e-3)) < 200e-9 := by
    norm_num
  constructor <;> nlinarith

end ExactFlows

end Papers.arxiv_2106_12347.StabilizedStokes
