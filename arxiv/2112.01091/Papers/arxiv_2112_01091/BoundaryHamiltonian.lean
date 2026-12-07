module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuum Medium Carrier and Boundary Hamiltonian

This module formalizes the continuum diffusive medium carrier and the boundary Hamiltonian
framework of Section 2 of Angèle Bouley and Claudio Landim, *Thermodynamics of
nonequilibrium driven diffusive systems in weak contact with boundary reservoirs*
(`arXiv:2112.01091v2`):

1. **Diffusive medium and differential operators** (`DiffusiveMedium`, `IsDiffusiveMedium`,
   `HasEinsteinRelation`): bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$, positive
   definite $d \times d$ diffusivity $D(\rho)$ and mobility $\sigma(\rho)$ satisfying the local
   Einstein relation $D(\rho) = f''(\rho)\,\sigma(\rho)$ (`\eqref{0-1}`), strictly positive
   continuous boundary coupling $\kappa$, and finite boundary jump measures $m_{\lambda,\rho}$
   (`\eqref{x5}`).
2. **Boundary moment functional** (`bdMomentExt`, `bdMoment`, `bdMomentDerivP`): extended-real and
   real boundary moment functionals `\eqref{x5}`, the two-Dirac nearest-neighbor specialization
   (Remark `\ref{rm01}`), and dominated differentiation under the integral sign
   (`hasDerivAt_bdMoment_of_integrable_exp`).
3. **Boundary Hamiltonian and variations** (`bdHamiltonian`, `bdHamiltonianDerivF`,
   `bdHamiltonianDerivRho`, `IsEquilibriumBoundary`): the boundary Hamiltonian `\eqref{x11}`, its
   functional derivative `\eqref{x8}`, the equilibrium boundary compatibility and sign conditions
   `\eqref{x13}` and `\eqref{3-06}`, and Gâteaux derivatives along $F$ and $\rho$.

## Main declarations

* `Papers.arxiv_2112_01091.DiffusiveMedium`,
  `Papers.arxiv_2112_01091.outerUnitNormal`,
  `Papers.arxiv_2112_01091.divergence`,
  `Papers.arxiv_2112_01091.hessianTrace`,
  `Papers.arxiv_2112_01091.freeEnergyDeriv`,
  `Papers.arxiv_2112_01091.freeEnergySecondDeriv`,
  `Papers.arxiv_2112_01091.diffusivityDeriv`,
  `Papers.arxiv_2112_01091.mobilityDeriv`,
  `Papers.arxiv_2112_01091.HasEinsteinRelation`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium`,
  `Papers.arxiv_2112_01091.IsEquilibriumBoundary`.
* `Papers.arxiv_2112_01091.IsDiffusiveMedium.isBoundedLipschitzDomain`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.domain_nonempty`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.isOpen_densityRange`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.densityRange_nonempty`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.isOpen_potentialRange`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.potentialRange_nonempty`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.continuous_kappa`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.kappa_pos`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.posDef_diffusivity`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.posDef_mobility`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.contDiffOn_diffusivity`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.contDiffOn_mobility`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.contDiffOn_freeEnergy`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.hasEinsteinRelation`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.isFiniteMeasure_bdJumpMeasure`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.isCompact_closure_domain`,
  `Papers.arxiv_2112_01091.IsDiffusiveMedium.isFiniteMeasure_euclideanSurface`,
  `Papers.arxiv_2112_01091.bdMoment`, `Papers.arxiv_2112_01091.bdMomentExt`,
  `Papers.arxiv_2112_01091.bdMomentDerivP`,
  `Papers.arxiv_2112_01091.bdMoment_dirac_pair`,
  `Papers.arxiv_2112_01091.bdMomentExt_dirac_pair`,
  `Papers.arxiv_2112_01091.hasDerivAt_bdMoment_of_integrable_exp`,
  `Papers.arxiv_2112_01091.bdHamiltonian`,
  `Papers.arxiv_2112_01091.bdHamiltonianDerivF`,
  `Papers.arxiv_2112_01091.bdHamiltonianDerivRho`,
  `Papers.arxiv_2112_01091.hasDerivAt_bdHamiltonian_add_smul_right`,
  `Papers.arxiv_2112_01091.hasDerivAt_bdHamiltonian_add_smul_left`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec0}`, lines 223–357):
  - `\eqref{x5}` — `bdMoment`, `bdMomentExt`.
  - Remark `\ref{rm01}` — `bdMoment_dirac_pair`, `bdMomentExt_dirac_pair`.
  - `\eqref{x11}`, `\eqref{x8}` — `bdHamiltonian`, `bdHamiltonianDerivF`,
    `hasDerivAt_bdHamiltonian_add_smul_right`.
  - `\eqref{0-1}` — `HasEinsteinRelation`.
  - `\eqref{x13}`, `\eqref{3-06}` — `IsEquilibriumBoundary`, `bdHamiltonianDerivRho_zero`,
    `IsEquilibriumBoundary.bdHamiltonianDerivF_zero_mul_nonpos`,
    `IsEquilibriumBoundary.bdHamiltonianDerivF_zero_eq_zero_iff`.

## Formalization Notes

None for the continuum boundary formalism of Section 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Continuum Medium Carrier, Differential Operators, and Structural Predicates -/

section CoreDefinitions

/-- A macroscopic driven diffusive medium in dimension `d`, bundling its bounded spatial domain
`domain ⊆ ℝ^d`, admissible density range, chemical potential range, boundary coupling `kappa`,
`d × d` diffusivity and mobility matrices, homogeneous free energy `freeEnergy`, and family of
boundary jump measures `bdJumpMeasure λ ρ`. -/
@[ext]
structure DiffusiveMedium (d : ℕ) where
  /-- Bounded spatial domain `Ω ⊆ ℝ^d`. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Admissible scalar density values `ℛ ⊆ ℝ`. -/
  densityRange : Set ℝ
  /-- Admissible chemical potential values `Λ ⊆ ℝ`. -/
  potentialRange : Set ℝ
  /-- Strictly positive continuous boundary coupling strength `κ : ℝ^d → ℝ`. -/
  kappa : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Matrix-valued diffusivity coefficient `D(ρ)`. -/
  diffusivity : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Matrix-valued mobility coefficient `σ(ρ)`. -/
  mobility : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Homogeneous equilibrium free energy density `f(ρ)`. -/
  freeEnergy : ℝ → ℝ
  /-- Boundary jump measure `m_{λ, ρ}` on `ℝ`. -/
  bdJumpMeasure : ℝ → ℝ → Measure ℝ

variable {d : ℕ}

/-- Measure-theoretic outer unit normal vector field `n` on `∂Ω`. -/
def outerUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y

/-- Definitional expansion of `outerUnitNormal`. -/
theorem outerUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    outerUnitNormal Ω y =
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y :=
  rfl

/-- Divergence `∇ · φ = Tr(Dφ)` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
def divergence (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Definitional expansion of `divergence`. -/
theorem divergence_def (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergence φ x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  rfl

/-- Matrix-weighted Hessian trace `Tr[A · Hess F(x)] = Tr(A ∘ D(∇F)(x))`. -/
def hessianTrace (A : Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    ((Matrix.toEuclideanLin A).comp
      (fderiv ℝ (∇ F) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `hessianTrace`. -/
theorem hessianTrace_def (A : Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianTrace A F x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((Matrix.toEuclideanLin A).comp
        (fderiv ℝ (∇ F) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- First derivative `f'(r)` of the homogeneous free energy. -/
def freeEnergyDeriv (M : DiffusiveMedium d) (r : ℝ) : ℝ := deriv M.freeEnergy r

/-- Definitional expansion of `freeEnergyDeriv`. -/
theorem freeEnergyDeriv_def (M : DiffusiveMedium d) (r : ℝ) :
    freeEnergyDeriv M r = deriv M.freeEnergy r :=
  rfl

/-- Second derivative `f''(r)` of the homogeneous free energy. -/
def freeEnergySecondDeriv (M : DiffusiveMedium d) (r : ℝ) : ℝ :=
  deriv (deriv M.freeEnergy) r

/-- Definitional expansion of `freeEnergySecondDeriv`. -/
theorem freeEnergySecondDeriv_def (M : DiffusiveMedium d) (r : ℝ) :
    freeEnergySecondDeriv M r = deriv (deriv M.freeEnergy) r :=
  rfl

/-- Entrywise derivative `D'(r)` of the diffusivity matrix. -/
def diffusivityDeriv (M : DiffusiveMedium d) (r : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ M.diffusivity s i j) r

/-- Entrywise evaluation of `diffusivityDeriv`. -/
@[simp, grind =]
theorem diffusivityDeriv_apply (M : DiffusiveMedium d) (r : ℝ) (i j : Fin d) :
    diffusivityDeriv M r i j = deriv (fun s ↦ M.diffusivity s i j) r :=
  rfl

/-- Entrywise derivative `σ'(r)` of the mobility matrix. -/
def mobilityDeriv (M : DiffusiveMedium d) (r : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ M.mobility s i j) r

/-- Entrywise evaluation of `mobilityDeriv`. -/
@[simp, grind =]
theorem mobilityDeriv_apply (M : DiffusiveMedium d) (r : ℝ) (i j : Fin d) :
    mobilityDeriv M r i j = deriv (fun s ↦ M.mobility s i j) r :=
  rfl

/-- Local Einstein relation `\eqref{0-1}`: `D(r) = f''(r) • σ(r)` for all `r ∈ M.densityRange`. -/
def HasEinsteinRelation (M : DiffusiveMedium d) : Prop :=
  ∀ r ∈ M.densityRange, M.diffusivity r = freeEnergySecondDeriv M r • M.mobility r

/-- Definitional expansion of `HasEinsteinRelation`. -/
theorem hasEinsteinRelation_def (M : DiffusiveMedium d) :
    HasEinsteinRelation M =
      (∀ r ∈ M.densityRange, M.diffusivity r = freeEnergySecondDeriv M r • M.mobility r) :=
  rfl

/-- Characterization of `HasEinsteinRelation`. -/
@[simp, grind =]
theorem hasEinsteinRelation_iff {M : DiffusiveMedium d} :
    HasEinsteinRelation M ↔
      ∀ r ∈ M.densityRange, M.diffusivity r = freeEnergySecondDeriv M r • M.mobility r :=
  Iff.rfl

/-- Standard regularity and positivity conditions for a continuum diffusive medium in Section 2:
nonempty bounded Lipschitz domain, open nonempty density and potential ranges, continuous strictly
positive boundary coupling `κ`, symmetric positive-definite `C¹` diffusivity and mobility
matrices, `C²` free energy satisfying the local Einstein relation, and finite boundary jump
measures. -/
def IsDiffusiveMedium (M : DiffusiveMedium d) : Prop :=
  IsBoundedLipschitzDomain M.domain ∧
  M.domain.Nonempty ∧
  IsOpen M.densityRange ∧
  M.densityRange.Nonempty ∧
  IsOpen M.potentialRange ∧
  M.potentialRange.Nonempty ∧
  Continuous M.kappa ∧
  (∀ x, 0 < M.kappa x) ∧
  (∀ r ∈ M.densityRange, (M.diffusivity r).PosDef ∧ (M.mobility r).PosDef) ∧
  (∀ i j, ContDiffOn ℝ 1 (fun r ↦ M.diffusivity r i j) M.densityRange) ∧
  (∀ i j, ContDiffOn ℝ 1 (fun r ↦ M.mobility r i j) M.densityRange) ∧
  ContDiffOn ℝ 2 M.freeEnergy M.densityRange ∧
  HasEinsteinRelation M ∧
  ∀ l ∈ M.potentialRange, ∀ r ∈ M.densityRange, IsFiniteMeasure (M.bdJumpMeasure l r)

/-- Definitional expansion of `IsDiffusiveMedium`. -/
theorem isDiffusiveMedium_def (M : DiffusiveMedium d) :
    IsDiffusiveMedium M =
      (IsBoundedLipschitzDomain M.domain ∧
      M.domain.Nonempty ∧
      IsOpen M.densityRange ∧
      M.densityRange.Nonempty ∧
      IsOpen M.potentialRange ∧
      M.potentialRange.Nonempty ∧
      Continuous M.kappa ∧
      (∀ x, 0 < M.kappa x) ∧
      (∀ r ∈ M.densityRange, (M.diffusivity r).PosDef ∧ (M.mobility r).PosDef) ∧
      (∀ i j, ContDiffOn ℝ 1 (fun r ↦ M.diffusivity r i j) M.densityRange) ∧
      (∀ i j, ContDiffOn ℝ 1 (fun r ↦ M.mobility r i j) M.densityRange) ∧
      ContDiffOn ℝ 2 M.freeEnergy M.densityRange ∧
      HasEinsteinRelation M ∧
      ∀ l ∈ M.potentialRange, ∀ r ∈ M.densityRange, IsFiniteMeasure (M.bdJumpMeasure l r)) :=
  rfl

/-- Characterization of `IsDiffusiveMedium`. -/
@[simp, grind =]
theorem isDiffusiveMedium_iff {M : DiffusiveMedium d} :
    IsDiffusiveMedium M ↔
      IsBoundedLipschitzDomain M.domain ∧
      M.domain.Nonempty ∧
      IsOpen M.densityRange ∧
      M.densityRange.Nonempty ∧
      IsOpen M.potentialRange ∧
      M.potentialRange.Nonempty ∧
      Continuous M.kappa ∧
      (∀ x, 0 < M.kappa x) ∧
      (∀ r ∈ M.densityRange, (M.diffusivity r).PosDef ∧ (M.mobility r).PosDef) ∧
      (∀ i j, ContDiffOn ℝ 1 (fun r ↦ M.diffusivity r i j) M.densityRange) ∧
      (∀ i j, ContDiffOn ℝ 1 (fun r ↦ M.mobility r i j) M.densityRange) ∧
      ContDiffOn ℝ 2 M.freeEnergy M.densityRange ∧
      HasEinsteinRelation M ∧
      ∀ l ∈ M.potentialRange, ∀ r ∈ M.densityRange, IsFiniteMeasure (M.bdJumpMeasure l r) :=
  Iff.rfl

/-- Domain bounded-Lipschitz regularity extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.isBoundedLipschitzDomain {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) : IsBoundedLipschitzDomain M.domain := hM.1

/-- Domain nonemptiness extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.domain_nonempty {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    M.domain.Nonempty := hM.2.1

/-- Openness of `M.densityRange` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.isOpen_densityRange {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    IsOpen M.densityRange := hM.2.2.1

/-- Nonemptiness of `M.densityRange` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.densityRange_nonempty {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) : M.densityRange.Nonempty := hM.2.2.2.1

/-- Openness of `M.potentialRange` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.isOpen_potentialRange {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) : IsOpen M.potentialRange := hM.2.2.2.2.1

/-- Nonemptiness of `M.potentialRange` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.potentialRange_nonempty {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) : M.potentialRange.Nonempty := hM.2.2.2.2.2.1

/-- Continuity of `M.kappa` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.continuous_kappa {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    Continuous M.kappa := hM.2.2.2.2.2.2.1

/-- Strict positivity of `M.kappa` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.kappa_pos {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < M.kappa x := hM.2.2.2.2.2.2.2.1 x

/-- Positive definiteness of `M.diffusivity r` for `r ∈ M.densityRange`. -/
theorem IsDiffusiveMedium.posDef_diffusivity {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) : (M.diffusivity r).PosDef :=
  (hM.2.2.2.2.2.2.2.2.1 r hr).1

/-- Positive definiteness of `M.mobility r` for `r ∈ M.densityRange`. -/
theorem IsDiffusiveMedium.posDef_mobility {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) : (M.mobility r).PosDef :=
  (hM.2.2.2.2.2.2.2.2.1 r hr).2

/-- `C¹` regularity of diffusivity entries on `M.densityRange`. -/
theorem IsDiffusiveMedium.contDiffOn_diffusivity {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (i j : Fin d) : ContDiffOn ℝ 1 (fun r ↦ M.diffusivity r i j) M.densityRange :=
  hM.2.2.2.2.2.2.2.2.2.1 i j

/-- `C¹` regularity of mobility entries on `M.densityRange`. -/
theorem IsDiffusiveMedium.contDiffOn_mobility {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (i j : Fin d) : ContDiffOn ℝ 1 (fun r ↦ M.mobility r i j) M.densityRange :=
  hM.2.2.2.2.2.2.2.2.2.2.1 i j

/-- `C²` regularity of free energy on `M.densityRange`. -/
theorem IsDiffusiveMedium.contDiffOn_freeEnergy {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) : ContDiffOn ℝ 2 M.freeEnergy M.densityRange :=
  hM.2.2.2.2.2.2.2.2.2.2.2.1

/-- Local Einstein relation `\eqref{0-1}` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.hasEinsteinRelation {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    HasEinsteinRelation M := hM.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Finiteness of boundary jump measures extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.isFiniteMeasure_bdJumpMeasure {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {l r : ℝ} (hl : l ∈ M.potentialRange) (hr : r ∈ M.densityRange) :
    IsFiniteMeasure (M.bdJumpMeasure l r) := hM.2.2.2.2.2.2.2.2.2.2.2.2.2 l hl r hr

/-- Compactness of `closure M.domain` extracted from `IsDiffusiveMedium`. -/
theorem IsDiffusiveMedium.isCompact_closure_domain {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) : IsCompact (closure M.domain) :=
  isCompact_of_isClosed_isBounded isClosed_closure
    (isBoundedLipschitzDomain_iff.mp hM.isBoundedLipschitzDomain).1.closure

/-- Finiteness of `TauCeti.PDE.euclideanSurfaceMeasure M.domain` for a diffusive medium. -/
theorem IsDiffusiveMedium.isFiniteMeasure_euclideanSurface {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure M.domain) := by
  rw [isFiniteMeasure_iff]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hM.isBoundedLipschitzDomain
  simpa [TauCeti.PDE.euclideanSurfaceMeasure_univ, TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_apply_univ] using hlt

end CoreDefinitions

/-! ### 2. Boundary Moment Functional and Boundary Hamiltonian -/

section BoundaryMoment

variable {d : ℕ}

/-- Real-valued boundary moment functional `ℳ^{bd}_{λ, ρ}(p) = ∫ (e^{px} - 1) dm_{λ, ρ}`
(`\eqref{x5}`), well-defined on the domain where `x ↦ exp (p * x)` is `m_{λ, ρ}`-integrable. -/
def bdMoment (M : DiffusiveMedium d) (l r p : ℝ) : ℝ :=
  ∫ x : ℝ, (Real.exp (p * x) - 1) ∂(M.bdJumpMeasure l r)

/-- Definitional expansion of `bdMoment`. -/
theorem bdMoment_def (M : DiffusiveMedium d) (l r p : ℝ) :
    bdMoment M l r p = ∫ x : ℝ, (Real.exp (p * x) - 1) ∂(M.bdJumpMeasure l r) :=
  rfl

/-- Extended-real boundary moment functional `ℳ^{bd}_{λ, ρ} : ℝ → [0, ∞] ∪ ℝ` (`\eqref{x5}`),
taking value `⊤` when `∫ exp (p * x) dm_{λ, ρ} = ∞`. -/
def bdMomentExt (M : DiffusiveMedium d) (l r p : ℝ) : EReal :=
  (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (p * x))
    ∂(M.bdJumpMeasure l r)).toEReal - ((M.bdJumpMeasure l r Set.univ).toReal : EReal)

/-- Definitional expansion of `bdMomentExt`. -/
theorem bdMomentExt_def (M : DiffusiveMedium d) (l r p : ℝ) :
    bdMomentExt M l r p =
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (p * x))
        ∂(M.bdJumpMeasure l r)).toEReal - ((M.bdJumpMeasure l r Set.univ).toReal : EReal) :=
  rfl

/-- At `p = 0`, `bdMoment M l r 0 = 0`. -/
@[simp, grind =]
theorem bdMoment_zero (M : DiffusiveMedium d) (l r : ℝ) : bdMoment M l r 0 = 0 := by
  simp [bdMoment]

/-- At `p = 0`, `bdMomentExt M l r 0 = 0` whenever `m_{λ, ρ}` is a finite measure. -/
theorem bdMomentExt_zero (M : DiffusiveMedium d) (l r : ℝ)
    [IsFiniteMeasure (M.bdJumpMeasure l r)] : bdMomentExt M l r 0 = 0 := by
  simp only [bdMomentExt, zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul]
  rw [← EReal.coe_ennreal_toReal (measure_ne_top (M.bdJumpMeasure l r) Set.univ), ← EReal.coe_sub,
    sub_self, EReal.coe_zero]

/-- When `x ↦ exp (p * x)` is `m_{λ, ρ}`-integrable and `m_{λ, ρ}` is finite, `bdMomentExt`
coincides with the finite real value `bdMoment`. -/
theorem bdMomentExt_eq_coe_of_integrable (M : DiffusiveMedium d) (l r p : ℝ)
    [IsFiniteMeasure (M.bdJumpMeasure l r)]
    (hint : Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r)) :
    bdMomentExt M l r p = (bdMoment M l r p : EReal) := by
  have heq : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (p * x))
      ∂(M.bdJumpMeasure l r)).toReal =
      ∫ x : ℝ, Real.exp (p * x) ∂(M.bdJumpMeasure l r) := by
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hint.aestronglyMeasurable]
  have hne_top : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (p * x))
      ∂(M.bdJumpMeasure l r)) ≠ ⊤ := by
    have hp := hint.lintegral_lt_top
    refine ne_of_lt ?_
    simpa [Real.eNorm_of_nonneg (Real.exp_pos _).le] using hp
  rw [bdMomentExt, ← EReal.coe_ennreal_toReal hne_top, heq, ← EReal.coe_sub, bdMoment,
    integral_sub hint (integrable_const 1), integral_const, smul_eq_mul, mul_one, Measure.real_def]

/-- When `x ↦ exp (p * x)` is not `m_{λ, ρ}`-integrable, `bdMomentExt` equals `⊤` (`+∞`). -/
theorem bdMomentExt_eq_top_of_not_integrable (M : DiffusiveMedium d) (l r p : ℝ)
    (hnot : ¬Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r)) :
    bdMomentExt M l r p = ⊤ := by
  have hlt : ¬ (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (p * x)) ∂(M.bdJumpMeasure l r) < ⊤) := by
    intro hfin
    apply hnot
    refine ⟨(Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (Real.exp_pos _).le] using hfin
  rw [not_lt_top_iff] at hlt
  rw [bdMomentExt, hlt]
  simp

/-- **Remark `\ref{rm01}`:** When `m_{λ, ρ} = C δ₁ + A δ_{-1}` for nonnegative creation and
annihilation rates `C` and `A`, `ℳ^{bd}_{λ, ρ}(p) = C (e^p - 1) + A (e^{-p} - 1)`. -/
theorem bdMoment_dirac_pair (M : DiffusiveMedium d) (l r p C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hmeas : M.bdJumpMeasure l r =
      ENNReal.ofReal C • Measure.dirac 1 + ENNReal.ofReal A • Measure.dirac (-1)) :
    bdMoment M l r p = C * (Real.exp p - 1) + A * (Real.exp (-p) - 1) := by
  have hi1 : Integrable (fun x : ℝ ↦ Real.exp (p * x) - 1)
      (ENNReal.ofReal C • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable (fun x : ℝ ↦ Real.exp (p * x) - 1)
      (ENNReal.ofReal A • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bdMoment, hmeas, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hA,
    smul_eq_mul, smul_eq_mul, mul_one, mul_neg, mul_one]

/-- Extended-real version of Remark `\ref{rm01}` for a two-Dirac jump measure `C δ₁ + A δ_{-1}`. -/
theorem bdMomentExt_dirac_pair (M : DiffusiveMedium d) (l r p C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hmeas : M.bdJumpMeasure l r =
      ENNReal.ofReal C • Measure.dirac 1 + ENNReal.ofReal A • Measure.dirac (-1)) :
    bdMomentExt M l r p = ((C * (Real.exp p - 1) + A * (Real.exp (-p) - 1) : ℝ) : EReal) := by
  have hfin : IsFiniteMeasure (M.bdJumpMeasure l r) := by
    rw [hmeas]
    have h1 : IsFiniteMeasure (ENNReal.ofReal C • Measure.dirac (1 : ℝ)) :=
      (Measure.dirac 1).smul_finite ENNReal.ofReal_ne_top
    have h2 : IsFiniteMeasure (ENNReal.ofReal A • Measure.dirac (-1 : ℝ)) :=
      (Measure.dirac (-1)).smul_finite ENNReal.ofReal_ne_top
    infer_instance
  have hint : Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r) := by
    rw [hmeas]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  rw [bdMomentExt_eq_coe_of_integrable M l r p hint,
    bdMoment_dirac_pair M l r p C A hC hA hmeas]

/-- Moment derivative `(ℳ^{bd}_{λ, ρ})'(p)` with respect to `p`. -/
def bdMomentDerivP (M : DiffusiveMedium d) (l r p : ℝ) : ℝ :=
  deriv (bdMoment M l r) p

/-- Definitional expansion of `bdMomentDerivP`. -/
theorem bdMomentDerivP_def (M : DiffusiveMedium d) (l r p : ℝ) :
    bdMomentDerivP M l r p = deriv (bdMoment M l r) p :=
  rfl

private lemma exp_integrable_between {μ : Measure ℝ} {pLo p₀ pHi : ℝ}
    (h1 : pLo ≤ p₀) (h2 : p₀ ≤ pHi)
    (hm : Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) μ)
    (hp : Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) μ) :
    Integrable (fun x : ℝ ↦ Real.exp (p₀ * x)) μ := by
  refine (hm.add hp).mono ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  rcases le_or_gt 0 x with hx | hx
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hx)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

private lemma mul_exp_abs_le {pLo pHi δ : ℝ} (hδ : 0 < δ) {q x : ℝ}
    (hq1 : pLo + δ ≤ q) (hq2 : q ≤ pHi - δ) :
    ‖x * Real.exp (q * x)‖ ≤ δ⁻¹ * (Real.exp (pLo * x) + Real.exp (pHi * x)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hstep := Real.add_one_le_exp (δ * x)
    have hmul : x * δ ≤ Real.exp (δ * x) := by linarith
    have hmul' : x ≤ δ⁻¹ * Real.exp (δ * x) :=
      calc x = δ⁻¹ * (x * δ) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * Real.exp (δ * x) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)
    calc x * Real.exp (q * x)
      _ ≤ (δ⁻¹ * Real.exp (δ * x)) * Real.exp (q * x) :=
          mul_le_mul_of_nonneg_right hmul' (Real.exp_pos _).le
      _ = δ⁻¹ * Real.exp ((q + δ) * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ δ⁻¹ * Real.exp (pHi * x) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
            (inv_nonneg.mpr hδ.le)
      _ ≤ δ⁻¹ * (Real.exp (pLo * x) + Real.exp (pHi * x)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
            (inv_nonneg.mpr hδ.le)
  · rw [abs_of_neg hx]
    have hstep := Real.add_one_le_exp (-(δ * x))
    have hmul : (-x) * δ ≤ Real.exp (-(δ * x)) := by linarith
    have hmul' : -x ≤ δ⁻¹ * Real.exp (-(δ * x)) :=
      calc -x = δ⁻¹ * ((-x) * δ) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * Real.exp (-(δ * x)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)
    calc (-x) * Real.exp (q * x)
      _ ≤ (δ⁻¹ * Real.exp (-(δ * x))) * Real.exp (q * x) :=
          mul_le_mul_of_nonneg_right hmul' (Real.exp_pos _).le
      _ = δ⁻¹ * Real.exp ((q - δ) * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ δ⁻¹ * Real.exp (pLo * x) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hδ.le)
          nlinarith
      _ ≤ δ⁻¹ * (Real.exp (pLo * x) + Real.exp (pHi * x)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
            (inv_nonneg.mpr hδ.le)

/-- Differentiation under the integral sign for `bdMoment`: whenever `exp (pLo * x)` and
`exp (pHi * x)` are `m_{λ, ρ}`-integrable with `pLo < p₀ < pHi`, `bdMoment M l r` is
differentiable at `p₀` with derivative `∫ x, x * exp (p₀ * x) dm_{λ, ρ}(x)`. -/
theorem hasDerivAt_bdMoment_of_integrable_exp (M : DiffusiveMedium d) (l r : ℝ)
    [IsFiniteMeasure (M.bdJumpMeasure l r)] {pLo p₀ pHi : ℝ} (hp1 : pLo < p₀) (hp2 : p₀ < pHi)
    (hm : Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure l r))
    (hp : Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure l r)) :
    HasDerivAt (bdMoment M l r)
      (∫ x : ℝ, x * Real.exp (p₀ * x) ∂(M.bdJumpMeasure l r)) p₀ := by
  let δ : ℝ := min (p₀ - pLo) (pHi - p₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hp1) (sub_pos.mpr hp2))
  let bound : ℝ → ℝ := fun x ↦ δ⁻¹ * (Real.exp (pLo * x) + Real.exp (pHi * x))
  have hbound_int : Integrable bound (M.bdJumpMeasure l r) := (hm.add hp).const_mul δ⁻¹
  have hball_mem : ball p₀ δ ∈ 𝓝 p₀ := ball_mem_nhds p₀ hδ
  have hmeas : ∀ᶠ q in 𝓝 p₀,
      AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (q * x) - 1) (M.bdJumpMeasure l r) :=
    Eventually.of_forall fun q ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const)
        |>.measurable.aestronglyMeasurable
  have hint₀ : Integrable (fun x : ℝ ↦ Real.exp (p₀ * x) - 1) (M.bdJumpMeasure l r) :=
    (exp_integrable_between hp1.le hp2.le hm hp).sub (integrable_const 1)
  have hmeas' : AEStronglyMeasurable (fun x : ℝ ↦ x * Real.exp (p₀ * x))
      (M.bdJumpMeasure l r) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.measurable.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂M.bdJumpMeasure l r, ∀ q ∈ ball p₀ δ, ‖x * Real.exp (q * x)‖ ≤ bound x :=
    Eventually.of_forall fun x q hq ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at hq
      have hδ1 : δ ≤ (p₀ - pLo) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hδ2 : δ ≤ (pHi - p₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact mul_exp_abs_le hδ (by linarith) (by linarith)
  have hdiff : ∀ᵐ x ∂M.bdJumpMeasure l r, ∀ q ∈ ball p₀ δ,
      HasDerivAt (fun s ↦ Real.exp (s * x) - 1) (x * Real.exp (q * x)) q :=
    Eventually.of_forall fun x q _ ↦ by
      have hmul : HasDerivAt (fun s ↦ s * x) x q := by
        simpa [one_mul] using (hasDerivAt_id q).mul_const x
      simpa [mul_comm] using (hmul.exp.sub_const 1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun q x ↦ Real.exp (q * x) - 1)
    hball_mem hmeas hint₀ hmeas' hbd hbound_int hdiff).2

/-- Closed-form derivative identity for `bdMomentDerivP` under local exponential integrability. -/
theorem bdMomentDerivP_eq_integral (M : DiffusiveMedium d) (l r : ℝ)
    [IsFiniteMeasure (M.bdJumpMeasure l r)] {pLo p₀ pHi : ℝ} (hp1 : pLo < p₀) (hp2 : p₀ < pHi)
    (hm : Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure l r))
    (hp : Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure l r)) :
    bdMomentDerivP M l r p₀ = ∫ x : ℝ, x * Real.exp (p₀ * x) ∂(M.bdJumpMeasure l r) :=
  (hasDerivAt_bdMoment_of_integrable_exp M l r hp1 hp2 hm hp).deriv

/-- Boundary Hamiltonian `\eqref{x11}`:
`ℋ^{bd}_λ(ρ, F) = ∫_{∂Ω} ℳ^{bd}_{λ(y), ρ(y)}(F(y)) κ(y) dS(y)`. -/
def bdHamiltonian (M : DiffusiveMedium d) (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ y, bdMoment M (lam y) (rho y) (F y) * M.kappa y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain

/-- Definitional expansion of `bdHamiltonian`. -/
theorem bdHamiltonian_def (M : DiffusiveMedium d) (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    bdHamiltonian M lam rho F =
      ∫ y, bdMoment M (lam y) (rho y) (F y) * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain :=
  rfl

/-- Functional derivative `δℋ^{bd}_λ / δF (ρ, F)(y) = κ(y) (ℳ^{bd}_{λ(y), ρ(y)})'(F(y))`
(`\eqref{x8}`). -/
def bdHamiltonianDerivF (M : DiffusiveMedium d) (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.kappa y * bdMomentDerivP M (lam y) (rho y) (F y)

/-- Definitional expansion of `bdHamiltonianDerivF`. -/
theorem bdHamiltonianDerivF_def (M : DiffusiveMedium d)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    bdHamiltonianDerivF M lam rho F y = M.kappa y * bdMomentDerivP M (lam y) (rho y) (F y) :=
  rfl

/-- Functional derivative
`δℋ^{bd}_λ / δρ (ρ, F)(y) = κ(y) ∂_r ℳ^{bd}_{λ(y), r}(F(y))|_{r = ρ(y)}`. -/
def bdHamiltonianDerivRho (M : DiffusiveMedium d) (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.kappa y * deriv (fun r ↦ bdMoment M (lam y) r (F y)) (rho y)

/-- Definitional expansion of `bdHamiltonianDerivRho`. -/
theorem bdHamiltonianDerivRho_def (M : DiffusiveMedium d)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    bdHamiltonianDerivRho M lam rho F y =
      M.kappa y * deriv (fun r ↦ bdMoment M (lam y) r (F y)) (rho y) :=
  rfl

/-- The first identity in `\eqref{3-06}`: `δℋ^{bd}_λ / δρ (ρ, 0) = 0`. -/
@[simp, grind =]
theorem bdHamiltonianDerivRho_zero (M : DiffusiveMedium d)
    (lam rho : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    bdHamiltonianDerivRho M lam rho 0 y = 0 := by
  simp [bdHamiltonianDerivRho]

/-- Equilibrium boundary compatibility `\eqref{x13}` and `\eqref{3-06}`:
1. `ℳ^{bd}_{λ, ρ}(f'(ρ) - λ) = 0` with integrable `exp((f'(ρ) - λ) x)`;
2. local exponential integrability around `0` so `(ℳ^{bd}_{λ, ρ})'(0)` is defined via
   `∫ x dm_{λ, ρ}`;
3. sign and strictness `(f'(ρ) - λ) (ℳ^{bd}_{λ, ρ})'(0) ≤ 0`, vanishing iff `f'(ρ) = λ`. -/
def IsEquilibriumBoundary (M : DiffusiveMedium d) : Prop :=
  ∀ l ∈ M.potentialRange, ∀ r ∈ M.densityRange,
    Integrable (fun x : ℝ ↦ Real.exp ((freeEnergyDeriv M r - l) * x)) (M.bdJumpMeasure l r) ∧
    bdMoment M l r (freeEnergyDeriv M r - l) = 0 ∧
    (∃ pLo pHi : ℝ, pLo < 0 ∧ 0 < pHi ∧
      Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure l r) ∧
      Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure l r)) ∧
    (freeEnergyDeriv M r - l) * bdMomentDerivP M l r 0 ≤ 0 ∧
    (bdMomentDerivP M l r 0 = 0 ↔ freeEnergyDeriv M r = l)

/-- Definitional expansion of `IsEquilibriumBoundary`. -/
theorem isEquilibriumBoundary_def (M : DiffusiveMedium d) :
    IsEquilibriumBoundary M =
      (∀ l ∈ M.potentialRange, ∀ r ∈ M.densityRange,
        Integrable (fun x : ℝ ↦ Real.exp ((freeEnergyDeriv M r - l) * x)) (M.bdJumpMeasure l r) ∧
        bdMoment M l r (freeEnergyDeriv M r - l) = 0 ∧
        (∃ pLo pHi : ℝ, pLo < 0 ∧ 0 < pHi ∧
          Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure l r) ∧
          Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure l r)) ∧
        (freeEnergyDeriv M r - l) * bdMomentDerivP M l r 0 ≤ 0 ∧
        (bdMomentDerivP M l r 0 = 0 ↔ freeEnergyDeriv M r = l)) :=
  rfl

/-- Characterization of `IsEquilibriumBoundary`. -/
@[simp, grind =]
theorem isEquilibriumBoundary_iff {M : DiffusiveMedium d} :
    IsEquilibriumBoundary M ↔
      ∀ l ∈ M.potentialRange, ∀ r ∈ M.densityRange,
        Integrable (fun x : ℝ ↦ Real.exp ((freeEnergyDeriv M r - l) * x)) (M.bdJumpMeasure l r) ∧
        bdMoment M l r (freeEnergyDeriv M r - l) = 0 ∧
        (∃ pLo pHi : ℝ, pLo < 0 ∧ 0 < pHi ∧
          Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure l r) ∧
          Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure l r)) ∧
        (freeEnergyDeriv M r - l) * bdMomentDerivP M l r 0 ≤ 0 ∧
        (bdMomentDerivP M l r 0 = 0 ↔ freeEnergyDeriv M r = l) :=
  Iff.rfl

/-- Boundary sign inequality from `\eqref{3-06}` for `δℋ^{bd}_λ / δF (ρ, 0)`. -/
theorem IsEquilibriumBoundary.bdHamiltonianDerivF_zero_mul_nonpos {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {lam rho : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hl : lam y ∈ M.potentialRange) (hr : rho y ∈ M.densityRange) :
    (freeEnergyDeriv M (rho y) - lam y) * bdHamiltonianDerivF M lam rho 0 y ≤ 0 := by
  have hpos : 0 < M.kappa y := hM.2.2.2.2.2.2.2.1 y
  have hle := (hbd (lam y) hl (rho y) hr).2.2.2.1
  rw [bdHamiltonianDerivF]
  change (freeEnergyDeriv M (rho y) - lam y) * (M.kappa y * bdMomentDerivP M (lam y) (rho y) 0) ≤ 0
  nlinarith

/-- Boundary vanishing criterion from `\eqref{3-06}`: `δℋ^{bd}_λ / δF (ρ, 0)(y) = 0` iff
`f'(ρ(y)) = λ(y)`. -/
theorem IsEquilibriumBoundary.bdHamiltonianDerivF_zero_eq_zero_iff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {lam rho : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hl : lam y ∈ M.potentialRange) (hr : rho y ∈ M.densityRange) :
    bdHamiltonianDerivF M lam rho 0 y = 0 ↔ freeEnergyDeriv M (rho y) = lam y := by
  have hpos : 0 < M.kappa y := hM.2.2.2.2.2.2.2.1 y
  rw [bdHamiltonianDerivF]
  change M.kappa y * bdMomentDerivP M (lam y) (rho y) 0 = 0 ↔ _
  rw [mul_eq_zero, or_iff_right hpos.ne']
  exact (hbd (lam y) hl (rho y) hr).2.2.2.2

end BoundaryMoment

/-! ### 3. Boundary Gâteaux Derivatives -/

section BoundaryVariations

variable {d : ℕ}

private lemma isFiniteMeasure_euclideanSurface {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [isFiniteMeasure_iff]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  simpa [TauCeti.PDE.euclideanSurfaceMeasure_univ, TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_apply_univ] using hlt

private lemma hasDerivAt_integral_of_compact_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {K : Set α} (hK_supp : ∀ᵐ x ∂μ, x ∈ K)
    {δ : ℝ} (hδ : 0 < δ) {Φ Φ' : ℝ → α → ℝ}
    (hΦ_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (Φ ε) μ)
    (hΦ_int0 : Integrable (Φ 0) μ)
    (hΦ'_meas : AEStronglyMeasurable (Φ' 0) μ)
    (hdiff : ∀ x ∈ K, ∀ ε ∈ ball (0 : ℝ) δ, HasDerivAt (fun s ↦ Φ s x) (Φ' ε x) ε)
    {C : ℝ} (hbound : ∀ x ∈ K, ∀ ε ∈ ball (0 : ℝ) δ, ‖Φ' ε x‖ ≤ C) :
    HasDerivAt (fun ε ↦ ∫ x, Φ ε x ∂μ) (∫ x, Φ' 0 x ∂μ) 0 :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hδ) hΦ_meas
    hΦ_int0 hΦ'_meas (hK_supp.mono fun x hx ε hε ↦ hbound x hx ε hε) (integrable_const C)
    (hK_supp.mono fun x hx ε hε ↦ hdiff x hx ε hε)).2

/-- **Equation `\eqref{x8}` (Boundary $F$-variation):** Under uniform local exponential
integrability and surface measurability/boundedness on `∂Ω`, the Gâteaux derivative of
`ℋ^{bd}_λ(ρ, F)` along `ψ` is `∫_{∂Ω} ψ · (δℋ^{bd}_λ / δF)(ρ, F) dS`. -/
theorem hasDerivAt_bdHamiltonian_add_smul_right (M : DiffusiveMedium d)
    (hΩ : IsBoundedLipschitzDomain M.domain)
    (lam rho F ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (h_int : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      IsFiniteMeasure (M.bdJumpMeasure (lam y) (rho y)) ∧
      ∃ pLo pHi : ℝ, pLo < F y + ε * ψ y ∧ F y + ε * ψ y < pHi ∧
        Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure (lam y) (rho y)) ∧
        Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure (lam y) (rho y)))
    (h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y ↦ bdMoment M (lam y) (rho y) ((F + ε • ψ) y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_int0 : Integrable (fun y ↦ bdMoment M (lam y) (rho y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_meas' : AEStronglyMeasurable
      (fun y ↦ ψ y * bdHamiltonianDerivF M lam rho F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    {C : ℝ} (hbound : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖ψ y * bdHamiltonianDerivF M lam rho (F + ε • ψ) y‖ ≤ C) :
    HasDerivAt (fun ε : ℝ ↦ bdHamiltonian M lam rho (F + ε • ψ))
      (∫ y, ψ y * bdHamiltonianDerivF M lam rho F y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    isFiniteMeasure_euclideanSurface hΩ
  have hK : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun _ hy ↦ hy
  simp_rw [bdHamiltonian_def]
  have hdiff : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ ↦ bdMoment M (lam y) (rho y) ((F + s • ψ) y) * M.kappa y)
        (ψ y * bdHamiltonianDerivF M lam rho (F + ε • ψ) y) ε := by
    intro y hy ε hε
    rcases h_int y hy ε hε with ⟨hfin, pLo, pHi, hp1, hp2, hm, hp⟩
    have hm_at : HasDerivAt (bdMoment M (lam y) (rho y))
        (∫ x : ℝ, x * Real.exp ((F y + ε * ψ y) * x) ∂(M.bdJumpMeasure (lam y) (rho y)))
        (F y + ε * ψ y) :=
      hasDerivAt_bdMoment_of_integrable_exp M (lam y) (rho y) hp1 hp2 hm hp
    have hbd_deriv : bdMomentDerivP M (lam y) (rho y) (F y + ε * ψ y) =
        ∫ x : ℝ, x * Real.exp ((F y + ε * ψ y) * x) ∂(M.bdJumpMeasure (lam y) (rho y)) :=
      hm_at.deriv
    have harg : HasDerivAt (fun s : ℝ ↦ F y + s * ψ y) (ψ y) ε := by
      simpa [one_mul] using ((hasDerivAt_id ε).mul_const (ψ y)).const_add (F y)
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ bdMoment M (lam y) (rho y) (F y + s * ψ y) * M.kappa y)
        ((bdMomentDerivP M (lam y) (rho y) (F y + ε * ψ y) * ψ y) * M.kappa y) ε := by
      rw [hbd_deriv]
      exact (hm_at.comp ε harg).mul_const (M.kappa y)
    have hfun : (fun s : ℝ ↦ bdMoment M (lam y) (rho y) ((F + s • ψ) y) * M.kappa y) =
        fun s : ℝ ↦ bdMoment M (lam y) (rho y) (F y + s * ψ y) * M.kappa y := by
      funext s; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    convert hcomp using 1
    simp [bdHamiltonianDerivF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_int0' : Integrable
      (fun y ↦ bdMoment M (lam y) (rho y) ((F + (0 : ℝ) • ψ) y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) := by
    simpa only [zero_smul, add_zero] using h_int0
  have h_meas'_eq : AEStronglyMeasurable
      (fun y ↦ ψ y * bdHamiltonianDerivF M lam rho (F + (0 : ℝ) • ψ) y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) := by
    simpa only [zero_smul, add_zero] using h_meas'
  have hres := hasDerivAt_integral_of_compact_bound hK hδ h_meas h_int0' h_meas'_eq hdiff hbound
  simpa using hres

/-- **Boundary $ρ$-variation:** Under differentiability of `r ↦ ℳ^{bd}_{λ(y), r}(F(y))` and
uniform bounds on `∂Ω`, the Gâteaux derivative of `ℋ^{bd}_λ(ρ, F)` along `η` is
`∫_{∂Ω} η · (δℋ^{bd}_λ / δρ)(ρ, F) dS`. -/
theorem hasDerivAt_bdHamiltonian_add_smul_left (M : DiffusiveMedium d)
    (hΩ : IsBoundedLipschitzDomain M.domain)
    (lam rho F η : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (h_diff_r : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      DifferentiableAt ℝ (fun r ↦ bdMoment M (lam y) r (F y)) (rho y + ε * η y))
    (h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y ↦ bdMoment M (lam y) ((rho + ε • η) y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_int0 : Integrable (fun y ↦ bdMoment M (lam y) (rho y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_meas' : AEStronglyMeasurable
      (fun y ↦ η y * bdHamiltonianDerivRho M lam rho F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    {C : ℝ} (hbound : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖η y * bdHamiltonianDerivRho M lam (rho + ε • η) F y‖ ≤ C) :
    HasDerivAt (fun ε : ℝ ↦ bdHamiltonian M lam (rho + ε • η) F)
      (∫ y, η y * bdHamiltonianDerivRho M lam rho F y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    isFiniteMeasure_euclideanSurface hΩ
  have hK : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun _ hy ↦ hy
  simp_rw [bdHamiltonian_def]
  have hdiff : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ ↦ bdMoment M (lam y) ((rho + s • η) y) (F y) * M.kappa y)
        (η y * bdHamiltonianDerivRho M lam (rho + ε • η) F y) ε := by
    intro y hy ε hε
    have hd_at : HasDerivAt (fun r : ℝ ↦ bdMoment M (lam y) r (F y))
        (deriv (fun r ↦ bdMoment M (lam y) r (F y)) (rho y + ε * η y)) (rho y + ε * η y) :=
      (h_diff_r y hy ε hε).hasDerivAt
    have harg : HasDerivAt (fun s : ℝ ↦ rho y + s * η y) (η y) ε := by
      simpa [one_mul] using ((hasDerivAt_id ε).mul_const (η y)).const_add (rho y)
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ bdMoment M (lam y) (rho y + s * η y) (F y) * M.kappa y)
        ((deriv (fun r ↦ bdMoment M (lam y) r (F y)) (rho y + ε * η y) * η y) *
          M.kappa y) ε := by
      simpa only [Function.comp_def] using (hd_at.comp ε harg).mul_const (M.kappa y)
    have hfun : (fun s : ℝ ↦ bdMoment M (lam y) ((rho + s • η) y) (F y) * M.kappa y) =
        fun s : ℝ ↦ bdMoment M (lam y) (rho y + s * η y) (F y) * M.kappa y := by
      funext s; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    convert hcomp using 1
    simp [bdHamiltonianDerivRho, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_int0' : Integrable
      (fun y ↦ bdMoment M (lam y) ((rho + (0 : ℝ) • η) y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) := by
    simpa only [zero_smul, add_zero] using h_int0
  have h_meas'_eq : AEStronglyMeasurable
      (fun y ↦ η y * bdHamiltonianDerivRho M lam (rho + (0 : ℝ) • η) F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) := by
    simpa only [zero_smul, add_zero] using h_meas'
  have hres := hasDerivAt_integral_of_compact_bound hK hδ h_meas h_int0' h_meas'_eq hdiff hbound
  simpa using hres

end BoundaryVariations

end Papers.arxiv_2112_01091

end
