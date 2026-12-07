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

public import Papers.arxiv_2112_01091.HamiltonEquations

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Clausius Inequality

This module formalizes the work functional, equilibrium free energy functional, boundary
first-order Taylor functional, work-dissipation identity, and dynamic Clausius inequality from
Section 4 of Angèle Bouley and Claudio Landim, *Thermodynamics of nonequilibrium
driven diffusive systems in weak contact with boundary reservoirs* (`arXiv:2112.01091v2`), all
proved under standard Lean axioms:

1. **Free energy and work functionals** (`freeEnergyFunctional`, `instantaneousPower`,
   `workFunctional`): the equilibrium free energy $F(\rho) = \int_\Omega f(\rho(x))\,dx$
   (`\eqref{10}`) and the energy $W_{[0,T]}(\lambda(\cdot), E(\cdot), \rho)$ exchanged between the
   system and the external boundary reservoirs and bulk field over $[0, T]$.
2. **Boundary Taylor functional** (`bdTaylorFunctional`, `HasQuadraticBoundaryTaylor`): the
   first-order Taylor remainder $\mathfrak{A}_\lambda(\rho, p)$ of the boundary moment functional
   `\eqref{1-08x}`, its nonnegativity and local quadratic upper bound `\eqref{x2b}`, and its exact
   compatibility and strict out-of-equilibrium positivity at $p = f'(\rho) - \lambda$ under
   `IsEquilibriumBoundary`.
3. **Dynamic derivation of the Clausius inequality** (`instantaneousPower_eq_boundary_add_bulk`,
   `bulk_dissipation_pointwise`, `instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq`,
   `workFunctional_eq_freeEnergy_diff_add_dissipation`, `clausius_inequality`): integration by
   parts via Gauss–Green (`\eqref{x7}`), the bulk Einstein constitutive identity, the exact
   work-dissipation balance `\eqref{04}`, and the Clausius inequality
   $F(u(T)) - F(\rho) \le W_{[0,T]}(\lambda(\cdot), E(\cdot), \rho)$ (`\eqref{03}`).

## Main declarations

* `Papers.arxiv_2112_01091.freeEnergyFunctional`,
  `Papers.arxiv_2112_01091.instantaneousPower`,
  `Papers.arxiv_2112_01091.workFunctional`,
  `Papers.arxiv_2112_01091.bdTaylorFunctional`,
  `Papers.arxiv_2112_01091.HasQuadraticBoundaryTaylor`.
* `Papers.arxiv_2112_01091.bdTaylorFunctional_freeEnergyDeriv_sub_eq`,
  `Papers.arxiv_2112_01091.bdTaylorFunctional_profile_eq`,
  `Papers.arxiv_2112_01091.bdTaylorFunctional_freeEnergyDeriv_sub_nonneg`,
  `Papers.arxiv_2112_01091.bdTaylorFunctional_freeEnergyDeriv_sub_pos_iff`.
* `Papers.arxiv_2112_01091.current_eq_neg_mobility_grad_sub`,
  `Papers.arxiv_2112_01091.current_eq_zero_iff`,
  `Papers.arxiv_2112_01091.bulk_dissipation_pointwise`,
  `Papers.arxiv_2112_01091.bulk_dissipation_pointwise_eq_mobility_grad_sub`.
* `Papers.arxiv_2112_01091.instantaneousPower_eq_boundary_add_bulk`,
  `Papers.arxiv_2112_01091.instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq`,
  `Papers.arxiv_2112_01091.hasDerivAt_freeEnergyFunctional`,
  `Papers.arxiv_2112_01091.workFunctional_eq_freeEnergy_diff_add_dissipation`,
  `Papers.arxiv_2112_01091.clausius_inequality`.

## Source correspondence

* `main.tex`, Section 4 (`\label{sec3}`, lines 943–1098):
  - `\eqref{10}` and work definition (lines 963–987) — `freeEnergyFunctional`,
    `instantaneousPower`, `workFunctional`.
  - `\eqref{x7}` (lines 988–1013) — `instantaneousPower_eq_boundary_add_bulk`.
  - `\eqref{1-08x}`, `\eqref{x2b}` (lines 1015–1063) — `bdTaylorFunctional`,
    `HasQuadraticBoundaryTaylor`, `bdTaylorFunctional_freeEnergyDeriv_sub_eq`,
    `bdTaylorFunctional_profile_eq`, `bdTaylorFunctional_freeEnergyDeriv_sub_nonneg`,
    `bdTaylorFunctional_freeEnergyDeriv_sub_pos_iff`.
  - Bulk constitutive and time-derivative calculation (lines 1064–1078) —
    `bulk_dissipation_pointwise`, `bulk_dissipation_pointwise_eq_mobility_grad_sub`,
    `hasDerivAt_freeEnergyFunctional`.
  - `\eqref{04}` (lines 1080–1090) — `instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq`,
    `workFunctional_eq_freeEnergy_diff_add_dissipation`.
  - `\eqref{03}` (lines 978–981, 1091–1093) — `clausius_inequality`.

## Formalization Notes

None for Section 4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Equilibrium Free Energy Functional and Work Functional -/

section EnergyAndWork

variable {d : ℕ}

/-- Equilibrium free energy functional `F(ρ) = ∫_Ω f(ρ(x)) dx` integrated over `M.domain`. -/
def freeEnergyFunctional (M : DiffusiveMedium d) (rho : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in M.domain, M.freeEnergy (rho x)

/-- Definitional expansion of `freeEnergyFunctional`. -/
theorem freeEnergyFunctional_def (M : DiffusiveMedium d)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    freeEnergyFunctional M rho = ∫ x in M.domain, M.freeEnergy (rho x) := by
  rfl

/-- Instantaneous power exchanged between the diffusive medium in profile `rho` and the external
boundary reservoirs `lam` and bulk driving field `E`:
`-∫_{∂Ω} λ(y) ⟪J_E(ρ)(y), n(y)⟫ dS(y) + ∫_Ω ⟪J_E(ρ)(x), E(x)⟫ dx`. -/
def instantaneousPower (M : DiffusiveMedium d) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -(∫ y, lam y * ⟪current M E rho y, outerUnitNormal M.domain y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
    ∫ x in M.domain, ⟪current M E rho x, E x⟫_ℝ

/-- Definitional expansion of `instantaneousPower`. -/
theorem instantaneousPower_def (M : DiffusiveMedium d) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    instantaneousPower M lam E rho =
      -(∫ y, lam y * ⟪current M E rho y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
        ∫ x in M.domain, ⟪current M E rho x, E x⟫_ℝ := by
  rfl

/-- Total energy (work) exchanged on `[0, T]` along a density trajectory `u` under time-dependent
chemical potential `lam` and external field `E`. -/
def workFunctional (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ t in Set.Icc 0 T, instantaneousPower M (lam t) (E t) (u t)

/-- Definitional expansion of `workFunctional`. -/
theorem workFunctional_def (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    workFunctional M lam E T u =
      ∫ t in Set.Icc 0 T, instantaneousPower M (lam t) (E t) (u t) := by
  rfl

/-- On a degenerate or empty interval with `T ≤ 0`, the exchanged work on `[0, T]` vanishes. -/
theorem workFunctional_of_nonpos (M : DiffusiveMedium d)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : T ≤ 0) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    workFunctional M lam E T u = 0 := by
  rw [workFunctional_def, integral_Icc_eq_integral_Ioc, Set.Ioc_eq_empty (not_lt.mpr hT),
    Measure.restrict_empty, integral_zero_measure]

@[simp, grind =]
theorem workFunctional_zero (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    workFunctional M lam E 0 u = 0 :=
  workFunctional_of_nonpos M lam E le_rfl u

/-- For time-independent driving `(lam, E)` and a constant-in-time profile `rho` over `[0, T]`
with `0 ≤ T`, the work functional equals `T` times the instantaneous power. -/
theorem workFunctional_const (M : DiffusiveMedium d) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 ≤ T) (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    workFunctional M (fun _ ↦ lam) (fun _ ↦ E) T (fun _ ↦ rho) =
      T * instantaneousPower M lam E rho := by
  rw [workFunctional_def, setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul]

end EnergyAndWork

/-! ### 2. Boundary First-Order Taylor Functional -/

section BoundaryTaylor

variable {d : ℕ}

/-- First-order Taylor remainder of the boundary moment functional scaled by the boundary coupling
`κ(y)`: `𝔄_λ(y, ρ, p) = κ(y) (ℳ^{bd}_{λ, ρ}(p) - ℳ^{bd}_{λ, ρ}(0) - p (ℳ^{bd}_{λ, ρ})'(0))`. -/
def bdTaylorFunctional (M : DiffusiveMedium d) (y : EuclideanSpace ℝ (Fin d))
    (l r p : ℝ) : ℝ :=
  M.kappa y * (bdMoment M l r p - bdMoment M l r 0 - p * bdMomentDerivP M l r 0)

/-- Definitional expansion of `bdTaylorFunctional`. -/
theorem bdTaylorFunctional_def (M : DiffusiveMedium d) (y : EuclideanSpace ℝ (Fin d))
    (l r p : ℝ) :
    bdTaylorFunctional M y l r p =
      M.kappa y * (bdMoment M l r p - bdMoment M l r 0 - p * bdMomentDerivP M l r 0) := by
  rfl

@[simp, grind =]
theorem bdTaylorFunctional_zero (M : DiffusiveMedium d) (y : EuclideanSpace ℝ (Fin d))
    (l r : ℝ) :
    bdTaylorFunctional M y l r 0 = 0 := by
  rw [bdTaylorFunctional_def]
  ring

/-- Simplified form of `bdTaylorFunctional` using `bdMoment M l r 0 = 0`. -/
theorem bdTaylorFunctional_eq_sub (M : DiffusiveMedium d) (y : EuclideanSpace ℝ (Fin d))
    (l r p : ℝ) :
    bdTaylorFunctional M y l r p =
      M.kappa y * (bdMoment M l r p - p * bdMomentDerivP M l r 0) := by
  rw [bdTaylorFunctional_def, bdMoment_zero, sub_zero]

/-- Under equilibrium boundary compatibility, evaluating `bdTaylorFunctional` at
`p = f'(r) - l` eliminates `bdMoment M l r (f'(r) - l)` and yields
`-(f'(r) - l) * δℋ^{bd}_l / δF (r, 0)(y)`. -/
theorem bdTaylorFunctional_freeEnergyDeriv_sub_eq {M : DiffusiveMedium d}
    (hbd : IsEquilibriumBoundary M) (y : EuclideanSpace ℝ (Fin d))
    {l r : ℝ} (hl : l ∈ M.potentialRange) (hr : r ∈ M.densityRange) :
    bdTaylorFunctional M y l r (freeEnergyDeriv M r - l) =
      -(freeEnergyDeriv M r - l) *
        bdHamiltonianDerivF M (fun _ ↦ l) (fun _ ↦ r) 0 y := by
  have hmom0 : bdMoment M l r (freeEnergyDeriv M r - l) = 0 :=
    (isEquilibriumBoundary_iff.mp hbd l hl r hr).2.1
  have hzero : (0 : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := rfl
  rw [bdTaylorFunctional_eq_sub, hmom0, bdHamiltonianDerivF_def, hzero]
  ring

/-- Pointwise boundary identity rewriting `-(λ(y) - f'(u(y))) * (-δℋ^{bd}_λ / δF (u, 0)(y))` as
`bdTaylorFunctional M y (λ(y)) (u(y)) (f'(u(y)) - λ(y))`. -/
theorem bdTaylorFunctional_profile_eq {M : DiffusiveMedium d}
    (hbd : IsEquilibriumBoundary M)
    {lam u : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hl : lam y ∈ M.potentialRange) (hu : u y ∈ M.densityRange) :
    -(lam y - freeEnergyDeriv M (u y)) * (-bdHamiltonianDerivF M lam u 0 y) =
      bdTaylorFunctional M y (lam y) (u y) (freeEnergyDeriv M (u y) - lam y) := by
  have hmom0 : bdMoment M (lam y) (u y) (freeEnergyDeriv M (u y) - lam y) = 0 :=
    (isEquilibriumBoundary_iff.mp hbd (lam y) hl (u y) hu).2.1
  have hzero : (0 : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := rfl
  rw [bdTaylorFunctional_eq_sub, hmom0, bdHamiltonianDerivF_def, hzero]
  ring

/-- Under `IsDiffusiveMedium` and `IsEquilibriumBoundary`, the boundary dissipation integrand
`bdTaylorFunctional M y l r (f'(r) - l)` is nonnegative for all `l ∈ M.potentialRange` and
`r ∈ M.densityRange`. -/
theorem bdTaylorFunctional_freeEnergyDeriv_sub_nonneg {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    (y : EuclideanSpace ℝ (Fin d)) {l r : ℝ}
    (hl : l ∈ M.potentialRange) (hr : r ∈ M.densityRange) :
    0 ≤ bdTaylorFunctional M y l r (freeEnergyDeriv M r - l) := by
  rw [bdTaylorFunctional_freeEnergyDeriv_sub_eq hbd y hl hr]
  have hle := hbd.bdHamiltonianDerivF_zero_mul_nonpos hM (lam := fun _ ↦ l) (rho := fun _ ↦ r)
    (y := y) hl hr
  linarith

/-- Under `IsDiffusiveMedium` and `IsEquilibriumBoundary`, the boundary dissipation integrand
`bdTaylorFunctional M y l r (f'(r) - l)` vanishes if and only if `f'(r) = l`. -/
theorem bdTaylorFunctional_freeEnergyDeriv_sub_eq_zero_iff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    (y : EuclideanSpace ℝ (Fin d)) {l r : ℝ}
    (hl : l ∈ M.potentialRange) (hr : r ∈ M.densityRange) :
    bdTaylorFunctional M y l r (freeEnergyDeriv M r - l) = 0 ↔ freeEnergyDeriv M r = l := by
  rw [bdTaylorFunctional_freeEnergyDeriv_sub_eq hbd y hl hr, neg_mul, neg_eq_zero, mul_eq_zero,
    sub_eq_zero, hbd.bdHamiltonianDerivF_zero_eq_zero_iff hM (lam := fun _ ↦ l)
      (rho := fun _ ↦ r) (y := y) hl hr, or_self]

/-- Strict out-of-equilibrium positivity of the boundary Taylor functional: under
`IsDiffusiveMedium` and `IsEquilibriumBoundary`, `0 < bdTaylorFunctional M y l r (f'(r) - l)`
holds if and only if `f'(r) ≠ l`. -/
theorem bdTaylorFunctional_freeEnergyDeriv_sub_pos_iff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    (y : EuclideanSpace ℝ (Fin d)) {l r : ℝ}
    (hl : l ∈ M.potentialRange) (hr : r ∈ M.densityRange) :
    0 < bdTaylorFunctional M y l r (freeEnergyDeriv M r - l) ↔ freeEnergyDeriv M r ≠ l := by
  have hnn := bdTaylorFunctional_freeEnergyDeriv_sub_nonneg hM hbd y hl hr
  have hz := bdTaylorFunctional_freeEnergyDeriv_sub_eq_zero_iff hM hbd y hl hr
  constructor
  · intro hpos hfeq
    exact lt_irrefl 0 ((hz.mpr hfeq) ▸ hpos)
  · intro hne
    exact lt_of_le_of_ne hnn (Ne.symm (mt hz.mp hne))

/-- Global nonnegativity on the exponential integrability domain together with a uniform local
quadratic upper bound `bdTaylorFunctional M y l r p ≤ C₀ * p^2` on compact subsets of admissible
potentials and densities and on `frontier M.domain`. -/
def HasQuadraticBoundaryTaylor (M : DiffusiveMedium d) : Prop :=
  (∀ y l r p, l ∈ M.potentialRange → r ∈ M.densityRange →
    Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r) →
    0 ≤ bdTaylorFunctional M y l r p) ∧
  ∀ K_l ⊆ M.potentialRange, IsCompact K_l →
    ∀ K_r ⊆ M.densityRange, IsCompact K_r →
      ∃ δ > 0, ∃ C₀ ≥ 0, ∀ y ∈ frontier M.domain, ∀ l ∈ K_l, ∀ r ∈ K_r, ∀ p,
        |p| ≤ δ → bdTaylorFunctional M y l r p ≤ C₀ * p ^ 2

/-- Definitional expansion of `HasQuadraticBoundaryTaylor`. -/
theorem hasQuadraticBoundaryTaylor_def (M : DiffusiveMedium d) :
    HasQuadraticBoundaryTaylor M =
      ((∀ y l r p, l ∈ M.potentialRange → r ∈ M.densityRange →
        Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r) →
        0 ≤ bdTaylorFunctional M y l r p) ∧
      ∀ K_l ⊆ M.potentialRange, IsCompact K_l →
        ∀ K_r ⊆ M.densityRange, IsCompact K_r →
          ∃ δ > 0, ∃ C₀ ≥ 0, ∀ y ∈ frontier M.domain, ∀ l ∈ K_l, ∀ r ∈ K_r, ∀ p,
            |p| ≤ δ → bdTaylorFunctional M y l r p ≤ C₀ * p ^ 2) := by
  rfl

@[simp, grind =]
theorem hasQuadraticBoundaryTaylor_iff {M : DiffusiveMedium d} :
    HasQuadraticBoundaryTaylor M ↔
      (∀ y l r p, l ∈ M.potentialRange → r ∈ M.densityRange →
        Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r) →
        0 ≤ bdTaylorFunctional M y l r p) ∧
      ∀ K_l ⊆ M.potentialRange, IsCompact K_l →
        ∀ K_r ⊆ M.densityRange, IsCompact K_r →
          ∃ δ > 0, ∃ C₀ ≥ 0, ∀ y ∈ frontier M.domain, ∀ l ∈ K_l, ∀ r ∈ K_r, ∀ p,
            |p| ≤ δ → bdTaylorFunctional M y l r p ≤ C₀ * p ^ 2 := by
  rfl

/-- Nonnegativity of `bdTaylorFunctional` extracted from `HasQuadraticBoundaryTaylor`. -/
theorem HasQuadraticBoundaryTaylor.nonneg {M : DiffusiveMedium d}
    (hQ : HasQuadraticBoundaryTaylor M) (y : EuclideanSpace ℝ (Fin d))
    {l r p : ℝ} (hl : l ∈ M.potentialRange) (hr : r ∈ M.densityRange)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l r)) :
    0 ≤ bdTaylorFunctional M y l r p :=
  (hasQuadraticBoundaryTaylor_iff.mp hQ).1 y l r p hl hr hint

/-- Local quadratic upper bound extracted from `HasQuadraticBoundaryTaylor`. -/
theorem HasQuadraticBoundaryTaylor.exists_quadratic_bound {M : DiffusiveMedium d}
    (hQ : HasQuadraticBoundaryTaylor M)
    {K_l : Set ℝ} (hKl_sub : K_l ⊆ M.potentialRange) (hKl : IsCompact K_l)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r) :
    ∃ δ > 0, ∃ C₀ ≥ 0, ∀ y ∈ frontier M.domain, ∀ l ∈ K_l, ∀ r ∈ K_r, ∀ p,
      |p| ≤ δ → bdTaylorFunctional M y l r p ≤ C₀ * p ^ 2 :=
  (hasQuadraticBoundaryTaylor_iff.mp hQ).2 K_l hKl_sub hKl K_r hKr_sub hKr

end BoundaryTaylor

/-! ### 3. Mobility Quadratic Forms and Bulk Constitutive Identity -/

section BulkConstitutive

variable {d : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanLin A v⟫_ℝ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct, Pi.star_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_posDef_self_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin A v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv' : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_eq_zero 2).mp h)
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact (hA.dotProduct_mulVec_pos hv').le

private lemma inner_posDef_self_pos_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 < ⟪v, Matrix.toEuclideanLin A v⟫_ℝ ↔ v ≠ 0 := by
  constructor
  · intro hpos hv
    simp [hv] at hpos
  · intro hv
    have hv' : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_eq_zero 2).mp h)
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hA.dotProduct_mulVec_pos hv'

/-- Nonnegativity of the quadratic form associated with the mobility matrix `σ(r)`. -/
theorem inner_mobility_self_nonneg {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin (M.mobility r) v⟫_ℝ :=
  inner_posDef_self_nonneg (hM.posDef_mobility hr) v

/-- Strict positivity characterization of the quadratic form associated with `σ(r)`. -/
theorem inner_mobility_self_pos_iff {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) (v : EuclideanSpace ℝ (Fin d)) :
    0 < ⟪v, Matrix.toEuclideanLin (M.mobility r) v⟫_ℝ ↔ v ≠ 0 :=
  inner_posDef_self_pos_iff (hM.posDef_mobility hr) v

/-- Nonnegativity of the quadratic form associated with the inverse mobility matrix `σ(r)⁻¹`. -/
theorem inner_mobility_inv_self_nonneg {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin (M.mobility r)⁻¹ v⟫_ℝ :=
  inner_posDef_self_nonneg (hM.posDef_mobility hr).inv v

/-- Strict positivity characterization of the quadratic form associated with `σ(r)⁻¹`. -/
theorem inner_mobility_inv_self_pos_iff {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) (v : EuclideanSpace ℝ (Fin d)) :
    0 < ⟪v, Matrix.toEuclideanLin (M.mobility r)⁻¹ v⟫_ℝ ↔ v ≠ 0 :=
  inner_posDef_self_pos_iff (hM.posDef_mobility hr).inv v

private lemma contDiffOn_freeEnergyDeriv {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    ContDiffOn ℝ 1 (freeEnergyDeriv M) M.densityRange := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ M.freeEnergy) M.densityRange :=
    hM.contDiffOn_freeEnergy.fderiv_of_isOpen hM.isOpen_densityRange (by norm_num)
  have heq : freeEnergyDeriv M = fun r ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
      (fderiv ℝ M.freeEnergy r) := by
    ext r
    rw [freeEnergyDeriv_def]
    rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd

private lemma gradient_freeEnergyDeriv_comp {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x = freeEnergySecondDeriv M (rho x) • ∇ rho x := by
  have hf1_diff : DifferentiableAt ℝ (freeEnergyDeriv M) (rho x) :=
    ((contDiffOn_freeEnergyDeriv hM).differentiableOn one_ne_zero (rho x) hr).differentiableAt
      (hM.isOpen_densityRange.mem_nhds hr)
  have hf1_deriv : HasDerivAt (freeEnergyDeriv M) (freeEnergySecondDeriv M (rho x)) (rho x) := by
    have hfeq : deriv M.freeEnergy = freeEnergyDeriv M :=
      funext fun r ↦ (freeEnergyDeriv_def M r).symm
    rw [freeEnergySecondDeriv_def, ← hfeq]
    exact hfeq ▸ hf1_diff.hasDerivAt
  have hcomp : HasFDerivAt (fun z ↦ freeEnergyDeriv M (rho z))
      (freeEnergySecondDeriv M (rho x) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ rho x)) x :=
    hf1_deriv.comp_hasFDerivAt x hrho.hasGradientAt.hasFDerivAt
  have hgrad : HasGradientAt (fun z ↦ freeEnergyDeriv M (rho z))
      (freeEnergySecondDeriv M (rho x) • ∇ rho x) x := by
    rw [HasGradientAt, HasGradientAtFilter, map_smul]
    exact hcomp
  exact hgrad.gradient

/-- Local Einstein constitutive rewrite of the macroscopic current:
`J_E(ρ)(x) = -σ(ρ(x)) (∇(f' ∘ ρ)(x) - E(x))`. -/
theorem current_eq_neg_mobility_grad_sub {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    current M E rho x =
      -Matrix.toEuclideanLin (M.mobility (rho x))
        (∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x) := by
  have hein : M.diffusivity (rho x) = freeEnergySecondDeriv M (rho x) • M.mobility (rho x) :=
    hasEinsteinRelation_iff.mp hM.hasEinsteinRelation (rho x) hr
  have hsmul : Matrix.toEuclideanLin (freeEnergySecondDeriv M (rho x) • M.mobility (rho x))
      (∇ rho x) = Matrix.toEuclideanLin (M.mobility (rho x))
        (freeEnergySecondDeriv M (rho x) • ∇ rho x) := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [current_apply, hein, hsmul, ← gradient_freeEnergyDeriv_comp hM hrho hr, map_sub, neg_sub]
  abel

private lemma toEuclideanLin_inv_mul_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  ext i
  have hmul : A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg (fun u ↦ u i) hmul

/-- Vanishing-current characterization under the Einstein relation: `J_E(ρ)(x) = 0` holds if and
only if `∇ (f' ∘ ρ)(x) = E(x)`. -/
theorem current_eq_zero_iff {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    current M E rho x = 0 ↔ ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x = E x := by
  rw [current_eq_neg_mobility_grad_sub hM E hrho hr, neg_eq_zero]
  constructor
  · intro h
    have hinv := congrArg (Matrix.toEuclideanLin (M.mobility (rho x))⁻¹) h
    rw [toEuclideanLin_inv_mul_self (hM.posDef_mobility hr), map_zero] at hinv
    exact sub_eq_zero.mp hinv
  · intro h
    rw [sub_eq_zero.mpr h, map_zero]

/-- Pointwise bulk constitutive identity in mobility-gradient form:
`-⟪∇(f' ∘ ρ)(x), J_E(ρ)(x)⟫ + ⟪J_E(ρ)(x), E(x)⟫ =
⟪∇(f' ∘ ρ)(x) - E(x), σ(ρ(x)) (∇(f' ∘ ρ)(x) - E(x))⟫`. -/
theorem bulk_dissipation_pointwise_eq_mobility_grad_sub {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    -(⟪∇ (fun z ↦ freeEnergyDeriv M (rho z)) x, current M E rho x⟫_ℝ) +
        ⟪current M E rho x, E x⟫_ℝ =
      ⟪∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x,
        Matrix.toEuclideanLin (M.mobility (rho x))
          (∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x)⟫_ℝ := by
  set w := ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x
  have hcur : current M E rho x = -Matrix.toEuclideanLin (M.mobility (rho x)) w :=
    current_eq_neg_mobility_grad_sub hM E hrho hr
  rw [real_inner_comm (E x) (current M E rho x), hcur]
  simp only [w, inner_neg_right, neg_neg, inner_sub_left]
  ring

/-- Pointwise bulk constitutive identity in inverse-mobility form:
`-⟪∇(f' ∘ ρ)(x), J_E(ρ)(x)⟫ + ⟪J_E(ρ)(x), E(x)⟫ = ⟪J_E(ρ)(x), σ(ρ(x))⁻¹ J_E(ρ)(x)⟫`. -/
theorem bulk_dissipation_pointwise {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    -(⟪∇ (fun z ↦ freeEnergyDeriv M (rho z)) x, current M E rho x⟫_ℝ) +
        ⟪current M E rho x, E x⟫_ℝ =
      ⟪current M E rho x,
        Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (current M E rho x)⟫_ℝ := by
  rw [bulk_dissipation_pointwise_eq_mobility_grad_sub hM E hrho hr]
  set w := ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x
  have hcur : current M E rho x = -Matrix.toEuclideanLin (M.mobility (rho x)) w :=
    current_eq_neg_mobility_grad_sub hM E hrho hr
  rw [hcur, map_neg, toEuclideanLin_inv_mul_self (hM.posDef_mobility hr), inner_neg_left,
    inner_neg_right, neg_neg, real_inner_comm]

/-- Equivalence of the inverse-mobility quadratic form on `J_E(ρ)(x)` and the mobility quadratic
form on `∇(f' ∘ ρ)(x) - E(x)`. -/
theorem bulk_dissipation_eq_mobility_grad_sub {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    ⟪current M E rho x,
        Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (current M E rho x)⟫_ℝ =
      ⟪∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x,
        Matrix.toEuclideanLin (M.mobility (rho x))
          (∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - E x)⟫_ℝ := by
  rw [← bulk_dissipation_pointwise hM E hrho hr,
    bulk_dissipation_pointwise_eq_mobility_grad_sub hM E hrho hr]

end BulkConstitutive

/-! ### 4. Gauss–Green Decomposition, Work-Dissipation Identity, and Clausius Inequality -/

section ClausiusDerivation

variable {d : ℕ}

private lemma contDiffOn_gradient_of_isOpen
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (∇ f) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f x) := by
    ext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    |>.contDiff).comp_contDiffOn hfd

private lemma contDiffOn_toEuclideanLin_comp
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ}
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun r ↦ A r i j) W)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U W)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U) :
    ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) U := by
  refine contDiffOn_piLp' (p := 2) fun i ↦ ?_
  have hcoord : (fun x ↦ (Matrix.toEuclideanLin (A (rho x)) (v x)) i) =
      fun x ↦ ∑ j : Fin d, A (rho x) i j * v x j := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  refine ContDiffOn.sum fun j _ ↦ ?_
  exact ((hA i j).comp hrho hmaps).mul
    ((contDiffOn_piLp_apply (p := 2)).comp hv (fun _ _ ↦ mem_univ _))

private lemma contDiffOn_current (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hE : ContDiffOn ℝ 1 E U)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange) :
    ContDiffOn ℝ 1 (current M E rho) U := by
  have hrho1 : ContDiffOn ℝ 1 rho U := hrho.of_le (by norm_num)
  have hg : ContDiffOn ℝ 1 (∇ rho) U := contDiffOn_gradient_of_isOpen hU hrho
  have hD : ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) U :=
    contDiffOn_toEuclideanLin_comp M.diffusivity hM.contDiffOn_diffusivity hrho1 hmaps hg
  have hS : ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (M.mobility (rho x)) (E x)) U :=
    contDiffOn_toEuclideanLin_comp M.mobility hM.contDiffOn_mobility hrho1 hmaps hE
  have heq : current M E rho =
      fun x ↦ -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
        Matrix.toEuclideanLin (M.mobility (rho x)) (E x) :=
    funext fun x ↦ current_def M E rho x
  rw [heq]
  exact hD.neg.add hS

private lemma continuousOn_gradient_of_contDiffOn_one
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := by
  have hfd : ContinuousOn (fderiv ℝ f) U := fun _ hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f x) := by
    ext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp_continuousOn
    hfd

private lemma continuousOn_divergence_of_contDiffOn
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (divergence φ) U := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hfd : ContinuousOn (fderiv ℝ φ) U := fun _ hx ↦
    ((hφ.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have heq : divergence φ = fun x ↦ ∑ i, ⟪b i, (fderiv ℝ φ x) (b i)⟫_ℝ := funext fun x ↦ by
    rw [divergence_def]
    exact LinearMap.trace_eq_sum_inner (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) b
  rw [heq]
  exact continuousOn_finsetSum _ fun i _ ↦ continuous_inner.comp_continuousOn
    (continuousOn_const.prodMk (hfd.clm_apply continuousOn_const))

private lemma integrable_frontier_mul_inner_outerUnitNormal
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hΩU : closure Ω ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω))
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ U) :
    Integrable (fun y ↦ g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let X := EuclideanSpace ℝ (Fin d)
  let σ : Measure X := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have hfin : IsFiniteMeasure σ := by
    rw [isFiniteMeasure_iff]
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    simpa [σ, TauCeti.PDE.euclideanSurfaceMeasure_univ, TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_apply_univ] using hlt
  have hKc : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  have hKfr : IsCompact (frontier Ω) :=
    hKc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrU : frontier Ω ⊆ U := frontier_subset_closure.trans hΩU
  have hσ_eq : σ.restrict (frontier Ω) = σ := by
    rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
        TauCeti.PDE.euclideanSurfaceMeasure_def Ω,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
  have hg_m : AEStronglyMeasurable g σ := by
    rw [← hσ_eq]
    exact hg.aestronglyMeasurable isClosed_frontier.measurableSet
  have hφ_m : AEStronglyMeasurable φ σ := by
    rw [← hσ_eq]
    exact (hφ.mono hfrU).aestronglyMeasurable isClosed_frontier.measurableSet
  have hnb_m : AEStronglyMeasurable (TauCeti.outerNormalBorel volume (⊤ : Opens X) Ω) σ :=
    (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := (⊤ : Opens X))
      (s := Ω)).aestronglyMeasurable
  have hfr_ae : ∀ᵐ y ∂σ, y ∈ frontier Ω := by
    rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
      TauCeti.PDE.euclideanSurfaceMeasure_def Ω]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hrb_ae : ∀ᵐ y ∂σ, y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω := by
    have hae1 : ∀ᵐ y ∂(μHE[d - 1] : Measure X),
        (y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω ↔ y ∈ frontier Ω) := by
      simpa only [eventuallyEqSet_iff] using hΩ.reducedBoundary_ae_eq_frontier
    have hae2 : ∀ᵐ y ∂σ,
        (y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω ↔ y ∈ frontier Ω) := by
      rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
        TauCeti.PDE.euclideanSurfaceMeasure_def Ω]
      exact ae_restrict_of_ae hae1
    filter_upwards [hae2, hfr_ae] with y hy_iff hy_fr
    exact hy_iff.mpr hy_fr
  have hmeas : AEStronglyMeasurable (fun y ↦ g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ) σ := by
    refine (hg_m.mul (continuous_inner.comp_aestronglyMeasurable (hφ_m.prodMk hnb_m))).congr ?_
    filter_upwards [hrb_ae] with y hy
    dsimp only [Pi.mul_apply]
    rw [TauCeti.outerNormalBorel_of_mem hy, outerUnitNormal_def]
  obtain ⟨Cg, hCg⟩ := hKfr.exists_bound_of_continuousOn hg
  obtain ⟨Cφ, hCφ⟩ := hKfr.exists_bound_of_continuousOn (hφ.mono hfrU)
  change Integrable (fun y ↦ g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ) σ
  rw [← Measure.restrict_univ (μ := σ)]
  refine (Measure.integrableOn_of_bounded (measure_ne_top σ univ) hmeas
    (M := max Cg 0 * max Cφ 0) ?_).integrable
  rw [Measure.restrict_univ]
  filter_upwards [hrb_ae, hfr_ae] with y hy_rb hy_fr
  have hn : ‖outerUnitNormal Ω y‖ = 1 := by
    rw [outerUnitNormal_def]
    exact TauCeti.norm_outerNormal hy_rb
  calc ‖g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ‖
      = ‖g y‖ * ‖⟪φ y, outerUnitNormal Ω y⟫_ℝ‖ := norm_mul _ _
    _ ≤ ‖g y‖ * (‖φ y‖ * ‖outerUnitNormal Ω y‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖g y‖ * ‖φ y‖ := by rw [hn, mul_one]
    _ ≤ max Cg 0 * max Cφ 0 :=
        mul_le_mul ((hCg y hy_fr).trans (le_max_left _ _))
          ((hCφ y hy_fr).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

/-- Instantaneous Gauss–Green identity decomposing `instantaneousPower` into a boundary integral
weighted by `λ - f'(ρ)` and a bulk integral of
`-f'(ρ) ∇·J_E(ρ) - ⟪∇(f' ∘ ρ), J_E(ρ)⟫ + ⟪J_E(ρ), E⟫`. -/
theorem instantaneousPower_eq_boundary_add_bulk {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ContinuousOn lam (frontier M.domain))
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hE : ContDiffOn ℝ 1 E U)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange) :
    instantaneousPower M lam E rho =
      -(∫ y, (lam y - freeEnergyDeriv M (rho y)) *
          ⟪current M E rho y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
        ∫ x in M.domain,
          (-(freeEnergyDeriv M (rho x) * divergence (current M E rho) x) -
            ⟪∇ (fun z ↦ freeEnergyDeriv M (rho z)) x, current M E rho x⟫_ℝ +
            ⟪current M E rho x, E x⟫_ℝ) := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ freeEnergyDeriv M (rho z)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := current M E rho
  have hrho1 : ContDiffOn ℝ 1 rho U := hrho.of_le (by norm_num)
  have hf : ContDiffOn ℝ 1 f U := (contDiffOn_freeEnergyDeriv hM).comp hrho1 hmaps
  have hφ : ContDiffOn ℝ 1 φ U := contDiffOn_current M hM hU hE hrho hmaps
  have hlam_int : Integrable (fun y ↦ lam y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    integrable_frontier_mul_inner_outerUnitNormal hΩ hΩU hlam hφ.continuousOn
  have hf_bd_int : Integrable (fun y ↦ f y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    integrable_frontier_mul_inner_outerUnitNormal hΩ hΩU
      (hf.continuousOn.mono (frontier_subset_closure.trans hΩU)) hφ.continuousOn
  have hbd_split :
      ∫ y, (lam y - f y) * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain =
        (∫ y, lam y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
            ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) -
          ∫ y, f y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
            ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    have hsub : (fun y ↦ (lam y - f y) * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ) =
        fun y ↦ lam y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ -
          f y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ := by
      ext y; ring
    rw [hsub, integral_sub hlam_int hf_bd_int]
  have hgg := hΩ.integral_inner_gradient_add_mul_trace_eq_surface hU hΩU hf hφ
  have hgg' : (∫ x in M.domain, ⟪∇ f x, φ x⟫_ℝ) + (∫ x in M.domain, f x * divergence φ x) =
      ∫ y, f y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    simpa only [divergence_def, outerUnitNormal_def] using hgg
  have hint_div : IntegrableOn (fun x ↦ f x * divergence φ x) M.domain :=
    ((hf.continuousOn.mul (continuousOn_divergence_of_contDiffOn hU hφ)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hint_grad : IntegrableOn (fun x ↦ ⟪∇ f x, φ x⟫_ℝ) M.domain :=
    (((continuous_inner (𝕜 := ℝ)).comp_continuousOn
      ((continuousOn_gradient_of_contDiffOn_one hU hf).prodMk hφ.continuousOn)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hint_E : IntegrableOn (fun x ↦ ⟪φ x, E x⟫_ℝ) M.domain :=
    (((continuous_inner (𝕜 := ℝ)).comp_continuousOn (hφ.continuousOn.prodMk hE.continuousOn)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hbulk_split :
      (∫ x in M.domain, (-(f x * divergence φ x) - ⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E x⟫_ℝ)) =
        -(∫ x in M.domain, f x * divergence φ x) - (∫ x in M.domain, ⟪∇ f x, φ x⟫_ℝ) +
          ∫ x in M.domain, ⟪φ x, E x⟫_ℝ := by
    have h1 := integral_add (hint_div.neg.sub hint_grad) hint_E
    have h2 := integral_sub hint_div.neg hint_grad
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1 h2
    rw [h1, h2, integral_neg]
  rw [instantaneousPower_def]
  change -(∫ y, lam y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
      (∫ x in M.domain, ⟪φ x, E x⟫_ℝ) =
    -(∫ y, (lam y - f y) * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
      ∫ x in M.domain, (-(f x * divergence φ x) - ⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E x⟫_ℝ)
  linarith [hbd_split, hgg', hbulk_split]

/-- Instantaneous dissipation rate decomposition along a trajectory `u` solving
`SolvesHydrodynamicEq M E lam I u` at time `t ∈ I`. -/
theorem instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M E lam I u) {t : ℝ} (ht : t ∈ I)
    (hu : ContDiffOn ℝ 2 (u t) U) (hu_maps : MapsTo (u t) U M.densityRange)
    (hE : ContDiffOn ℝ 1 (E t) U)
    (hlam_cont : ContinuousOn (lam t) (frontier M.domain))
    (hlam_maps : MapsTo (lam t) (frontier M.domain) M.potentialRange) :
    instantaneousPower M (lam t) (E t) (u t) =
      (∫ x in M.domain, freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x)) +
        (∫ x in M.domain, ⟪current M (E t) (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) +
        ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  rw [instantaneousPower_eq_boundary_add_bulk hM hU hΩU hlam_cont hE hu hu_maps]
  have hbd_bc := (solvesHydrodynamicEq_iff.mp hu_sol).2 t ht
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbd_eq :
      -(∫ y, (lam t y - freeEnergyDeriv M (u t y)) *
          ⟪current M (E t) (u t) y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
        ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    rw [← integral_neg]
    refine integral_congr_ae (hfr_ae.mono fun y hy ↦ ?_)
    have hyU : y ∈ U := hΩU (frontier_subset_closure hy)
    dsimp only
    rw [← neg_mul, hbd_bc y hy, bdTaylorFunctional_profile_eq hbd (hlam_maps hy) (hu_maps hyU)]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ freeEnergyDeriv M (u t z)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := current M (E t) (u t)
  have hu1 : ContDiffOn ℝ 1 (u t) U := hu.of_le (by norm_num)
  have hf : ContDiffOn ℝ 1 f U := (contDiffOn_freeEnergyDeriv hM).comp hu1 hu_maps
  have hφ : ContDiffOn ℝ 1 φ U := contDiffOn_current M hM hU hE hu hu_maps
  have hint1 : IntegrableOn
      (fun x ↦ freeEnergyDeriv M (u t x) * (-divergence φ x)) M.domain :=
    ((hf.continuousOn.mul (continuousOn_divergence_of_contDiffOn hU hφ).neg).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hint_dissip_lhs : IntegrableOn
      (fun x ↦ -⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E t x⟫_ℝ) M.domain := by
    have hg := ((continuous_inner (𝕜 := ℝ)).comp_continuousOn
      ((continuousOn_gradient_of_contDiffOn_one hU hf).prodMk hφ.continuousOn)).neg
    have hE' := (continuous_inner (𝕜 := ℝ)).comp_continuousOn
      (hφ.continuousOn.prodMk hE.continuousOn)
    exact ((hg.add hE').mono hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hpt_dissip : EqOn
      (fun x ↦ -⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E t x⟫_ℝ)
      (fun x ↦ ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ)
      M.domain := fun x hx ↦ by
    have hxU : x ∈ U := hΩU (subset_closure hx)
    have hu_diff : DifferentiableAt ℝ (u t) x :=
      (hu1.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    exact bulk_dissipation_pointwise hM (E t) hu_diff (hu_maps hxU)
  have hint2 : IntegrableOn
      (fun x ↦ ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ) M.domain :=
    hint_dissip_lhs.congr_fun hpt_dissip hΩ.isOpen.measurableSet
  have hbulk_eq :
      (∫ x in M.domain, (-(f x * divergence φ x) - ⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E t x⟫_ℝ)) =
        (∫ x in M.domain, f x * (-divergence φ x)) +
          ∫ x in M.domain, ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ := by
    have hpt : EqOn
        (fun x ↦ -(f x * divergence φ x) - ⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E t x⟫_ℝ)
        (fun x ↦ f x * (-divergence φ x) +
          ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ)
        M.domain := fun x hx ↦ by
      have hd := hpt_dissip hx
      linarith
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, integral_add hint1 hint2]
  rw [hbd_eq]
  change (∫ y, bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
      (∫ x in M.domain, (-(f x * divergence φ x) - ⟪∇ f x, φ x⟫_ℝ + ⟪φ x, E t x⟫_ℝ)) =
    (∫ x in M.domain, f x * (-divergence φ x)) +
      (∫ x in M.domain, ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ) +
      ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain
  linarith [hbulk_eq]

/-- Dominated differentiation of `t ↦ freeEnergyFunctional M (u t)` at an interior time `t₀`. -/
theorem hasDerivAt_freeEnergyFunctional {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hΩU : closure M.domain ⊆ U)
    {s : Set ℝ} {t₀ : ℝ} (hs : s ∈ 𝓝 t₀)
    {u u_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_deriv : ∀ t ∈ s, ∀ x ∈ M.domain, HasDerivAt (fun τ ↦ u τ x) (u_t t x) t)
    (hu_reg : ∀ t ∈ s, ContinuousOn (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hut_meas : AEStronglyMeasurable
      (fun x ↦ freeEnergyDeriv M (u t₀ x) * u_t t₀ x) (volume.restrict M.domain))
    {C : ℝ} (hdom : ∀ t ∈ s, ∀ x ∈ M.domain, |freeEnergyDeriv M (u t x) * u_t t x| ≤ C) :
    HasDerivAt (fun τ ↦ freeEnergyFunctional M (u τ))
      (∫ x in M.domain, freeEnergyDeriv M (u t₀ x) * u_t t₀ x) t₀ := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  have hfin : IsFiniteMeasure (volume.restrict M.domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ M.freeEnergy (u t x)) (volume.restrict M.domain) := by
    filter_upwards [hs] with t ht
    have hc : ContinuousOn (fun x ↦ M.freeEnergy (u t x)) U :=
      hM.contDiffOn_freeEnergy.continuousOn.comp (hu_reg t ht).1 (hu_reg t ht).2
    exact (hc.mono (subset_closure.trans hΩU)).aestronglyMeasurable hΩ.isOpen.measurableSet
  have hF_int0 : IntegrableOn (fun x ↦ M.freeEnergy (u t₀ x)) M.domain := by
    have hc : ContinuousOn (fun x ↦ M.freeEnergy (u t₀ x)) U :=
      hM.contDiffOn_freeEnergy.continuousOn.comp (hu_reg t₀ ht₀).1 (hu_reg t₀ ht₀).2
    exact ((hc.mono hΩU).integrableOn_compact hKc).mono_set subset_closure
  have hbd : ∀ᵐ x ∂(volume.restrict M.domain), ∀ t ∈ s,
      ‖freeEnergyDeriv M (u t x) * u_t t x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx t ht
    rw [Real.norm_eq_abs]
    exact hdom t ht x hx
  have hdiff : ∀ᵐ x ∂(volume.restrict M.domain), ∀ t ∈ s,
      HasDerivAt (fun τ ↦ M.freeEnergy (u τ x)) (freeEnergyDeriv M (u t x) * u_t t x) t := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx t ht
    have hr : u t x ∈ M.densityRange := (hu_reg t ht).2 (hΩU (subset_closure hx))
    have hf_diff : HasDerivAt M.freeEnergy (freeEnergyDeriv M (u t x)) (u t x) := by
      rw [freeEnergyDeriv_def]
      exact ((hM.contDiffOn_freeEnergy.differentiableOn (by norm_num) (u t x)
        hr).differentiableAt (hM.isOpen_densityRange.mem_nhds hr)).hasDerivAt
    exact hf_diff.comp t (hu_deriv t ht x hx)
  have hfun : (fun τ ↦ freeEnergyFunctional M (u τ)) =
      fun τ ↦ ∫ x in M.domain, M.freeEnergy (u τ x) :=
    funext fun τ ↦ freeEnergyFunctional_def M (u τ)
  rw [hfun]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int0 hut_meas hbd
    (integrable_const C) hdiff).2

private lemma continuousOn_freeEnergyFunctional_Icc {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩU : closure M.domain ⊆ U) {T : ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    {C : ℝ} (hdom : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C) :
    ContinuousOn (fun t ↦ freeEnergyFunctional M (u t)) (Set.Icc 0 T) := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  have hfin : IsFiniteMeasure (volume.restrict M.domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hint_t : ∀ t ∈ Set.Icc 0 T, IntegrableOn (fun x ↦ M.freeEnergy (u t x)) M.domain :=
    fun t ht ↦ by
      have hc : ContinuousOn (fun x ↦ M.freeEnergy (u t x)) U :=
        hM.contDiffOn_freeEnergy.continuousOn.comp (hu_reg t ht).1.continuousOn (hu_reg t ht).2
      exact ((hc.mono hΩU).integrableOn_compact hKc).mono_set subset_closure
  have hpt_lip : ∀ x ∈ M.domain, ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
      ‖M.freeEnergy (u s₂ x) - M.freeEnergy (u s₁ x)‖ ≤ C' * ‖s₂ - s₁‖ := by
    intro x hx s₁ hs₁ s₂ hs₂
    have hderiv_w : ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ M.freeEnergy (u τ x))
          (freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x))
          (Set.Icc 0 T) t := fun t ht ↦ by
      have hr : u t x ∈ M.densityRange := (hu_reg t ht).2 (hΩU (subset_closure hx))
      have hf_diff : HasDerivAt M.freeEnergy (freeEnergyDeriv M (u t x)) (u t x) := by
        rw [freeEnergyDeriv_def]
        exact ((hM.contDiffOn_freeEnergy.differentiableOn (by norm_num) (u t x)
          hr).differentiableAt (hM.isOpen_densityRange.mem_nhds hr)).hasDerivAt
      exact (hf_diff.comp t ((solvesHydrodynamicEq_iff.mp hu_sol).1 t ht x hx)).hasDerivWithinAt
    have hb_w : ∀ t ∈ Set.Icc 0 T,
        ‖freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x)‖ ≤ C' :=
      fun t ht ↦ by
        rw [Real.norm_eq_abs, mul_neg, abs_neg]
        exact (hdom t ht x hx).trans (le_max_left _ _)
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_w hb_w (convex_Icc 0 T)
      hs₁ hs₂
  rw [Metric.continuousOn_iff]
  intro s₁ hs₁ ε hε
  let L : ℝ := C' * volume.real M.domain + 1
  have hL : 0 < L := by
    have hv : 0 ≤ volume.real M.domain := ENNReal.toReal_nonneg
    positivity
  refine ⟨ε / L, div_pos hε hL, fun s₂ hs₂ hdist ↦ ?_⟩
  rw [Real.dist_eq, freeEnergyFunctional_def, freeEnergyFunctional_def,
    ← integral_sub (hint_t s₂ hs₂) (hint_t s₁ hs₁), ← Real.norm_eq_abs]
  have hle1 : ‖∫ x in M.domain, (M.freeEnergy (u s₂ x) - M.freeEnergy (u s₁ x))‖ ≤
      ∫ x in M.domain, (C' * ‖s₂ - s₁‖) := by
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    exact hpt_lip x hx s₁ hs₁ s₂ hs₂
  rw [setIntegral_const, smul_eq_mul] at hle1
  have hle2 : volume.real M.domain * (C' * ‖s₂ - s₁‖) ≤ L * ‖s₂ - s₁‖ := by
    have hn : 0 ≤ ‖s₂ - s₁‖ := norm_nonneg _
    dsimp only [L]
    nlinarith
  have hlt : L * ‖s₂ - s₁‖ < ε := by
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hdist
    exact (lt_div_iff₀' hL).mp hdist
  exact (hle1.trans hle2).trans_lt hlt

private lemma integrableOn_freeEnergyRate_Icc {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (E t) U)
    {C : ℝ} (hdom : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C) :
    IntegrableOn
      (fun t ↦ ∫ x in M.domain,
        freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x))
      (Set.Icc 0 T) ∧
    (∫ t in Set.Icc 0 T, ∫ x in M.domain,
      freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x)) =
      freeEnergyFunctional M (u T) - freeEnergyFunctional M (u 0) := by
  let hΩ := hM.isBoundedLipschitzDomain
  let A : ℝ → ℝ := fun t ↦ ∫ x in M.domain,
    freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x)
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · refine ⟨?_, ?_⟩
    · rw [Set.Icc_self]
      exact integrableOn_singleton (hx := by simp)
    · rw [integral_Icc_eq_integral_Ioc, Set.Ioc_self, Measure.restrict_empty,
        integral_zero_measure, sub_self]
  · have hderiv_Ioo : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun τ ↦ freeEnergyFunctional M (u τ)) (A t) t := by
      intro t ht
      have hs : Set.Icc 0 T ∈ 𝓝 t :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
      have ht_cc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht
      have hu1 : ContDiffOn ℝ 1 (u t) U := (hu_reg t ht_cc).1.of_le (by norm_num)
      have hf : ContDiffOn ℝ 1 (fun z ↦ freeEnergyDeriv M (u t z)) U :=
        (contDiffOn_freeEnergyDeriv hM).comp hu1 (hu_reg t ht_cc).2
      have hφ : ContDiffOn ℝ 1 (current M (E t) (u t)) U :=
        contDiffOn_current M hM hU (hE_reg t ht_cc) (hu_reg t ht_cc).1 (hu_reg t ht_cc).2
      have hut_meas : AEStronglyMeasurable
          (fun x ↦ freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x))
          (volume.restrict M.domain) :=
        ((hf.continuousOn.mul (continuousOn_divergence_of_contDiffOn hU hφ).neg).mono
          (subset_closure.trans hΩU)).aestronglyMeasurable hΩ.isOpen.measurableSet
      exact hasDerivAt_freeEnergyFunctional hM hΩU hs
        (fun s hs' x hx ↦ (solvesHydrodynamicEq_iff.mp hu_sol).1 s hs' x hx)
        (fun s hs' ↦ ⟨(hu_reg s hs').1.continuousOn, (hu_reg s hs').2⟩)
        hut_meas
        (fun s hs' x hx ↦ by rw [mul_neg, abs_neg]; exact hdom s hs' x hx)
    have hcont : ContinuousOn (fun τ ↦ freeEnergyFunctional M (u τ)) (Set.Icc 0 T) :=
      continuousOn_freeEnergyFunctional_Icc hM hΩU hu_sol hu_reg hdom
    have hae_eq : (deriv (fun τ ↦ freeEnergyFunctional M (u τ))) =ᵐ[volume.restrict (Set.Icc 0 T)]
        A := by
      have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∈ Set.Ioo 0 T := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
        have hT' : ({T} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
        filter_upwards [h0, hT'] with t ht0 htT ht_cc
        exact ⟨lt_of_le_of_ne ht_cc.1 (Ne.symm ht0), lt_of_le_of_ne ht_cc.2 htT⟩
      filter_upwards [hIoo_ae] with t ht
      exact (hderiv_Ioo t ht).deriv
    have hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 T)) :=
      (aestronglyMeasurable_deriv (fun τ ↦ freeEnergyFunctional M (u τ))
        (volume.restrict (Set.Icc 0 T))).congr hae_eq
    have hfin_dom : IsFiniteMeasure (volume.restrict M.domain) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
    let C' : ℝ := max C 0
    have hA_bd : ∀ t ∈ Set.Icc 0 T, ‖A t‖ ≤ volume.real M.domain * C' := by
      intro t ht
      have hle : ‖A t‖ ≤ ∫ _ in M.domain, C' := by
        refine norm_integral_le_of_norm_le (integrable_const C') ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs, mul_neg, abs_neg]
        exact (hdom t ht x hx).trans (le_max_left _ _)
      simpa [setIntegral_const, smul_eq_mul] using hle
    have hA_int : IntegrableOn A (Set.Icc 0 T) := by
      have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact measure_Icc_lt_top⟩
      exact Integrable.of_bound hA_meas (volume.real M.domain * C')
        ((ae_restrict_mem measurableSet_Icc).mono hA_bd)
    have hA_iint : IntervalIntegrable A volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hA_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv_Ioo hA_iint
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hftc
    exact ⟨hA_int, hftc⟩

/-- Integrability of `t ↦ instantaneousPower M (lam t) (E t) (u t)` on `[0, T]` along a smooth
solution of the hydrodynamic equation with integrable bulk and boundary dissipation rates. -/
theorem integrableOn_instantaneousPower {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Icc 0 T, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hb_int : IntegrableOn
      (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ)
      (Set.Icc 0 T))
    (hbd_int : IntegrableOn
      (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Icc 0 T)) :
    IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Icc 0 T) := by
  obtain ⟨C, hC⟩ := hdom
  have hA_int := (integrableOn_freeEnergyRate_Icc hM hU hΩU hT hu_sol hu_reg hE_reg hC).1
  refine ((hA_int.add hb_int).add hbd_int).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
  exact (instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq hM hbd hU hΩU hu_sol ht
    (hu_reg t ht).1 (hu_reg t ht).2 (hE_reg t ht) (hlam_reg t ht).1 (hlam_reg t ht).2).symm

/-- Exact time-integrated work-dissipation identity on `[0, T]` along a solution `u` of
`SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u` with initial condition `u 0 = rho`. -/
theorem workFunctional_eq_freeEnergy_diff_add_dissipation {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rho)
    (hu_sol : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Icc 0 T, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hb_int : IntegrableOn
      (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ)
      (Set.Icc 0 T))
    (hbd_int : IntegrableOn
      (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Icc 0 T)) :
    workFunctional M lam E T u =
      freeEnergyFunctional M (u T) - freeEnergyFunctional M rho +
        (∫ t in Set.Icc 0 T, ∫ x in M.domain, ⟪current M (E t) (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) +
        ∫ t in Set.Icc 0 T, ∫ y,
          bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
            ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  obtain ⟨C, hC⟩ := hdom
  obtain ⟨hA_int, hftc⟩ := integrableOn_freeEnergyRate_Icc hM hU hΩU hT hu_sol hu_reg hE_reg hC
  rw [workFunctional_def]
  have hpt : EqOn
      (fun t ↦ instantaneousPower M (lam t) (E t) (u t))
      (fun t ↦ (∫ x in M.domain,
          freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x)) +
        (∫ x in M.domain, ⟪current M (E t) (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) +
        ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Icc 0 T) := fun t ht ↦
    instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq hM hbd hU hΩU hu_sol ht
      (hu_reg t ht).1 (hu_reg t ht).2 (hE_reg t ht) (hlam_reg t ht).1 (hlam_reg t ht).2
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  have h1 := integral_add (hA_int.add hb_int) hbd_int
  have h2 := integral_add hA_int hb_int
  dsimp only [Pi.add_apply] at h1 h2
  rw [h1, h2, hftc, hu_init]

/-- Dynamic Clausius inequality: along any smooth solution `u` of the hydrodynamic equation on
`[0, T]` with initial profile `u 0 = rho`, the variation of equilibrium free energy is bounded
above by the total work exchanged with the external reservoirs and driving field:
`F(u(T)) - F(rho) ≤ W_{[0, T]}(lam, E, u)`. -/
theorem clausius_inequality {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rho)
    (hu_sol : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Icc 0 T, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hb_int : IntegrableOn
      (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ)
      (Set.Icc 0 T))
    (hbd_int : IntegrableOn
      (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Icc 0 T)) :
    freeEnergyFunctional M (u T) - freeEnergyFunctional M rho ≤
      workFunctional M lam E T u := by
  rw [workFunctional_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hT hu_init hu_sol hu_reg
    hE_reg hlam_reg hdom hb_int hbd_int]
  let hΩ := hM.isBoundedLipschitzDomain
  have hbulk_nn : 0 ≤ ∫ t in Set.Icc 0 T, ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ := by
    refine setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_
    refine setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ ?_
    exact inner_mobility_inv_self_nonneg hM ((hu_reg t ht).2 (hΩU (subset_closure hx))) _
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbd_nn : 0 ≤ ∫ t in Set.Icc 0 T, ∫ y,
      bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    refine setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_
    refine integral_nonneg_of_ae (hfr_ae.mono fun y hy ↦ ?_)
    exact bdTaylorFunctional_freeEnergyDeriv_sub_nonneg hM hbd y
      ((hlam_reg t ht).2 hy) ((hu_reg t ht).2 (hΩU (frontier_subset_closure hy)))
  linarith

end ClausiusDerivation

end Papers.arxiv_2112_01091

end
