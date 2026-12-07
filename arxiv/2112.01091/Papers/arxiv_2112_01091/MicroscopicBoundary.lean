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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Tilted
public import Papers.arxiv_2112_01091.BoundaryHamiltonian
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Tilted

/-!
# Microscopic Boundary Dynamics, Exponential Families, and Thermodynamic Identities

This module formalizes Section 7 (`\label{sec1}`, *Microscopic dynamics*) of Angèle Bouley and
Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak contact with
boundary reservoirs* (`arXiv:2112.01091v2`), proved under standard Lean axioms:

1. **Discretized lattice domain, boundary, and state space** (`scaledLattice`,
   `discretizedDomain`, `discretizedBoundary`, `microStateSpace`).
2. **Boundary Markov generator and exponential families** (`microGenerator`, `IsMicroStationary`,
   `IsMicroInvariant`, `IsMicroReversible`, `partitionFun`, `pressureFun`, `expFamilyMeasure`,
   `meanDensity`), including $R(\lambda) = p'(\lambda)$, $R'(\lambda) = \mathrm{Var}_{m_\lambda}$,
   and strict monotonicity / injectivity on convex open intervals.
3. **Microscopic boundary moment, Donsker–Varadhan bound, and models** (`expTest`,
   `microBdMoment`, `microJumpDiffMeasure`, `donskerVaradhanRate`, `creationRate`,
   `annihilationRate`), connecting `\eqref{3-02}` to `bdMoment`, establishing Remark `\ref{rm1}`,
   and evaluating nearest-neighbor (`\eqref{3-03}`), simple exclusion, zero-range, and KMP models.
4. **Equilibrium and relative free energy** (`legendreFreeEnergy`, `relFreeEnergy`), proving
   `\eqref{1-06}` and the shifted-domain relative free energy formulas and derivatives.
5. **Stationary and reversible identities** (`microBdMoment_freeEnergyDeriv_sub_eq_zero`,
   `microActionTerm`, `hasDerivAt_microBdMoment_zero`, `microBdMoment_symm_eq`), proving
   `\eqref{x17}`, nonnegativity and local quadratic bounds on $\mathfrak{A}_\lambda$,
   `\eqref{x16}`, reversible sign and vanishing (`\eqref{3-06}`), the $\rho$-derivative of
   $\mathcal{H}^{\mathrm{bd}}_\lambda$, `\eqref{x15}`, and four compiling source-errata
   counterexamples.

## Main declarations

* `Papers.arxiv_2112_01091.scaledLattice`, `Papers.arxiv_2112_01091.discretizedDomain`,
  `Papers.arxiv_2112_01091.discretizedBoundary`, `Papers.arxiv_2112_01091.microStateSpace`.
* `Papers.arxiv_2112_01091.microGenerator`, `Papers.arxiv_2112_01091.IsMicroInvariant`,
  `Papers.arxiv_2112_01091.IsMicroReversible`, `Papers.arxiv_2112_01091.partitionFun`,
  `Papers.arxiv_2112_01091.pressureFun`, `Papers.arxiv_2112_01091.expFamilyMeasure`,
  `Papers.arxiv_2112_01091.meanDensity`, `Papers.arxiv_2112_01091.hasDerivAt_meanDensity`,
  `Papers.arxiv_2112_01091.strictMonoOn_meanDensity`.
* `Papers.arxiv_2112_01091.microBdMoment`, `Papers.arxiv_2112_01091.microJumpDiffMeasure`,
  `Papers.arxiv_2112_01091.donskerVaradhanRate`, `Papers.arxiv_2112_01091.creationRate`,
  `Papers.arxiv_2112_01091.annihilationRate`,
  `Papers.arxiv_2112_01091.microBdMoment_nearestNeighbor`,
  `Papers.arxiv_2112_01091.microBdMoment_simpleExclusion`,
  `Papers.arxiv_2112_01091.microBdMoment_zeroRange`,
  `Papers.arxiv_2112_01091.kmp_integrable_exp_sub_iff`,
  `Papers.arxiv_2112_01091.kmp_microBdMoment_eq`,
  `Papers.arxiv_2112_01091.kmp_bdMomentExt_eq_top_iff`.
* `Papers.arxiv_2112_01091.legendreFreeEnergy`, `Papers.arxiv_2112_01091.relFreeEnergy`,
  `Papers.arxiv_2112_01091.legendreFreeEnergy_eq`, `Papers.arxiv_2112_01091.relFreeEnergy_eq`.
* `Papers.arxiv_2112_01091.microBdMoment_freeEnergyDeriv_sub_eq_zero`,
  `Papers.arxiv_2112_01091.microActionTerm`, `Papers.arxiv_2112_01091.microActionTerm_nonneg`,
  `Papers.arxiv_2112_01091.microActionTerm_le_mul_sq`,
  `Papers.arxiv_2112_01091.hasDerivAt_microBdMoment_zero`,
  `Papers.arxiv_2112_01091.deriv_microBdMoment_zero_eq_symm_integral`,
  `Papers.arxiv_2112_01091.deriv_microBdMoment_zero_eq_zero_iff`,
  `Papers.arxiv_2112_01091.hasDerivAt_kappa_mul_microBdMoment_rho`,
  `Papers.arxiv_2112_01091.microBdMoment_symm_eq`.

## Source correspondence

* `main.tex`, Section 7 (`\label{sec1}`, lines 1681–2136):
  - Lines 1693–1717 — `scaledLattice`, `discretizedDomain`, `discretizedBoundary`,
    `microStateSpace`.
  - `\eqref{3-1}`, `\eqref{1-01}`, `\eqref{3-2}` (lines 1729–1786) — `microGenerator`,
    `IsMicroStationary`, `IsMicroInvariant`, `IsMicroReversible`, `partitionFun`, `pressureFun`,
    `expFamilyMeasure`, `meanDensity`, `meanDensity_eq_deriv_pressure`, `hasDerivAt_meanDensity`,
    `strictMonoOn_meanDensity`, `meanDensity_injOn`.
  - `\eqref{3-02}`, `\eqref{3-03}`, Remark `\ref{rm1}`, Examples (lines 1787–1897) — `expTest`,
    `microBdMoment`, `microJumpDiffMeasure`, `microBdMoment_eq_bdMoment`, `donskerVaradhanRate`,
    `neg_donskerVaradhanRate_le_microBdMoment`, `creationRate`, `annihilationRate`,
    `microBdMoment_nearestNeighbor`, `microBdMoment_simpleExclusion`, `microBdMoment_zeroRange`,
    `kmp_integrable_exp_sub_iff`, `kmp_microBdMoment_eq`, `kmp_bdMomentExt_eq_top_iff`.
  - `\eqref{1-06}` (lines 1899–1939) — `legendreFreeEnergy`, `relFreeEnergy`,
    `legendreFreeEnergy_eq`, `hasDerivAt_legendreFreeEnergy`, `relFreeEnergy_eq`,
    `hasDerivAt_relFreeEnergy`.
  - `\eqref{x17}`, `\mathfrak{A}_\lambda`, `\eqref{x16}`, `\eqref{3-06}`, `\eqref{x15}`
    (lines 1940–2136) — `microBdMoment_freeEnergyDeriv_sub_eq_zero`, `microActionTerm`,
    `microActionTerm_nonneg`, `microActionTerm_le_mul_sq`, `microActionTerm_nearestNeighbor`,
    `hasDerivAt_microBdMoment_zero`, `hasDerivAt_kappa_mul_microBdMoment_zero`,
    `deriv_microBdMoment_zero_eq_zero_at_mean`, `deriv_microBdMoment_zero_eq_symm_integral`,
    `sub_mul_deriv_microBdMoment_zero_nonpos`, `sub_mul_deriv_microBdMoment_zero_neg_of_ne`,
    `deriv_microBdMoment_zero_eq_zero_iff`, `hasDerivAt_kappa_mul_microBdMoment_rho`,
    `hasDerivAt_kappa_mul_microBdMoment_rho_zero`, `microBdMoment_symm_eq`.

## Formalization Notes

Four compiled-source discrepancies in Section 7 are repaired and refuted by compiling
counterexamples in this module:
1. KMP boundary moment domain (`main.tex` lines 1868–1872): finite on `(-ρ⁻¹, τ⁻¹)`,
   not `(0, τ⁻¹)` (`kmp_bdMomentExt_discrepancy_counterexample`).
2. Relative free energy domain (`main.tex` line 1906): requires `λ + θ ∈ Λ`, not `θ ∈ Λ`
   (`kmp_relFreeEnergy_domain_counterexample`).
3. Nearest-neighbor `\mathfrak{A}_\lambda` (`main.tex` line 1990): omits the factor `κ`
   (`nearestNeighbor_taylor_missing_kappa_counterexample`).
4. Reversible `\delta \mathcal{H}^{\mathrm{bd}}_\lambda / \delta \rho` (`main.tex` line 2093):
   prints an extraneous `x` factor in the second inner product
   (`bernoulli_bdDerivRho_discrepancy_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2112_01091

/-! ### 1. Discretized Lattice Domain, Boundary, and Microscopic State Space -/

section LatticeDiscretization

/-- The scaled lattice `(ℤ / N)^d ⊆ ℝ^d` of grid spacing `1 / N`. -/
def scaledLattice (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, ∃ k : ℤ, x i = (k : ℝ) / (N : ℝ)}
theorem scaledLattice_def (d N : ℕ) :
    scaledLattice d N = {x | ∀ i : Fin d, ∃ k : ℤ, x i = (k : ℝ) / (N : ℝ)} := by rfl
@[simp, grind =] theorem mem_scaledLattice {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledLattice d N ↔ ∀ i : Fin d, ∃ k : ℤ, x i = (k : ℝ) / (N : ℝ) := Iff.rfl

/-- The discretized spatial domain `Ω_N = Ω ∩ (ℤ / N)^d`. -/
def discretizedDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) := Ω ∩ scaledLattice d N
theorem discretizedDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    discretizedDomain Ω N = Ω ∩ scaledLattice d N := by rfl
@[simp, grind =] theorem mem_discretizedDomain {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ discretizedDomain Ω N ↔ x ∈ Ω ∧ x ∈ scaledLattice d N := Iff.rfl

/-- The discretized boundary `∂Ω_N` of points in `Ω_N` at distance `1 / N` from `(ℤ / N)^d \ Ω`. -/
def discretizedBoundary {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ discretizedDomain Ω N | ∃ y ∈ scaledLattice d N \ Ω, ‖y - x‖ = 1 / (N : ℝ)}
theorem discretizedBoundary_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    discretizedBoundary Ω N =
      {x ∈ discretizedDomain Ω N | ∃ y ∈ scaledLattice d N \ Ω, ‖y - x‖ = 1 / (N : ℝ)} := by rfl
@[simp, grind =] theorem mem_discretizedBoundary {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ discretizedBoundary Ω N ↔
      x ∈ discretizedDomain Ω N ∧ ∃ y ∈ scaledLattice d N \ Ω, ‖y - x‖ = 1 / (N : ℝ) := Iff.rfl

/-- The discretized boundary `∂Ω_N` is a subset of `Ω_N`. -/
theorem discretizedBoundary_subset {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    discretizedBoundary Ω N ⊆ discretizedDomain Ω N := fun _ hx ↦ hx.1

/-- Microscopic configuration space `Σ_N = E^{Ω_N}` of `E`-valued occupation profiles on `Ω_N`. -/
def microStateSpace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) (E : Set ℝ) :
    Set (discretizedDomain Ω N → ℝ) := {η | ∀ x : discretizedDomain Ω N, η x ∈ E}
theorem microStateSpace_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) (E : Set ℝ) :
    microStateSpace Ω N E = {η | ∀ x : discretizedDomain Ω N, η x ∈ E} := by rfl
@[simp, grind =] theorem mem_microStateSpace {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {E : Set ℝ} {η : discretizedDomain Ω N → ℝ} :
    η ∈ microStateSpace Ω N E ↔ ∀ x : discretizedDomain Ω N, η x ∈ E := Iff.rfl

end LatticeDiscretization

/-! ### 2. Measure-Valued Boundary Generator and Exponential Families -/

section GeneratorAndExpFamily

/-- Boundary Markov jump generator `(ℒ f)(x) = ∫ (f y - f x) dr(x, y)`. -/
def microGenerator (r : ℝ → Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, (f y - f x) ∂(r x)
theorem microGenerator_def (r : ℝ → Measure ℝ) (f : ℝ → ℝ) :
    microGenerator r f = fun x ↦ ∫ y, (f y - f x) ∂(r x) := by rfl
@[grind =] theorem microGenerator_apply (r : ℝ → Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    microGenerator r f x = ∫ y, (f y - f x) ∂(r x) := by rfl

/-- The boundary jump generator annihilates constant functions. -/
@[simp] theorem microGenerator_const (r : ℝ → Measure ℝ) (c x : ℝ) :
    microGenerator r (fun _ ↦ c) x = 0 := by simp [microGenerator]

/-- Iterated jump integrability of a bivariate observable `Φ` under `(μ, r)`. -/
def IsJumpIntegrable (μ : Measure ℝ) (r : ℝ → Measure ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂μ, Integrable (fun y ↦ Φ x y) (r x)) ∧
  Integrable (fun x ↦ ∫ y, ‖Φ x y‖ ∂(r x)) μ ∧ Integrable (fun x ↦ ∫ y, Φ x y ∂(r x)) μ
theorem isJumpIntegrable_def (μ : Measure ℝ) (r : ℝ → Measure ℝ) (Φ : ℝ → ℝ → ℝ) :
    IsJumpIntegrable μ r Φ = ((∀ᵐ x ∂μ, Integrable (fun y ↦ Φ x y) (r x)) ∧
      Integrable (fun x ↦ ∫ y, ‖Φ x y‖ ∂(r x)) μ ∧
      Integrable (fun x ↦ ∫ y, Φ x y ∂(r x)) μ) := by rfl
@[simp, grind =] theorem isJumpIntegrable_iff {μ : Measure ℝ} {r : ℝ → Measure ℝ}
    {Φ : ℝ → ℝ → ℝ} : IsJumpIntegrable μ r Φ ↔ (∀ᵐ x ∂μ, Integrable (fun y ↦ Φ x y) (r x)) ∧
      Integrable (fun x ↦ ∫ y, ‖Φ x y‖ ∂(r x)) μ ∧
      Integrable (fun x ↦ ∫ y, Φ x y ∂(r x)) μ := Iff.rfl

/-- Single-observable stationarity `∫ (ℒ g) dμ = 0`. -/
def IsMicroStationary (μ : Measure ℝ) (r : ℝ → Measure ℝ) (g : ℝ → ℝ) : Prop :=
  ∫ x, microGenerator r g x ∂μ = 0
theorem isMicroStationary_def (μ : Measure ℝ) (r : ℝ → Measure ℝ) (g : ℝ → ℝ) :
    IsMicroStationary μ r g = (∫ x, microGenerator r g x ∂μ = 0) := by rfl
@[simp, grind =] theorem isMicroStationary_iff {μ : Measure ℝ} {r : ℝ → Measure ℝ} {g : ℝ → ℝ} :
    IsMicroStationary μ r g ↔ ∫ x, microGenerator r g x ∂μ = 0 := Iff.rfl

/-- Invariance of `μ` for `r`: `∫ (ℒ g) dμ = 0` for all `g` with jump-integrable increments. -/
def IsMicroInvariant (μ : Measure ℝ) (r : ℝ → Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsJumpIntegrable μ r (fun x y ↦ g y - g x) → IsMicroStationary μ r g
theorem isMicroInvariant_def (μ : Measure ℝ) (r : ℝ → Measure ℝ) : IsMicroInvariant μ r =
    (∀ g : ℝ → ℝ, IsJumpIntegrable μ r (fun x y ↦ g y - g x) → IsMicroStationary μ r g) := by rfl
@[simp, grind =] theorem isMicroInvariant_iff {μ : Measure ℝ} {r : ℝ → Measure ℝ} :
    IsMicroInvariant μ r ↔
      ∀ g : ℝ → ℝ, IsJumpIntegrable μ r (fun x y ↦ g y - g x) → IsMicroStationary μ r g := Iff.rfl

/-- Reversibility (detailed balance) of `μ` for `r`: symmetry of `μ(dx) r(x, dy)` under swap. -/
def IsMicroReversible (μ : Measure ℝ) (r : ℝ → Measure ℝ) : Prop :=
  ∀ Φ : ℝ → ℝ → ℝ, IsJumpIntegrable μ r Φ → IsJumpIntegrable μ r (fun x y ↦ Φ y x) →
    ∫ x, ∫ y, Φ x y ∂(r x) ∂μ = ∫ x, ∫ y, Φ y x ∂(r x) ∂μ
theorem isMicroReversible_def (μ : Measure ℝ) (r : ℝ → Measure ℝ) :
    IsMicroReversible μ r =
      (∀ Φ : ℝ → ℝ → ℝ, IsJumpIntegrable μ r Φ → IsJumpIntegrable μ r (fun x y ↦ Φ y x) →
        ∫ x, ∫ y, Φ x y ∂(r x) ∂μ = ∫ x, ∫ y, Φ y x ∂(r x) ∂μ) := by rfl
@[simp, grind =] theorem isMicroReversible_iff {μ : Measure ℝ} {r : ℝ → Measure ℝ} :
    IsMicroReversible μ r ↔
      ∀ Φ : ℝ → ℝ → ℝ, IsJumpIntegrable μ r Φ → IsJumpIntegrable μ r (fun x y ↦ Φ y x) →
        ∫ x, ∫ y, Φ x y ∂(r x) ∂μ = ∫ x, ∫ y, Φ y x ∂(r x) ∂μ := Iff.rfl

/-- Detailed balance (`IsMicroReversible`) implies stationarity (`IsMicroInvariant`). -/
theorem IsMicroReversible.isMicroInvariant {μ : Measure ℝ} {r : ℝ → Measure ℝ}
    (hrev : IsMicroReversible μ r) : IsMicroInvariant μ r := by
  intro g ⟨h1, h2, h3⟩; rw [isMicroStationary_iff]
  have hswap : IsJumpIntegrable μ r (fun x y ↦ g x - g y) :=
    ⟨by filter_upwards [h1] with x hx
        exact hx.neg.congr (Eventually.of_forall fun y ↦ neg_sub (g y) (g x)),
     h2.congr (Eventually.of_forall fun x ↦
       integral_congr_ae (Eventually.of_forall fun y ↦ norm_sub_rev (g y) (g x))),
     h3.neg.congr (Eventually.of_forall fun x ↦ by
       simp only [Pi.neg_apply, ← integral_neg]
       exact integral_congr_ae (Eventually.of_forall fun y ↦ neg_sub (g y) (g x)))⟩
  have hsym := hrev (fun x y ↦ g y - g x) ⟨h1, h2, h3⟩ hswap
  have hneg : ∫ x, ∫ y, (g x - g y) ∂(r x) ∂μ = -(∫ x, ∫ y, (g y - g x) ∂(r x) ∂μ) := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)
  simp only [microGenerator_apply]; linarith

/-- Dirichlet-form representation `∫ f (ℒ g) dμ = -(1/2) ∫∫ (f y - f x)(g y - g x) dr dμ`. -/
theorem IsMicroReversible.integral_mul_microGenerator_eq_dirichlet {μ : Measure ℝ}
    {r : ℝ → Measure ℝ} (hrev : IsMicroReversible μ r) {f g : ℝ → ℝ}
    (hfg : IsJumpIntegrable μ r (fun x y ↦ f x * (g y - g x)))
    (hfg' : IsJumpIntegrable μ r (fun x y ↦ f y * (g x - g y))) :
    ∫ x, f x * microGenerator r g x ∂μ =
      -(1 / 2 : ℝ) * ∫ x, ∫ y, (f y - f x) * (g y - g x) ∂(r x) ∂μ := by
  have hL : ∫ x, f x * microGenerator r g x ∂μ = ∫ x, ∫ y, f x * (g y - g x) ∂(r x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [microGenerator_apply, ← integral_const_mul])
  have hsym := hrev (fun x y ↦ f x * (g y - g x)) hfg hfg'
  have hsplit : (fun x ↦ ∫ y, (f x * (g y - g x) + f y * (g x - g y)) ∂(r x)) =ᵐ[μ]
      fun x ↦ (∫ y, f x * (g y - g x) ∂(r x)) + ∫ y, f y * (g x - g y) ∂(r x) := by
    filter_upwards [hfg.1, hfg'.1] with x hx1 hx2; exact integral_add hx1 hx2
  have hadd : ∫ x, ∫ y, (f x * (g y - g x) + f y * (g x - g y)) ∂(r x) ∂μ =
      2 * ∫ x, ∫ y, f x * (g y - g x) ∂(r x) ∂μ := by
    rw [integral_congr_ae hsplit, integral_add hfg.2.2 hfg'.2.2, ← hsym]; ring
  have hneg : ∫ x, ∫ y, (f x * (g y - g x) + f y * (g x - g y)) ∂(r x) ∂μ =
      -(∫ x, ∫ y, (f y - f x) * (g y - g x) ∂(r x) ∂μ) := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)
  rw [hL]; linarith

/-- Symmetry `∫ f (ℒ g) dμ = ∫ g (ℒ f) dμ` of a reversible jump generator in `L²(μ)`. -/
theorem IsMicroReversible.integral_mul_microGenerator_comm {μ : Measure ℝ} {r : ℝ → Measure ℝ}
    (hrev : IsMicroReversible μ r) {f g : ℝ → ℝ}
    (hfg : IsJumpIntegrable μ r (fun x y ↦ f x * (g y - g x)))
    (hfg' : IsJumpIntegrable μ r (fun x y ↦ f y * (g x - g y)))
    (hgf : IsJumpIntegrable μ r (fun x y ↦ g x * (f y - f x)))
    (hgf' : IsJumpIntegrable μ r (fun x y ↦ g y * (f x - f y))) :
    ∫ x, f x * microGenerator r g x ∂μ = ∫ x, g x * microGenerator r f x ∂μ := by
  rw [hrev.integral_mul_microGenerator_eq_dirichlet hfg hfg',
    hrev.integral_mul_microGenerator_eq_dirichlet hgf hgf']; congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

/-- Partition function `Z(λ) = ∫ e^{λ x} dν₀(x)`. -/
def partitionFun (ν₀ : Measure ℝ) (l : ℝ) : ℝ := ProbabilityTheory.mgf id ν₀ l
theorem partitionFun_def (ν₀ : Measure ℝ) :
    partitionFun ν₀ = ProbabilityTheory.mgf id ν₀ := by rfl
@[simp, grind =] theorem partitionFun_apply (ν₀ : Measure ℝ) (l : ℝ) :
    partitionFun ν₀ l = ProbabilityTheory.mgf id ν₀ l := by rfl

/-- Pressure `p(λ) = log Z(λ)` of the exponential family. -/
def pressureFun (ν₀ : Measure ℝ) (l : ℝ) : ℝ := ProbabilityTheory.cgf id ν₀ l
theorem pressureFun_def (ν₀ : Measure ℝ) : pressureFun ν₀ = ProbabilityTheory.cgf id ν₀ := by rfl
@[simp, grind =] theorem pressureFun_apply (ν₀ : Measure ℝ) (l : ℝ) :
    pressureFun ν₀ l = ProbabilityTheory.cgf id ν₀ l := by rfl

/-- The pressure equals the logarithm of the partition function. -/
theorem pressureFun_eq_log_partitionFun (ν₀ : Measure ℝ) (l : ℝ) :
    pressureFun ν₀ l = Real.log (partitionFun ν₀ l) := by rfl

/-- Exponential-family probability measure `m_λ(dx) = Z(λ)⁻¹ e^{λ x} dν₀(x)`. -/
def expFamilyMeasure (ν₀ : Measure ℝ) (l : ℝ) : Measure ℝ := ν₀.tilted (l * id ·)
theorem expFamilyMeasure_def (ν₀ : Measure ℝ) (l : ℝ) :
    expFamilyMeasure ν₀ l = ν₀.tilted (l * id ·) := by rfl

private lemma integral_expFamilyMeasure_change {ν₀ : Measure ℝ} [NeZero ν₀] {l₁ l₂ : ℝ}
    (hl₁ : Integrable (fun x : ℝ ↦ Real.exp (l₁ * x)) ν₀)
    (hl₂ : Integrable (fun x : ℝ ↦ Real.exp (l₂ * x)) ν₀) (h : ℝ → ℝ) :
    ∫ x, Real.exp ((l₁ - l₂) * x) * h x ∂(expFamilyMeasure ν₀ l₂) =
      (partitionFun ν₀ l₁ / partitionFun ν₀ l₂) * ∫ x, h x ∂(expFamilyMeasure ν₀ l₁) := by
  have hZ₁ : ProbabilityTheory.mgf id ν₀ l₁ ≠ 0 :=
    (ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) hl₁).ne'
  have hZ₂ : ProbabilityTheory.mgf id ν₀ l₂ ≠ 0 :=
    (ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) hl₂).ne'
  rw [expFamilyMeasure_def, expFamilyMeasure_def, ProbabilityTheory.integral_tilted_mul_eq_mgf,
    ProbabilityTheory.integral_tilted_mul_eq_mgf, partitionFun_apply, partitionFun_apply,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; simp only [smul_eq_mul, id_eq]
  have hexp : Real.exp (l₂ * x) * Real.exp ((l₁ - l₂) * x) = Real.exp (l₁ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (l₂ * x) / ProbabilityTheory.mgf id ν₀ l₂) * (Real.exp ((l₁ - l₂) * x) * h x)
    _ = ((Real.exp (l₂ * x) * Real.exp ((l₁ - l₂) * x)) /
          ProbabilityTheory.mgf id ν₀ l₂) * h x := by ring
    _ = Real.exp (l₁ * x) / ProbabilityTheory.mgf id ν₀ l₂ * h x := by rw [hexp]
    _ = ProbabilityTheory.mgf id ν₀ l₁ / ProbabilityTheory.mgf id ν₀ l₂ *
          ((Real.exp (l₁ * x) / ProbabilityTheory.mgf id ν₀ l₁) * h x) := by field_simp [hZ₁, hZ₂]

/-- Mean density `R(λ) = ∫ x dm_λ(x)` of the exponential family. -/
def meanDensity (ν₀ : Measure ℝ) (l : ℝ) : ℝ := ∫ x, x ∂(expFamilyMeasure ν₀ l)
theorem meanDensity_def (ν₀ : Measure ℝ) :
    meanDensity ν₀ = fun l ↦ ∫ x, x ∂(expFamilyMeasure ν₀ l) := by rfl
@[simp, grind =] theorem meanDensity_apply (ν₀ : Measure ℝ) (l : ℝ) :
    meanDensity ν₀ l = ∫ x, x ∂(expFamilyMeasure ν₀ l) := by rfl

/-- The mean density `R(λ)` equals the derivative `p'(λ)` of the pressure. -/
theorem meanDensity_eq_deriv_pressure {ν₀ : Measure ℝ} {l : ℝ}
    (hl : l ∈ interior (ProbabilityTheory.integrableExpSet id ν₀)) :
    meanDensity ν₀ l = deriv (pressureFun ν₀) l := by
  rw [meanDensity_apply, expFamilyMeasure_def, pressureFun_def]
  simpa using ProbabilityTheory.integral_tilted_mul_self hl

/-- Differentiability of `pressureFun` with derivative `meanDensity ν₀ l`. -/
theorem hasDerivAt_pressureFun {ν₀ : Measure ℝ} {l : ℝ}
    (hl : l ∈ interior (ProbabilityTheory.integrableExpSet id ν₀)) :
    HasDerivAt (pressureFun ν₀) (meanDensity ν₀ l) l := by
  rw [meanDensity_eq_deriv_pressure hl, pressureFun_def]
  exact (ProbabilityTheory.analyticAt_cgf hl).differentiableAt.hasDerivAt

/-- Differentiability of `meanDensity` with derivative equal to the variance under `m_λ`. -/
theorem hasDerivAt_meanDensity {ν₀ : Measure ℝ} {l : ℝ}
    (hl : l ∈ interior (ProbabilityTheory.integrableExpSet id ν₀)) :
    HasDerivAt (meanDensity ν₀) (ProbabilityTheory.variance id (expFamilyMeasure ν₀ l)) l := by
  have hvar : ProbabilityTheory.variance id (expFamilyMeasure ν₀ l) =
      deriv (deriv (pressureFun ν₀)) l := by
    rw [expFamilyMeasure_def, ProbabilityTheory.variance_tilted_mul hl, iteratedDeriv_succ,
      iteratedDeriv_one, pressureFun_def]
  have hdiff : DifferentiableAt ℝ (deriv (pressureFun ν₀)) l := by
    rw [pressureFun_def]
    exact ((ProbabilityTheory.analyticOnNhd_cgf (X := id) (μ := ν₀)).deriv l hl).differentiableAt
  have hev : meanDensity ν₀ =ᶠ[𝓝 l] deriv (pressureFun ν₀) := by
    filter_upwards [isOpen_interior.mem_nhds hl] with t ht; exact meanDensity_eq_deriv_pressure ht
  rw [hvar]; exact hdiff.hasDerivAt.congr_of_eventuallyEq hev

/-- Strict monotonicity of `meanDensity` on any convex open interval with positive variance. -/
theorem strictMonoOn_meanDensity {ν₀ : Measure ℝ} {Λ : Set ℝ} (hΛ_conv : Convex ℝ Λ)
    (hΛ_open : IsOpen Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hvar : ∀ l ∈ Λ, 0 < ProbabilityTheory.variance id (expFamilyMeasure ν₀ l)) :
    StrictMonoOn (meanDensity ν₀) Λ := by
  refine strictMonoOn_of_deriv_pos hΛ_conv
    (fun l hl ↦ (hasDerivAt_meanDensity (hΛ_sub hl)).continuousAt.continuousWithinAt)
    fun l hl ↦ ?_
  rw [hΛ_open.interior_eq] at hl; rw [(hasDerivAt_meanDensity (hΛ_sub hl)).deriv]; exact hvar l hl

/-- Injectivity of `meanDensity` on any convex open interval with positive variance. -/
theorem meanDensity_injOn {ν₀ : Measure ℝ} {Λ : Set ℝ} (hΛ_conv : Convex ℝ Λ)
    (hΛ_open : IsOpen Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hvar : ∀ l ∈ Λ, 0 < ProbabilityTheory.variance id (expFamilyMeasure ν₀ l)) :
    InjOn (meanDensity ν₀) Λ :=
  (strictMonoOn_meanDensity hΛ_conv hΛ_open hΛ_sub hvar).injOn

end GeneratorAndExpFamily

/-! ### 3. Microscopic Boundary Moment, Donsker–Varadhan Bound, and Examples -/

section BoundaryMomentAndExamples

/-- Exponential test function `U_p(x) = e^{p x}`. -/
def expTest (p x : ℝ) : ℝ := Real.exp (p * x)
theorem expTest_def (p : ℝ) : expTest p = fun x ↦ Real.exp (p * x) := by rfl
@[simp, grind =] theorem expTest_apply (p x : ℝ) : expTest p x = Real.exp (p * x) := by rfl

/-- Microscopic boundary moment functional `ℳ^{bd}_{λ, ρ}(p) = ∫ U_p⁻¹ (ℒ_λ U_p) dm_{Ξ(ρ)}`. -/
def microBdMoment (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ) (l rho p : ℝ) : ℝ :=
  ∫ x, (expTest (-p) x * microGenerator (r l) (expTest p) x) ∂(expFamilyMeasure ν₀ (Ξ rho))
theorem microBdMoment_def (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ) (l rho p : ℝ) :
    microBdMoment ν₀ r Ξ l rho p =
      ∫ x, (expTest (-p) x * microGenerator (r l) (expTest p) x)
        ∂(expFamilyMeasure ν₀ (Ξ rho)) := by rfl

/-- The microscopic boundary moment vanishes at `p = 0`. -/
@[simp, grind =] theorem microBdMoment_zero (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ)
    (Ξ : ℝ → ℝ) (l rho : ℝ) : microBdMoment ν₀ r Ξ l rho 0 = 0 := by
  rw [microBdMoment_def]; have h0 : expTest 0 = fun _ ↦ 1 := by ext x; simp
  simp [h0]

/-- Double-integral representation `ℳ^{bd}_{λ, ρ}(p) = ∫∫ (e^{p(y - x)} - 1) dr_λ dm_{Ξ(ρ)}`. -/
theorem microBdMoment_eq_double_integral (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (l rho p : ℝ) : microBdMoment ν₀ r Ξ l rho p =
      ∫ x, ∫ y, (Real.exp (p * (y - x)) - 1) ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) := by
  rw [microBdMoment_def]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [microGenerator_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [expTest_apply, mul_sub, ← Real.exp_add]; congr 1
  · congr 1; ring
  · rw [show -p * x + p * x = 0 by ring, Real.exp_zero]

/-- Pushed-forward jump difference measure `m_{λ, ρ}(dy) = ∫ m_{Ξ(ρ)}(dx) r_λ(x, x + dy)`. -/
def microJumpDiffMeasure (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (l rho : ℝ) : Measure ℝ :=
  (expFamilyMeasure ν₀ (Ξ rho)).bind fun x ↦ (r l x).map (fun y ↦ y - x)
theorem microJumpDiffMeasure_def (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (l rho : ℝ) : microJumpDiffMeasure ν₀ r Ξ l rho =
      (expFamilyMeasure ν₀ (Ξ rho)).bind fun x ↦ (r l x).map (fun y ↦ y - x) := by rfl

/-- Agreement between `microBdMoment` and macroscopic `bdMoment` under `microJumpDiffMeasure`. -/
theorem microBdMoment_eq_bdMoment {d : ℕ} (M : DiffusiveMedium d) (ν₀ : Measure ℝ)
    (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ) (l rho p : ℝ)
    (hK : AEMeasurable (fun x ↦ (r l x).map (fun y ↦ y - x)) (expFamilyMeasure ν₀ (Ξ rho)))
    (hmeas : M.bdJumpMeasure l rho = microJumpDiffMeasure ν₀ r Ξ l rho)
    (hint : Integrable (fun z : ℝ ↦ Real.exp (p * z) - 1) (microJumpDiffMeasure ν₀ r Ξ l rho)) :
    microBdMoment ν₀ r Ξ l rho p = bdMoment M l rho p := by
  rw [bdMoment_def, hmeas, microJumpDiffMeasure_def, Measure.integral_bind hK hint,
    microBdMoment_eq_double_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  exact (integral_map (measurable_id.sub_const x).aemeasurable
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const)
      |>.measurable.aestronglyMeasurable)).symm

/-- Donsker–Varadhan rate functional `I_λ(μ) = sup_{u > 0} (- ∫ u⁻¹ (ℒ_λ u) dμ)`. -/
def donskerVaradhanRate (r : ℝ → Measure ℝ) (μ : Measure ℝ) : ℝ :=
  sSup {val : ℝ | ∃ u : ℝ → ℝ, (∀ x, 0 < u x) ∧
    Integrable (fun x ↦ (u x)⁻¹ * microGenerator r u x) μ ∧
    val = -(∫ x, (u x)⁻¹ * microGenerator r u x ∂μ)}
theorem donskerVaradhanRate_def (r : ℝ → Measure ℝ) (μ : Measure ℝ) :
    donskerVaradhanRate r μ = sSup {val : ℝ | ∃ u : ℝ → ℝ, (∀ x, 0 < u x) ∧
      Integrable (fun x ↦ (u x)⁻¹ * microGenerator r u x) μ ∧
      val = -(∫ x, (u x)⁻¹ * microGenerator r u x ∂μ)} := by rfl

/-- Variational lower bound `ℳ^{bd}_{λ, ρ}(p) ≥ -I_λ(m_{Ξ(ρ)})`. -/
theorem neg_donskerVaradhanRate_le_microBdMoment (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ)
    (Ξ : ℝ → ℝ) (l rho p : ℝ)
    (hint : Integrable (fun x ↦ (expTest p x)⁻¹ * microGenerator (r l) (expTest p) x)
      (expFamilyMeasure ν₀ (Ξ rho)))
    (hbdd : BddAbove {val : ℝ | ∃ u : ℝ → ℝ, (∀ x, 0 < u x) ∧
      Integrable (fun x ↦ (u x)⁻¹ * microGenerator (r l) u x) (expFamilyMeasure ν₀ (Ξ rho)) ∧
      val = -(∫ x, (u x)⁻¹ * microGenerator (r l) u x ∂(expFamilyMeasure ν₀ (Ξ rho)))}) :
    -donskerVaradhanRate (r l) (expFamilyMeasure ν₀ (Ξ rho)) ≤ microBdMoment ν₀ r Ξ l rho p := by
  have hle : -(∫ x, (expTest p x)⁻¹ * microGenerator (r l) (expTest p) x
      ∂(expFamilyMeasure ν₀ (Ξ rho))) ≤
      donskerVaradhanRate (r l) (expFamilyMeasure ν₀ (Ξ rho)) := by
    rw [donskerVaradhanRate_def]
    exact le_csSup hbdd ⟨expTest p, fun _ ↦ Real.exp_pos _, hint, rfl⟩
  have heq : ∫ x, (expTest p x)⁻¹ * microGenerator (r l) (expTest p) x
      ∂(expFamilyMeasure ν₀ (Ξ rho)) = microBdMoment ν₀ r Ξ l rho p := by
    rw [microBdMoment_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [expTest_apply, neg_mul, Real.exp_neg])
  linarith

/-- Expected nearest-neighbor creation rate `C_λ(ρ) = ∫ r^+_λ(k) dm_{Ξ(ρ)}(k)`. -/
def creationRate (ν₀ : Measure ℝ) (Ξ : ℝ → ℝ) (rPlus : ℝ → ℝ → ℝ) (l rho : ℝ) : ℝ :=
  ∫ k, rPlus l k ∂(expFamilyMeasure ν₀ (Ξ rho))
theorem creationRate_def (ν₀ : Measure ℝ) (Ξ : ℝ → ℝ) (rPlus : ℝ → ℝ → ℝ) :
    creationRate ν₀ Ξ rPlus = fun l rho ↦ ∫ k, rPlus l k ∂(expFamilyMeasure ν₀ (Ξ rho)) := by rfl
@[simp, grind =] theorem creationRate_apply (ν₀ : Measure ℝ) (Ξ : ℝ → ℝ) (rPlus : ℝ → ℝ → ℝ)
    (l rho : ℝ) : creationRate ν₀ Ξ rPlus l rho =
      ∫ k, rPlus l k ∂(expFamilyMeasure ν₀ (Ξ rho)) := by rfl

/-- Expected nearest-neighbor annihilation rate `A_λ(ρ) = ∫ r^-_λ(k) dm_{Ξ(ρ)}(k)`. -/
def annihilationRate (ν₀ : Measure ℝ) (Ξ : ℝ → ℝ) (rMinus : ℝ → ℝ → ℝ) (l rho : ℝ) : ℝ :=
  ∫ k, rMinus l k ∂(expFamilyMeasure ν₀ (Ξ rho))
theorem annihilationRate_def (ν₀ : Measure ℝ) (Ξ : ℝ → ℝ) (rMinus : ℝ → ℝ → ℝ) :
    annihilationRate ν₀ Ξ rMinus =
      fun l rho ↦ ∫ k, rMinus l k ∂(expFamilyMeasure ν₀ (Ξ rho)) := by rfl
@[simp, grind =] theorem annihilationRate_apply (ν₀ : Measure ℝ) (Ξ : ℝ → ℝ) (rMinus : ℝ → ℝ → ℝ)
    (l rho : ℝ) : annihilationRate ν₀ Ξ rMinus l rho =
      ∫ k, rMinus l k ∂(expFamilyMeasure ν₀ (Ξ rho)) := by rfl

/-- Nearest-neighbor formula `ℳ^{bd}_{λ, ρ}(p) = C_λ(ρ) (e^p - 1) + A_λ(ρ) (e^{-p} - 1)`. -/
theorem microBdMoment_nearestNeighbor (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (rPlus rMinus : ℝ → ℝ → ℝ) (l rho p : ℝ)
    (hPlus_nn : ∀ k, 0 ≤ rPlus l k) (hMinus_nn : ∀ k, 0 ≤ rMinus l k)
    (hr : ∀ k, r l k = ENNReal.ofReal (rPlus l k) • Measure.dirac (k + 1) +
      ENNReal.ofReal (rMinus l k) • Measure.dirac (k - 1))
    (hPlus_int : Integrable (rPlus l) (expFamilyMeasure ν₀ (Ξ rho)))
    (hMinus_int : Integrable (rMinus l) (expFamilyMeasure ν₀ (Ξ rho))) :
    microBdMoment ν₀ r Ξ l rho p =
      creationRate ν₀ Ξ rPlus l rho * (Real.exp p - 1) +
      annihilationRate ν₀ Ξ rMinus l rho * (Real.exp (-p) - 1) := by
  rw [microBdMoment_eq_double_integral, creationRate_apply, annihilationRate_apply]
  have hinner : ∀ k : ℝ, ∫ y, (Real.exp (p * (y - k)) - 1) ∂(r l k) =
      rPlus l k * (Real.exp p - 1) + rMinus l k * (Real.exp (-p) - 1) := fun k ↦ by
    rw [hr k, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (hPlus_nn k), ENNReal.toReal_ofReal (hMinus_nn k),
      smul_eq_mul, smul_eq_mul]; ring_nf
  simp_rw [hinner]
  rw [integral_add (hPlus_int.mul_const _) (hMinus_int.mul_const _),
    integral_mul_const, integral_mul_const]

/-- Explicit boundary moment for the simple exclusion process on `bernoulliMeasure`. -/
theorem microBdMoment_simpleExclusion (rho : I) (R_lam p : ℝ)
    (hR0 : 0 ≤ R_lam) (hR1 : R_lam ≤ 1) (r : ℝ → Measure ℝ)
    (hr0 : r 0 = ENNReal.ofReal R_lam • Measure.dirac 1)
    (hr1 : r 1 = ENNReal.ofReal (1 - R_lam) • Measure.dirac 0) :
    ∫ x, (expTest (-p) x * microGenerator r (expTest p) x)
        ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) rho) =
      (1 - (rho : ℝ)) * R_lam * (Real.exp p - 1) +
        (rho : ℝ) * (1 - R_lam) * (Real.exp (-p) - 1) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  have h1 : expTest (-p) 1 * microGenerator r (expTest p) 1 =
      (1 - R_lam) * (Real.exp (-p) - 1) := by
    rw [microGenerator_apply, hr1, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hR1), smul_eq_mul]
    simp only [expTest_apply, mul_one, mul_zero, Real.exp_zero]
    have hexp : Real.exp (-p) * Real.exp p = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-p) * ((1 - R_lam) * (1 - Real.exp p))
      _ = (1 - R_lam) * (Real.exp (-p) - Real.exp (-p) * Real.exp p) := by ring
      _ = (1 - R_lam) * (Real.exp (-p) - 1) := by rw [hexp]
  have h0 : expTest (-p) 0 * microGenerator r (expTest p) 0 = R_lam * (Real.exp p - 1) := by
    rw [microGenerator_apply, hr0, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hR0, smul_eq_mul]
    simp only [expTest_apply, mul_zero, mul_one, Real.exp_zero, one_mul]
  rw [h1, h0, smul_eq_mul, smul_eq_mul]; ring

/-- Explicit boundary moment for the zero-range process. -/
theorem microBdMoment_zeroRange (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (g : ℝ → ℝ) (l rho p : ℝ) [IsProbabilityMeasure (expFamilyMeasure ν₀ (Ξ rho))]
    (hg_nn : ∀ k, 0 ≤ g k) (hg_int : Integrable g (expFamilyMeasure ν₀ (Ξ rho)))
    (hr : ∀ k, r l k = ENNReal.ofReal (Real.exp l) • Measure.dirac (k + 1) +
      ENNReal.ofReal (g k) • Measure.dirac (k - 1)) :
    microBdMoment ν₀ r Ξ l rho p =
      Real.exp l * (Real.exp p - 1) +
        (∫ k, g k ∂(expFamilyMeasure ν₀ (Ξ rho))) * (Real.exp (-p) - 1) := by
  have h := microBdMoment_nearestNeighbor ν₀ r Ξ (fun l _ ↦ Real.exp l) (fun _ k ↦ g k) l rho p
    (fun _ ↦ (Real.exp_pos l).le) hg_nn hr (integrable_const _) hg_int
  simpa [creationRate_apply, annihilationRate_apply, integral_const, probReal_univ] using h

/-- Exact exponential-moment integrability domain `(-ρ⁻¹, τ⁻¹)` for the KMP boundary kernel. -/
theorem kmp_integrable_exp_sub_iff {rho tau p : ℝ} (hrho : 0 < rho) (htau : 0 < tau) :
    Integrable (fun z : ℝ × ℝ ↦ Real.exp (p * (z.2 - z.1)))
      ((ProbabilityTheory.expMeasure rho⁻¹).prod (ProbabilityTheory.expMeasure tau⁻¹)) ↔
      p ∈ Set.Ioo (-rho⁻¹) tau⁻¹ := by
  have hrho_inv : 0 < rho⁻¹ := inv_pos.mpr hrho
  have htau_inv : 0 < tau⁻¹ := inv_pos.mpr htau
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure rho⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrho_inv
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure tau⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure htau_inv
  have hsplit : (fun z : ℝ × ℝ ↦ Real.exp (p * (z.2 - z.1))) =
      fun z : ℝ × ℝ ↦ Real.exp ((-p) * z.1) * Real.exp (p * z.2) := by
    funext z; rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]; constructor
  · intro hint
    rcases (integrable_prod_iff hint.aestronglyMeasurable).mp hint with ⟨hae, hint_out⟩
    have hp_lt : p < tau⁻¹ := by
      rcases hae.exists with ⟨x, hx⟩
      exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff htau_inv).mp
        ((hx.const_mul (Real.exp ((-p) * x))⁻¹).congr (Eventually.of_forall fun y ↦ by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]))
    have hnegp_lt : -p < rho⁻¹ := by
      let C : ℝ := ∫ y, Real.exp (p * y) ∂(ProbabilityTheory.expMeasure tau⁻¹)
      have hpos : 0 < C := by
        have hC : C = tau⁻¹ / (tau⁻¹ - p) := by
          simpa [C, ProbabilityTheory.mgf] using
            TauCeti.Probability.mgf_id_expMeasure htau_inv hp_lt
        rw [hC]; exact div_pos htau_inv (sub_pos.mpr hp_lt)
      have hsimp : Integrable (fun x ↦ Real.exp ((-p) * x) * C)
          (ProbabilityTheory.expMeasure rho⁻¹) :=
        hint_out.congr (Eventually.of_forall fun x ↦ by
          dsimp only [C]; rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]))
      exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hrho_inv).mp
        ((hsimp.mul_const C⁻¹).congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]))
    exact ⟨by linarith, hp_lt⟩
  · rintro ⟨hlo, hhi⟩
    exact ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hrho_inv).mpr (by linarith))
      |>.mul_prod ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff htau_inv).mpr hhi)

/-- Explicit evaluation of the KMP boundary moment on `p ∈ (-ρ⁻¹, τ⁻¹)`. -/
theorem kmp_microBdMoment_eq {rho tau p : ℝ} (hrho : 0 < rho) (htau : 0 < tau)
    (hp : p ∈ Set.Ioo (-rho⁻¹) tau⁻¹) :
    ∫ x, ∫ y, (Real.exp (p * (y - x)) - 1)
        ∂(ProbabilityTheory.expMeasure tau⁻¹) ∂(ProbabilityTheory.expMeasure rho⁻¹) =
      (tau / (rho + tau)) * ((1 - tau * p)⁻¹ - 1) +
        (rho / (rho + tau)) * ((1 + rho * p)⁻¹ - 1) := by
  have hrho_inv : 0 < rho⁻¹ := inv_pos.mpr hrho
  have htau_inv : 0 < tau⁻¹ := inv_pos.mpr htau
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure rho⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrho_inv
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure tau⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure htau_inv
  have hint_prod := (kmp_integrable_exp_sub_iff hrho htau).mpr hp
  have hsub_int : Integrable (fun z : ℝ × ℝ ↦ Real.exp (p * (z.2 - z.1)) - 1)
      ((ProbabilityTheory.expMeasure rho⁻¹).prod (ProbabilityTheory.expMeasure tau⁻¹)) :=
    hint_prod.sub (integrable_const 1)
  rw [← integral_prod _ hsub_int,
    integral_sub hint_prod (integrable_const 1), integral_const, probReal_univ, one_smul]
  have hsplit : ∫ z : ℝ × ℝ, Real.exp (p * (z.2 - z.1))
      ∂((ProbabilityTheory.expMeasure rho⁻¹).prod (ProbabilityTheory.expMeasure tau⁻¹)) =
      (∫ x, Real.exp ((-p) * x) ∂(ProbabilityTheory.expMeasure rho⁻¹)) *
        (∫ y, Real.exp (p * y) ∂(ProbabilityTheory.expMeasure tau⁻¹)) := by
    rw [show (fun z : ℝ × ℝ ↦ Real.exp (p * (z.2 - z.1))) =
      fun z : ℝ × ℝ ↦ Real.exp ((-p) * z.1) * Real.exp (p * z.2) by
        funext z; rw [← Real.exp_add]; congr 1; ring]
    exact integral_prod_mul (L := ℝ) (fun x ↦ Real.exp ((-p) * x)) (fun y ↦ Real.exp (p * y))
  have hmgf1 : ∫ x, Real.exp ((-p) * x) ∂(ProbabilityTheory.expMeasure rho⁻¹) =
      (1 + rho * p)⁻¹ := by
    have hm : ∫ x, Real.exp ((-p) * x) ∂(ProbabilityTheory.expMeasure rho⁻¹) =
        rho⁻¹ / (rho⁻¹ - (-p)) := by
      simpa [ProbabilityTheory.mgf] using
        TauCeti.Probability.mgf_id_expMeasure hrho_inv (show -p < rho⁻¹ by linarith [hp.1])
    rw [hm, ← mul_div_mul_left _ _ hrho.ne', mul_inv_cancel₀ hrho.ne', mul_sub,
      mul_inv_cancel₀ hrho.ne', mul_neg, sub_neg_eq_add, one_div]
  have hmgf2 : ∫ y, Real.exp (p * y) ∂(ProbabilityTheory.expMeasure tau⁻¹) =
      (1 - tau * p)⁻¹ := by
    have hm : ∫ y, Real.exp (p * y) ∂(ProbabilityTheory.expMeasure tau⁻¹) =
        tau⁻¹ / (tau⁻¹ - p) := by
      simpa [ProbabilityTheory.mgf] using TauCeti.Probability.mgf_id_expMeasure htau_inv hp.2
    rw [hm, ← mul_div_mul_left _ _ htau.ne', mul_inv_cancel₀ htau.ne', mul_sub,
      mul_inv_cancel₀ htau.ne', one_div]
  have h1 : 1 - tau * p ≠ 0 := by
    have := mul_lt_mul_of_pos_left hp.2 htau; rw [mul_inv_cancel₀ htau.ne'] at this; linarith
  have h2 : 1 + rho * p ≠ 0 := by
    have := mul_lt_mul_of_pos_left hp.1 hrho
    rw [mul_neg, mul_inv_cancel₀ hrho.ne'] at this; linarith
  have hsum : rho + tau ≠ 0 := (add_pos hrho htau).ne'
  rw [hsplit, hmgf1, hmgf2]
  set u := 1 - tau * p; set v := 1 + rho * p
  simp only [inv_eq_one_div]; field_simp [h1, h2, hsum]; dsimp only [u, v]; ring

/-- The extended-real KMP boundary moment `bdMomentExt` equals `⊤` iff `p ∉ (-ρ⁻¹, τ⁻¹)`. -/
theorem kmp_bdMomentExt_eq_top_iff {d : ℕ} (M : DiffusiveMedium d) {l rho tau p : ℝ}
    (hrho : 0 < rho) (htau : 0 < tau)
    (hmeas : M.bdJumpMeasure l rho =
      ((ProbabilityTheory.expMeasure rho⁻¹).prod (ProbabilityTheory.expMeasure tau⁻¹)).map
        (fun z : ℝ × ℝ ↦ z.2 - z.1)) :
    bdMomentExt M l rho p = ⊤ ↔ p ∉ Set.Ioo (-rho⁻¹) tau⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure rho⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hrho)
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure tau⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr htau)
  have : IsFiniteMeasure (M.bdJumpMeasure l rho) := by
    rw [hmeas]; exact Measure.isFiniteMeasure_map _ _
  have hint_iff : Integrable (fun x : ℝ ↦ Real.exp (p * x)) (M.bdJumpMeasure l rho) ↔
      p ∈ Set.Ioo (-rho⁻¹) tau⁻¹ := by
    have hexp_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (p * x))
        (((ProbabilityTheory.expMeasure rho⁻¹).prod (ProbabilityTheory.expMeasure tau⁻¹)).map
          (fun z : ℝ × ℝ ↦ z.2 - z.1)) :=
      (continuous_const.mul continuous_id).rexp.measurable.aestronglyMeasurable
    have hsub_meas : AEMeasurable (fun z : ℝ × ℝ ↦ z.2 - z.1)
        ((ProbabilityTheory.expMeasure rho⁻¹).prod (ProbabilityTheory.expMeasure tau⁻¹)) :=
      (measurable_snd.sub measurable_fst).aemeasurable
    rw [hmeas, integrable_map_measure hexp_meas hsub_meas]
    exact kmp_integrable_exp_sub_iff hrho htau
  exact ⟨fun htop hp ↦ EReal.coe_ne_top _
      ((bdMomentExt_eq_coe_of_integrable M l rho p (hint_iff.mpr hp)).symm.trans htop),
    fun hnot ↦ bdMomentExt_eq_top_of_not_integrable M l rho p (hnot ∘ hint_iff.mp)⟩

/-- Counterexample showing KMP `bdMomentExt` is finite at `p = 0, -1/2` outside `(0, 1)`. -/
theorem kmp_bdMomentExt_discrepancy_counterexample {d : ℕ} (M : DiffusiveMedium d)
    (hmeas : M.bdJumpMeasure (-1) 1 =
      ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)).map
        (fun z : ℝ × ℝ ↦ z.2 - z.1)) :
    (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∧ (-1 / 2 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∧
    bdMomentExt M (-1) 1 0 ≠ ⊤ ∧ bdMomentExt M (-1) 1 (-1 / 2) ≠ ⊤ := by
  have hmeas' : M.bdJumpMeasure (-1) 1 =
      ((ProbabilityTheory.expMeasure (1 : ℝ)⁻¹).prod (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)).map
        (fun z : ℝ × ℝ ↦ z.2 - z.1) := by simpa using hmeas
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;>
    · rw [ne_eq, kmp_bdMomentExt_eq_top_iff M zero_lt_one zero_lt_one hmeas']; norm_num

end BoundaryMomentAndExamples

/-! ### 4. Equilibrium Free Energy, Pressure, and Relative Free Energy -/

section FreeEnergyAndPressure

/-- Equilibrium free energy `f(ρ) = sup_{θ ∈ Λ} {θ ρ - p(θ)}`. -/
def legendreFreeEnergy (ν₀ : Measure ℝ) (Λ : Set ℝ) (rho : ℝ) : ℝ :=
  sSup ((fun θ ↦ θ * rho - pressureFun ν₀ θ) '' Λ)
theorem legendreFreeEnergy_def (ν₀ : Measure ℝ) (Λ : Set ℝ) (rho : ℝ) :
    legendreFreeEnergy ν₀ Λ rho = sSup ((fun θ ↦ θ * rho - pressureFun ν₀ θ) '' Λ) := by rfl

/-- Relative equilibrium free energy `f_λ(ρ) = sup_{λ + θ ∈ Λ} {θ ρ - log E_{m_λ}[e^{θ x}]}`. -/
def relFreeEnergy (ν₀ : Measure ℝ) (Λ : Set ℝ) (l rho : ℝ) : ℝ :=
  sSup ((fun θ ↦ θ * rho - Real.log (ProbabilityTheory.mgf id (expFamilyMeasure ν₀ l) θ)) ''
    {θ : ℝ | l + θ ∈ Λ})
theorem relFreeEnergy_def (ν₀ : Measure ℝ) (Λ : Set ℝ) (l rho : ℝ) :
    relFreeEnergy ν₀ Λ l rho =
      sSup ((fun θ ↦ θ * rho - Real.log (ProbabilityTheory.mgf id (expFamilyMeasure ν₀ l) θ)) ''
        {θ : ℝ | l + θ ∈ Λ}) := by rfl

/-- Convexity of `pressureFun` on any convex subset of `interior (integrableExpSet id ν₀)`. -/
theorem convexOn_pressureFun {ν₀ : Measure ℝ} {Λ : Set ℝ} (hΛ_conv : Convex ℝ Λ)
    (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀)) :
    ConvexOn ℝ Λ (pressureFun ν₀) := by
  have hd2 : ∀ θ ∈ Λ, HasDerivAt (deriv (pressureFun ν₀))
      (ProbabilityTheory.variance id (expFamilyMeasure ν₀ θ)) θ := fun θ hθ ↦ by
    refine (hasDerivAt_meanDensity (hΛ_sub hθ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds (hΛ_sub hθ)] with t ht
    exact (meanDensity_eq_deriv_pressure ht).symm
  refine convexOn_of_deriv2_nonneg' hΛ_conv
    (fun θ hθ ↦ (hasDerivAt_pressureFun (hΛ_sub hθ)).differentiableAt.differentiableWithinAt)
    (fun θ hθ ↦ (hd2 θ hθ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
  change 0 ≤ deriv (deriv (pressureFun ν₀)) θ
  rw [(hd2 θ hθ).deriv]; exact ProbabilityTheory.variance_nonneg id (expFamilyMeasure ν₀ θ)

/-- Fenchel–Young maximization `θ ρ - p(θ) ≤ θ₀ ρ - p(θ₀)` when `meanDensity ν₀ θ₀ = ρ`. -/
theorem legendre_le_at_meanDensity {ν₀ : Measure ℝ} {Λ : Set ℝ} {θ₀ rho θ : ℝ}
    (hΛ_conv : Convex ℝ Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hθ₀ : θ₀ ∈ Λ) (hθ : θ ∈ Λ) (hmean : meanDensity ν₀ θ₀ = rho) :
    θ * rho - pressureFun ν₀ θ ≤ θ₀ * rho - pressureFun ν₀ θ₀ := by
  have hconv := convexOn_pressureFun hΛ_conv hΛ_sub
  have hdiff := (hasDerivAt_pressureFun (hΛ_sub hθ₀)).differentiableAt
  have hderiv : deriv (pressureFun ν₀) θ₀ = rho := by
    rw [← meanDensity_eq_deriv_pressure (hΛ_sub hθ₀), hmean]
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · have hsl := hconv.slope_le_deriv hθ hθ₀ hlt hdiff
    rw [hderiv, slope_def_field] at hsl; linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hsl]
  · exact le_rfl
  · have hsl := hconv.deriv_le_slope hθ₀ hθ hgt hdiff
    rw [hderiv, slope_def_field] at hsl; linarith [(le_div_iff₀ (sub_pos.mpr hgt)).mp hsl]

/-- Explicit Legendre free energy `f(ρ) = Ξ(ρ) ρ - p(Ξ(ρ))` when `R(Ξ(ρ)) = ρ`. -/
theorem legendreFreeEnergy_eq {ν₀ : Measure ℝ} {Λ : Set ℝ} {Ξ : ℝ → ℝ} {rho : ℝ}
    (hΛ_conv : Convex ℝ Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hΞ_mem : Ξ rho ∈ Λ) (hΞ_inv : meanDensity ν₀ (Ξ rho) = rho) :
    legendreFreeEnergy ν₀ Λ rho = Ξ rho * rho - pressureFun ν₀ (Ξ rho) := by
  rw [legendreFreeEnergy_def]
  have hub : ∀ x ∈ (fun θ ↦ θ * rho - pressureFun ν₀ θ) '' Λ,
      x ≤ Ξ rho * rho - pressureFun ν₀ (Ξ rho) := by
    rintro _ ⟨θ, hθ, rfl⟩; exact legendre_le_at_meanDensity hΛ_conv hΛ_sub hΞ_mem hθ hΞ_inv
  exact le_antisymm (csSup_le ⟨_, ⟨Ξ rho, hΞ_mem, rfl⟩⟩ hub)
    (le_csSup ⟨_, hub⟩ ⟨Ξ rho, hΞ_mem, rfl⟩)

/-- Derivative identity `f'(ρ) = Ξ(ρ)` for the Legendre free energy. -/
theorem hasDerivAt_legendreFreeEnergy {ν₀ : Measure ℝ} {Λ : Set ℝ} {Ξ : ℝ → ℝ} {rho : ℝ}
    (hΛ_conv : Convex ℝ Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hΞ_near : ∀ᶠ r in 𝓝 rho, Ξ r ∈ Λ ∧ meanDensity ν₀ (Ξ r) = r)
    (hΞ_diff : DifferentiableAt ℝ Ξ rho) :
    HasDerivAt (legendreFreeEnergy ν₀ Λ) (Ξ rho) rho := by
  have hmem0 := hΞ_near.self_of_nhds
  have hev : legendreFreeEnergy ν₀ Λ =ᶠ[𝓝 rho] fun r ↦ Ξ r * r - pressureFun ν₀ (Ξ r) := by
    filter_upwards [hΞ_near] with r hr; exact legendreFreeEnergy_eq hΛ_conv hΛ_sub hr.1 hr.2
  have hsub := (hΞ_diff.hasDerivAt.mul (hasDerivAt_id rho)).sub
    ((hasDerivAt_pressureFun (hΛ_sub hmem0.1)).comp rho hΞ_diff.hasDerivAt)
  dsimp only [id_eq] at hsub
  rw [hmem0.2, show deriv Ξ rho * rho + Ξ rho * 1 - rho * deriv Ξ rho = Ξ rho by ring] at hsub
  exact hsub.congr_of_eventuallyEq hev

/-- Explicit evaluation of `relFreeEnergy` and its relation to `legendreFreeEnergy`. -/
theorem relFreeEnergy_eq {ν₀ : Measure ℝ} [NeZero ν₀] {Λ : Set ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hΛ_conv : Convex ℝ Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hl : l ∈ Λ) (hΞ_mem : Ξ rho ∈ Λ) (hΞ_inv : meanDensity ν₀ (Ξ rho) = rho) :
    relFreeEnergy ν₀ Λ l rho =
      (Ξ rho - l) * rho - Real.log (partitionFun ν₀ (Ξ rho) / partitionFun ν₀ l) ∧
    relFreeEnergy ν₀ Λ l rho = legendreFreeEnergy ν₀ Λ rho - (l * rho - pressureFun ν₀ l) := by
  have hl_int : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀ := interior_subset (hΛ_sub hl)
  have hΞ_int : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀ :=
    interior_subset (hΛ_sub hΞ_mem)
  have hZl_pos : 0 < partitionFun ν₀ l := ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) hl_int
  have hZΞ_pos : 0 < partitionFun ν₀ (Ξ rho) := ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) hΞ_int
  have hterm : ∀ θ : ℝ, l + θ ∈ Λ →
      θ * rho - Real.log (ProbabilityTheory.mgf id (expFamilyMeasure ν₀ l) θ) =
        ((l + θ) * rho - pressureFun ν₀ (l + θ)) - (l * rho - pressureFun ν₀ l) := fun θ hθ ↦ by
    have hcgf : Real.log (ProbabilityTheory.mgf id (expFamilyMeasure ν₀ l) θ) =
        pressureFun ν₀ (l + θ) - pressureFun ν₀ l := by
      simpa [expFamilyMeasure_def, pressureFun_apply, ProbabilityTheory.cgf] using
        TauCeti.cgf_tilted_mul (X := id) (μ := ν₀) hl_int (interior_subset (hΛ_sub hθ))
    rw [hcgf]; ring
  have h0 : Ξ rho - l ∈ {θ : ℝ | l + θ ∈ Λ} := by simpa [add_sub_cancel] using hΞ_mem
  have hub : ∀ x ∈ (fun θ ↦ θ * rho -
      Real.log (ProbabilityTheory.mgf id (expFamilyMeasure ν₀ l) θ)) '' {θ : ℝ | l + θ ∈ Λ},
      x ≤ (Ξ rho * rho - pressureFun ν₀ (Ξ rho)) - (l * rho - pressureFun ν₀ l) := by
    rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [hterm θ hθ]
    linarith [legendre_le_at_meanDensity hΛ_conv hΛ_sub hΞ_mem hθ hΞ_inv]
  have hrel_eq : relFreeEnergy ν₀ Λ l rho =
      (Ξ rho * rho - pressureFun ν₀ (Ξ rho)) - (l * rho - pressureFun ν₀ l) := by
    rw [relFreeEnergy_def]
    exact le_antisymm (csSup_le ⟨_, ⟨Ξ rho - l, h0, rfl⟩⟩ hub)
      (le_csSup ⟨_, hub⟩ ⟨Ξ rho - l, h0, by
        dsimp only; rw [hterm (Ξ rho - l) h0, add_sub_cancel]⟩)
  have hlog : Real.log (partitionFun ν₀ (Ξ rho) / partitionFun ν₀ l) =
      pressureFun ν₀ (Ξ rho) - pressureFun ν₀ l := by
    rw [Real.log_div hZΞ_pos.ne' hZl_pos.ne', pressureFun_eq_log_partitionFun,
      pressureFun_eq_log_partitionFun]
  exact ⟨by rw [hrel_eq, hlog]; ring,
    by rw [hrel_eq, legendreFreeEnergy_eq hΛ_conv hΛ_sub hΞ_mem hΞ_inv]⟩

/-- Derivative identity `f'_λ(ρ) = Ξ(ρ) - λ` for the relative free energy. -/
theorem hasDerivAt_relFreeEnergy {ν₀ : Measure ℝ} [NeZero ν₀] {Λ : Set ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hΛ_conv : Convex ℝ Λ) (hΛ_sub : Λ ⊆ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hl : l ∈ Λ) (hΞ_near : ∀ᶠ r in 𝓝 rho, Ξ r ∈ Λ ∧ meanDensity ν₀ (Ξ r) = r)
    (hΞ_diff : DifferentiableAt ℝ Ξ rho) :
    HasDerivAt (relFreeEnergy ν₀ Λ l) (Ξ rho - l) rho := by
  have hev : relFreeEnergy ν₀ Λ l =ᶠ[𝓝 rho]
      fun r ↦ legendreFreeEnergy ν₀ Λ r - (l * r - pressureFun ν₀ l) := by
    filter_upwards [hΞ_near] with r hr; exact (relFreeEnergy_eq hΛ_conv hΛ_sub hl hr.1 hr.2).2
  have hd := (hasDerivAt_legendreFreeEnergy hΛ_conv hΛ_sub hΞ_near hΞ_diff).sub
    (((hasDerivAt_id rho).const_mul l).sub_const (pressureFun ν₀ l))
  rw [mul_one] at hd; exact hd.congr_of_eventuallyEq hev

/-- Counterexample showing the unshifted supremum over `θ ∈ (-∞, 0)` gives `0 ≠ 1 - log 2`. -/
theorem kmp_relFreeEnergy_domain_counterexample :
    legendreFreeEnergy (ProbabilityTheory.expMeasure 1) (Set.Iio 0) 2 = 0 ∧
    (0 : ℝ) ≠ 1 - Real.log 2 := by
  rw [legendreFreeEnergy_def]
  let g : ℝ → ℝ := fun θ ↦
    θ * 2 - Real.log (ProbabilityTheory.mgf id (ProbabilityTheory.expMeasure 1) θ)
  change sSup (g '' Set.Iio 0) = 0 ∧ (0 : ℝ) ≠ 1 - Real.log 2
  have hnonpos : ∀ θ ∈ Set.Iio (0 : ℝ), g θ ≤ 0 := fun θ hθ ↦ by
    rw [mem_Iio] at hθ; have hlt : θ < 1 := lt_trans hθ zero_lt_one; dsimp only [g]
    rw [TauCeti.Probability.mgf_id_expMeasure zero_lt_one hlt, one_div, Real.log_inv,
      sub_neg_eq_add]
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hlt)]
  have hsup : sSup (g '' Set.Iio 0) = 0 := by
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨-1, by norm_num, rfl⟩⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩; exact hnonpos θ hθ
    · by_contra hlt; push Not at hlt
      let s := sSup (g '' Set.Iio 0); let θ₀ : ℝ := max (s / 3) (-1 / 2)
      have hθ₀_neg : θ₀ < 0 := max_lt (by linarith) (by norm_num)
      have hmem : g θ₀ ≤ s := le_csSup ⟨0, by rintro _ ⟨θ, hθ, rfl⟩; exact hnonpos θ hθ⟩
        ⟨θ₀, hθ₀_neg, rfl⟩
      dsimp only [g] at hmem
      rw [TauCeti.Probability.mgf_id_expMeasure zero_lt_one (lt_trans hθ₀_neg zero_lt_one),
        one_div, Real.log_inv] at hmem
      have hlog_pos : 0 < Real.log (1 - θ₀) := Real.log_pos (by linarith)
      have hθ₀_ge : s / 3 ≤ θ₀ := le_max_left _ _
      linarith
  refine ⟨hsup, ?_⟩
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  linarith

end FreeEnergyAndPressure

/-! ### 5. Stationary Identity, `𝔄_λ` Bounds, and Reversible Identities -/

section StationaryAndReversibleIdentities

/-- Under stationarity `IsMicroInvariant m_λ r_λ` alone, `ℳ^{bd}_{λ, ρ}(Ξ(ρ) - λ) = 0`. -/
theorem microBdMoment_freeEnergyDeriv_sub_eq_zero {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hl : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀)
    (hΞ : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀)
    (hinv : IsMicroInvariant (expFamilyMeasure ν₀ l) (r l))
    (hdom : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ expTest (Ξ rho - l) y - expTest (Ξ rho - l) x)) :
    microBdMoment ν₀ r Ξ l rho (Ξ rho - l) = 0 := by
  rw [microBdMoment_def, show (fun x ↦ expTest (-(Ξ rho - l)) x *
        microGenerator (r l) (expTest (Ξ rho - l)) x) =
      fun x ↦ Real.exp ((l - Ξ rho) * x) * microGenerator (r l) (expTest (Ξ rho - l)) x by
    funext x; simp only [expTest_apply]; congr 2; ring,
    integral_expFamilyMeasure_change hl hΞ, isMicroStationary_iff.mp (hinv _ hdom), mul_zero]

/-- Microscopic Taylor-remainder dissipation functional `𝔄_λ(ρ, p)`. -/
def microActionTerm (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (kappa l rho p : ℝ) : ℝ :=
  kappa * ∫ x, ∫ y, (Real.exp (p * (y - x)) - 1 - p * (y - x))
    ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho))
theorem microActionTerm_def (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (kappa l rho p : ℝ) : microActionTerm ν₀ r Ξ kappa l rho p =
      kappa * ∫ x, ∫ y, (Real.exp (p * (y - x)) - 1 - p * (y - x))
        ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) := by rfl

/-- Nonnegativity `0 ≤ 𝔄_λ(ρ, p)` for nonnegative boundary coupling `κ ≥ 0`. -/
theorem microActionTerm_nonneg (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    {kappa : ℝ} (hκ : 0 ≤ kappa) (l rho p : ℝ) :
    0 ≤ microActionTerm ν₀ r Ξ kappa l rho p := by
  rw [microActionTerm_def]
  exact mul_nonneg hκ (integral_nonneg fun x ↦ integral_nonneg fun y ↦ by
    dsimp only [Pi.zero_apply]; linarith [Real.add_one_le_exp (p * (y - x))])

private lemma exp_mul_le_exp_add_exp_neg {δ q z : ℝ} (hq : |q| ≤ δ) :
    Real.exp (q * z) ≤ Real.exp (δ * z) + Real.exp ((-δ) * z) := by
  have h1 : Real.exp (q * z) ≤ Real.exp (δ * |z|) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((abs_mul q z).le.trans (mul_le_mul_of_nonneg_right hq (abs_nonneg z))))
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h1; linarith [Real.exp_pos ((-δ) * z)]
  · rw [abs_of_neg hz, mul_neg, ← neg_mul] at h1; linarith [Real.exp_pos (δ * z)]

private lemma exp_sub_one_sub_le_sq_mul {δ p z : ℝ} (hp : |p| ≤ δ) :
    Real.exp (p * z) - 1 - p * z ≤
      (1 / 2 : ℝ) * p ^ 2 * (z ^ 2 * (Real.exp (δ * z) + Real.exp ((-δ) * z))) := by
  set t := p * z
  have h1 : Real.exp t - 1 - t ≤ (1 / 2 : ℝ) * t ^ 2 * Real.exp |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 * Real.exp t - (Real.exp u - 1 - u)
      have hdg : ∀ u, HasDerivAt g (u * Real.exp t - (Real.exp u - 1)) u := fun u ↦ by
        have hraw := (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).mul_const (Real.exp t)).sub
          (((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u))
        rw [show (1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1)) * Real.exp t - (Real.exp u - 1) =
          u * Real.exp t - (Real.exp u - 1) by norm_num; ring] at hraw
        exact hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hmono : MonotoneOn g (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun u _ ↦ (hdg u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hdg u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
            rw [interior_Icc] at hu; rw [(hdg u).deriv]
            have hmv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
            rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmv
            linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2.le) hu.1.le]
      have h0 := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      simp only [g, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero, sub_self] at h0
      linarith
    · rw [abs_of_neg ht]; have hneg : 0 ≤ -t := by linarith
      let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 - (Real.exp (-u) - 1 + u)
      have hdg : ∀ u, HasDerivAt g (u + Real.exp (-u) - 1) u := fun u ↦ by
        have hraw := ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).sub
          ((((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).sub_const 1).add
            (hasDerivAt_id u))
        rw [show (1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1)) - (Real.exp (-u) * (-1) + 1) =
          u + Real.exp (-u) - 1 by norm_num; ring] at hraw
        exact hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hmono : MonotoneOn g (Set.Icc 0 (-t)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (-t))
          (fun u _ ↦ (hdg u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hdg u).differentiableAt.differentiableWithinAt) fun u _ ↦ by
            rw [(hdg u).deriv]; linarith [Real.add_one_le_exp (-u)]
      have hle0 := hmono (left_mem_Icc.mpr hneg) (right_mem_Icc.mpr hneg) hneg
      simp only [g, zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero, sub_self, add_zero,
        neg_neg, even_two.neg_pow] at hle0
      have hmul : (1 / 2 : ℝ) * t ^ 2 * 1 ≤ (1 / 2 : ℝ) * t ^ 2 * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp hneg) (by positivity)
      linarith
  have hexp : Real.exp |t| ≤ Real.exp (δ * z) + Real.exp ((-δ) * z) := by
    have hle1 : Real.exp |t| ≤ Real.exp (δ * |z|) :=
      Real.exp_le_exp.mpr ((abs_mul p z).le.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg z)))
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hle1; linarith [Real.exp_pos ((-δ) * z)]
    · rw [abs_of_neg hz, mul_neg, ← neg_mul] at hle1; linarith [Real.exp_pos (δ * z)]
  calc Real.exp t - 1 - t
    _ ≤ (1 / 2 : ℝ) * t ^ 2 * Real.exp |t| := h1
    _ ≤ (1 / 2 : ℝ) * t ^ 2 * (Real.exp (δ * z) + Real.exp ((-δ) * z)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 2 : ℝ) * p ^ 2 * (z ^ 2 * (Real.exp (δ * z) + Real.exp ((-δ) * z))) := by
        dsimp [t]; ring

/-- Local quadratic upper bound `𝔄_λ(ρ, p) ≤ C₀ p²` for `|p| ≤ δ`. -/
theorem microActionTerm_le_mul_sq (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    {kappa δ : ℝ} (hκ : 0 ≤ kappa) (l rho : ℝ)
    (h1 : ∀ x, Integrable (fun y ↦ (y - x) ^ 2 *
      (Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x)))) (r l x))
    (h2 : Integrable (fun x ↦ ∫ y, (y - x) ^ 2 *
      (Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x))) ∂(r l x))
      (expFamilyMeasure ν₀ (Ξ rho)))
    (h3 : ∀ p, |p| ≤ δ → ∀ x,
      Integrable (fun y ↦ Real.exp (p * (y - x)) - 1 - p * (y - x)) (r l x))
    (h4 : ∀ p, |p| ≤ δ → Integrable (fun x ↦ ∫ y, (Real.exp (p * (y - x)) - 1 - p * (y - x))
      ∂(r l x)) (expFamilyMeasure ν₀ (Ξ rho))) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ p, |p| ≤ δ → microActionTerm ν₀ r Ξ kappa l rho p ≤ C₀ * p ^ 2 := by
  let M : ℝ := ∫ x, ∫ y, (y - x) ^ 2 *
    (Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x))) ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho))
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  refine ⟨kappa * ((1 / 2 : ℝ) * M), by positivity, fun p hp ↦ ?_⟩; rw [microActionTerm_def]
  have hint_le : ∫ x, ∫ y, (Real.exp (p * (y - x)) - 1 - p * (y - x)) ∂(r l x)
      ∂(expFamilyMeasure ν₀ (Ξ rho)) ≤ (1 / 2 : ℝ) * p ^ 2 * M := by
    rw [← integral_const_mul]; refine integral_mono (h4 p hp) (h2.const_mul _) fun x ↦ ?_
    dsimp only; rw [← integral_const_mul]
    exact integral_mono (h3 p hp x) ((h1 x).const_mul _) fun _ ↦ exp_sub_one_sub_le_sq_mul hp
  linarith [mul_le_mul_of_nonneg_left hint_le hκ]

/-- Nearest-neighbor formula `𝔄_λ(ρ, p) = κ (C_λ(ρ)(e^p - 1 - p) + A_λ(ρ)(e^{-p} - 1 + p))`. -/
theorem microActionTerm_nearestNeighbor (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (rPlus rMinus : ℝ → ℝ → ℝ) (kappa l rho p : ℝ)
    (hPlus_nn : ∀ k, 0 ≤ rPlus l k) (hMinus_nn : ∀ k, 0 ≤ rMinus l k)
    (hr : ∀ k, r l k = ENNReal.ofReal (rPlus l k) • Measure.dirac (k + 1) +
      ENNReal.ofReal (rMinus l k) • Measure.dirac (k - 1))
    (hPlus_int : Integrable (rPlus l) (expFamilyMeasure ν₀ (Ξ rho)))
    (hMinus_int : Integrable (rMinus l) (expFamilyMeasure ν₀ (Ξ rho))) :
    microActionTerm ν₀ r Ξ kappa l rho p =
      kappa * (creationRate ν₀ Ξ rPlus l rho * (Real.exp p - 1 - p) +
        annihilationRate ν₀ Ξ rMinus l rho * (Real.exp (-p) - 1 + p)) := by
  rw [microActionTerm_def, creationRate_apply, annihilationRate_apply]; congr 1
  have hinner : ∀ k : ℝ, ∫ y, (Real.exp (p * (y - k)) - 1 - p * (y - k)) ∂(r l k) =
      rPlus l k * (Real.exp p - 1 - p) + rMinus l k * (Real.exp (-p) - 1 + p) := fun k ↦ by
    rw [hr k, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (hPlus_nn k), ENNReal.toReal_ofReal (hMinus_nn k),
      smul_eq_mul, smul_eq_mul]; ring_nf
  simp_rw [hinner]
  rw [integral_add (hPlus_int.mul_const _) (hMinus_int.mul_const _),
    integral_mul_const, integral_mul_const]

/-- Counterexample showing omission of the factor `κ` fails on `microActionTerm` for
`κ = 2, C = 1, A = 0, p = 1`. -/
theorem nearestNeighbor_taylor_missing_kappa_counterexample :
    let ν₀ : Measure ℝ := Measure.dirac 0
    let Ξ : ℝ → ℝ := id
    let rPlus : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let rMinus : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let r : ℝ → ℝ → Measure ℝ := fun l k ↦
      ENNReal.ofReal (rPlus l k) • Measure.dirac (k + 1) +
        ENNReal.ofReal (rMinus l k) • Measure.dirac (k - 1)
    let kappa : ℝ := 2
    (∀ k, 0 ≤ rPlus 0 k) ∧ (∀ k, 0 ≤ rMinus 0 k) ∧
    Integrable (rPlus 0) (expFamilyMeasure ν₀ (Ξ 0)) ∧
    Integrable (rMinus 0) (expFamilyMeasure ν₀ (Ξ 0)) ∧
    microActionTerm ν₀ r Ξ kappa 0 0 1 ≠
      creationRate ν₀ Ξ rPlus 0 0 * (Real.exp 1 - 1 - 1) +
        annihilationRate ν₀ Ξ rMinus 0 0 * (Real.exp (-1) - 1 + 1) := by
  intro ν₀ Ξ rPlus rMinus r kappa
  have htilted : expFamilyMeasure ν₀ (Ξ 0) = Measure.dirac 0 := by
    rw [expFamilyMeasure_def]
    refine Measure.ext fun s hs ↦ ?_
    rw [ProbabilityTheory.tilted_mul_apply_mgf' hs]
    simp [ν₀, Ξ, ProbabilityTheory.mgf]
  have hPlus_nn : ∀ k, 0 ≤ rPlus 0 k := fun _ ↦ zero_le_one
  have hMinus_nn : ∀ k, 0 ≤ rMinus 0 k := fun _ ↦ le_rfl
  have hPlus_int : Integrable (rPlus 0) (expFamilyMeasure ν₀ (Ξ 0)) := by
    rw [htilted]; exact integrable_const 1
  have hMinus_int : Integrable (rMinus 0) (expFamilyMeasure ν₀ (Ξ 0)) := by
    rw [htilted]; exact integrable_const 0
  have hC : creationRate ν₀ Ξ rPlus 0 0 = 1 := by
    rw [creationRate_apply, htilted]; simp [rPlus]
  have hA : annihilationRate ν₀ Ξ rMinus 0 0 = 0 := by
    rw [annihilationRate_apply, htilted]; simp [rMinus]
  refine ⟨hPlus_nn, hMinus_nn, hPlus_int, hMinus_int, ?_⟩
  rw [microActionTerm_nearestNeighbor ν₀ r Ξ rPlus rMinus kappa 0 0 1 hPlus_nn hMinus_nn
    (fun _ ↦ rfl) hPlus_int hMinus_int, hC, hA]
  dsimp only [kappa]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma sub_mul_exp_abs_le {δ q z : ℝ} (hδ : 0 < δ) (hq : |q| ≤ δ / 2) :
    ‖z * Real.exp (q * z)‖ ≤ (2 / δ) * (Real.exp (δ * z) + Real.exp ((-δ) * z)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |z| ≤ (2 / δ) * Real.exp ((δ / 2) * |z|) := by
    calc |z| = (2 / δ) * ((δ / 2) * |z|) := by field_simp [hδ.ne']
      _ ≤ (2 / δ) * Real.exp ((δ / 2) * |z|) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp ((δ / 2) * |z|)]) (by positivity)
  have h2 : Real.exp ((δ / 2) * |z|) * Real.exp (q * z) ≤
      Real.exp (δ * z) + Real.exp ((-δ) * z) := by
    rw [← Real.exp_add]
    have hqz : q * z ≤ (δ / 2) * |z| := (le_abs_self _).trans
      ((abs_mul q z).le.trans (mul_le_mul_of_nonneg_right hq (abs_nonneg z)))
    have hle : Real.exp ((δ / 2) * |z| + q * z) ≤ Real.exp (δ * |z|) :=
      Real.exp_le_exp.mpr (by linarith)
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hle ⊢; linarith [Real.exp_pos ((-δ) * z)]
    · rw [abs_of_neg hz] at hle ⊢
      rw [show δ * -z = (-δ) * z by ring] at hle; linarith [Real.exp_pos (δ * z)]
  calc |z| * Real.exp (q * z)
    _ ≤ (2 / δ) * Real.exp ((δ / 2) * |z|) * Real.exp (q * z) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 / δ) * (Real.exp ((δ / 2) * |z|) * Real.exp (q * z)) := by ring
    _ ≤ (2 / δ) * (Real.exp (δ * z) + Real.exp ((-δ) * z)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Derivative `(ℳ^{bd}_{λ, ρ})'(0) = ∫ ℒ_λ(id)(x) dm_{Ξ(ρ)}(x)` under exponential domination. -/
theorem hasDerivAt_microBdMoment_zero (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ)
    (l rho : ℝ) {δ : ℝ} (hδ : 0 < δ) (hr_fin : ∀ x, IsFiniteMeasure (r l x))
    (hdom_in : ∀ x,
      Integrable (fun y ↦ Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x))) (r l x))
    (hdom_out : Integrable (fun x ↦ ∫ y, (Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x)))
      ∂(r l x)) (expFamilyMeasure ν₀ (Ξ rho)))
    (hmeas : ∀ᶠ q in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ ∫ y, (Real.exp (q * (y - x)) - 1) ∂(r l x))
        (expFamilyMeasure ν₀ (Ξ rho)))
    (hmeas' : AEStronglyMeasurable (fun x ↦ microGenerator (r l) id x)
      (expFamilyMeasure ν₀ (Ξ rho))) :
    HasDerivAt (microBdMoment ν₀ r Ξ l rho)
      (∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho))) 0 := by
  rw [show microBdMoment ν₀ r Ξ l rho =
      fun q ↦ ∫ x, ∫ y, (Real.exp (q * (y - x)) - 1) ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) by
    funext q; exact microBdMoment_eq_double_integral ν₀ r Ξ l rho q]
  have hinner_diff : ∀ x, ∀ q ∈ ball (0 : ℝ) (δ / 2),
      HasDerivAt (fun s ↦ ∫ y, (Real.exp (s * (y - x)) - 1) ∂(r l x))
        (∫ y, (y - x) * Real.exp (q * (y - x)) ∂(r l x)) q := fun x q hq ↦ by
    have : IsFiniteMeasure (r l x) := hr_fin x
    rw [mem_ball, Real.dist_eq, sub_zero] at hq
    have hcont : ∀ s : ℝ, AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (s * (y - x)) - 1) (r l x) :=
      fun _ ↦ ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).sub
          continuous_const).measurable.aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ Real.exp (s * (y - x)) - 1)
      (F' := fun s y ↦ (y - x) * Real.exp (s * (y - x)))
      (ball_mem_nhds q (sub_pos.mpr hq)) (Eventually.of_forall hcont) ?_ ?_ ?_
      ((hdom_in x).const_mul (2 / δ)) ?_).2
    · refine ((hdom_in x).add (integrable_const (1 : ℝ))).mono (hcont q)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (by positivity), abs_le]
      have hexp := exp_mul_le_exp_add_exp_neg (z := y - x) (show |q| ≤ δ by linarith)
      exact ⟨by linarith [Real.exp_pos (q * (y - x))], by linarith⟩
    · exact ((continuous_id.sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
          |>.measurable.aestronglyMeasurable
    · refine Eventually.of_forall fun y s hs ↦ ?_; rw [mem_ball, Real.dist_eq] at hs
      exact sub_mul_exp_abs_le hδ (by linarith [abs_sub_abs_le_abs_sub s q])
    · refine Eventually.of_forall fun y s _ ↦ ?_
      have hmul : HasDerivAt (fun t ↦ t * (y - x)) (y - x) s := by
        simpa [one_mul] using (hasDerivAt_id s).mul_const (y - x)
      simpa [mul_comm] using hmul.exp.sub_const 1
  have hbound : ∀ᵐ x ∂(expFamilyMeasure ν₀ (Ξ rho)), ∀ q ∈ ball (0 : ℝ) (δ / 2),
      ‖∫ y, (y - x) * Real.exp (q * (y - x)) ∂(r l x)‖ ≤
        (2 / δ) * ∫ y, (Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x))) ∂(r l x) :=
    Eventually.of_forall fun x q hq ↦ by
      rw [mem_ball, Real.dist_eq, sub_zero] at hq
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hdom_in x).const_mul _) (Eventually.of_forall fun _ ↦ sub_mul_exp_abs_le hδ hq.le))
          |>.trans_eq (integral_const_mul _ _))
  simpa [microGenerator_def] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun q x ↦ ∫ y, (Real.exp (q * (y - x)) - 1) ∂(r l x))
    (F' := fun q x ↦ ∫ y, (y - x) * Real.exp (q * (y - x)) ∂(r l x))
    (ball_mem_nhds 0 (half_pos hδ)) hmeas (by simp) (by simpa [microGenerator_def] using hmeas')
    hbound (hdom_out.const_mul (2 / δ)) (Eventually.of_forall hinner_diff)).2

/-- Scaled boundary derivative `∂_p (κ ℳ^{bd}_{λ, ρ})(0) = κ ∫ ℒ_λ(id)(x) dm_{Ξ(ρ)}(x)`. -/
theorem hasDerivAt_kappa_mul_microBdMoment_zero (ν₀ : Measure ℝ) (r : ℝ → ℝ → Measure ℝ)
    (Ξ : ℝ → ℝ) (kappa l rho : ℝ) {δ : ℝ} (hδ : 0 < δ) (hr_fin : ∀ x, IsFiniteMeasure (r l x))
    (hdom_in : ∀ x,
      Integrable (fun y ↦ Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x))) (r l x))
    (hdom_out : Integrable (fun x ↦ ∫ y, (Real.exp (δ * (y - x)) + Real.exp ((-δ) * (y - x)))
      ∂(r l x)) (expFamilyMeasure ν₀ (Ξ rho)))
    (hmeas : ∀ᶠ q in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ ∫ y, (Real.exp (q * (y - x)) - 1) ∂(r l x))
        (expFamilyMeasure ν₀ (Ξ rho)))
    (hmeas' : AEStronglyMeasurable (fun x ↦ microGenerator (r l) id x)
      (expFamilyMeasure ν₀ (Ξ rho))) :
    HasDerivAt (fun p ↦ kappa * microBdMoment ν₀ r Ξ l rho p)
      (kappa * ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho))) 0 :=
  (hasDerivAt_microBdMoment_zero ν₀ r Ξ l rho hδ hr_fin hdom_in hdom_out hmeas hmeas').const_mul
    kappa

/-- Vanishing of `∫ ℒ_λ(id) dm_{Ξ(ρ)}` at equilibrium `Ξ(ρ) = λ` under reversibility. -/
theorem deriv_microBdMoment_zero_eq_zero_at_mean {ν₀ : Measure ℝ} {r : ℝ → ℝ → Measure ℝ}
    {Ξ : ℝ → ℝ} {l rho : ℝ} (hΞ : Ξ rho = l)
    (hrev : IsMicroReversible (expFamilyMeasure ν₀ l) (r l))
    (hdom : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l) (fun x y ↦ y - x)) :
    ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho)) = 0 := by
  rw [hΞ]; exact isMicroStationary_iff.mp (hrev.isMicroInvariant id hdom)

/-- Symmetrized reversible formula for `∫ ℒ_λ(id) dm_{Ξ(ρ)}`. -/
theorem deriv_microBdMoment_zero_eq_symm_integral {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hl : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀)
    (hΞ : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀)
    (hrev : IsMicroReversible (expFamilyMeasure ν₀ l) (r l))
    (hd1 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * x) * (y - x)))
    (hd2 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * y) * (x - y))) :
    ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho)) =
      -(1 / 2 : ℝ) * ∫ x, ∫ y, (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)
        ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) := by
  have hZl : partitionFun ν₀ l ≠ 0 := (ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) hl).ne'
  have hZΞ : partitionFun ν₀ (Ξ rho) ≠ 0 := (ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) hΞ).ne'
  have hchange1 := integral_expFamilyMeasure_change hΞ hl (microGenerator (r l) id)
  have hL : ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho)) =
      (partitionFun ν₀ l / partitionFun ν₀ (Ξ rho)) *
        ∫ x, Real.exp ((Ξ rho - l) * x) * microGenerator (r l) id x ∂(expFamilyMeasure ν₀ l) := by
    rw [hchange1, ← mul_assoc, div_mul_div_cancel₀ hZΞ, div_self hZl, one_mul]
  have hdir := hrev.integral_mul_microGenerator_eq_dirichlet
    (f := fun x ↦ Real.exp ((Ξ rho - l) * x)) (g := id) hd1 hd2
  simp only [id_eq] at hdir; rw [hL, hdir, mul_left_comm]; congr 1
  have hchange2 := integral_expFamilyMeasure_change hΞ hl
    (fun x ↦ ∫ y, (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x) ∂(r l x))
  have hfact : ∫ x, Real.exp ((Ξ rho - l) * x) *
        (∫ y, (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x) ∂(r l x))
          ∂(expFamilyMeasure ν₀ l) =
      ∫ x, ∫ y, (Real.exp ((Ξ rho - l) * y) - Real.exp ((Ξ rho - l) * x)) * (y - x)
        ∂(r l x) ∂(expFamilyMeasure ν₀ l) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    have hexp : Real.exp ((Ξ rho - l) * x) * Real.exp ((Ξ rho - l) * (y - x)) =
        Real.exp ((Ξ rho - l) * y) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp ((Ξ rho - l) * x) * ((Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x))
      _ = (Real.exp ((Ξ rho - l) * x) * Real.exp ((Ξ rho - l) * (y - x)) -
            Real.exp ((Ξ rho - l) * x)) * (y - x) := by ring
      _ = (Real.exp ((Ξ rho - l) * y) - Real.exp ((Ξ rho - l) * x)) * (y - x) := by rw [hexp]
  rw [← hfact, hchange2, ← mul_assoc, div_mul_div_cancel₀ hZΞ, div_self hZl, one_mul]

private lemma mul_exp_sub_one_mul_nonneg (a z : ℝ) :
    0 ≤ a * ((Real.exp (a * z) - 1) * z) := by
  rw [show a * ((Real.exp (a * z) - 1) * z) = (a * z) * (Real.exp (a * z) - 1) by ring]
  rcases le_or_gt 0 (a * z) with h | h
  · exact mul_nonneg h (sub_nonneg.mpr (Real.one_le_exp h))
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h.le))

private lemma mul_exp_sub_one_mul_pos {a z : ℝ} (ha : a ≠ 0) (hz : z ≠ 0) :
    0 < a * ((Real.exp (a * z) - 1) * z) := by
  rw [show a * ((Real.exp (a * z) - 1) * z) = (a * z) * (Real.exp (a * z) - 1) by ring]
  rcases lt_or_gt_of_ne (mul_ne_zero ha hz) with h | h
  · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (Real.exp_lt_one_iff.mpr h))
  · exact mul_pos h (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))

/-- Reversible sign inequality `(Ξ(ρ) - λ) ∫ ℒ_λ(id) dm_{Ξ(ρ)} ≤ 0`. -/
theorem sub_mul_deriv_microBdMoment_zero_nonpos {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hl : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀)
    (hΞ : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀)
    (hrev : IsMicroReversible (expFamilyMeasure ν₀ l) (r l))
    (hd1 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * x) * (y - x)))
    (hd2 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * y) * (x - y))) :
    (Ξ rho - l) * ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho)) ≤ 0 := by
  rw [deriv_microBdMoment_zero_eq_symm_integral hl hΞ hrev hd1 hd2]
  have hnn : 0 ≤ ∫ x, ∫ y, (Ξ rho - l) * ((Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x))
      ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_exp_sub_one_mul_nonneg _ _
  have hpull : (Ξ rho - l) * (-(1 / 2 : ℝ) *
        ∫ x, ∫ y, (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)
          ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho))) =
      -(1 / 2 : ℝ) * ∫ x, ∫ y, (Ξ rho - l) * ((Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x))
        ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) := by simp_rw [integral_const_mul]; ring
  rw [hpull]; linarith

/-- Strict dissipation `(Ξ(ρ) - λ) ∫ ℒ_λ(id) dm_{Ξ(ρ)} < 0` when `Ξ(ρ) ≠ λ` and jumps occur. -/
theorem sub_mul_deriv_microBdMoment_zero_neg_of_ne {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hl : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀)
    (hΞ : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀)
    (hrev : IsMicroReversible (expFamilyMeasure ν₀ l) (r l))
    (hd1 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * x) * (y - x)))
    (hd2 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * y) * (x - y)))
    (hint_in : ∀ᵐ x ∂(expFamilyMeasure ν₀ (Ξ rho)),
      Integrable (fun y ↦ (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)) (r l x))
    (hint_out : Integrable (fun x ↦ ∫ y, (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)
      ∂(r l x)) (expFamilyMeasure ν₀ (Ξ rho)))
    (hoff : ¬ (∀ᵐ x ∂(expFamilyMeasure ν₀ (Ξ rho)), ∀ᵐ y ∂(r l x), y = x))
    (hne : Ξ rho ≠ l) :
    (Ξ rho - l) * ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho)) < 0 := by
  refine lt_of_le_of_ne (sub_mul_deriv_microBdMoment_zero_nonpos hl hΞ hrev hd1 hd2) fun h0 ↦ ?_
  have ha : Ξ rho - l ≠ 0 := sub_ne_zero.mpr hne
  have hsym := deriv_microBdMoment_zero_eq_symm_integral hl hΞ hrev hd1 hd2; rw [hsym] at h0
  have hint0 : ∫ x, ∫ y, (Ξ rho - l) * ((Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x))
      ∂(r l x) ∂(expFamilyMeasure ν₀ (Ξ rho)) = 0 := by simp_rw [integral_const_mul]; linarith
  have houter_int : Integrable (fun x ↦ ∫ y, (Ξ rho - l) *
      ((Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)) ∂(r l x))
      (expFamilyMeasure ν₀ (Ξ rho)) := by
    simpa only [integral_const_mul] using hint_out.const_mul (Ξ rho - l)
  have hae_out := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ mul_exp_sub_one_mul_nonneg _ _) houter_int).mp hint0
  apply hoff; filter_upwards [hae_out, hint_in] with x hx0 hxint
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_exp_sub_one_mul_nonneg _ _)
    (hxint.const_mul _)).mp hx0] with y hy
  by_contra hyx
  simp only [Pi.zero_apply] at hy; linarith [mul_exp_sub_one_mul_pos ha (sub_ne_zero.mpr hyx)]

/-- Reversible equilibrium characterization `∫ ℒ_λ(id) dm_{Ξ(ρ)} = 0 ↔ Ξ(ρ) = λ`. -/
theorem deriv_microBdMoment_zero_eq_zero_iff {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {l rho : ℝ}
    (hl : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀)
    (hΞ : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀)
    (hrev : IsMicroReversible (expFamilyMeasure ν₀ l) (r l))
    (hd1 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * x) * (y - x)))
    (hd2 : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ Real.exp ((Ξ rho - l) * y) * (x - y)))
    (hint_in : ∀ᵐ x ∂(expFamilyMeasure ν₀ (Ξ rho)),
      Integrable (fun y ↦ (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)) (r l x))
    (hint_out : Integrable (fun x ↦ ∫ y, (Real.exp ((Ξ rho - l) * (y - x)) - 1) * (y - x)
      ∂(r l x)) (expFamilyMeasure ν₀ (Ξ rho)))
    (hoff : ¬ (∀ᵐ x ∂(expFamilyMeasure ν₀ (Ξ rho)), ∀ᵐ y ∂(r l x), y = x)) :
    ∫ x, microGenerator (r l) id x ∂(expFamilyMeasure ν₀ (Ξ rho)) = 0 ↔ Ξ rho = l := by
  refine ⟨fun hzero ↦ by_contra fun hne ↦ ?_, fun heq ↦ ?_⟩
  · have hneg :=
      sub_mul_deriv_microBdMoment_zero_neg_of_ne hl hΞ hrev hd1 hd2 hint_in hint_out hoff hne
    rw [hzero, mul_zero] at hneg; exact lt_irrefl 0 hneg
  · rw [deriv_microBdMoment_zero_eq_symm_integral hl hΞ hrev hd1 hd2, heq]; simp

/-- Exact `ρ`-derivative of `κ ℳ^{bd}_{λ, ρ}(p)` along the exponential family `m_{Ξ(ρ)}`. -/
theorem hasDerivAt_kappa_mul_microBdMoment_rho {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {kappa l rho p : ℝ}
    (hΞ_int : Ξ rho ∈ interior (ProbabilityTheory.integrableExpSet id ν₀))
    (hΞ_diff : DifferentiableAt ℝ Ξ rho)
    (hG_diff : HasDerivAt
      (fun θ ↦ ∫ x, Real.exp (θ * x) * (expTest (-p) x * microGenerator (r l) (expTest p) x) ∂ν₀)
      (∫ x, x * Real.exp (Ξ rho * x) *
        (expTest (-p) x * microGenerator (r l) (expTest p) x) ∂ν₀) (Ξ rho)) :
    HasDerivAt (fun r' ↦ kappa * microBdMoment ν₀ r Ξ l r' p)
      (kappa * deriv Ξ rho *
        ((∫ x, x * expTest (-p) x * microGenerator (r l) (expTest p) x
            ∂(expFamilyMeasure ν₀ (Ξ rho))) -
          meanDensity ν₀ (Ξ rho) *
            (∫ x, expTest (-p) x * microGenerator (r l) (expTest p) x
              ∂(expFamilyMeasure ν₀ (Ξ rho))))) rho := by
  let G : ℝ → ℝ := fun x ↦ expTest (-p) x * microGenerator (r l) (expTest p) x
  let N : ℝ → ℝ := fun θ ↦ ∫ x, Real.exp (θ * x) * G x ∂ν₀
  have hZ_pos := ProbabilityTheory.mgf_pos' (NeZero.ne ν₀) (interior_subset hΞ_int)
  have hmgf_d : HasDerivAt (ProbabilityTheory.mgf id ν₀)
      (∫ x, x * Real.exp (Ξ rho * x) ∂ν₀) (Ξ rho) := by
    simpa only [id_eq] using ProbabilityTheory.hasDerivAt_mgf hΞ_int
  have hquot := ((hG_diff.div hmgf_d hZ_pos.ne').comp rho hΞ_diff.hasDerivAt).const_mul kappa
  have hfun : (fun r' ↦ kappa * microBdMoment ν₀ r Ξ l r' p) =
      fun r' ↦ kappa * ((N / ProbabilityTheory.mgf id ν₀) ∘ Ξ) r' := by
    funext r'; dsimp only [Function.comp_apply, Pi.div_apply]; congr 1
    rw [microBdMoment_def, expFamilyMeasure_def, ProbabilityTheory.integral_tilted_mul_eq_mgf]
    simp only [N, G, smul_eq_mul, id_eq]; rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have h1 : ∫ x, x * expTest (-p) x * microGenerator (r l) (expTest p) x
      ∂(expFamilyMeasure ν₀ (Ξ rho)) =
      (∫ x, x * Real.exp (Ξ rho * x) * G x ∂ν₀) / ProbabilityTheory.mgf id ν₀ (Ξ rho) := by
    rw [expFamilyMeasure_def, ProbabilityTheory.integral_tilted_mul_eq_mgf, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [G, smul_eq_mul, id_eq]; ring)
  have h2 : ∫ x, expTest (-p) x * microGenerator (r l) (expTest p) x
      ∂(expFamilyMeasure ν₀ (Ξ rho)) = N (Ξ rho) / ProbabilityTheory.mgf id ν₀ (Ξ rho) := by
    rw [expFamilyMeasure_def, ProbabilityTheory.integral_tilted_mul_eq_mgf, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [G, smul_eq_mul, id_eq]; ring)
  have h3 : meanDensity ν₀ (Ξ rho) =
      (∫ x, x * Real.exp (Ξ rho * x) ∂ν₀) / ProbabilityTheory.mgf id ν₀ (Ξ rho) := by
    rw [meanDensity_eq_deriv_pressure hΞ_int, pressureFun_def, ProbabilityTheory.deriv_cgf hΞ_int]
    simp only [id_eq]
  rw [hfun, h1, h2, h3]
  set A := ∫ x, x * Real.exp (Ξ rho * x) * G x ∂ν₀; set B := N (Ξ rho)
  set C := ∫ x, x * Real.exp (Ξ rho * x) ∂ν₀; set Z := ProbabilityTheory.mgf id ν₀ (Ξ rho)
  rw [show kappa * deriv Ξ rho * (A / Z - C / Z * (B / Z)) =
    kappa * ((A * Z - B * C) / Z ^ 2 * deriv Ξ rho) by field_simp [hZ_pos.ne']]
  exact hquot

/-- Vanishing of `∂_ρ (κ ℳ^{bd}_{λ, ρ})(0)` at `p = 0`. -/
theorem hasDerivAt_kappa_mul_microBdMoment_rho_zero (ν₀ : Measure ℝ)
    (r : ℝ → ℝ → Measure ℝ) (Ξ : ℝ → ℝ) (kappa l rho : ℝ) :
    HasDerivAt (fun r' ↦ kappa * microBdMoment ν₀ r Ξ l r' 0) 0 rho := by
  simpa using hasDerivAt_const rho (0 : ℝ)

/-- Counterexample showing an extra `x` factor in the second inner product gives `-1/4 ≠ -3/4`,
while `hasDerivAt_kappa_mul_microBdMoment_rho` gives the true derivative `-3/4`. -/
theorem bernoulli_bdDerivRho_discrepancy_counterexample :
    let ν₀ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩
    let Ξ : ℝ → ℝ := fun r' ↦ Real.log (r' / (1 - r'))
    let p : ℝ := Real.log 2
    let r : ℝ → ℝ → Measure ℝ := fun _ x ↦ ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 - x)
    let G : ℝ → ℝ := fun x ↦ expTest (-p) x * microGenerator (r 0) (expTest p) x
    let trueDeriv : ℝ := (1 : ℝ) * deriv Ξ (1 / 2) *
      ((∫ x, x * G x ∂(expFamilyMeasure ν₀ (Ξ (1 / 2)))) -
        meanDensity ν₀ (Ξ (1 / 2)) * (∫ x, G x ∂(expFamilyMeasure ν₀ (Ξ (1 / 2)))))
    let paperFormula : ℝ := (1 : ℝ) * deriv Ξ (1 / 2) *
      ((∫ x, x * G x ∂(expFamilyMeasure ν₀ (Ξ (1 / 2)))) -
        meanDensity ν₀ (Ξ (1 / 2)) * (∫ x, x * G x ∂(expFamilyMeasure ν₀ (Ξ (1 / 2)))))
    HasDerivAt (fun r' ↦ (1 : ℝ) * microBdMoment ν₀ r Ξ 0 r' p) trueDeriv (1 / 2) ∧
    trueDeriv = -3 / 4 ∧ paperFormula = -1 / 4 ∧ trueDeriv ≠ paperFormula := by
  intro ν₀ Ξ p r G trueDeriv paperFormula
  have hΞ0 : Ξ (1 / 2) = 0 := by dsimp [Ξ]; norm_num
  have hΞ_mem : Ξ (1 / 2) ∈ interior (ProbabilityTheory.integrableExpSet id ν₀) := by
    have huniv : ProbabilityTheory.integrableExpSet id ν₀ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
    rw [huniv, interior_univ]
    trivial
  have hΞ_deriv : HasDerivAt Ξ 4 (1 / 2) := by
    have hsub : HasDerivAt (fun r' : ℝ ↦ 1 - r') (-1) (1 / 2) := by
      convert (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 / 2 : ℝ)) using 1
      norm_num
    have hq : HasDerivAt (fun r' : ℝ ↦ r' / (1 - r')) 4 (1 / 2) := by
      convert (hasDerivAt_id' (1 / 2 : ℝ)).fun_div hsub (by norm_num) using 1
      norm_num
    have hl := hq.log (by norm_num)
    convert hl using 1
    norm_num
  have hΞ_diff : DifferentiableAt ℝ Ξ (1 / 2) := hΞ_deriv.differentiableAt
  have hΞ_d : deriv Ξ (1 / 2) = 4 := hΞ_deriv.deriv
  have htilted : expFamilyMeasure ν₀ (Ξ (1 / 2)) = ν₀ := by
    rw [hΞ0, expFamilyMeasure_def]
    refine Measure.ext fun s hs ↦ ?_
    rw [ProbabilityTheory.tilted_mul_apply_mgf' hs]
    simp [ν₀, ProbabilityTheory.mgf]
  have hG_eq : (fun θ ↦ ∫ x, Real.exp (θ * x) * G x ∂ν₀) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.exp θ * G 1) + (1 / 2 : ℝ) * G 0 := by
    funext θ
    dsimp only [ν₀]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [mul_one, mul_zero, Real.exp_zero, one_mul]
    ring
  have hG_diff : HasDerivAt
      (fun θ ↦ ∫ x, Real.exp (θ * x) * (expTest (-p) x * microGenerator (r 0) (expTest p) x) ∂ν₀)
      (∫ x, x * Real.exp (Ξ (1 / 2) * x) *
        (expTest (-p) x * microGenerator (r 0) (expTest p) x) ∂ν₀) (Ξ (1 / 2)) := by
    change HasDerivAt (fun θ ↦ ∫ x, Real.exp (θ * x) * G x ∂ν₀)
      (∫ x, x * Real.exp (Ξ (1 / 2) * x) * G x ∂ν₀) (Ξ (1 / 2))
    rw [hG_eq, hΞ0]
    have hint_d : ∫ x, x * Real.exp ((0 : ℝ) * x) * G x ∂ν₀ = (1 / 2 : ℝ) * G 1 := by
      dsimp only [ν₀]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp
    rw [hint_d]
    have hd := (((Real.hasDerivAt_exp 0).mul_const (G 1)).const_mul (1 / 2 : ℝ)).add_const
      ((1 / 2 : ℝ) * G 0)
    simpa using hd
  have hTrue : HasDerivAt (fun r' ↦ (1 : ℝ) * microBdMoment ν₀ r Ξ 0 r' p) trueDeriv (1 / 2) := by
    convert hasDerivAt_kappa_mul_microBdMoment_rho hΞ_mem hΞ_diff hG_diff using 2
    dsimp only [trueDeriv, G]
    simp only [mul_assoc]
  have hp_exp : Real.exp p = 2 := Real.exp_log (by norm_num)
  have hnp_exp : Real.exp (-p) = 1 / 2 := by rw [Real.exp_neg, hp_exp]; norm_num
  have hG0 : G 0 = 1 / 2 := by
    dsimp only [G, r]; rw [microGenerator_apply, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
    simp only [expTest_apply, sub_zero, mul_zero, mul_one, Real.exp_zero, hp_exp]; norm_num
  have hG1 : G 1 = -1 / 4 := by
    dsimp only [G, r]; rw [microGenerator_apply, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
    simp only [expTest_apply, sub_self, mul_one, mul_zero, Real.exp_zero, hp_exp, hnp_exp]
    norm_num
  have hmean : meanDensity ν₀ (Ξ (1 / 2)) = 1 / 2 := by
    rw [meanDensity_apply, htilted]
    dsimp only [ν₀]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have hintG : ∫ x, G x ∂(expFamilyMeasure ν₀ (Ξ (1 / 2))) = 1 / 8 := by
    rw [htilted]; dsimp only [ν₀]; rw [ProbabilityTheory.integral_bernoulliMeasure]
    change (1 / 2 : ℝ) * G 1 + (1 - 1 / 2 : ℝ) * G 0 = 1 / 8; rw [hG1, hG0]; norm_num
  have hintxG : ∫ x, x * G x ∂(expFamilyMeasure ν₀ (Ξ (1 / 2))) = -1 / 8 := by
    rw [htilted]; dsimp only [ν₀]; rw [ProbabilityTheory.integral_bernoulliMeasure]
    change (1 / 2 : ℝ) * (1 * G 1) + (1 - 1 / 2 : ℝ) * (0 * G 0) = -1 / 8; rw [hG1, hG0]; norm_num
  refine ⟨hTrue, ?_, ?_, ?_⟩ <;>
    · dsimp only [trueDeriv, paperFormula]
      rw [hΞ_d, hmean, hintxG]
      (try rw [hintG])
      norm_num

/-- Reversible symmetry `ℳ^{bd}_{λ, ρ}(Ξ(ρ) - Ξ(q)) = ℳ^{bd}_{λ, ρ}(Ξ(q) - λ)`. -/
theorem microBdMoment_symm_eq {ν₀ : Measure ℝ} [NeZero ν₀]
    {r : ℝ → ℝ → Measure ℝ} {Ξ : ℝ → ℝ} {l rho q : ℝ}
    (hl : Integrable (fun x : ℝ ↦ Real.exp (l * x)) ν₀)
    (hΞ : Integrable (fun x : ℝ ↦ Real.exp (Ξ rho * x)) ν₀)
    (hrev : IsMicroReversible (expFamilyMeasure ν₀ l) (r l))
    (hfg : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ expTest (Ξ q - l) x * (expTest (Ξ rho - Ξ q) y - expTest (Ξ rho - Ξ q) x)))
    (hfg' : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ expTest (Ξ q - l) y * (expTest (Ξ rho - Ξ q) x - expTest (Ξ rho - Ξ q) y)))
    (hgf : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ expTest (Ξ rho - Ξ q) x * (expTest (Ξ q - l) y - expTest (Ξ q - l) x)))
    (hgf' : IsJumpIntegrable (expFamilyMeasure ν₀ l) (r l)
      (fun x y ↦ expTest (Ξ rho - Ξ q) y * (expTest (Ξ q - l) x - expTest (Ξ q - l) y))) :
    microBdMoment ν₀ r Ξ l rho (Ξ rho - Ξ q) = microBdMoment ν₀ r Ξ l rho (Ξ q - l) := by
  have hLHS : microBdMoment ν₀ r Ξ l rho (Ξ rho - Ξ q) =
      (partitionFun ν₀ l / partitionFun ν₀ (Ξ rho)) *
        ∫ x, expTest (Ξ q - l) x * microGenerator (r l) (expTest (Ξ rho - Ξ q)) x
          ∂(expFamilyMeasure ν₀ l) := by
    rw [microBdMoment_def, ← integral_expFamilyMeasure_change hl hΞ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; simp only [expTest_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hRHS : microBdMoment ν₀ r Ξ l rho (Ξ q - l) =
      (partitionFun ν₀ l / partitionFun ν₀ (Ξ rho)) *
        ∫ x, expTest (Ξ rho - Ξ q) x * microGenerator (r l) (expTest (Ξ q - l)) x
          ∂(expFamilyMeasure ν₀ l) := by
    rw [microBdMoment_def, ← integral_expFamilyMeasure_change hl hΞ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; simp only [expTest_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hLHS, hRHS, hrev.integral_mul_microGenerator_comm hfg hfg' hgf hgf']

end StationaryAndReversibleIdentities

end Papers.arxiv_2112_01091

end
