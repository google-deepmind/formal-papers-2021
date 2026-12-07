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

public import Papers.arxiv_2112_01091.ClausiusInequality
public import Papers.arxiv_2112_01091.MicroscopicBoundary
public import Papers.arxiv_2112_01091.QuasiPotentialFormula
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# KMP Model: Macroscopic Hamiltonians, Boundary Moment, and 1D Quasi-Potential

Formalization of the macroscopic KMP medium, boundary reversibility, `\eqref{3-05b}`, Remark
`\ref{rm-x2}`, and 1D quasi-potential PDEs `\eqref{3-13d}` and `\eqref{3-13db}` from Section 10
(`\label{sap3}`, *KMP model*, lines 2615–2694) and Remark `\ref{rm-x2}` (lines 861–868) of Angèle
Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak
contact with boundary reservoirs* (`arXiv:2112.01091v2`), proved under standard Lean axioms:

1. **Macroscopic KMP medium, `\eqref{10-01}`, `\eqref{3-00d}`, & `\eqref{3-05b}`** (`kmpMean`,
   `kmpChemPot`, `kmpFreeEnergy`, `kmpMedium`, `isDiffusiveMedium_kmpMedium`,
   `isEquilibriumBoundary_kmpMedium`, `hasQuadraticBoundaryTaylor_kmpMedium`,
   `hasScalarDiffusivity_kmpMedium`, `kmp_bulkHamiltonian_eq`, `kmpSiteBdGen`,
   `kmp_isMicroInvariant_site`, `kmp_site_reversible_eq`, `kmp_bdMoment_eq`,
   `kmp_bdMomentDerivP_zero`).
2. **Remark `\ref{rm-x2}`, 1D PDEs `\eqref{3-13d}` & `\eqref{3-13db}`, & `\eqref{3-14}`**
   (`kmp_not_hasBoundaryCoincidenceRelation`, `SolvesKMPAuxPDE`, `SolvesKMPAuxDualPDE`,
   `solvesKMPAuxPDE_iff_solvesKMPAuxDualPDE`, `kmp_solvesAuxQuasiPotentialPDE_of_solvesKMPAuxPDE`,
   `solvesAuxQuasiPotentialPDE_iff_solvesKMPAuxPDE`, `kmp_solvesHamiltonJacobi_of_solvesKMPAuxPDE`,
   `kmp_solvesKMPAuxPDE_const`).

## Formalization Notes

* Boundary moment domain (`main.tex` lines 1868–1872, 2643): the compiled text states
  `\ms M^{\rm bd}_{\lambda, \rho} : (0, \tau^{-1}) \to \bb R`, whereas `\eqref{3-05b}` converges
  and holds identically on the full open interval `(-ρ⁻¹, τ⁻¹)`, diverging to `+∞` outside it
  (`kmp_bdMoment_eq`, `kmpMedium_bdMomentExt_eq_top_iff`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Matrix Topology unitInterval

namespace Papers.arxiv_2112_01091

/-! ### 2. Macroscopic KMP Medium, Bulk Hamiltonian, and Boundary Moment -/

section MacroscopicKMP

variable {d : ℕ}

/-- Mean energy `τ(λ) = -λ⁻¹` of the KMP exponential marginal `expMeasure (-λ)` for `λ < 0`. -/
def kmpMean (l : ℝ) : ℝ := -l⁻¹
/-- Pointwise evaluation of `kmpMean`. -/
@[simp, grind =] theorem kmpMean_apply (l : ℝ) : kmpMean l = -l⁻¹ := by rfl
/-- Strict positivity of `kmpMean l` for `l < 0`. -/
theorem kmpMean_pos {l : ℝ} (hl : l < 0) : 0 < kmpMean l := by
  rw [kmpMean_apply, neg_pos, inv_lt_zero]; exact hl

/-- Inverse thermodynamic parameter `Ξ(ρ) = -ρ⁻¹` mapping density `ρ > 0` to `Λ = (-∞, 0)`. -/
def kmpChemPot (r : ℝ) : ℝ := -r⁻¹
/-- Pointwise evaluation of `kmpChemPot`. -/
@[simp, grind =] theorem kmpChemPot_apply (r : ℝ) : kmpChemPot r = -r⁻¹ := by rfl
/-- For `r > 0`, `kmpChemPot r < 0` and `kmpMean (kmpChemPot r) = r`. -/
theorem kmpMean_kmpChemPot {r : ℝ} (hr : 0 < r) :
    kmpChemPot r < 0 ∧ kmpMean (kmpChemPot r) = r :=
  ⟨by rw [kmpChemPot_apply, neg_lt_zero, inv_pos]; exact hr,
   by simp [kmpMean_apply, kmpChemPot_apply]⟩

/-- Equilibrium free energy `f(ρ) = -1 - log ρ` of the KMP model (`f'(ρ) = -ρ⁻¹`, `f''(ρ) = ρ⁻²`).
-/
def kmpFreeEnergy (r : ℝ) : ℝ := -1 - Real.log r
/-- Pointwise evaluation of `kmpFreeEnergy`. -/
@[simp, grind =] theorem kmpFreeEnergy_apply (r : ℝ) : kmpFreeEnergy r = -1 - Real.log r := by rfl

/-- Single-site KMP boundary jump kernel `r_λ(x, dy) = expMeasure (-λ)(dy)`. -/
def kmpSiteJumpMeasure (l : ℝ) : ℝ → Measure ℝ := fun _ ↦ ProbabilityTheory.expMeasure (-l)
/-- Definitional expansion of `kmpSiteJumpMeasure`. -/
theorem kmpSiteJumpMeasure_def (l : ℝ) :
    kmpSiteJumpMeasure l = fun _ ↦ ProbabilityTheory.expMeasure (-l) := by rfl

/-- Single-site KMP boundary generator `(ℒ_λ f)(x) = (-λ) ∫_0^∞ [f(y) - f(x)] e^{λ y} dy`. -/
def kmpSiteBdGen (l : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := microGenerator (kmpSiteJumpMeasure l) f x
/-- Definitional expansion of `kmpSiteBdGen`. -/
theorem kmpSiteBdGen_def (l : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kmpSiteBdGen l f x = microGenerator (kmpSiteJumpMeasure l) f x := by rfl

/-- Density-weighted `(0, ∞)` integral expression for `kmpSiteBdGen` when `l < 0`. -/
theorem kmpSiteBdGen_eq_integral_Ioi {l : ℝ} (hl : l < 0) (f : ℝ → ℝ) (x : ℝ) :
    kmpSiteBdGen l f x = (-l) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (l * y) * (f y - f x) := by
  rw [kmpSiteBdGen_def, microGenerator_apply, kmpSiteJumpMeasure_def,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (neg_pos.mpr hl), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [smul_eq_mul, ← neg_mul]; ring_nf

/-- Stationarity (`IsMicroInvariant`) of `expMeasure (-l)` for `kmpSiteJumpMeasure l` when
`l < 0`. -/
theorem kmp_isMicroInvariant_site {l : ℝ} (hl : l < 0) :
    IsMicroInvariant (ProbabilityTheory.expMeasure (-l)) (kmpSiteJumpMeasure l) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  rw [isMicroInvariant_iff]; intro g hg; rw [isMicroStationary_iff]
  rcases isJumpIntegrable_iff.mp hg with ⟨h1, _, _⟩
  obtain ⟨x₀, hx₀⟩ := h1.exists; rw [kmpSiteJumpMeasure_def] at hx₀
  have hg_int : Integrable g (ProbabilityTheory.expMeasure (-l)) :=
    (hx₀.add (integrable_const (g x₀))).congr (Eventually.of_forall fun y ↦ sub_add_cancel _ _)
  have hinner (x : ℝ) : microGenerator (kmpSiteJumpMeasure l) g x =
      (∫ y, g y ∂(ProbabilityTheory.expMeasure (-l))) - g x := by
    rw [microGenerator_apply, kmpSiteJumpMeasure_def, integral_sub hg_int (integrable_const (g x)),
      integral_const, probReal_univ, one_smul]
  simp_rw [hinner]
  rw [integral_sub (integrable_const _) hg_int, integral_const, probReal_univ, one_smul, sub_self]

/-- Symmetry of the bivariate expectation `∫∫ Φ(x, y) dm_l(y) dm_l(x) = ∫∫ Φ(y, x) dm_l(y) dm_l(x)`
for measurable jump-integrable `Φ` under `kmpSiteJumpMeasure l` (`l < 0`). -/
theorem kmp_site_reversible_eq {l : ℝ} (hl : l < 0) {Φ : ℝ → ℝ → ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ : IsJumpIntegrable (ProbabilityTheory.expMeasure (-l)) (kmpSiteJumpMeasure l) Φ) :
    ∫ x, ∫ y, Φ x y ∂(kmpSiteJumpMeasure l x) ∂(ProbabilityTheory.expMeasure (-l)) =
      ∫ x, ∫ y, Φ y x ∂(kmpSiteJumpMeasure l x) ∂(ProbabilityTheory.expMeasure (-l)) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  rcases isJumpIntegrable_iff.mp hΦ with ⟨h1, h2, _⟩; simp_rw [kmpSiteJumpMeasure_def] at h1 h2 ⊢
  exact integral_integral_swap ((integrable_prod_iff hΦ_meas.aestronglyMeasurable).mpr ⟨h1, h2⟩)

/-- Macroscopic `DiffusiveMedium d` representing the KMP model (`D(ρ) = 1`, `σ(ρ) = ρ²`,
`f(ρ) = -1 - log ρ`) on `Ω` with coupling `kappa`. -/
def kmpMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : DiffusiveMedium d where
  domain := Ω
  densityRange := Set.Ioi 0
  potentialRange := Set.Iio 0
  kappa := kappa
  diffusivity := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)
  mobility := fun r ↦ (r ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  freeEnergy := kmpFreeEnergy
  bdJumpMeasure := fun l r ↦
    ((ProbabilityTheory.expMeasure r⁻¹).prod (ProbabilityTheory.expMeasure (-l))).map
      (fun z : ℝ × ℝ ↦ z.2 - z.1)

/-- Domain projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_domain (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : (kmpMedium Ω kappa).domain = Ω := by rfl
/-- Density-range projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_densityRange (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : (kmpMedium Ω kappa).densityRange = Set.Ioi 0 := by rfl
/-- Potential-range projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_potentialRange (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    (kmpMedium Ω kappa).potentialRange = Set.Iio 0 := by rfl
/-- Coupling projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_kappa (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : (kmpMedium Ω kappa).kappa = kappa := by rfl
/-- Diffusivity projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_diffusivity (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (kmpMedium Ω kappa).diffusivity r = (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Mobility projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_mobility (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (kmpMedium Ω kappa).mobility r = (r ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Free-energy projection for `kmpMedium`. -/
@[simp, grind =] theorem kmpMedium_freeEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (kmpMedium Ω kappa).freeEnergy r = kmpFreeEnergy r := by rfl
/-- Boundary-jump-measure projection for `kmpMedium`. -/
theorem kmpMedium_bdJumpMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l r : ℝ) :
    (kmpMedium Ω kappa).bdJumpMeasure l r =
      ((ProbabilityTheory.expMeasure r⁻¹).prod (ProbabilityTheory.expMeasure (-l))).map
        (fun z : ℝ × ℝ ↦ z.2 - z.1) := by rfl

/-- First derivative of `kmpFreeEnergy` at `r > 0`: `f'(r) = -r⁻¹`. -/
@[simp, grind =] theorem kmpMedium_freeEnergyDeriv (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 < r) :
    freeEnergyDeriv (kmpMedium Ω kappa) r = -r⁻¹ := by
  rw [freeEnergyDeriv_def, show (kmpMedium Ω kappa).freeEnergy = fun s ↦ -1 - Real.log s from
    funext (kmpMedium_freeEnergy Ω kappa)]
  exact ((hasDerivAt_const r (-1 : ℝ)).sub (Real.hasDerivAt_log hr.ne')).congr_deriv
    (by ring) |>.deriv

/-- Second derivative of `kmpFreeEnergy` at `r > 0`: `f''(r) = r⁻²`. -/
@[simp, grind =] theorem kmpMedium_freeEnergySecondDeriv (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 < r) :
    freeEnergySecondDeriv (kmpMedium Ω kappa) r = (r ^ 2)⁻¹ := by
  rw [freeEnergySecondDeriv_def]
  have hev : deriv (kmpMedium Ω kappa).freeEnergy =ᶠ[𝓝 r] fun s : ℝ ↦ -s⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs; exact kmpMedium_freeEnergyDeriv Ω kappa hs
  exact ((hasDerivAt_inv hr.ne').neg.congr_deriv (by ring)).congr_of_eventuallyEq hev |>.deriv

private lemma matrix_posDef_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.smul (star_trivial c)) fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  exact mul_pos hc (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩)

/-- `kmpMedium Ω kappa` satisfies `IsDiffusiveMedium` whenever `Ω` is a nonempty bounded Lipschitz
domain and `kappa` is continuous and strictly positive. -/
theorem isDiffusiveMedium_kmpMedium {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_lip : IsBoundedLipschitzDomain Ω) (hΩ_ne : Ω.Nonempty)
    {kappa : EuclideanSpace ℝ (Fin d) → ℝ} (hκ_cont : Continuous kappa)
    (hκ_pos : ∀ x, 0 < kappa x) : IsDiffusiveMedium (kmpMedium Ω kappa) := by
  rw [isDiffusiveMedium_iff]
  refine ⟨hΩ_lip, hΩ_ne, isOpen_Ioi, ⟨1, zero_lt_one⟩, isOpen_Iio, ⟨-1, by norm_num⟩, hκ_cont,
    hκ_pos, fun r hr ↦ ?_, fun _ _ ↦ by simp only [kmpMedium_diffusivity]; exact contDiffOn_const,
    fun _ _ ↦ by
      simp only [kmpMedium_mobility, Matrix.smul_apply, smul_eq_mul]
      exact (contDiffOn_id.pow 2).mul contDiffOn_const,
    ?_, ?_, fun l hl r hr ↦ ?_⟩
  · rw [kmpMedium_densityRange, mem_Ioi] at hr
    exact ⟨by simpa [kmpMedium_diffusivity] using matrix_posDef_smul_one (d := d) zero_lt_one,
      by rw [kmpMedium_mobility]; exact matrix_posDef_smul_one (sq_pos_of_pos hr)⟩
  · rw [show (kmpMedium Ω kappa).freeEnergy = fun r ↦ -1 - Real.log r from
      funext (kmpMedium_freeEnergy Ω kappa)]
    exact contDiffOn_const.sub (Real.contDiffOn_log.mono fun _ hr ↦ ne_of_gt hr)
  · rw [hasEinsteinRelation_iff]; intro r hr; rw [kmpMedium_densityRange, mem_Ioi] at hr
    rw [kmpMedium_diffusivity, kmpMedium_mobility, kmpMedium_freeEnergySecondDeriv _ _ hr,
      smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hr).ne', one_smul]
  · rw [kmpMedium_potentialRange, mem_Iio] at hl; rw [kmpMedium_densityRange, mem_Ioi] at hr
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hr)
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
    rw [kmpMedium_bdJumpMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- `kmpMedium Ω kappa` has `HasScalarDiffusivity` with `D_sc = 1`, `σ_sc(r) = r²`, and
`dPrim(r) = r`. -/
theorem hasScalarDiffusivity_kmpMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasScalarDiffusivity (kmpMedium Ω kappa) (fun _ ↦ 1) (fun r ↦ r ^ 2) id :=
  hasScalarDiffusivity_iff.mpr
    ⟨fun _ _ ↦ by simp [kmpMedium_diffusivity], fun _ _ ↦ by simp [kmpMedium_mobility],
     fun r _ ↦ hasDerivAt_id r⟩

/-- **Bulk Hamiltonian `\eqref{3-00d}`** of the KMP model:
`ℋ^{bulk}_0(ρ, F) = -∫_Ω ⟪∇ρ, ∇F⟫ dx + ∫_Ω ρ² ‖∇F‖² dx`. -/
theorem kmp_bulkHamiltonian_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (h1 : IntegrableOn (fun x ↦ ⟪∇ rho x, ∇ F x⟫_ℝ) Ω)
    (h2 : IntegrableOn (fun x ↦ (rho x) ^ 2 * ‖∇ F x‖ ^ 2) Ω) :
    bulkHamiltonian (kmpMedium Ω kappa) 0 rho F =
      -(∫ x in Ω, ⟪∇ rho x, ∇ F x⟫_ℝ) + ∫ x in Ω, (rho x) ^ 2 * ‖∇ F x‖ ^ 2 := by
  rw [bulkHamiltonian_def, kmpMedium_domain]
  have hsub : EqOn
      (fun x ↦ -⟪Matrix.toEuclideanLin ((kmpMedium Ω kappa).diffusivity (rho x)) (∇ rho x),
          ∇ F x⟫_ℝ +
        ⟪Matrix.toEuclideanLin ((kmpMedium Ω kappa).mobility (rho x))
            ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x + ∇ F x), ∇ F x⟫_ℝ)
      (fun x ↦ -⟪∇ rho x, ∇ F x⟫_ℝ + (rho x) ^ 2 * ‖∇ F x‖ ^ 2) Ω := fun x _ ↦ by
    have hD : Matrix.toEuclideanLin ((kmpMedium Ω kappa).diffusivity (rho x)) (∇ rho x) =
        ∇ rho x := by ext i; simp [kmpMedium_diffusivity, Matrix.toEuclideanLin]
    have hS : Matrix.toEuclideanLin ((kmpMedium Ω kappa).mobility (rho x)) (∇ F x) =
        ((rho x) ^ 2) • ∇ F x := by ext i; simp [kmpMedium_mobility, Matrix.toEuclideanLin]
    dsimp only; rw [Pi.zero_apply, zero_add, hD, hS, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  rw [setIntegral_congr_fun hΩ hsub]
  simpa only [Pi.neg_apply, integral_neg] using integral_add h1.neg h2

/-- Exponential-moment integrability domain for `kmpMedium`: `p ↦ exp (p x)` is integrable under
`bdJumpMeasure l r` iff `p ∈ (-r⁻¹, -l) = (-ρ⁻¹, τ⁻¹)`. -/
theorem kmpMedium_integrable_exp_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {l r p : ℝ} (hl : l < 0) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.exp (p * x)) ((kmpMedium Ω kappa).bdJumpMeasure l r) ↔
      p ∈ Set.Ioo (-r⁻¹) (-l) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hr)
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have hexp_m : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (p * x))
      ((kmpMedium Ω kappa).bdJumpMeasure l r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  rw [kmpMedium_bdJumpMeasure_def, integrable_map_measure hexp_m
    (measurable_snd.sub measurable_fst).aemeasurable]
  have hiff := kmp_integrable_exp_sub_iff (p := p) hr (kmpMean_pos hl)
  rwa [kmpMean_apply, inv_neg, inv_inv] at hiff

/-- **Boundary moment formula `\eqref{3-05b}`** for `kmpMedium` on its full convergence domain
`p ∈ (-r⁻¹, τ⁻¹) = (-r⁻¹, -l)`. -/
theorem kmp_bdMoment_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {l r p : ℝ} (hl : l < 0) (hr : 0 < r)
    (hp : p ∈ Set.Ioo (-r⁻¹) (-l)) :
    bdMoment (kmpMedium Ω kappa) l r p =
      (kmpMean l / (r + kmpMean l)) * ((1 - kmpMean l * p)⁻¹ - 1) +
        (r / (r + kmpMean l)) * ((1 + r * p)⁻¹ - 1) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hr)
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have hmom := kmp_microBdMoment_eq hr (kmpMean_pos hl)
    (show p ∈ Set.Ioo (-r⁻¹) (kmpMean l)⁻¹ by rwa [kmpMean_apply, inv_neg, inv_inv])
  rw [kmpMean_apply, inv_neg, inv_inv] at hmom
  have hmap : AEMeasurable (fun z : ℝ × ℝ ↦ z.2 - z.1)
      ((ProbabilityTheory.expMeasure r⁻¹).prod (ProbabilityTheory.expMeasure (-l))) :=
    (measurable_snd.sub measurable_fst).aemeasurable
  have hexp_m : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (p * x))
      ((kmpMedium Ω kappa).bdJumpMeasure l r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  have hint_sub : Integrable (fun z : ℝ × ℝ ↦ Real.exp (p * (z.2 - z.1)) - 1)
      ((ProbabilityTheory.expMeasure r⁻¹).prod (ProbabilityTheory.expMeasure (-l))) := by
    have h1 := (kmpMedium_integrable_exp_iff Ω kappa hl hr).mpr hp
    rw [kmpMedium_bdJumpMeasure_def] at h1 hexp_m
    exact ((integrable_map_measure hexp_m hmap).mp h1).sub (integrable_const 1)
  have hf_m : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (p * x) - 1)
      ((kmpMedium Ω kappa).bdJumpMeasure l r) := hexp_m.sub aestronglyMeasurable_const
  rw [kmpMedium_bdJumpMeasure_def] at hf_m
  rw [bdMoment_def, kmpMedium_bdJumpMeasure_def, integral_map hmap hf_m, integral_prod _ hint_sub]
  exact hmom

/-- Extended-real KMP boundary moment diverges to `⊤` outside `(-r⁻¹, -l)`. -/
theorem kmpMedium_bdMomentExt_eq_top_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {l r p : ℝ} (hl : l < 0) (hr : 0 < r) :
    bdMomentExt (kmpMedium Ω kappa) l r p = ⊤ ↔ p ∉ Set.Ioo (-r⁻¹) (-l) := by
  have hmeas : (kmpMedium Ω kappa).bdJumpMeasure l r =
      ((ProbabilityTheory.expMeasure r⁻¹).prod (ProbabilityTheory.expMeasure (kmpMean l)⁻¹)).map
        (fun z : ℝ × ℝ ↦ z.2 - z.1) := by
    rw [kmpMedium_bdJumpMeasure_def, kmpMean_apply, inv_neg, inv_inv]
  have htop := kmp_bdMomentExt_eq_top_iff (kmpMedium Ω kappa) hr (kmpMean_pos hl) hmeas (p := p)
  rwa [kmpMean_apply, inv_neg, inv_inv] at htop

private lemma kmp_bdMoment_denoms_pos {l r p : ℝ} (hl : l < 0) (hr : 0 < r)
    (hp : p ∈ Set.Ioo (-r⁻¹) (-l)) : 0 < 1 - kmpMean l * p ∧ 0 < 1 + r * p := by
  have htau := kmpMean_pos hl
  have h1 := mul_lt_mul_of_pos_left
    (show p < (kmpMean l)⁻¹ by simpa [kmpMean_apply, inv_neg, inv_inv] using hp.2) htau
  rw [mul_inv_cancel₀ htau.ne'] at h1
  have h2 := mul_lt_mul_of_pos_left hp.1 hr; rw [mul_neg, mul_inv_cancel₀ hr.ne'] at h2
  exact ⟨by linarith, by linarith⟩

private lemma kmp_bdMoment_taylor_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {l r p : ℝ} (hl : l < 0) (hr : 0 < r)
    (hp : p ∈ Set.Ioo (-r⁻¹) (-l)) :
    bdMoment (kmpMedium Ω kappa) l r p - p * (kmpMean l - r) =
      p ^ 2 * ((kmpMean l) ^ 3 / (1 - kmpMean l * p) + r ^ 3 / (1 + r * p)) /
        (r + kmpMean l) := by
  obtain ⟨h1, h2⟩ := kmp_bdMoment_denoms_pos hl hr hp
  have hsum : r + kmpMean l ≠ 0 := (add_pos hr (kmpMean_pos hl)).ne'
  rw [kmp_bdMoment_eq Ω kappa hl hr hp, inv_eq_one_div, inv_eq_one_div]
  field_simp [h1.ne', h2.ne', hsum]; ring

/-- Closed-form derivative of `bdMoment (kmpMedium Ω kappa) l r` on `(-r⁻¹, -l)`. -/
theorem kmp_hasDerivAt_bdMoment (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {l r p : ℝ} (hl : l < 0) (hr : 0 < r)
    (hp : p ∈ Set.Ioo (-r⁻¹) (-l)) :
    HasDerivAt (bdMoment (kmpMedium Ω kappa) l r)
      ((kmpMean l) ^ 2 / (r + kmpMean l) / (1 - kmpMean l * p) ^ 2 -
        r ^ 2 / (r + kmpMean l) / (1 + r * p) ^ 2) p := by
  obtain ⟨h1, h2⟩ := kmp_bdMoment_denoms_pos hl hr hp; let tau := kmpMean l
  have hd_u : HasDerivAt (fun q ↦ 1 - tau * q) (-tau) p := by
    simpa [one_mul] using HasDerivAt.const_sub 1 ((hasDerivAt_id p).const_mul tau)
  have hd_v : HasDerivAt (fun q ↦ 1 + r * q) r p := by
    simpa [one_mul] using ((hasDerivAt_id p).const_mul r).const_add 1
  have hd_g : HasDerivAt
      (fun q ↦ (tau / (r + tau)) * ((1 - tau * q)⁻¹ - 1) + (r / (r + tau)) * ((1 + r * q)⁻¹ - 1))
      ((tau / (r + tau)) * (tau / (1 - tau * p) ^ 2) +
        (r / (r + tau)) * (-r / (1 + r * p) ^ 2)) p := by
    simpa [neg_neg] using (((hd_u.inv h1.ne').sub_const 1).const_mul (tau / (r + tau))).fun_add
      (((hd_v.inv h2.ne').sub_const 1).const_mul (r / (r + tau)))
  have hev : bdMoment (kmpMedium Ω kappa) l r =ᶠ[𝓝 p] fun q ↦
      (tau / (r + tau)) * ((1 - tau * q)⁻¹ - 1) + (r / (r + tau)) * ((1 + r * q)⁻¹ - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq; exact kmp_bdMoment_eq Ω kappa hl hr hq
  refine (hd_g.congr_of_eventuallyEq hev).congr_deriv ?_
  change _ = tau ^ 2 / (r + tau) / (1 - tau * p) ^ 2 - r ^ 2 / (r + tau) / (1 + r * p) ^ 2; ring

/-- Exact derivative `(ℳ^{bd}_{l, r})'(0) = τ(l) - r` at `p = 0`. -/
@[simp, grind =] theorem kmp_bdMomentDerivP_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {l r : ℝ} (hl : l < 0) (hr : 0 < r) :
    bdMomentDerivP (kmpMedium Ω kappa) l r 0 = kmpMean l - r := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r⁻¹) (-l) := ⟨neg_lt_zero.mpr (inv_pos.mpr hr), neg_pos.mpr hl⟩
  rw [bdMomentDerivP_def, (kmp_hasDerivAt_bdMoment Ω kappa hl hr h0).deriv]
  have hsum : r + kmpMean l ≠ 0 := (add_pos hr (kmpMean_pos hl)).ne'
  simp only [mul_zero, sub_zero, add_zero, one_pow, div_one]; field_simp [hsum]; ring

/-- Equilibrium boundary compatibility `\eqref{x13}` and `\eqref{3-06}` for `kmpMedium`. -/
theorem isEquilibriumBoundary_kmpMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : IsEquilibriumBoundary (kmpMedium Ω kappa) := by
  rw [isEquilibriumBoundary_iff]; intro l hl r hr
  rw [kmpMedium_potentialRange, mem_Iio] at hl; rw [kmpMedium_densityRange, mem_Ioi] at hr
  have htau := kmpMean_pos hl; have hf' := kmpMedium_freeEnergyDeriv Ω kappa hr
  have hdiff_lt : -r⁻¹ - l ∈ Set.Ioo (-r⁻¹) (-l) := ⟨by linarith, by linarith [inv_pos.mpr hr]⟩
  have hderiv := kmp_bdMomentDerivP_zero Ω kappa hl hr
  refine ⟨by rw [hf', kmpMedium_integrable_exp_iff Ω kappa hl hr]; exact hdiff_lt, ?_,
    ⟨-r⁻¹ / 2, -l / 2, by linarith [inv_pos.mpr hr], by linarith [neg_pos.mpr hl],
      (kmpMedium_integrable_exp_iff Ω kappa hl hr).mpr
        ⟨by linarith [inv_pos.mpr hr], by linarith [inv_pos.mpr hr, neg_pos.mpr hl]⟩,
      (kmpMedium_integrable_exp_iff Ω kappa hl hr).mpr
        ⟨by linarith [inv_pos.mpr hr, neg_pos.mpr hl], by linarith [neg_pos.mpr hl]⟩⟩, ?_, ?_⟩
  · rw [hf', kmp_bdMoment_eq Ω kappa hl hr hdiff_lt]
    obtain ⟨h1, h2⟩ := kmp_bdMoment_denoms_pos hl hr hdiff_lt
    have hsum : r + kmpMean l ≠ 0 := (add_pos hr htau).ne'
    have hl_eq : l = -(kmpMean l)⁻¹ := by simp [kmpMean_apply]
    set τ := kmpMean l; rw [hl_eq] at h1 h2 ⊢; simp only [inv_eq_one_div] at h1 h2 hsum ⊢
    field_simp [hr.ne', htau.ne', h1.ne', h2.ne', hsum]; ring
  · rw [hf', hderiv, kmpMean_apply]
    have heq : (-r⁻¹ - l) * (-l⁻¹ - r) = -(1 + r * l) ^ 2 / (r * (-l)) := by
      simp only [inv_eq_one_div]; field_simp [hr.ne', hl.ne]; ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_pos hr (neg_pos.mpr hl)).le
  · rw [hf', hderiv, kmpMean_apply]
    refine ⟨fun h ↦ by rw [← sub_eq_zero.mp h]; simp, fun h ↦ ?_⟩
    have hr' : r = -l⁻¹ := by rw [← inv_inv r, show r⁻¹ = -l by linarith, inv_neg]
    linarith

/-- `HasQuadraticBoundaryTaylor` (`\eqref{x2b}`) for `kmpMedium` when `Ω` is bounded Lipschitz
and `kappa` is continuous and nonnegative. -/
theorem hasQuadraticBoundaryTaylor_kmpMedium {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_lip : IsBoundedLipschitzDomain Ω) {kappa : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_cont : Continuous kappa) (hκ_nn : ∀ x, 0 ≤ kappa x) :
    HasQuadraticBoundaryTaylor (kmpMedium Ω kappa) := by
  rw [hasQuadraticBoundaryTaylor_iff]; refine ⟨fun y l r p hl hr hint ↦ ?_, ?_⟩
  · rw [kmpMedium_potentialRange, mem_Iio] at hl; rw [kmpMedium_densityRange, mem_Ioi] at hr
    have hp_m := (kmpMedium_integrable_exp_iff Ω kappa hl hr).mp hint
    obtain ⟨h1, h2⟩ := kmp_bdMoment_denoms_pos hl hr hp_m
    rw [bdTaylorFunctional_eq_sub, kmp_bdMomentDerivP_zero Ω kappa hl hr,
      kmp_bdMoment_taylor_eq Ω kappa hl hr hp_m, kmpMedium_kappa]
    have hκy := hκ_nn y; have hτ := kmpMean_pos hl; positivity
  · intro K_l hKl_sub hKl K_r hKr_sub hKr
    have hKc : IsCompact (frontier Ω) := isCompact_of_isClosed_isBounded isClosed_frontier
      ((isBoundedLipschitzDomain_iff.mp hΩ_lip).1.closure.subset frontier_subset_closure)
    obtain ⟨K0, hK0⟩ := hKc.exists_bound_of_continuousOn hκ_cont.continuousOn
    let Kmax := max K0 0
    have hKmax (y) (hy : y ∈ frontier Ω) : kappa y ≤ Kmax :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK0 y hy).trans (le_max_left _ _))
    by_cases hne : K_l.Nonempty ∧ K_r.Nonempty
    · obtain ⟨lmax, hlmax_m, hlmax⟩ := hKl.exists_isMaxOn hne.1 continuousOn_id
      obtain ⟨lmin, hlmin_m, hlmin⟩ := hKl.exists_isMinOn hne.1 continuousOn_id
      obtain ⟨rmax, hrmax_m, hrmax⟩ := hKr.exists_isMaxOn hne.2 continuousOn_id
      obtain ⟨rmin, hrmin_m, hrmin⟩ := hKr.exists_isMinOn hne.2 continuousOn_id
      have hlmax_neg : lmax < 0 := by simpa [kmpMedium_potentialRange] using hKl_sub hlmax_m
      have hlmin_neg : lmin < 0 := by simpa [kmpMedium_potentialRange] using hKl_sub hlmin_m
      have hrmax_pos : 0 < rmax := by simpa [kmpMedium_densityRange] using hKr_sub hrmax_m
      have hrmin_pos : 0 < rmin := by simpa [kmpMedium_densityRange] using hKr_sub hrmin_m
      let tau_max := kmpMean lmax; let tau_min := kmpMean lmin
      have htm_p : 0 < tau_max := kmpMean_pos hlmax_neg
      have htn_p : 0 < tau_min := kmpMean_pos hlmin_neg
      refine ⟨min (rmax⁻¹ / 2) (-lmax / 2),
        lt_min (half_pos (inv_pos.mpr hrmax_pos)) (half_pos (neg_pos.mpr hlmax_neg)),
        2 * Kmax * (tau_max ^ 3 + rmax ^ 3) / (rmin + tau_min), by positivity,
        fun y hy l hl r hr p hp ↦ ?_⟩
      have hl_neg : l < 0 := by simpa [kmpMedium_potentialRange] using hKl_sub hl
      have hr_pos : 0 < r := by simpa [kmpMedium_densityRange] using hKr_sub hr
      have hτ_pos := kmpMean_pos hl_neg
      have hr_inv_le : rmax⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hrmax_pos hr_pos).mpr (hrmax hr)
      have hneg_l_ge : -lmax ≤ -l := neg_le_neg (hlmax hl)
      have hp1 : |p| ≤ rmax⁻¹ / 2 := hp.trans (min_le_left _ _)
      have hp2 : |p| ≤ -lmax / 2 := hp.trans (min_le_right _ _)
      have hp_m : p ∈ Set.Ioo (-r⁻¹) (-l) :=
        ⟨by linarith [(abs_le.mp hp1).1, inv_pos.mpr hrmax_pos],
         by linarith [(abs_le.mp hp2).2, neg_pos.mpr hlmax_neg]⟩
      have htau_le : kmpMean l ≤ tau_max := by
        simpa [tau_max, kmpMean_apply, inv_neg] using
          (inv_le_inv₀ (neg_pos.mpr hl_neg) (neg_pos.mpr hlmax_neg)).mpr hneg_l_ge
      have htau_ge : tau_min ≤ kmpMean l := by
        simpa [tau_min, kmpMean_apply, inv_neg] using
          (inv_le_inv₀ (neg_pos.mpr hlmin_neg) (neg_pos.mpr hl_neg)).mpr (neg_le_neg (hlmin hl))
      have h1 : 1 / 2 ≤ 1 - kmpMean l * p := by
        have hle := (mul_le_mul_of_nonneg_left (le_abs_self p) hτ_pos.le).trans
          (mul_le_mul htau_le hp2 (abs_nonneg p) htm_p.le)
        have hpr : tau_max * (-lmax / 2) = 1 / 2 := by
          dsimp [tau_max]; rw [kmpMean_apply]; simp only [inv_eq_one_div]; field_simp [hlmax_neg.ne]
        linarith
      have h2 : 1 / 2 ≤ 1 + r * p := by
        have hle := mul_le_mul_of_nonneg_left (neg_abs_le p) hr_pos.le
        have hle2 : r * |p| ≤ rmax * (rmax⁻¹ / 2) :=
          mul_le_mul (hrmax hr) hp1 (abs_nonneg p) hrmax_pos.le
        have hpr : rmax * (rmax⁻¹ / 2) = 1 / 2 := by
          simp only [inv_eq_one_div]; field_simp [hrmax_pos.ne']
        linarith
      rw [bdTaylorFunctional_eq_sub, kmp_bdMomentDerivP_zero Ω kappa hl_neg hr_pos,
        kmp_bdMoment_taylor_eq Ω kappa hl_neg hr_pos hp_m, kmpMedium_kappa]
      have hdiv1 : (kmpMean l) ^ 3 / (1 - kmpMean l * p) ≤ 2 * tau_max ^ 3 := by
        rw [div_le_iff₀ (by linarith)]; have := pow_le_pow_left₀ hτ_pos.le htau_le 3
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * tau_max ^ 3 by positivity)]
      have hdiv2 : r ^ 3 / (1 + r * p) ≤ 2 * rmax ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        have : r ^ 3 ≤ rmax ^ 3 := pow_le_pow_left₀ hr_pos.le (hrmax hr) 3
        nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * rmax ^ 3 by positivity)]
      have hfrac : p ^ 2 * ((kmpMean l) ^ 3 / (1 - kmpMean l * p) + r ^ 3 / (1 + r * p)) /
          (r + kmpMean l) ≤ 2 * (tau_max ^ 3 + rmax ^ 3) / (rmin + tau_min) * p ^ 2 :=
        calc _ ≤ p ^ 2 * (2 * (tau_max ^ 3 + rmax ^ 3)) / (r + kmpMean l) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg p))
                (by positivity)
          _ ≤ p ^ 2 * (2 * (tau_max ^ 3 + rmax ^ 3)) / (rmin + tau_min) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (add_le_add (hrmin hr) htau_ge)
          _ = 2 * (tau_max ^ 3 + rmax ^ 3) / (rmin + tau_min) * p ^ 2 := by ring
      have h1p : 0 < 1 - kmpMean l * p := by linarith
      have h2p : 0 < 1 + r * p := by linarith
      exact (mul_le_mul (hKmax y (by simpa [kmpMedium_domain] using hy)) hfrac (by positivity)
        (le_max_right K0 0)).trans_eq (by ring)
    · exact ⟨1, zero_lt_one, 0, le_rfl, fun _ _ l hl r hr _ _ ↦ absurd ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ hne⟩

end MacroscopicKMP

/-! ### 3. Failure of Boundary Coincidence (Remark `\ref{rm-x2}`), 1D Auxiliary PDEs `\eqref{3-13d}`
& `\eqref{3-13db}`, and Quasi-Potential `\eqref{3-14}` -/

section KMPQuasiPotential

variable {d : ℕ}

/-- **Remark `\ref{rm-x2}` (lines 861–868, 2664–2666):** The KMP model does NOT satisfy the
boundary coincidence relation `\eqref{x18}` (`HasBoundaryCoincidenceRelation`), so the boundary
condition in `\eqref{3-13d}` differs strictly from the stationary Robin boundary condition
`\eqref{3-09}`. -/
theorem kmp_not_hasBoundaryCoincidenceRelation (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬HasBoundaryCoincidenceRelation (kmpMedium Ω kappa) (fun r ↦ r ^ 2) id := by
  intro hbc; rw [hasBoundaryCoincidenceRelation_iff] at hbc
  have h := hbc (-1) (by simp) 2 (by simp) 3 (by simp)
  have h1 := kmpMedium_freeEnergyDeriv Ω kappa (r := 2) (by norm_num)
  have h2 := kmpMedium_freeEnergyDeriv Ω kappa (r := 3) (by norm_num)
  have hmom := kmp_bdMoment_eq Ω kappa (l := -1) (r := 2) (p := -(2 : ℝ)⁻¹ - -(3 : ℝ)⁻¹)
    (by norm_num) (by norm_num) (by norm_num)
  have htau : kmpMean (-1) = 1 := by simp [kmpMean_apply]
  have hderiv : bdMomentDerivP (kmpMedium Ω kappa) (-1) 3 0 = 1 - 3 := by
    rw [kmp_bdMomentDerivP_zero Ω kappa (by norm_num) (by norm_num), htau]
  rw [h1, h2, hmom, hderiv, htau] at h; norm_num [id] at h

/-- 1D KMP auxiliary PDE `\eqref{3-13d}` on `Ω = (0, 1)`:
`Δ F + (ρ - F) ‖∇F‖² / F² = 0` in `Ω`, and `∇F · n = κ F² (τ - F) / (ρ F - τ ρ + τ F)` on `∂Ω`,
with positivity `F > 0, ρ > 0, λ < 0` and denominator positivity `ρ F - τ ρ + τ F > 0` on `∂Ω`. -/
def SolvesKMPAuxPDE (kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ) : Prop :=
  (∀ x ∈ MeasureTheory.euclideanInterval 0 1, 0 < F x ∧ 0 < rho x) ∧
  (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
    0 < F y ∧ 0 < rho y ∧ lam y < 0 ∧
      0 < rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y) ∧
  (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
    (Δ F) x + (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x) ^ 2 = 0) ∧
  (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
    ⟪∇ F y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ =
      kappa y * (F y) ^ 2 * (kmpMean (lam y) - F y) /
        (rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y))
/-- Characterization of `SolvesKMPAuxPDE`. -/
@[simp, grind =] theorem solvesKMPAuxPDE_iff {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ} :
    SolvesKMPAuxPDE kappa lam rho F ↔
      (∀ x ∈ MeasureTheory.euclideanInterval 0 1, 0 < F x ∧ 0 < rho x) ∧
      (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
        0 < F y ∧ 0 < rho y ∧ lam y < 0 ∧
          0 < rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y) ∧
      (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
        (Δ F) x + (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x) ^ 2 = 0) ∧
      (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
        ⟪∇ F y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ =
          kappa y * (F y) ^ 2 * (kmpMean (lam y) - F y) /
            (rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y)) := by rfl

/-- Dual 1D KMP auxiliary PDE `\eqref{3-13db}` in variables `G = -F⁻¹ < 0`, `γ = -ρ⁻¹ < 0`,
`lam < 0`: `Δ G - (γ⁻¹ + G⁻¹) ‖∇ G‖² = 0` in `(0, 1)`, and
`∇ G · n = κ γ (G - λ) / (G - λ - γ)` on `∂(0, 1)`. -/
def SolvesKMPAuxDualPDE (kappa lam gam G : EuclideanSpace ℝ (Fin 1) → ℝ) : Prop :=
  (∀ x ∈ MeasureTheory.euclideanInterval 0 1, G x < 0 ∧ gam x < 0) ∧
  (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
    G y < 0 ∧ gam y < 0 ∧ lam y < 0 ∧ 0 < G y - lam y - gam y) ∧
  (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
    (Δ G) x - ((gam x)⁻¹ + (G x)⁻¹) * ‖∇ G x‖ ^ 2 = 0) ∧
  (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
    ⟪∇ G y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ =
      kappa y * gam y * (G y - lam y) / (G y - lam y - gam y))
/-- Characterization of `SolvesKMPAuxDualPDE`. -/
@[simp, grind =] theorem solvesKMPAuxDualPDE_iff {kappa lam gam G : EuclideanSpace ℝ (Fin 1) → ℝ} :
    SolvesKMPAuxDualPDE kappa lam gam G ↔
      (∀ x ∈ MeasureTheory.euclideanInterval 0 1, G x < 0 ∧ gam x < 0) ∧
      (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
        G y < 0 ∧ gam y < 0 ∧ lam y < 0 ∧ 0 < G y - lam y - gam y) ∧
      (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
        (Δ G) x - ((gam x)⁻¹ + (G x)⁻¹) * ‖∇ G x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
        ⟪∇ G y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ =
          kappa y * gam y * (G y - lam y) / (G y - lam y - gam y)) := by rfl

private lemma kmp_neg_inv_grad_and_laplacian {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin 1) → ℝ} (hF_cd : ContDiffOn ℝ 2 F U) (hF_pos : ∀ z ∈ U, 0 < F z)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ U) :
    ∇ (fun z ↦ -(F z)⁻¹) x = ((F x) ^ 2)⁻¹ • ∇ F x ∧
    (Δ (fun z ↦ -(F z)⁻¹)) x = ((F x) ^ 2)⁻¹ * (Δ F) x - 2 * (F x)⁻¹ ^ 3 * ‖∇ F x‖ ^ 2 := by
  let X := EuclideanSpace ℝ (Fin 1)
  have hG_grad (z : X) (hz : z ∈ U) : ∇ (fun w ↦ -(F w)⁻¹) z = ((F z) ^ 2)⁻¹ • ∇ F z := by
    have hd := (hF_cd.differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)
    have hg : HasGradientAt (fun w ↦ -(F w)⁻¹) ((F z ^ 2)⁻¹ • ∇ F z) z := by
      rw [HasGradientAt, HasGradientAtFilter, map_smul]
      exact ((hasDerivAt_inv (hF_pos z hz).ne').neg.congr_deriv (by ring)).comp_hasFDerivAt z
        hd.hasGradientAt.hasFDerivAt
    exact hg.gradient
  have hFx_diff := (hF_cd.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hgradF_diff : DifferentiableAt ℝ (∇ F) x :=
    ((((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearMap.contDiff).comp_contDiffOn
      (hF_cd.fderiv_of_isOpen hU (by norm_num))).differentiableOn one_ne_zero x hx).differentiableAt
      (hU.mem_nhds hx)
  have hcoeff_fd : HasFDerivAt (fun z ↦ (F z ^ 2)⁻¹)
      ((-2 * (F x)⁻¹ ^ 3) • InnerProductSpace.toDual ℝ X (∇ F x)) x :=
    (((hasDerivAt_pow 2 (F x)).inv (pow_ne_zero 2 (hF_pos x hx).ne')).congr_deriv (by
      simp only [inv_eq_one_div]; field_simp [(hF_pos x hx).ne']; ring)).comp_hasFDerivAt x
      hFx_diff.hasGradientAt.hasFDerivAt
  refine ⟨hG_grad x hx, ?_⟩
  rw [laplacian_eq_divergence_gradient, divergence_def,
    (eventuallyEq_of_mem (hU.mem_nhds hx) hG_grad).fderiv_eq,
    TauCeti.trace_fderiv_smul hcoeff_fd.differentiableAt hgradF_diff, ← divergence_def,
    ← laplacian_eq_divergence_gradient, hcoeff_fd.fderiv, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]; ring

private lemma kmp_freeEnergyDeriv_grad_and_laplacian {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : IsOpen U) (kappa F : EuclideanSpace ℝ (Fin 1) → ℝ) (hF_pos : ∀ z ∈ U, 0 < F z)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ U) :
    ∇ (fun z ↦ freeEnergyDeriv (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (F z)) x =
      ∇ (fun z ↦ -(F z)⁻¹) x ∧
    (Δ (fun z ↦ freeEnergyDeriv (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (F z))) x =
      (Δ (fun z ↦ -(F z)⁻¹)) x := by
  let Ω := MeasureTheory.euclideanInterval 0 1; let M := kmpMedium Ω kappa
  have hgrad_U (z : EuclideanSpace ℝ (Fin 1)) (hz : z ∈ U) :
      ∇ (fun w ↦ freeEnergyDeriv M (F w)) z = ∇ (fun w ↦ -(F w)⁻¹) z := by
    have hev : (fun w ↦ freeEnergyDeriv M (F w)) =ᶠ[𝓝 z] fun w ↦ -(F w)⁻¹ :=
      eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦
        kmpMedium_freeEnergyDeriv Ω kappa (hF_pos w hw)
    simp only [gradient, hev.fderiv_eq]
  refine ⟨hgrad_U x hx, ?_⟩
  rw [laplacian_eq_divergence_gradient, laplacian_eq_divergence_gradient, divergence_def,
    divergence_def, (eventuallyEq_of_mem (hU.mem_nhds hx) hgrad_U).fderiv_eq]

/-- Exact equivalence between `\eqref{3-13d}` (`SolvesKMPAuxPDE`) and its dual formulation
`\eqref{3-13db}` (`SolvesKMPAuxDualPDE`) under `G = -F⁻¹` and `γ = -ρ⁻¹`. -/
theorem solvesKMPAuxPDE_iff_solvesKMPAuxDualPDE
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF_cd : ContDiffOn ℝ 2 F U) (hF_pos : ∀ z ∈ U, 0 < F z) :
    SolvesKMPAuxPDE kappa lam rho F ↔
      SolvesKMPAuxDualPDE kappa lam (fun z ↦ -(rho z)⁻¹) (fun z ↦ -(F z)⁻¹) := by
  let Ω := MeasureTheory.euclideanInterval 0 1
  simp only [solvesKMPAuxPDE_iff, solvesKMPAuxDualPDE_iff]
  have hden_eq (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      -a⁻¹ - c - -b⁻¹ = (b * a - kmpMean c * b + kmpMean c * a) / (b * a * kmpMean c) := by
    simp only [kmpMean_apply, inv_eq_one_div]; field_simp [ha, hb, hc]; ring
  have h1_iff : (∀ x ∈ Ω, 0 < F x ∧ 0 < rho x) ↔ (∀ x ∈ Ω, -(F x)⁻¹ < 0 ∧ -(rho x)⁻¹ < 0) :=
    forall₂_congr fun _ _ ↦ by simp [inv_pos]
  have h2_iff : (∀ y ∈ frontier Ω, 0 < F y ∧ 0 < rho y ∧ lam y < 0 ∧
        0 < rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y) ↔
      (∀ y ∈ frontier Ω, -(F y)⁻¹ < 0 ∧ -(rho y)⁻¹ < 0 ∧ lam y < 0 ∧
        0 < -(F y)⁻¹ - lam y - -(rho y)⁻¹) := forall₂_congr fun y _ ↦
    ⟨fun ⟨hF, hr, hl, hd⟩ ↦ ⟨by simp [inv_pos, hF], by simp [inv_pos, hr], hl, by
      rw [hden_eq _ _ _ hF.ne' hr.ne' hl.ne]
      exact div_pos hd (mul_pos (mul_pos hr hF) (kmpMean_pos hl))⟩,
     fun ⟨hF, hr, hl, hd⟩ ↦ by
      have hF' : 0 < F y := by simpa [inv_pos] using hF
      have hr' : 0 < rho y := by simpa [inv_pos] using hr
      have hpos := mul_pos hd (mul_pos (mul_pos hr' hF') (kmpMean_pos hl))
      rw [hden_eq _ _ _ hF'.ne' hr'.ne' hl.ne, div_mul_cancel₀ _
        (mul_pos (mul_pos hr' hF') (kmpMean_pos hl)).ne'] at hpos
      exact ⟨hF', hr', hl, hpos⟩⟩
  have hbulk_eq (x) (hx : x ∈ Ω) (hFx : 0 < F x) (hrx : 0 < rho x) :
      (Δ (fun z ↦ -(F z)⁻¹)) x -
          ((-(rho x)⁻¹)⁻¹ + (-(F x)⁻¹)⁻¹) * ‖∇ (fun z ↦ -(F z)⁻¹) x‖ ^ 2 =
        ((F x) ^ 2)⁻¹ * ((Δ F) x + (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x) ^ 2) := by
    obtain ⟨hgrad, hlap⟩ :=
      kmp_neg_inv_grad_and_laplacian hU hF_cd hF_pos (hΩU (subset_closure hx))
    have hnx : ‖∇ (fun z ↦ -(F z)⁻¹) x‖ ^ 2 = (F x)⁻¹ ^ 4 * ‖∇ F x‖ ^ 2 := by
      rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
        mul_pow]; ring
    rw [hlap, hnx]; simp only [inv_eq_one_div]; field_simp [hFx.ne', hrx.ne']; ring
  have hbc_eq (y) (hFy : 0 < F y) (hry : 0 < rho y) (hlmy : lam y < 0)
      (hden : 0 < rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y) :
      ((F y) ^ 2)⁻¹ * (kappa y * (F y) ^ 2 * (kmpMean (lam y) - F y) /
          (rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y)) =
        kappa y * -(rho y)⁻¹ * (-(F y)⁻¹ - lam y) / (-(F y)⁻¹ - lam y - -(rho y)⁻¹) := by
    have htau : kmpMean (lam y) ≠ 0 := (kmpMean_pos hlmy).ne'
    have hlam_eq : lam y = -(kmpMean (lam y))⁻¹ := by simp [kmpMean_apply]
    rw [hden_eq (F y) (rho y) (lam y) hFy.ne' hry.ne' hlmy.ne]; set τ := kmpMean (lam y)
    rw [hlam_eq]; simp only [inv_eq_one_div]; field_simp [hFy.ne', hry.ne', htau, hden.ne']; ring
  refine ⟨fun ⟨h1, h2, hbulk, hbc⟩ ↦ ⟨h1_iff.mp h1, h2_iff.mp h2,
      fun x hx ↦ by rw [hbulk_eq x hx (h1 x hx).1 (h1 x hx).2, hbulk x hx, mul_zero],
      fun y hy ↦ by
        obtain ⟨hFy, hry, hlmy, hden⟩ := h2 y hy
        rw [(kmp_neg_inv_grad_and_laplacian hU hF_cd hF_pos (hΩU (frontier_subset_closure hy))).1,
          real_inner_smul_left, hbc y hy]; exact hbc_eq y hFy hry hlmy hden⟩,
    fun ⟨h1, h2, hbulk, hbc⟩ ↦ ?_⟩
  have h1' := h1_iff.mpr h1; have h2' := h2_iff.mpr h2
  refine ⟨h1', h2', fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hb := hbulk x hx; rw [hbulk_eq x hx (h1' x hx).1 (h1' x hx).2, mul_eq_zero] at hb
    exact hb.resolve_left (inv_ne_zero (pow_ne_zero 2 (h1' x hx).1.ne'))
  · obtain ⟨hFy, hry, hlmy, hden⟩ := h2' y hy; have hby := hbc y hy
    rw [(kmp_neg_inv_grad_and_laplacian hU hF_cd hF_pos (hΩU (frontier_subset_closure hy))).1,
      real_inner_smul_left] at hby
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hFy.ne'))
      (hby.trans (hbc_eq y hFy hry hlmy hden).symm)

private lemma kmp_auxBulk_lhs_eq {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (kappa rho F : EuclideanSpace ℝ (Fin 1) → ℝ) (hF_cd : ContDiffOn ℝ 2 F U)
    (hF_pos : ∀ z ∈ U, 0 < F z) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ U) :
    (id (rho x) - id (F x)) * (Δ (fun z ↦ freeEnergyDeriv
        (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (F z))) x +
      ((rho x) ^ 2 - (F x) ^ 2) * ‖∇ (fun z ↦ freeEnergyDeriv
        (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (F z)) x‖ ^ 2 =
      ((rho x - F x) / (F x) ^ 2) * ((Δ F) x + (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x) ^ 2) := by
  obtain ⟨hg_eq, hl_eq⟩ := kmp_freeEnergyDeriv_grad_and_laplacian hU kappa F hF_pos hx
  obtain ⟨hgrad, hlap⟩ := kmp_neg_inv_grad_and_laplacian hU hF_cd hF_pos hx
  have hnx : ‖((F x) ^ 2)⁻¹ • ∇ F x‖ ^ 2 = ((F x) ^ 2)⁻¹ ^ 2 * ‖∇ F x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow]
  rw [hg_eq, hl_eq, hgrad, hlap, hnx]
  dsimp only [id]; simp only [inv_eq_one_div]; field_simp [(hF_pos x hx).ne']; ring

private lemma kmp_auxBoundary_diff_eq {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ) (hF_cd : ContDiffOn ℝ 2 F U)
    (hF_pos : ∀ z ∈ U, 0 < F z) {y : EuclideanSpace ℝ (Fin 1)} (hyU : y ∈ U) (hry : 0 < rho y)
    (hlmy : lam y < 0)
    (hden : 0 < rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y) :
    (id (rho y) - id (F y)) * ⟪∇ (fun z ↦ freeEnergyDeriv
          (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (F z)) y,
        outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ -
      kappa y * bdMoment (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (lam y) (rho y)
        (freeEnergyDeriv (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (rho y) -
          freeEnergyDeriv (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa) (F y)) =
      ((rho y - F y) / (F y) ^ 2) *
        (⟪∇ F y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ -
          kappa y * (F y) ^ 2 * (kmpMean (lam y) - F y) /
            (rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y)) := by
  let Ω := MeasureTheory.euclideanInterval 0 1
  have hFy : 0 < F y := hF_pos y hyU; have htau := kmpMean_pos hlmy
  have hp_mem : -(rho y)⁻¹ - -(F y)⁻¹ ∈ Set.Ioo (-(rho y)⁻¹) (-lam y) := by
    have hdiff : -lam y - (-(rho y)⁻¹ - -(F y)⁻¹) =
        (rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y) /
          (rho y * F y * kmpMean (lam y)) := by
      simp only [kmpMean_apply, inv_eq_one_div]; field_simp [hry.ne', hFy.ne', hlmy.ne]; ring
    have hpos : 0 < -lam y - (-(rho y)⁻¹ - -(F y)⁻¹) :=
      hdiff ▸ div_pos hden (mul_pos (mul_pos hry hFy) htau)
    exact ⟨by linarith [inv_pos.mpr hFy], by linarith⟩
  rw [(kmp_freeEnergyDeriv_grad_and_laplacian hU kappa F hF_pos hyU).1,
    (kmp_neg_inv_grad_and_laplacian hU hF_cd hF_pos hyU).1, real_inner_smul_left,
    kmpMedium_freeEnergyDeriv Ω kappa hry, kmpMedium_freeEnergyDeriv Ω kappa hFy,
    kmp_bdMoment_eq Ω kappa hlmy hry hp_mem]
  set τ := kmpMean (lam y); set D := rho y * F y - τ * rho y + τ * F y
  have h1_eq : 1 - τ * (-(rho y)⁻¹ - -(F y)⁻¹) = D / (rho y * F y) := by
    simp only [D, inv_eq_one_div]; field_simp [hry.ne', hFy.ne']; ring
  have h2_eq : 1 + rho y * (-(rho y)⁻¹ - -(F y)⁻¹) = rho y / F y := by
    simp only [inv_eq_one_div]; field_simp [hry.ne', hFy.ne']; ring
  rw [h1_eq, h2_eq, inv_div, inv_div]; dsimp only [id]; simp only [inv_eq_one_div]
  field_simp [hFy.ne', hry.ne', (add_pos hry htau).ne', hden.ne']; simp only [D]; ring

/-- **Specialization of `\eqref{3-13}` to KMP `\eqref{3-13d}`:** Any solution `F` of
`SolvesKMPAuxPDE` solves `SolvesAuxQuasiPotentialPDE (kmpMedium (euclideanInterval 0 1) kappa)
(fun r ↦ r ^ 2) id lam rho F`. -/
theorem kmp_solvesAuxQuasiPotentialPDE_of_solvesKMPAuxPDE
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF_cd : ContDiffOn ℝ 2 F U) (hF_pos : ∀ z ∈ U, 0 < F z)
    (hpde : SolvesKMPAuxPDE kappa lam rho F) :
    SolvesAuxQuasiPotentialPDE (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa)
      (fun r ↦ r ^ 2) id lam rho F := by
  obtain ⟨_, h2, hbulk, hbc⟩ := solvesKMPAuxPDE_iff.mp hpde
  rw [solvesAuxQuasiPotentialPDE_iff]; refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [kmpMedium_domain] at hx
    rw [kmp_auxBulk_lhs_eq hU kappa rho F hF_cd hF_pos (hΩU (subset_closure hx)),
      hbulk x hx, mul_zero]
  · rw [kmpMedium_domain] at hy; rw [kmpMedium_domain, kmpMedium_kappa]
    obtain ⟨_, hry, hlmy, hden⟩ := h2 y hy
    have hd := kmp_auxBoundary_diff_eq hU kappa lam rho F hF_cd hF_pos
      (hΩU (frontier_subset_closure hy)) hry hlmy hden
    rw [hbc y hy, sub_self, mul_zero] at hd; linarith

/-- Equivalence between `\eqref{3-13}` (`SolvesAuxQuasiPotentialPDE`) and `\eqref{3-13d}`
(`SolvesKMPAuxPDE`) on `(0, 1)` whenever `rho ≠ F` on `Ω` and `∂Ω` and the positivity/integrability
conditions hold. -/
theorem solvesAuxQuasiPotentialPDE_iff_solvesKMPAuxPDE
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF_cd : ContDiffOn ℝ 2 F U) (hF_pos : ∀ z ∈ U, 0 < F z)
    (hrho_pos : ∀ z ∈ closure (MeasureTheory.euclideanInterval 0 1), 0 < rho z)
    (hlam_neg : ∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1), lam y < 0)
    (hden_pos : ∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1),
      0 < rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y)
    (hne_dom : ∀ x ∈ MeasureTheory.euclideanInterval 0 1, rho x ≠ F x)
    (hne_bd : ∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1), rho y ≠ F y) :
    SolvesAuxQuasiPotentialPDE (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa)
        (fun r ↦ r ^ 2) id lam rho F ↔ SolvesKMPAuxPDE kappa lam rho F := by
  refine ⟨fun hpde ↦ ?_, kmp_solvesAuxQuasiPotentialPDE_of_solvesKMPAuxPDE hU hΩU hF_cd hF_pos⟩
  obtain ⟨hbulk, hbc⟩ := solvesAuxQuasiPotentialPDE_iff.mp hpde; rw [solvesKMPAuxPDE_iff]
  refine ⟨fun x hx ↦ ⟨hF_pos x (hΩU (subset_closure hx)), hrho_pos x (subset_closure hx)⟩,
    fun y hy ↦ ⟨hF_pos y (hΩU (frontier_subset_closure hy)),
      hrho_pos y (frontier_subset_closure hy), hlam_neg y hy, hden_pos y hy⟩,
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxU := hΩU (subset_closure hx); have hb := hbulk x hx
    rw [kmp_auxBulk_lhs_eq hU kappa rho F hF_cd hF_pos hxU] at hb
    exact (mul_eq_zero.mp hb).resolve_left
      (div_ne_zero (sub_ne_zero.mpr (hne_dom x hx)) (pow_ne_zero 2 (hF_pos x hxU).ne'))
  · have hyU := hΩU (frontier_subset_closure hy)
    have hd := kmp_auxBoundary_diff_eq hU kappa lam rho F hF_cd hF_pos hyU
      (hrho_pos y (frontier_subset_closure hy)) (hlam_neg y hy) (hden_pos y hy)
    have hb := hbc y hy; rw [kmpMedium_domain, kmpMedium_kappa] at hb
    have h0 : ((rho y - F y) / (F y) ^ 2) *
        (⟪∇ F y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ -
          kappa y * (F y) ^ 2 * (kmpMean (lam y) - F y) /
            (rho y * F y - kmpMean (lam y) * rho y + kmpMean (lam y) * F y)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left
      (div_ne_zero (sub_ne_zero.mpr (hne_bd y hy)) (pow_ne_zero 2 (hF_pos y hyU).ne'))]

private lemma kmp_hamiltonian_congr_of_eqOn_open (M : DiffusiveMedium 1)
    (hΩ_open : IsOpen M.domain) (E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (lam rho Γ₁ Γ₂ : EuclideanSpace ℝ (Fin 1) → ℝ) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : IsOpen U) (hΩU : closure M.domain ⊆ U) (heq : EqOn Γ₁ Γ₂ U) :
    hamiltonian M E lam rho Γ₁ = hamiltonian M E lam rho Γ₂ := by
  have hbulk : bulkHamiltonian M E rho Γ₁ = bulkHamiltonian M E rho Γ₂ := by
    rw [bulkHamiltonian_def, bulkHamiltonian_def]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hgrad : ∇ Γ₁ x = ∇ Γ₂ x := by
      simp only [gradient, (eventuallyEq_of_mem (hU.mem_nhds (hΩU (subset_closure hx)))
        fun _ hz ↦ heq hz).fderiv_eq]
    rw [hgrad]
  have hbd : bdHamiltonian M lam rho Γ₁ = bdHamiltonian M lam rho Γ₂ := by
    rw [bdHamiltonian_def, bdHamiltonian_def]
    refine integral_congr_ae (((TauCeti.PDE.euclideanSurfaceMeasure_def M.domain).symm ▸
      ae_restrict_mem isClosed_frontier.measurableSet).mono fun y hy ↦ ?_)
    dsimp only; rw [heq (hΩU (frontier_subset_closure hy))]
  rw [hamiltonian_def, hamiltonian_def, hbulk, hbd]

/-- **Main KMP Quasi-Potential Theorem (`\eqref{3-14}`, lines 2688–2693):** Whenever `F` solves
the 1D KMP auxiliary PDE `\eqref{3-13d}`, `VDeriv(rho)(x) = (F x)⁻¹ - (rho x)⁻¹` solves the
stationary Hamilton–Jacobi equation `SolvesHamiltonJacobi (kmpMedium (euclideanInterval 0 1) kappa)
0 lam VDeriv rho`. -/
theorem kmp_solvesHamiltonJacobi_of_solvesKMPAuxPDE
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hκ_cont : Continuous kappa) (hκ_pos : ∀ x, 0 < kappa x)
    (hrho_cd : ContDiffOn ℝ 1 rho U) (hrho_pos : ∀ z ∈ U, 0 < rho z)
    (hF_cd : ContDiffOn ℝ 2 F U) (hF_pos : ∀ z ∈ U, 0 < F z)
    (hpde : SolvesKMPAuxPDE kappa lam rho F) (hV : VDeriv rho = fun x ↦ (F x)⁻¹ - (rho x)⁻¹) :
    SolvesHamiltonJacobi (kmpMedium (MeasureTheory.euclideanInterval 0 1) kappa)
      0 lam VDeriv rho := by
  let Ω := MeasureTheory.euclideanInterval 0 1; let M := kmpMedium Ω kappa
  have hM : IsDiffusiveMedium M := isDiffusiveMedium_kmpMedium
    (MeasureTheory.isBoundedLipschitzDomain_euclideanInterval zero_lt_one)
    ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), by
      rw [MeasureTheory.mem_euclideanInterval]; simp; norm_num⟩ hκ_cont hκ_pos
  have hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U :=
    ((hF_cd.inv fun z hz ↦ (hF_pos z hz).ne').neg).congr fun z hz ↦
      kmpMedium_freeEnergyDeriv Ω kappa (hF_pos z hz)
  have h0 := hamiltonian_eq_zero_of_solvesAuxQuasiPotentialPDE M hM
    (hasScalarDiffusivity_kmpMedium Ω kappa) hU hΩU hrho_cd
    (fun z hz ↦ by simp [M, kmpMedium_densityRange, hrho_pos z hz])
    (hF_cd.of_le (by norm_num)) (fun z hz ↦ by simp [M, kmpMedium_densityRange, hF_pos z hz])
    hfF (kmp_solvesAuxQuasiPotentialPDE_of_solvesKMPAuxPDE hU hΩU hF_cd hF_pos hpde)
  rw [solvesHamiltonJacobi_iff, hV,
    kmp_hamiltonian_congr_of_eqOn_open M (MeasureTheory.isOpen_euclideanInterval 0 1) 0 lam rho
      (fun x ↦ (F x)⁻¹ - (rho x)⁻¹) (fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x))
      hU hΩU fun z hz ↦ by
        dsimp only; rw [kmpMedium_freeEnergyDeriv Ω kappa (hrho_pos z hz),
          kmpMedium_freeEnergyDeriv Ω kappa (hF_pos z hz)]; ring]
  exact h0

/-- Joint satisfiability witness for `SolvesKMPAuxPDE` (and hence `SolvesKMPAuxDualPDE` and
`SolvesHamiltonJacobi`): at constant chemical potential `l₀ < 0`, the equilibrium temperature
profile `F = kmpMean l₀` solves `\eqref{3-13d}` for any strictly positive density profile `rho`
(including nonconstant profiles with `rho ≠ F`). -/
theorem kmp_solvesKMPAuxPDE_const (kappa rho : EuclideanSpace ℝ (Fin 1) → ℝ) {l₀ : ℝ}
    (hl₀ : l₀ < 0) (hrho : ∀ z ∈ closure (MeasureTheory.euclideanInterval 0 1), 0 < rho z) :
    SolvesKMPAuxPDE kappa (fun _ ↦ l₀) rho (fun _ ↦ kmpMean l₀) := by
  have htau := kmpMean_pos hl₀
  have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ kmpMean l₀) = 0 := gradient_const' (kmpMean l₀)
  rw [solvesKMPAuxPDE_iff]
  refine ⟨fun x hx ↦ ⟨htau, hrho x (subset_closure hx)⟩,
    fun y hy ↦ ⟨htau, hrho y (frontier_subset_closure hy), hl₀, by
      rw [show rho y * kmpMean l₀ - kmpMean l₀ * rho y + kmpMean l₀ * kmpMean l₀ =
        kmpMean l₀ * kmpMean l₀ by ring]; exact mul_pos htau htau⟩,
    fun x _ ↦ by
      have hf0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x = 0 := by simp
      rw [laplacian_eq_divergence_gradient, divergence_def, hgrad, hf0]; simp,
    fun y _ ↦ by rw [hgrad, Pi.zero_apply, inner_zero_left, sub_self, mul_zero, zero_div]⟩

end KMPQuasiPotential

end Papers.arxiv_2112_01091

end
