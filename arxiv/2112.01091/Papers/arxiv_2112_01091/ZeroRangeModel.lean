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
public import Papers.arxiv_2112_01091.ClausiusInequality
public import Papers.arxiv_2112_01091.MicroscopicBoundary
public import Papers.arxiv_2112_01091.QuasiPotentialFormula
public import Papers.arxiv_2112_01091.ZeroRangeMicroscopic

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Zero-Range Dynamics: Macroscopic Medium, Quasi-Potential, and Poisson Witnesses

Formalization of the macroscopic zero-range model, boundary reversibility, quasi-potential formula,
and Poisson witnesses from Section 8 (`\label{sec2}`, *Zero range dynamics*, lines 2286–2390) of
Angèle Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak
contact with boundary reservoirs* (`arXiv:2112.01091v2`), proved under standard Lean axioms:

1. **Macroscopic zero-range medium & boundary reversibility** (`zrPhi`, `zeroRangeMedium`,
   `isDiffusiveMedium_zeroRangeMedium`, `hasScalarDiffusivity_zeroRangeMedium`,
   `zr_bulkHamiltonian_eq`, `zrSiteBdGen`, `zrBdKernel`, `isMicroReversible_zrBdKernel`,
   `zr_bdMoment_eq`, `zr_microBdMoment_eq`, `isEquilibriumBoundary_zeroRangeMedium`,
   `hasQuadraticBoundaryTaylor_zeroRangeMedium`).
2. **Quasi-potential & concrete Poisson witnesses** (`zr_hasBoundaryCoincidenceRelation`,
   `zr_boundary_coincidence_quotient`, `zr_coincidence_prefactor_discrepancy_counterexample`,
   `zr_auxSystem_iff_isStationaryProfile`, `zr_solvesAuxQuasiPotentialPDE_of_isStationaryProfile`,
   `zr_solvesHamiltonJacobi_stationary`, `poissonZeroRangeMedium_ball_properties`,
   `poissonZeroRangeMedium_interval_nonequilibrium_witness`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 3. Macroscopic Zero-Range Medium, Bulk Hamiltonian, and Boundary Hamiltonian -/

section MacroscopicMedium

/-- Macroscopic zero-range fugacity / mobility function `Φ(ρ) = e^{Ξ(ρ)}`. -/
def zrPhi (Ξ : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (Ξ r)

/-- Definitional expansion of `zrPhi`. -/
theorem zrPhi_def (Ξ : ℝ → ℝ) : zrPhi Ξ = fun r ↦ Real.exp (Ξ r) := by rfl

/-- Pointwise evaluation of `zrPhi`. -/
@[simp, grind =]
theorem zrPhi_apply (Ξ : ℝ → ℝ) (r : ℝ) : zrPhi Ξ r = Real.exp (Ξ r) := by rfl

/-- Strict positivity `0 < Φ(ρ)` for all `ρ : ℝ`. -/
theorem zrPhi_pos (Ξ : ℝ → ℝ) (r : ℝ) : 0 < zrPhi Ξ r := Real.exp_pos (Ξ r)

/-- Derivative formula `Φ'(r) = Φ(r) Ξ'(r)`. -/
theorem hasDerivAt_zrPhi {Ξ : ℝ → ℝ} {r : ℝ} (hΞ : DifferentiableAt ℝ Ξ r) :
    HasDerivAt (zrPhi Ξ) (zrPhi Ξ r * deriv Ξ r) r := by
  change HasDerivAt (fun s ↦ Real.exp (Ξ s)) _ r
  simpa [zrPhi_apply, mul_comm] using hΞ.hasDerivAt.exp

/-- Pointwise `deriv` formula `deriv (zrPhi Ξ) r = zrPhi Ξ r * deriv Ξ r`. -/
theorem deriv_zrPhi {Ξ : ℝ → ℝ} {r : ℝ} (hΞ : DifferentiableAt ℝ Ξ r) :
    deriv (zrPhi Ξ) r = zrPhi Ξ r * deriv Ξ r := (hasDerivAt_zrPhi hΞ).deriv

section MediumAPI
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (kappa : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Macroscopic `DiffusiveMedium d` associated with a zero-range process. -/
def zeroRangeMedium (Ξ f : ℝ → ℝ) : DiffusiveMedium d :=
  { domain := Ω, densityRange := Set.Ioi 0, potentialRange := Set.univ, kappa := kappa
    diffusivity := fun r ↦ deriv (zrPhi Ξ) r • 1, mobility := fun r ↦ zrPhi Ξ r • 1
    freeEnergy := f
    bdJumpMeasure := fun l r ↦ ENNReal.ofReal (Real.exp l) • Measure.dirac 1 +
      ENNReal.ofReal (zrPhi Ξ r) • Measure.dirac (-1) }

/-- Definitional expansion of `zeroRangeMedium`. -/
theorem zeroRangeMedium_def (Ξ f : ℝ → ℝ) :
    zeroRangeMedium Ω kappa Ξ f =
      { domain := Ω, densityRange := Set.Ioi 0, potentialRange := Set.univ, kappa := kappa
        diffusivity := fun r ↦ deriv (zrPhi Ξ) r • 1, mobility := fun r ↦ zrPhi Ξ r • 1
        freeEnergy := f
        bdJumpMeasure := fun l r ↦ ENNReal.ofReal (Real.exp l) • Measure.dirac 1 +
          ENNReal.ofReal (zrPhi Ξ r) • Measure.dirac (-1) } := by rfl

/-- Free energy first derivative `f'(r) = Ξ(r)` on `(0, ∞)` for `zeroRangeMedium`. -/
theorem freeEnergyDeriv_zeroRangeMedium {Ξ f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    freeEnergyDeriv (zeroRangeMedium Ω kappa Ξ f) r = Ξ r := by
  rw [freeEnergyDeriv_def, zeroRangeMedium_def]; exact (hf r hr).deriv

/-- Logarithm form `f'(r) = log Φ(r)` on `(0, ∞)` for `zeroRangeMedium`. -/
theorem freeEnergyDeriv_zeroRangeMedium_eq_log_zrPhi {Ξ f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    freeEnergyDeriv (zeroRangeMedium Ω kappa Ξ f) r = Real.log (zrPhi Ξ r) := by
  rw [freeEnergyDeriv_zeroRangeMedium Ω kappa hf hr, zrPhi_apply, Real.log_exp]

/-- Free energy second derivative `f''(r) = Ξ'(r)` on `(0, ∞)` for `zeroRangeMedium`. -/
theorem freeEnergySecondDeriv_zeroRangeMedium {Ξ f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    freeEnergySecondDeriv (zeroRangeMedium Ω kappa Ξ f) r = deriv Ξ r := by
  rw [freeEnergySecondDeriv_def, zeroRangeMedium_def]
  exact (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ (hf s hs).deriv).deriv_eq

/-- Local Einstein relation `D(r) = f''(r) • σ(r)` for `zeroRangeMedium`. -/
theorem hasEinsteinRelation_zeroRangeMedium {Ξ f : ℝ → ℝ}
    (hΞ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Ξ r)
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) :
    HasEinsteinRelation (zeroRangeMedium Ω kappa Ξ f) := by
  rw [hasEinsteinRelation_iff]; intro r hr
  rw [freeEnergySecondDeriv_zeroRangeMedium Ω kappa hf hr]; simp only [zeroRangeMedium_def]
  rw [deriv_zrPhi (hΞ_diff r hr), mul_comm (zrPhi Ξ r) (deriv Ξ r), ← smul_smul]

/-- Scalar diffusivity and primitive relation `d(ρ) = Φ(ρ) = σ(ρ)` for `zeroRangeMedium`. -/
theorem hasScalarDiffusivity_zeroRangeMedium {Ξ : ℝ → ℝ} (f : ℝ → ℝ)
    (hΞ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Ξ r) :
    HasScalarDiffusivity (zeroRangeMedium Ω kappa Ξ f) (deriv (zrPhi Ξ)) (zrPhi Ξ) (zrPhi Ξ) := by
  rw [hasScalarDiffusivity_iff]
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
  have hd := hasDerivAt_zrPhi (hΞ_diff r hr); rwa [← deriv_zrPhi (hΞ_diff r hr)] at hd

/-- Bulk Hamiltonian formula for `zeroRangeMedium`. -/
theorem zr_bulkHamiltonian_eq (Ξ f : ℝ → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) (hOpen : IsOpen Ω) :
    bulkHamiltonian (zeroRangeMedium Ω kappa Ξ f) E rho F =
      ∫ x in Ω, (-deriv (zrPhi Ξ) (rho x) * ⟪∇ rho x, ∇ F x⟫_ℝ +
        zrPhi Ξ (rho x) * ⟪E x + ∇ F x, ∇ F x⟫_ℝ) := by
  have hone (v : EuclideanSpace ℝ (Fin d)) : Matrix.toEuclideanLin (1 : Matrix _ _ ℝ) v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [bulkHamiltonian_def, zeroRangeMedium_def]
  refine setIntegral_congr_fun hOpen.measurableSet fun x _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, hone, real_inner_smul_left]; ring

/-- Boundary moment formula `ℳ^{bd}_{λ, a}(p) = e^λ (e^p - 1) + e^{Ξ(a)} (e^{-p} - 1)`. -/
theorem zr_bdMoment_eq (Ξ f : ℝ → ℝ) (l a p : ℝ) :
    bdMoment (zeroRangeMedium Ω kappa Ξ f) l a p =
      Real.exp l * (Real.exp p - 1) + Real.exp (Ξ a) * (Real.exp (-p) - 1) :=
  bdMoment_dirac_pair (zeroRangeMedium Ω kappa Ξ f) l a p (Real.exp l) (zrPhi Ξ a)
    (Real.exp_pos l).le (zrPhi_pos Ξ a).le rfl

/-- Derivative of `bdMoment (zeroRangeMedium Ω kappa Ξ f) l a` with respect to `p`. -/
theorem hasDerivAt_zr_bdMoment (Ξ f : ℝ → ℝ) (l a p : ℝ) :
    HasDerivAt (bdMoment (zeroRangeMedium Ω kappa Ξ f) l a)
      (Real.exp l * Real.exp p - zrPhi Ξ a * Real.exp (-p)) p := by
  rw [show bdMoment (zeroRangeMedium Ω kappa Ξ f) l a = _ from
    funext (zr_bdMoment_eq Ω kappa Ξ f l a)]
  convert (((Real.hasDerivAt_exp p).sub_const 1).const_mul (Real.exp l)).add
    ((((Real.hasDerivAt_exp (-p)).comp p (hasDerivAt_id p).neg).sub_const 1).const_mul
      (Real.exp (Ξ a))) using 1
  · ext q; simp
  · rw [zrPhi_apply]; ring

/-- Evaluation `(ℳ^{bd}_{λ, a})'(0) = e^λ - Φ(a)` for `zeroRangeMedium`. -/
theorem zr_bdMomentDerivP_zero (Ξ f : ℝ → ℝ) (l a : ℝ) :
    bdMomentDerivP (zeroRangeMedium Ω kappa Ξ f) l a 0 = Real.exp l - zrPhi Ξ a := by
  rw [bdMomentDerivP_def, (hasDerivAt_zr_bdMoment Ω kappa Ξ f l a 0).deriv]; simp

/-- Equilibrium boundary compatibility `IsEquilibriumBoundary` for `zeroRangeMedium`. -/
theorem isEquilibriumBoundary_zeroRangeMedium {Ξ f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) :
    IsEquilibriumBoundary (zeroRangeMedium Ω kappa Ξ f) := by
  rw [isEquilibriumBoundary_iff]; intro l _ r hr
  have hint (q : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (q * x))
      ((zeroRangeMedium Ω kappa Ξ f).bdJumpMeasure l r) := by
    rw [zeroRangeMedium_def]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  rw [freeEnergyDeriv_zeroRangeMedium Ω kappa hf hr, zr_bdMomentDerivP_zero, zrPhi_apply]
  refine ⟨hint _, ?_, ⟨-1, 1, by norm_num, by norm_num, hint _, hint _⟩, ?_,
    by rw [sub_eq_zero, Real.exp_injective.eq_iff, eq_comm]⟩
  · rw [zr_bdMoment_eq, mul_sub_one, mul_sub_one, ← Real.exp_add, ← Real.exp_add]; ring_nf
  · rcases lt_trichotomy (Ξ r) l with h | h | h
    · nlinarith [Real.exp_lt_exp.mpr h]
    · simp [h]
    · nlinarith [Real.exp_lt_exp.mpr h]

end MediumAPI

private lemma posDef_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_one.smul (star_trivial c))
    fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul]
  exact mul_pos hc (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
    fun h0 ↦ hx (dotProduct_self_eq_zero.mp h0.symm))

/-- `zeroRangeMedium Ω kappa Ξ f` satisfies all hypotheses of `IsDiffusiveMedium`. -/
theorem isDiffusiveMedium_zeroRangeMedium {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty)
    {kappa : EuclideanSpace ℝ (Fin d) → ℝ} (hkappa_cont : Continuous kappa)
    (hkappa_pos : ∀ x, 0 < kappa x) {Ξ f : ℝ → ℝ}
    (hΞ : ContDiffOn ℝ 2 Ξ (Set.Ioi 0)) (hΞ_pos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < deriv Ξ r)
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) :
    IsDiffusiveMedium (zeroRangeMedium Ω kappa Ξ f) := by
  have hΞ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Ξ r := fun r hr ↦
    (hΞ.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hPhi_cd2 : ContDiffOn ℝ 2 (zrPhi Ξ) (Set.Ioi 0) := Real.contDiff_exp.comp_contDiffOn hΞ
  have hdPhi_cd1 : ContDiffOn ℝ 1 (deriv (zrPhi Ξ)) (Set.Ioi 0) :=
    hPhi_cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf_cd2 : ContDiffOn ℝ 2 f (Set.Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun r hr ↦ (hf r hr).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
      (hΞ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).congr fun r hr ↦ (hf r hr).deriv⟩
  rw [isDiffusiveMedium_iff, zeroRangeMedium_def]
  refine ⟨hΩ, hne, isOpen_Ioi, ⟨1, zero_lt_one⟩, isOpen_univ, ⟨0, trivial⟩, hkappa_cont,
    hkappa_pos, fun r hr ↦ ?_, fun _ _ ↦ by simpa using hdPhi_cd1.mul contDiffOn_const,
    fun _ _ ↦ by simpa using (hPhi_cd2.of_le (by norm_num)).mul contDiffOn_const, hf_cd2,
    hasEinsteinRelation_zeroRangeMedium Ω kappa hΞ_diff hf, fun l _ r _ ↦ ?_⟩
  · dsimp only; rw [deriv_zrPhi (hΞ_diff r hr)]
    exact ⟨posDef_smul_one (mul_pos (zrPhi_pos Ξ r) (hΞ_pos r hr)),
      posDef_smul_one (zrPhi_pos Ξ r)⟩
  · have _ := (Measure.dirac (1 : ℝ)).smul_finite (c := ENNReal.ofReal (Real.exp l))
      ENNReal.ofReal_ne_top
    have _ := (Measure.dirac (-1 : ℝ)).smul_finite (c := ENNReal.ofReal (zrPhi Ξ r))
      ENNReal.ofReal_ne_top
    infer_instance

/-- Nonnegativity and local quadratic boundary Taylor bound `HasQuadraticBoundaryTaylor`. -/
theorem hasQuadraticBoundaryTaylor_zeroRangeMedium {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {kappa : EuclideanSpace ℝ (Fin d) → ℝ} (hkappa_cont : Continuous kappa)
    (hkappa_pos : ∀ x, 0 < kappa x) {Ξ : ℝ → ℝ} (f : ℝ → ℝ)
    (hΞ_cont : ContinuousOn Ξ (Set.Ioi 0)) :
    HasQuadraticBoundaryTaylor (zeroRangeMedium Ω kappa Ξ f) := by
  have hbt (y l r p) : bdTaylorFunctional (zeroRangeMedium Ω kappa Ξ f) y l r p =
      kappa y * (Real.exp l * (Real.exp p - 1 - p) + zrPhi Ξ r * (Real.exp (-p) - 1 - (-p))) := by
    rw [bdTaylorFunctional_eq_sub, zr_bdMoment_eq, zr_bdMomentDerivP_zero]
    simp only [zeroRangeMedium_def, zrPhi_apply]; ring
  have hnn (q : ℝ) : 0 ≤ Real.exp q - 1 - q := by linarith [Real.add_one_le_exp q]
  rw [hasQuadraticBoundaryTaylor_iff]
  refine ⟨fun y l r p _ _ _ ↦ hbt y l r p ▸ mul_nonneg (hkappa_pos y).le (add_nonneg
      (mul_nonneg (Real.exp_pos l).le (hnn p)) (mul_nonneg (zrPhi_pos Ξ r).le (hnn (-p)))),
    fun K_l _ hKl K_r hKr_sub hKr ↦ ?_⟩
  have hKc : IsCompact (frontier Ω) := (isCompact_of_isClosed_isBounded isClosed_closure
    (isBoundedLipschitzDomain_iff.mp hΩ).1.closure).of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  obtain ⟨C_κ, hCκ⟩ := hKc.exists_bound_of_continuousOn hkappa_cont.continuousOn
  obtain ⟨C_l, hCl⟩ := hKl.exists_bound_of_continuousOn Real.continuous_exp.continuousOn
  obtain ⟨C_r, hCr⟩ := hKr.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp_continuousOn hΞ_cont).mono hKr_sub)
  refine ⟨1, zero_lt_one, max C_κ 0 * (max C_l 0 + max C_r 0), by positivity,
    fun y hy l hl r hr p hp ↦ ?_⟩
  have hle_max {a C : ℝ} (h : ‖a‖ ≤ C) : a ≤ max C 0 :=
    (le_abs_self a).trans (h.trans (le_max_left _ _))
  have hsq {q : ℝ} (hq : |q| ≤ 1) : Real.exp q - 1 - q ≤ q ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hq)
  have hsq_neg : Real.exp (-p) - 1 - (-p) ≤ p ^ 2 := by
    have := hsq (abs_neg p ▸ hp); rwa [neg_sq] at this
  rw [hbt]
  calc kappa y * (Real.exp l * (Real.exp p - 1 - p) + zrPhi Ξ r * (Real.exp (-p) - 1 - (-p)))
    _ ≤ max C_κ 0 * (max C_l 0 * p ^ 2 + max C_r 0 * p ^ 2) :=
      mul_le_mul (hle_max (hCκ y hy)) (add_le_add (mul_le_mul (hle_max (hCl l hl)) (hsq hp) (hnn p)
        (le_max_right _ _)) (mul_le_mul (hle_max (hCr r hr)) hsq_neg (hnn (-p)) (le_max_right _ _)))
        (add_nonneg (mul_nonneg (Real.exp_pos l).le (hnn p))
          (mul_nonneg (zrPhi_pos Ξ r).le (hnn (-p)))) (le_max_right _ _)
    _ = max C_κ 0 * (max C_l 0 + max C_r 0) * p ^ 2 := by ring

/-- Single-site birth-death boundary generator
`(L_λ f)(k) = g(k) (f(k - 1) - f(k)) + e^λ (f(k + 1) - f(k))` on `ℕ`. -/
def zrSiteBdGen (g : ℕ → ℝ) (l : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  g k * (f (k - 1) - f k) + Real.exp l * (f (k + 1) - f k)

/-- Definitional expansion of `zrSiteBdGen`. -/
theorem zrSiteBdGen_def (g : ℕ → ℝ) (l : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    zrSiteBdGen g l f k = g k * (f (k - 1) - f k) + Real.exp l * (f (k + 1) - f k) := by rfl

/-- Extension of `g : ℕ → ℝ` by zero off `ℕ ⊆ ℝ` for `zrBdKernel`. -/
def zrRateReal (g : ℕ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x ∧ x = (⌊x⌋₊ : ℝ) then g ⌊x⌋₊ else 0

/-- Definitional expansion of `zrRateReal`. -/
theorem zrRateReal_def (g : ℕ → ℝ) (x : ℝ) :
    zrRateReal g x = if 0 ≤ x ∧ x = (⌊x⌋₊ : ℝ) then g ⌊x⌋₊ else 0 := by rfl

/-- Evaluation of `zrRateReal` on natural occupation counts `(k : ℝ)`. -/
@[simp, grind =]
theorem zrRateReal_natCast (g : ℕ → ℝ) (k : ℕ) : zrRateReal g (k : ℝ) = g k := by
  simp [zrRateReal_def, Nat.cast_nonneg]

private lemma g_nonneg_of_spec {g : ℕ → ℝ} (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j) (k : ℕ) :
    0 ≤ g k := by rcases Nat.eq_zero_or_pos k with rfl | hk <;> [simp [hg0]; exact (hgp k hk).le]

/-- Nonnegativity of `zrRateReal g x` when `g` is nonnegative on `ℕ`. -/
theorem zrRateReal_nonneg {g : ℕ → ℝ} (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j) (x : ℝ) :
    0 ≤ zrRateReal g x := by
  rw [zrRateReal_def]; split_ifs <;> [exact g_nonneg_of_spec hg0 hgp ⌊x⌋₊; exact le_rfl]

private lemma measurable_zrRateReal (g : ℕ → ℝ) : Measurable (zrRateReal g) :=
  Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_eq_fun measurable_id (measurable_from_top.comp Nat.measurable_floor)))
    (measurable_from_top.comp Nat.measurable_floor) measurable_const

/-- Measure-valued boundary jump kernel `r_λ(x, dy) = e^λ δ_{x+1} + g(x) δ_{x-1}` on `ℝ`. -/
def zrBdKernel (g : ℕ → ℝ) (l x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp l) • Measure.dirac (x + 1) +
    ENNReal.ofReal (zrRateReal g x) • Measure.dirac (x - 1)

/-- Definitional expansion of `zrBdKernel`. -/
theorem zrBdKernel_def (g : ℕ → ℝ) (l x : ℝ) :
    zrBdKernel g l x = ENNReal.ofReal (Real.exp l) • Measure.dirac (x + 1) +
      ENNReal.ofReal (zrRateReal g x) • Measure.dirac (x - 1) := by rfl

private lemma integral_zrBdKernel_natCast {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) (h : ℝ → ℝ) (k : ℕ) :
    ∫ y : ℝ, h y ∂(zrBdKernel g l (k : ℝ)) =
      Real.exp l * h ((k : ℝ) + 1) + g k * h ((k : ℝ) - 1) := by
  rw [zrBdKernel_def, zrRateReal_natCast,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (Real.exp_pos l).le, ENNReal.toReal_ofReal (g_nonneg_of_spec hg0 hgp k),
    smul_eq_mul, smul_eq_mul]

/-- Evaluation of `microGenerator (zrBdKernel g l)` at `(k : ℝ)` recovers the birth-death
boundary generator `g(k) (f(k - 1) - f(k)) + e^λ (f(k + 1) - f(k))`. -/
theorem microGenerator_zrBdKernel_natCast {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    microGenerator (zrBdKernel g l) f (k : ℝ) =
      g k * (f ((k : ℝ) - 1) - f (k : ℝ)) + Real.exp l * (f ((k : ℝ) + 1) - f (k : ℝ)) := by
  rw [microGenerator_apply, integral_zrBdKernel_natCast hg0 hgp l (fun y ↦ f y - f (k : ℝ)) k]; ring

/-- Reversibility (detailed balance) of `zrBdKernel g l` with respect to
`expFamilyMeasure (zrRefMeasure g) l`. -/
theorem isMicroReversible_zrBdKernel {g : ℕ → ℝ} (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j)
    (l : ℝ) : IsMicroReversible (expFamilyMeasure (zrRefMeasure g) l) (zrBdKernel g l) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  let ν := (zrSingleMeasure g l).map (Nat.cast : ℕ → ℝ)
  rw [isMicroReversible_iff]; intro Φ hΦ1 hΦ2
  rw [← zrSingleMeasure_map_eq_expFamilyMeasure hgp l] at hΦ1 hΦ2 ⊢
  have heval (Ψ : ℝ → ℝ → ℝ) (hΨ : IsJumpIntegrable ν (zrBdKernel g l) Ψ) :
      ∫ x, ∫ y, Ψ x y ∂(zrBdKernel g l x) ∂ν =
        (∑' k : ℕ, zrSingleWeight g l k * (Real.exp l * Ψ (k : ℝ) ((k : ℝ) + 1))) +
        (∑' k : ℕ, zrSingleWeight g l k * (Real.exp l * Ψ ((k : ℝ) + 1) (k : ℝ))) := by
    have hΨ2 := (isJumpIntegrable_iff.mp hΨ).2.1
    have hnorm := (integrable_map_measure hΨ2.aestronglyMeasurable hcast.aemeasurable).mp hΨ2
    rw [zrSingleMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)] at hnorm
    have hle (k : ℕ) : zrSingleWeight g l k *
          (Real.exp l * ‖Ψ (k : ℝ) ((k : ℝ) + 1)‖ + g k * ‖Ψ (k : ℝ) ((k : ℝ) - 1)‖) =
        (ENNReal.ofReal (zrSingleWeight g l k)).toReal *
          ‖∫ y, ‖Ψ (k : ℝ) y‖ ∂(zrBdKernel g l (k : ℝ))‖ := by
      rw [ENNReal.toReal_ofReal (zrSingleWeight_nonneg hgp l k),
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_zrBdKernel_natCast hg0 hgp l (fun y ↦ ‖Ψ (k : ℝ) y‖) k]
    have hS1 : Summable fun k : ℕ ↦ zrSingleWeight g l k * (Real.exp l * Ψ (k : ℝ) ((k : ℝ) + 1)) :=
      Summable.of_norm_bounded hnorm fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [← hle k, norm_mul, norm_mul, Real.norm_of_nonneg (zrSingleWeight_nonneg hgp l k),
          Real.norm_of_nonneg (Real.exp_pos l).le]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (g_nonneg_of_spec hg0 hgp k) (norm_nonneg _))) (zrSingleWeight_nonneg hgp l k)
    have hS2 : Summable fun k : ℕ ↦ zrSingleWeight g l k * (g k * Ψ (k : ℝ) ((k : ℝ) - 1)) :=
      Summable.of_norm_bounded hnorm fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [← hle k, norm_mul, norm_mul, Real.norm_of_nonneg (zrSingleWeight_nonneg hgp l k),
          Real.norm_of_nonneg (g_nonneg_of_spec hg0 hgp k)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (mul_nonneg (Real.exp_pos l).le (norm_nonneg _))) (zrSingleWeight_nonneg hgp l k)
    rw [integral_map hcast.aemeasurable (isJumpIntegrable_iff.mp hΨ).2.2.aestronglyMeasurable,
      zrSingleMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
      tsum_congr fun k ↦ by
        rw [ENNReal.toReal_ofReal (zrSingleWeight_nonneg hgp l k), smul_eq_mul,
          integral_zrBdKernel_natCast hg0 hgp l (Ψ (k : ℝ)) k, mul_add],
      hS1.tsum_add hS2, hS2.tsum_eq_zero_add, hg0, zero_mul, mul_zero, zero_add]
    congr 1; exact tsum_congr fun k ↦ by
      rw [← mul_assoc, zrSingleWeight_succ_mul_g hgp l k, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right, mul_assoc]
  rw [heval Φ hΦ1, heval (fun x y ↦ Φ y x) hΦ2, add_comm]

/-- Microscopic-to-macroscopic boundary moment agreement `microBdMoment = bdMoment`. -/
theorem zr_microBdMoment_eq {g : ℕ → ℝ} (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j)
    (Ξ : ℝ → ℝ) (l a p : ℝ)
    (hsum : Summable fun k : ℕ ↦ Real.exp (Ξ a * (k : ℝ)) / zrProdG g k) :
    microBdMoment (zrRefMeasure g) (zrBdKernel g) Ξ l a p =
      Real.exp l * (Real.exp p - 1) + Real.exp (Ξ a) * (Real.exp (-p) - 1) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hmap := (zrSingleMeasure_map_eq_expFamilyMeasure hgp (Ξ a)).symm
  have _ : IsProbabilityMeasure (expFamilyMeasure (zrRefMeasure g) (Ξ a)) := hmap ▸
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).mpr
      (isProbabilityMeasure_zrSingleMeasure hgp hsum)
  have hint_g : Integrable (zrRateReal g) (expFamilyMeasure (zrRefMeasure g) (Ξ a)) := by
    rw [hmap,
      integrable_map_measure (measurable_zrRateReal g).aestronglyMeasurable hcast.aemeasurable,
      zrSingleMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact (summable_zrSingleWeight_mul_g hgp hsum).congr fun k ↦ by
      rw [ENNReal.toReal_ofReal (zrSingleWeight_nonneg hgp _ k), Function.comp_apply,
        zrRateReal_natCast, Real.norm_of_nonneg (g_nonneg_of_spec hg0 hgp k)]
  have hmain := microBdMoment_zeroRange (zrRefMeasure g) (zrBdKernel g) Ξ (zrRateReal g) l a p
    (zrRateReal_nonneg hg0 hgp) hint_g (zrBdKernel_def g l)
  rwa [show ∫ k : ℝ, zrRateReal g k ∂(expFamilyMeasure (zrRefMeasure g) (Ξ a)) =
      Real.exp (Ξ a) by
    rw [hmap, integral_map hcast.aemeasurable (measurable_zrRateReal g).aestronglyMeasurable]
    simp_rw [zrRateReal_natCast]; exact integral_zrSingleMeasure_rate hg0 hgp hsum] at hmain

end MacroscopicMedium

/-! ### 4. Boundary Coincidence, Auxiliary PDE Equivalence, and Explicit Quasi-Potential -/

section QuasiPotentialZeroRange

/-- Multiplicative boundary coincidence relation `HasBoundaryCoincidenceRelation` for
`zeroRangeMedium` with `σ_sc = dPrim = Φ`. -/
theorem zr_hasBoundaryCoincidenceRelation {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {Ξ f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) :
    HasBoundaryCoincidenceRelation (zeroRangeMedium Ω kappa Ξ f) (zrPhi Ξ) (zrPhi Ξ) := by
  rw [hasBoundaryCoincidenceRelation_iff]; intro μ _ ϱ hϱ p hp
  rw [freeEnergyDeriv_zeroRangeMedium Ω kappa hf hϱ, freeEnergyDeriv_zeroRangeMedium Ω kappa hf hp,
    zr_bdMoment_eq, zr_bdMomentDerivP_zero]
  simp only [zrPhi_apply]
  linear_combination
    Real.exp μ * (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (Ξ p) * Real.exp (Ξ ϱ - Ξ p) = Real.exp (Ξ ϱ)) +
    Real.exp (Ξ p) * (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (Ξ ϱ) * Real.exp (-(Ξ ϱ - Ξ p)) = Real.exp (Ξ p))

/-- Explicit quotient boundary coincidence identity for zero-range dynamics. -/
theorem zr_boundary_coincidence_quotient {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (Ξ f : ℝ → ℝ) (l : ℝ)
    {rho F_val : ℝ} (hne : zrPhi Ξ rho ≠ zrPhi Ξ F_val) :
    (zrPhi Ξ F_val / (zrPhi Ξ rho - zrPhi Ξ F_val)) *
        (Real.exp l * (zrPhi Ξ rho / zrPhi Ξ F_val - 1) +
          zrPhi Ξ rho * (zrPhi Ξ F_val / zrPhi Ξ rho - 1)) =
      Real.exp l - zrPhi Ξ F_val ∧
    Real.exp l - zrPhi Ξ F_val = bdMomentDerivP (zeroRangeMedium Ω kappa Ξ f) l F_val 0 := by
  refine ⟨?_, (zr_bdMomentDerivP_zero Ω kappa Ξ f l F_val).symm⟩
  field_simp [(zrPhi_pos Ξ rho).ne', (zrPhi_pos Ξ F_val).ne', sub_ne_zero.mpr hne]; ring

/-- Counterexample on the Poisson zero-range model showing that `main.tex` line 2353's prefactor
`Φ(ρ) / (Φ(ρ) - Φ(F))` yields `4 ≠ 2 = e^λ - Φ(F)` at `ρ = 2, F = 1, λ = log 3`. -/
theorem zr_coincidence_prefactor_discrepancy_counterexample :
    let Ξ := Real.log
    let l := Real.log 3
    let rho : ℝ := 2
    let F_val : ℝ := 1
    rho ∈ Set.Ioi (0 : ℝ) ∧ F_val ∈ Set.Ioi (0 : ℝ) ∧ zrPhi Ξ rho ≠ zrPhi Ξ F_val ∧
    (zrPhi Ξ rho / (zrPhi Ξ rho - zrPhi Ξ F_val)) *
        (Real.exp l * (zrPhi Ξ rho / zrPhi Ξ F_val - 1) +
          zrPhi Ξ rho * (zrPhi Ξ F_val / zrPhi Ξ rho - 1)) ≠
      Real.exp l - zrPhi Ξ F_val := by
  dsimp only
  rw [zrPhi_apply, zrPhi_apply, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 1), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

section StationaryQP
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {kappa : EuclideanSpace ℝ (Fin d) → ℝ} {Ξ f : ℝ → ℝ}
  (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty)
  (hkappa_cont : Continuous kappa) (hkappa_pos : ∀ x, 0 < kappa x)
  (hΞ : ContDiffOn ℝ 2 Ξ (Set.Ioi 0)) (hΞ_pos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < deriv Ξ r)
  (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r)
include hΩ hne hkappa_cont hkappa_pos hΞ hΞ_pos hf

private lemma zr_medium_qp_setup {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hmaps_F : MapsTo F U (Set.Ioi 0)) :
    IsDiffusiveMedium (zeroRangeMedium Ω kappa Ξ f) ∧
    HasScalarDiffusivity (zeroRangeMedium Ω kappa Ξ f) (deriv (zrPhi Ξ)) (zrPhi Ξ) (zrPhi Ξ) ∧
    ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv (zeroRangeMedium Ω kappa Ξ f) (F z)) U :=
  ⟨isDiffusiveMedium_zeroRangeMedium hΩ hne hkappa_cont hkappa_pos hΞ hΞ_pos hf,
    hasScalarDiffusivity_zeroRangeMedium Ω kappa f fun r hr ↦
      (hΞ.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr),
    (hΞ.comp hF hmaps_F).congr fun z hz ↦ freeEnergyDeriv_zeroRangeMedium Ω kappa hf (hmaps_F hz)⟩

/-- Equivalence between the autonomous zero-range auxiliary PDE system
`Δ f'(F) + ‖∇ f'(F)‖² = 0` on `Ω` with Robin boundary condition and `IsStationaryProfile`. -/
theorem zr_auxSystem_iff_isStationaryProfile {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {lam F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hmaps_F : MapsTo F U (Set.Ioi 0)) :
    ((∀ x ∈ Ω,
        (Δ (fun z ↦ freeEnergyDeriv (zeroRangeMedium Ω kappa Ξ f) (F z))) x +
          ‖∇ (fun z ↦ freeEnergyDeriv (zeroRangeMedium Ω kappa Ξ f) (F z)) x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier Ω,
        ⟪current (zeroRangeMedium Ω kappa Ξ f) 0 F y, outerUnitNormal Ω y⟫_ℝ =
          -kappa y * bdMomentDerivP (zeroRangeMedium Ω kappa Ξ f) (lam y) (F y) 0)) ↔
      IsStationaryProfile (zeroRangeMedium Ω kappa Ξ f) 0 lam F := by
  obtain ⟨hM, hsc, hfF⟩ :=
    zr_medium_qp_setup hΩ hne hkappa_cont hkappa_pos hΞ hΞ_pos hf hF hmaps_F
  rw [isStationaryProfile_iff, show (zeroRangeMedium Ω kappa Ξ f).domain = Ω by
    rw [zeroRangeMedium_def]]
  refine and_congr (forall₂_congr fun x hx ↦ ?_) (forall₂_congr fun y _ ↦ ?_)
  · rw [divergence_current_zero_eq_of_mobility_eq_dPrim hM hsc (fun _ _ ↦ rfl) hU
      (hF.of_le (by norm_num)) hmaps_F hfF (hΩU (subset_closure hx)), neg_mul, neg_eq_zero,
      mul_eq_zero, or_iff_right (zrPhi_pos Ξ (F x)).ne']
  · rw [bdHamiltonianDerivF_def, Pi.zero_apply,
      show (zeroRangeMedium Ω kappa Ξ f).kappa = kappa by rw [zeroRangeMedium_def], neg_mul]

/-- Every stationary profile `rhoBar` of `zeroRangeMedium` at `E = 0` solves
`SolvesAuxQuasiPotentialPDE` for every density profile `rho` valued in `(0, ∞)`. -/
theorem zr_solvesAuxQuasiPotentialPDE_of_isStationaryProfile {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {lam rho rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstat : IsStationaryProfile (zeroRangeMedium Ω kappa Ξ f) 0 lam rhoBar)
    (hmaps_rho : MapsTo rho U (Set.Ioi 0))
    (hrhoBar : ContDiffOn ℝ 2 rhoBar U) (hmapsBar : MapsTo rhoBar U (Set.Ioi 0)) :
    SolvesAuxQuasiPotentialPDE (zeroRangeMedium Ω kappa Ξ f) (zrPhi Ξ) (zrPhi Ξ) lam rho
      rhoBar := by
  obtain ⟨hM, hsc, hfBar⟩ :=
    zr_medium_qp_setup hΩ hne hkappa_cont hkappa_pos hΞ hΞ_pos hf hrhoBar hmapsBar
  exact solvesAuxQuasiPotentialPDE_of_isStationaryProfile hM hsc (fun _ _ ↦ rfl)
    (zr_hasBoundaryCoincidenceRelation Ω kappa hf) hU hΩU hstat (mapsTo_univ _ _) hmaps_rho
    (hrhoBar.of_le (by norm_num)) hmapsBar hfBar

/-- **Zero-Range Explicit Quasi-Potential Theorem**: at `E = 0`, if `rhoBar` solves
`IsStationaryProfile (zeroRangeMedium Ω kappa Ξ f) 0 lam rhoBar`, then `eqQuasiPotentialDeriv`
solves `SolvesHamiltonJacobi` at every admissible `C¹` profile `rho`, even out of equilibrium. -/
theorem zr_solvesHamiltonJacobi_stationary {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstat : IsStationaryProfile (zeroRangeMedium Ω kappa Ξ f) 0 lam rhoBar)
    (hrhoBar : ContDiffOn ℝ 2 rhoBar U) (hmapsBar : MapsTo rhoBar U (Set.Ioi 0))
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U (Set.Ioi 0)) :
    SolvesHamiltonJacobi (zeroRangeMedium Ω kappa Ξ f) 0 lam
      (eqQuasiPotentialDeriv (zeroRangeMedium Ω kappa Ξ f) rhoBar) rho := by
  obtain ⟨hM, hsc, hfBar⟩ :=
    zr_medium_qp_setup hΩ hne hkappa_cont hkappa_pos hΞ hΞ_pos hf hrhoBar hmapsBar
  exact solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE _ hM hsc hU hΩU hrho hmaps_rho
    (hrhoBar.of_le (by norm_num)) hmapsBar hfBar
    (zr_solvesAuxQuasiPotentialPDE_of_isStationaryProfile hΩ hne hkappa_cont hkappa_pos hΞ hΞ_pos
      hf hU hΩU hstat hmaps_rho hrhoBar hmapsBar)
    (eqQuasiPotentialDeriv_def _ rhoBar rho)

end StationaryQP

end QuasiPotentialZeroRange

/-! ### 5. Concrete Independent/Poisson Zero-Range Instantiation and Non-Equilibrium Witness -/

section ConcretePoissonModel

/-- Independent-particle (Poisson) zero-range jump rate `g(k) = k`. -/
def poissonZRRate (k : ℕ) : ℝ := (k : ℝ)

/-- Definitional expansion of `poissonZRRate`. -/
theorem poissonZRRate_def : poissonZRRate = fun k : ℕ ↦ (k : ℝ) := by rfl

/-- Pointwise evaluation of `poissonZRRate`. -/
@[simp, grind =]
theorem poissonZRRate_apply (k : ℕ) : poissonZRRate k = (k : ℝ) := by rfl

/-- Factorial evaluation `zrProdG poissonZRRate k = k!`. -/
@[simp, grind =]
theorem zrProdG_poissonZRRate (k : ℕ) : zrProdG poissonZRRate k = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih => simp [zrProdG_succ, ih, Nat.factorial_succ, mul_comm]

/-- Convergence and closed-form evaluation `Z(λ) = exp(e^λ)` of the Poisson partition function. -/
theorem zrPartition_poissonZRRate (l : ℝ) :
    (Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG poissonZRRate k) ∧
    zrPartition poissonZRRate l = Real.exp (Real.exp l) := by
  rw [zrPartition_def, show (fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG poissonZRRate k) =
      fun k : ℕ ↦ (Real.exp l) ^ k / (k.factorial : ℝ) from funext fun k ↦ by
    rw [zrProdG_poissonZRRate, ← Real.exp_nat_mul, mul_comm]]
  exact ⟨Real.summable_pow_div_factorial (Real.exp l),
    (congrFun NormedSpace.exp_eq_tsum_div (Real.exp l)).symm.trans (Real.exp_eq_exp_ℝ ▸ rfl)⟩

/-- Critical chemical potential `λ_c = +∞` (`⊤`) for the Poisson zero-range process. -/
theorem zrCriticalPotential_poissonZRRate : zrCriticalPotential poissonZRRate = ⊤ := by
  rw [zrCriticalPotential_def, eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
  by_cases hbot : b = ⊥
  · exact hbot ▸ lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (le_sSup ⟨0, (zrPartition_poissonZRRate 0).1, rfl⟩)
  · rw [← EReal.coe_toReal hb.ne hbot]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one b.toReal))
      (le_sSup ⟨b.toReal + 1, (zrPartition_poissonZRRate (b.toReal + 1)).1, rfl⟩)

/-- Macroscopic Poisson zero-range medium (`Ξ(r) = log r`, `f(r) = r log r - r`). -/
def poissonZeroRangeMedium {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : DiffusiveMedium d :=
  zeroRangeMedium Ω kappa Real.log (fun r ↦ r * Real.log r - r)

/-- Definitional expansion of `poissonZeroRangeMedium`. -/
theorem poissonZeroRangeMedium_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonZeroRangeMedium Ω kappa =
      zeroRangeMedium Ω kappa Real.log (fun r ↦ r * Real.log r - r) := by rfl

private lemma hasDerivAt_poissonFreeEnergy :
    ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s * Real.log s - s) (Real.log r) r :=
  fun r hr ↦ by
    convert ((hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')).sub (hasDerivAt_id r) using 1
    · ext s; simp
    · simp [mul_inv_cancel₀ hr.ne']

private lemma contDiffOn_log_Ioi {n : WithTop ℕ∞} : ContDiffOn ℝ n Real.log (Set.Ioi 0) :=
  Real.contDiffOn_log.mono fun _ hr ↦ ne_of_gt hr

private lemma deriv_log_Ioi : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < deriv Real.log r := fun r hr ↦ by
  rw [(Real.hasDerivAt_log hr.ne').deriv]; exact inv_pos.mpr hr

/-- Joint macroscopic non-vacuity on the `d`-dimensional unit ball (`d ≥ 1`) with `κ = 1`. -/
theorem poissonZeroRangeMedium_ball_properties {d : ℕ} (hd : 0 < d) (l₀ : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let M := poissonZeroRangeMedium Ω (fun _ ↦ 1)
    let rhoBar : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ Real.exp l₀
    let rho : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp l₀ + 1 + ‖x‖ ^ 2
    IsDiffusiveMedium M ∧ IsEquilibriumBoundary M ∧ HasQuadraticBoundaryTaylor M ∧
    HasScalarDiffusivity M (deriv (zrPhi Real.log)) (zrPhi Real.log) (zrPhi Real.log) ∧
    HasBoundaryCoincidenceRelation M (zrPhi Real.log) (zrPhi Real.log) ∧
    IsStationaryProfile M 0 (fun _ ↦ l₀) rhoBar ∧
    SolvesHamiltonJacobi M 0 (fun _ ↦ l₀) (eqQuasiPotentialDeriv M rhoBar) rho := by
  intro Ω M rhoBar rho
  have hΩ :=
    MeasureTheory.isBoundedLipschitzDomain_ball hd (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
  have hne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hstat : IsStationaryProfile M 0 (fun _ ↦ l₀) rhoBar := by
    have hc0 : current M 0 rhoBar = 0 := funext fun z ↦ by
      rw [current_apply, Pi.zero_apply, map_zero, add_zero, gradient_fun_const z (Real.exp l₀),
        map_zero, neg_zero]
    rw [isStationaryProfile_iff]; refine ⟨fun _ _ ↦ by simp [divergence_def, hc0], fun y _ ↦ ?_⟩
    rw [congrFun hc0 y, Pi.zero_apply, inner_zero_left, bdHamiltonianDerivF_def, Pi.zero_apply]
    change 0 = -(1 * bdMomentDerivP (zeroRangeMedium Ω (fun _ ↦ 1) Real.log
      (fun r ↦ r * Real.log r - r)) l₀ (Real.exp l₀) 0)
    rw [zr_bdMomentDerivP_zero, zrPhi_apply, Real.log_exp, sub_self, mul_zero, neg_zero]
  exact ⟨isDiffusiveMedium_zeroRangeMedium hΩ hne continuous_const (fun _ ↦ zero_lt_one)
      contDiffOn_log_Ioi deriv_log_Ioi hasDerivAt_poissonFreeEnergy,
    isEquilibriumBoundary_zeroRangeMedium Ω (fun _ ↦ 1) hasDerivAt_poissonFreeEnergy,
    hasQuadraticBoundaryTaylor_zeroRangeMedium hΩ continuous_const (fun _ ↦ zero_lt_one) _
      (contDiffOn_log_Ioi (n := 2)).continuousOn,
    hasScalarDiffusivity_zeroRangeMedium Ω (fun _ ↦ 1) _
      (fun _ hr ↦ Real.differentiableAt_log hr.ne'),
    zr_hasBoundaryCoincidenceRelation Ω (fun _ ↦ 1) hasDerivAt_poissonFreeEnergy, hstat,
    zr_solvesHamiltonJacobi_stationary hΩ hne continuous_const (fun _ ↦ zero_lt_one)
      contDiffOn_log_Ioi deriv_log_Ioi hasDerivAt_poissonFreeEnergy isOpen_univ (subset_univ _)
      hstat contDiffOn_const (fun _ _ ↦ Real.exp_pos l₀)
      (((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffOn).of_le (by simp : (1 : ℕ∞ω) ≤ ⊤))
      fun x _ ↦ by change 0 < Real.exp l₀ + 1 + ‖x‖ ^ 2; positivity⟩

/-- Genuine 1D non-equilibrium zero-range witness on `(0, 1)`. -/
theorem poissonZeroRangeMedium_interval_nonequilibrium_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.euclideanInterval 0 1
    let M := poissonZeroRangeMedium Ω (fun _ ↦ 1)
    let lam : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 * Real.log 4
    let rhoBar : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 + x 0
    IsStationaryProfile M 0 lam rhoBar ∧ (∀ x ∈ Ω, current M 0 rhoBar x ≠ 0) ∧
    ¬ IsEquilibriumState M 0 lam rhoBar ∧
    ∀ rho : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiffOn ℝ 1 rho (MeasureTheory.euclideanInterval (-1) 2) →
      MapsTo rho (MeasureTheory.euclideanInterval (-1) 2) (Set.Ioi 0) →
      SolvesHamiltonJacobi M 0 lam (eqQuasiPotentialDeriv M rhoBar) rho := by
  intro Ω M lam rhoBar
  have hΩ := MeasureTheory.isBoundedLipschitzDomain_euclideanInterval zero_lt_one
  have hne : Ω.Nonempty := ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), by
    rw [MeasureTheory.mem_euclideanInterval]; simp; norm_num⟩
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1)
  have hL (x : EuclideanSpace ℝ (Fin 1)) : L x = x 0 := by
    simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hΩU : closure Ω ⊆ MeasureTheory.euclideanInterval (-1) 2 := fun x hx ↦ by
    have hmem : L x ∈ Set.Icc (0 : ℝ) 1 := closure_minimal
      (fun y hy ↦ by rw [MeasureTheory.mem_euclideanInterval] at hy; simp [hL, hy.1.le, hy.2.le])
      (isClosed_Icc.preimage L.continuous) hx
    rw [hL] at hmem; rw [MeasureTheory.mem_euclideanInterval]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hfn : rhoBar = fun x ↦ (2 : ℝ) + L x := funext fun x ↦ by simp [rhoBar, hL]
  have hposU : MapsTo rhoBar (MeasureTheory.euclideanInterval (-1) 2) (Set.Ioi 0) := fun x hx ↦ by
    rw [MeasureTheory.mem_euclideanInterval] at hx; change 0 < 2 + x 0; linarith [hx.1]
  have hcurBar : ∀ x ∈ MeasureTheory.euclideanInterval (-1) 2,
      current M 0 rhoBar x = -EuclideanSpace.single (0 : Fin 1) 1 := fun x hx ↦ by
    have hderiv1 : deriv (zrPhi Real.log) (rhoBar x) = 1 := by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (hposU hx))
        fun s hs ↦ by rw [zrPhi_apply, Real.exp_log hs]).deriv_eq, congr_fun deriv_id'' (rhoBar x)]
    have hgrad_at : HasGradientAt rhoBar (EuclideanSpace.single 0 1) x :=
      ((L.hasFDerivAt (x := x)).const_add 2).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ congrFun hfn z)
    rw [current_apply, Pi.zero_apply, map_zero, add_zero]
    change -(Matrix.toEuclideanLin (deriv (zrPhi Real.log) (rhoBar x) •
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) (∇ rhoBar x)) = _
    rw [hderiv1, one_smul, hgrad_at.gradient]; ext i; simp [Matrix.toEuclideanLin]
  have hstat : IsStationaryProfile M 0 lam rhoBar := by
    rw [isStationaryProfile_iff,
      show M.domain = Ω by dsimp only [M]; rw [poissonZeroRangeMedium_def, zeroRangeMedium_def]]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hev : current M 0 rhoBar =ᶠ[𝓝 x] fun _ ↦ -EuclideanSpace.single (0 : Fin 1) 1 :=
        Filter.eventuallyEq_of_mem ((MeasureTheory.isOpen_euclideanInterval (-1) 2).mem_nhds
          (hΩU (subset_closure hx))) hcurBar
      rw [divergence_def, hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.toLinearMap_zero,
        map_zero]
    · have hyU := hΩU (frontier_subset_closure hy)
      rw [hcurBar y hyU, bdHamiltonianDerivF_def, Pi.zero_apply]
      change ⟪-EuclideanSpace.single 0 1, outerUnitNormal Ω y⟫_ℝ =
        -(1 * bdMomentDerivP (zeroRangeMedium Ω (fun _ ↦ 1) Real.log
          (fun r ↦ r * Real.log r - r)) (lam y) (rhoBar y) 0)
      rw [zr_bdMomentDerivP_zero, zrPhi_apply, Real.exp_log (hposU hyU)]
      rw [MeasureTheory.frontier_euclideanInterval zero_lt_one] at hy
      rcases (by simpa using hy :
        y = EuclideanSpace.single (0 : Fin 1) 0 ∨ y = EuclideanSpace.single (0 : Fin 1) 1) with
          rfl | rfl
      · rw [outerUnitNormal_def, MeasureTheory.outerNormal_euclideanInterval_left zero_lt_one,
          inner_neg_left, inner_neg_right, neg_neg, EuclideanSpace.inner_single_left,
          PiLp.single_apply]; simp [lam, rhoBar]; norm_num
      · rw [outerUnitNormal_def, MeasureTheory.outerNormal_euclideanInterval_right zero_lt_one,
          inner_neg_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
        simp only [↓reduceIte, mul_one, conj_trivial, lam, rhoBar, PiLp.single_apply, one_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hcur_ne : ∀ x ∈ Ω, current M 0 rhoBar x ≠ 0 := fun x hx h0 ↦ by
    rw [hcurBar x (hΩU (subset_closure hx)), neg_eq_zero] at h0
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  exact ⟨hstat, hcur_ne,
    fun heq ↦ hcur_ne _ hne.some_mem (heq.current_eq_zero_domain hne.some_mem),
    fun rho hrho hmaps_rho ↦ zr_solvesHamiltonJacobi_stationary hΩ hne continuous_const
      (fun _ ↦ zero_lt_one) contDiffOn_log_Ioi deriv_log_Ioi hasDerivAt_poissonFreeEnergy
      (MeasureTheory.isOpen_euclideanInterval (-1) 2) hΩU hstat
      (hfn ▸ (contDiff_const.add L.contDiff).contDiffOn) hposU hrho hmaps_rho⟩

end ConcretePoissonModel

end Papers.arxiv_2112_01091

end
