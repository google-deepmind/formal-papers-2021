module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.SampleMean

import TauCeti.Probability.Distributions.Affine

/-!
# Monte Carlo Sampling and Benchmark Input Laws for Stochastic Dynamical Systems

This module formalizes the standard Monte Carlo sampling framework on multidimensional product
spaces together with the parametric input probability laws and numerical moment benchmarks used to
validate the flow-driven spectral chaos (FSC) method for second-order stochastic dynamical systems
(`arXiv:2105.10544v2`).

## Main declarations

- **Product cumulative distribution functions**:
  `Papers.arxiv_2105_10544.jointProductCDF`, `Papers.arxiv_2105_10544.jointProductCDF_eq_prod`,
  `Papers.arxiv_2105_10544.jointProductCDF_eq_prod_cdf`,
  `Papers.arxiv_2105_10544.jointProductCDF_mem_Icc`.
- **Empirical Monte Carlo estimators and dimension-independent convergence**:
  `Papers.arxiv_2105_10544.mcSampleMean`, `Papers.arxiv_2105_10544.mcSampleMean_eq_finiteMean`,
  `Papers.arxiv_2105_10544.mcSampleVariance`, `Papers.arxiv_2105_10544.mcSampleVariance_nonneg`,
  `Papers.arxiv_2105_10544.sum_sub_mcSampleMean_sq`,
  `Papers.arxiv_2105_10544.integral_mcSampleMean`,
  `Papers.arxiv_2105_10544.integral_mcSampleMean_sub_sq`,
  `Papers.arxiv_2105_10544.sqrt_integral_mcSampleMean_sub_sq`,
  `Papers.arxiv_2105_10544.integral_mcSampleMean_sub_sq_pi`,
  `Papers.arxiv_2105_10544.sqrt_integral_mcSampleMean_sub_sq_pi`,
  `Papers.arxiv_2105_10544.integral_mcSampleVariance`,
  `Papers.arxiv_2105_10544.integral_mcSampleVariance_pi`.
- **Four-parameter Beta and three-parameter shifted Gamma laws**:
  `Papers.arxiv_2105_10544.intervalBetaMeasure`, `Papers.arxiv_2105_10544.intervalBetaPDFReal`,
  `Papers.arxiv_2105_10544.isProbabilityMeasure_intervalBetaMeasure`,
  `Papers.arxiv_2105_10544.intervalBetaMeasure_eq_withDensity`,
  `Papers.arxiv_2105_10544.integral_id_intervalBetaMeasure`,
  `Papers.arxiv_2105_10544.variance_id_intervalBetaMeasure`,
  `Papers.arxiv_2105_10544.intervalBeta_gaussJacobi_kernel`,
  `Papers.arxiv_2105_10544.intervalBetaPDFReal_gaussJacobi`,
  `Papers.arxiv_2105_10544.shiftedGammaMeasure`, `Papers.arxiv_2105_10544.shiftedGammaPDFReal`,
  `Papers.arxiv_2105_10544.isProbabilityMeasure_shiftedGammaMeasure`,
  `Papers.arxiv_2105_10544.shiftedGammaMeasure_eq_withDensity`,
  `Papers.arxiv_2105_10544.integral_id_shiftedGammaMeasure`,
  `Papers.arxiv_2105_10544.variance_id_shiftedGammaMeasure`,
  `Papers.arxiv_2105_10544.shiftedGamma_gaussLaguerre_kernel`.
- **Numerical case-study benchmarks**:
  `Papers.arxiv_2105_10544.caseStudy1_integral_id`,
  `Papers.arxiv_2105_10544.caseStudy1_variance_id`,
  `Papers.arxiv_2105_10544.caseStudy2_integral_id`,
  `Papers.arxiv_2105_10544.caseStudy2_integral_id_approx`,
  `Papers.arxiv_2105_10544.caseStudy2_variance_id`,
  `Papers.arxiv_2105_10544.caseStudy2_variance_id_approx`,
  `Papers.arxiv_2105_10544.caseStudy2_gaussJacobi_exponents`,
  `Papers.arxiv_2105_10544.caseStudy3_integral_id`,
  `Papers.arxiv_2105_10544.caseStudy3_variance_id`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_integral_id`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_integral_id_approx`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_variance_id`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_variance_id_approx`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_jointProductCDF_midpoint`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_mcSampleVariance_stiffness_million`,
  `Papers.arxiv_2105_10544.duffingRhoUniform_integral_id`,
  `Papers.arxiv_2105_10544.duffingRhoUniform_variance_id`,
  `Papers.arxiv_2105_10544.duffingRhoUniform_variance_id_approx`.

## Source correspondence

- Appendix C (`\label{appsec1OveStaMonCarMet}`, `appendix1.tex`, lines 175--204):
  `Papers.arxiv_2105_10544.jointProductCDF`, `Papers.arxiv_2105_10544.jointProductCDF_eq_prod`,
  `Papers.arxiv_2105_10544.mcSampleMean`, `Papers.arxiv_2105_10544.mcSampleVariance`,
  `Papers.arxiv_2105_10544.integral_mcSampleMean`,
  `Papers.arxiv_2105_10544.integral_mcSampleMean_sub_sq`,
  `Papers.arxiv_2105_10544.sqrt_integral_mcSampleMean_sub_sq`,
  `Papers.arxiv_2105_10544.integral_mcSampleMean_sub_sq_pi`,
  `Papers.arxiv_2105_10544.sqrt_integral_mcSampleMean_sub_sq_pi`,
  `Papers.arxiv_2105_10544.integral_mcSampleVariance`.
- Section 6.1, Table 1 (`\label{tab1CaseStudies10}`, `body1.tex`, lines 461--485):
  `Papers.arxiv_2105_10544.intervalBetaMeasure`, `Papers.arxiv_2105_10544.intervalBetaPDFReal`,
  `Papers.arxiv_2105_10544.intervalBetaMeasure_eq_withDensity`,
  `Papers.arxiv_2105_10544.integral_id_intervalBetaMeasure`,
  `Papers.arxiv_2105_10544.variance_id_intervalBetaMeasure`,
  `Papers.arxiv_2105_10544.intervalBeta_gaussJacobi_kernel`,
  `Papers.arxiv_2105_10544.shiftedGammaMeasure`, `Papers.arxiv_2105_10544.shiftedGammaPDFReal`,
  `Papers.arxiv_2105_10544.shiftedGammaMeasure_eq_withDensity`,
  `Papers.arxiv_2105_10544.integral_id_shiftedGammaMeasure`,
  `Papers.arxiv_2105_10544.variance_id_shiftedGammaMeasure`,
  `Papers.arxiv_2105_10544.caseStudy1_integral_id`,
  `Papers.arxiv_2105_10544.caseStudy1_variance_id`,
  `Papers.arxiv_2105_10544.caseStudy2_integral_id`,
  `Papers.arxiv_2105_10544.caseStudy2_variance_id`,
  `Papers.arxiv_2105_10544.caseStudy3_integral_id`,
  `Papers.arxiv_2105_10544.caseStudy3_variance_id`.
- Section 6.2 (`\label{sec1NumRes20}`, `body1.tex`, line 623):
  `Papers.arxiv_2105_10544.forcedAmpBeta_integral_id`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_integral_id_approx`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_variance_id`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_variance_id_approx`,
  `Papers.arxiv_2105_10544.forcedAmpBeta_jointProductCDF_midpoint`.
- Section 6.3 (`\label{sec1NumRes30}`, `body1.tex`, line 745):
  `Papers.arxiv_2105_10544.duffingRhoUniform_integral_id`,
  `Papers.arxiv_2105_10544.duffingRhoUniform_variance_id`,
  `Papers.arxiv_2105_10544.duffingRhoUniform_variance_id_approx`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Finset Set Real
open scoped ENNReal

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### Joint product cumulative distribution functions -/

section ProductCDF

/-- Joint cumulative distribution function
$F(\xi) = (\bigotimes_{j=1}^d \mu^j)(\{x \in \mathbb{R}^d \mid \forall j,\, x_j \le \xi_j\})$
of a $d$-tuple of univariate real measures. -/
def jointProductCDF {d : ℕ} (μ : Fin d → Measure ℝ) (ξ : Fin d → ℝ) : ℝ :=
  (Measure.pi μ).real {x : Fin d → ℝ | ∀ j, x j ≤ ξ j}

/-- Definitional formula for `Papers.arxiv_2105_10544.jointProductCDF`. -/
theorem jointProductCDF_def {d : ℕ} (μ : Fin d → Measure ℝ) (ξ : Fin d → ℝ) :
    jointProductCDF μ ξ = (Measure.pi μ).real {x : Fin d → ℝ | ∀ j, x j ≤ ξ j} := by
  rfl

/-- Evaluation of `Papers.arxiv_2105_10544.jointProductCDF` in dimension zero equals $1$. -/
@[simp, grind =]
theorem jointProductCDF_zero (μ : Fin 0 → Measure ℝ) (ξ : Fin 0 → ℝ) :
    jointProductCDF μ ξ = 1 := by
  have huniv : {x : Fin 0 → ℝ | ∀ j, x j ≤ ξ j} = Set.univ :=
    Set.eq_univ_of_forall fun _ j ↦ Fin.elim0 j
  rw [jointProductCDF_def, huniv, Measure.pi_of_empty (x := ![])]
  simp [Measure.real]

/-- The joint product cumulative distribution function is always nonnegative. -/
theorem jointProductCDF_nonneg {d : ℕ} (μ : Fin d → Measure ℝ) (ξ : Fin d → ℝ) :
    0 ≤ jointProductCDF μ ξ := by
  rw [jointProductCDF_def]
  exact measureReal_nonneg

/-- Coordinatewise monotonicity of `Papers.arxiv_2105_10544.jointProductCDF` for finite factor
measures. -/
theorem jointProductCDF_mono {d : ℕ} (μ : Fin d → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {ξ₁ ξ₂ : Fin d → ℝ} (hξ : ∀ j, ξ₁ j ≤ ξ₂ j) :
    jointProductCDF μ ξ₁ ≤ jointProductCDF μ ξ₂ := by
  rw [jointProductCDF_def, jointProductCDF_def]
  exact measureReal_mono fun x hx j ↦ (hx j).trans (hξ j)

/-- Factorization $F(\xi) = \prod_{j=1}^d \mu^j((-\infty, \xi^j])$ of the joint product cumulative
distribution function for $\sigma$-finite marginal measures. -/
theorem jointProductCDF_eq_prod {d : ℕ} (μ : Fin d → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (ξ : Fin d → ℝ) :
    jointProductCDF μ ξ = ∏ j : Fin d, (μ j).real (Set.Iic (ξ j)) := by
  have hset : {x : Fin d → ℝ | ∀ j, x j ≤ ξ j} = Set.pi Set.univ fun j ↦ Set.Iic (ξ j) := by
    ext x
    simp [Pi.le_def]
  rw [jointProductCDF_def, hset, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- For univariate probability measures, `Papers.arxiv_2105_10544.jointProductCDF` is the product
of the
marginal cumulative distribution functions `Papers.arxiv_2105_10544.cdf`. -/
theorem jointProductCDF_eq_prod_cdf {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (ξ : Fin d → ℝ) :
    jointProductCDF μ ξ = ∏ j : Fin d, cdf (μ j) (ξ j) := by
  rw [jointProductCDF_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [cdf_eq_real]

/-- For univariate probability measures, `Papers.arxiv_2105_10544.jointProductCDF` is at most $1$.
-/
theorem jointProductCDF_le_one {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (ξ : Fin d → ℝ) :
    jointProductCDF μ ξ ≤ 1 := by
  rw [jointProductCDF_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For univariate probability measures, `Papers.arxiv_2105_10544.jointProductCDF` takes values in
$[0, 1]$. -/
theorem jointProductCDF_mem_Icc {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (ξ : Fin d → ℝ) :
    0 ≤ jointProductCDF μ ξ ∧ jointProductCDF μ ξ ≤ 1 :=
  ⟨jointProductCDF_nonneg μ ξ, jointProductCDF_le_one μ ξ⟩

end ProductCDF

/-! ### Empirical Monte Carlo mean and Bessel-corrected sample variance -/

section EmpiricalMoments

variable {Ξ : Type*}

/-- Empirical Monte Carlo sample mean
$\mathbf{E}^*[z](t) = N^{-1} \sum_{i=1}^N z(t, \xi_i)$ of a time-indexed observable
$z : \mathbb{R} \to \Xi \to \mathbb{R}$ across $N$ realizations $\xi : \mathrm{Fin}\, N \to \Xi$. -/
def mcSampleMean {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, z t (ξ i)

/-- Definitional formula for `Papers.arxiv_2105_10544.mcSampleMean`. -/
theorem mcSampleMean_def {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) :
    mcSampleMean z t ξ = (N : ℝ)⁻¹ * ∑ i : Fin N, z t (ξ i) := by
  rfl

/-- At $N = 0$ realizations, `Papers.arxiv_2105_10544.mcSampleMean` vanishes. -/
@[simp, grind =]
theorem mcSampleMean_zero (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin 0 → Ξ) :
    mcSampleMean z t ξ = 0 := by simp [mcSampleMean_def]

/-- At $N = 1$ realization, `Papers.arxiv_2105_10544.mcSampleMean` evaluates $z(t, \xi_0)$. -/
@[simp, grind =]
theorem mcSampleMean_one (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin 1 → Ξ) :
    mcSampleMean z t ξ = z t (ξ 0) := by simp [mcSampleMean_def]

/-- Bridge identifying `Papers.arxiv_2105_10544.mcSampleMean` with `TauCeti.finiteMean` on `Fin
N`. -/
theorem mcSampleMean_eq_finiteMean {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) :
    mcSampleMean z t ξ = TauCeti.finiteMean ℝ (fun i : Fin N ↦ z t (ξ i)) := by
  rw [mcSampleMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- The empirical deviations $z(t, \xi_i) - \mathbf{E}^*[z](t)$ sum to zero. -/
theorem sum_sub_mcSampleMean_eq_zero {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) :
    ∑ i : Fin N, (z t (ξ i) - mcSampleMean z t ξ) = 0 := by
  rw [mcSampleMean_eq_finiteMean]
  exact TauCeti.sum_sub_finiteMean (R := ℝ) (fun i : Fin N ↦ z t (ξ i))

/-- Parallel-axis sum-of-squares decomposition around any reference value $m \in \mathbb{R}$:
$\sum_{i=1}^N (z(t, \xi_i) - \mathbf{E}^*[z](t))^2
= \sum_{i=1}^N (z(t, \xi_i) - m)^2 - N (\mathbf{E}^*[z](t) - m)^2$. -/
theorem sum_sub_mcSampleMean_sq {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) (m : ℝ) :
    ∑ i : Fin N, (z t (ξ i) - mcSampleMean z t ξ) ^ 2 =
      (∑ i : Fin N, (z t (ξ i) - m) ^ 2) - (N : ℝ) * (mcSampleMean z t ξ - m) ^ 2 := by
  have hzero : ∑ i : Fin N, (z t (ξ i) - mcSampleMean z t ξ) = 0 :=
    sum_sub_mcSampleMean_eq_zero z t ξ
  have hsplit : ∀ i : Fin N, (z t (ξ i) - m) ^ 2 =
      (z t (ξ i) - mcSampleMean z t ξ) ^ 2 +
        2 * (mcSampleMean z t ξ - m) * (z t (ξ i) - mcSampleMean z t ξ) +
        (mcSampleMean z t ξ - m) ^ 2 := fun _ ↦ by ring
  have hsum : ∑ i : Fin N, (z t (ξ i) - m) ^ 2 =
      (∑ i : Fin N, (z t (ξ i) - mcSampleMean z t ξ) ^ 2) +
        (N : ℝ) * (mcSampleMean z t ξ - m) ^ 2 := by
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Bessel-corrected empirical Monte Carlo sample variance
$\mathrm{Var}^*[z](t) = (N - 1)^{-1} \sum_{i=1}^N (z(t, \xi_i) - \mathbf{E}^*[z](t))^2$. -/
def mcSampleVariance {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (z t (ξ i) - mcSampleMean z t ξ) ^ 2

/-- Definitional formula for `Papers.arxiv_2105_10544.mcSampleVariance`. -/
theorem mcSampleVariance_def {N : ℕ} (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) :
    mcSampleVariance z t ξ =
      ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (z t (ξ i) - mcSampleMean z t ξ) ^ 2 := by
  rfl

/-- At $N = 0$ realizations, `Papers.arxiv_2105_10544.mcSampleVariance` vanishes. -/
@[simp, grind =]
theorem mcSampleVariance_zero (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin 0 → Ξ) :
    mcSampleVariance z t ξ = 0 := by simp [mcSampleVariance_def]

/-- At $N = 1$ realization, `Papers.arxiv_2105_10544.mcSampleVariance` vanishes. -/
@[simp, grind =]
theorem mcSampleVariance_one (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin 1 → Ξ) :
    mcSampleVariance z t ξ = 0 := by simp [mcSampleVariance_def]

/-- For $N \ge 2$ realizations, `Papers.arxiv_2105_10544.mcSampleVariance` is nonnegative. -/
theorem mcSampleVariance_nonneg {N : ℕ} (hN : 2 ≤ N) (z : ℝ → Ξ → ℝ) (t : ℝ) (ξ : Fin N → Ξ) :
    0 ≤ mcSampleVariance z t ξ := by
  have hN1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  rw [mcSampleVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hN1).le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end EmpiricalMoments

/-! ### Unbiasedness and dimension-independent $N^{-1/2}$ convergence of Monte Carlo estimators -/

section MonteCarloConvergence

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Integrability of `Papers.arxiv_2105_10544.mcSampleMean` for identically distributed
realizations of an
integrable observable. -/
theorem integrable_mcSampleMean {N : ℕ} {P : Measure Ω} {μ : Measure Ξ}
    {X : Fin N → Ω → Ξ} {z : ℝ → Ξ → ℝ} {t : ℝ}
    (hX : ∀ i, HasLaw (X i) μ P) (hz : Integrable (z t) μ) :
    Integrable (fun ω ↦ mcSampleMean z t (fun i ↦ X i ω)) P := by
  simp_rw [mcSampleMean_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_fun_comp hz).const_mul _

/-- $L^2(P)$ membership of `Papers.arxiv_2105_10544.mcSampleMean` for identically distributed
realizations of a square-integrable observable. -/
theorem memLp_mcSampleMean {N : ℕ} {P : Measure Ω} {μ : Measure Ξ}
    {X : Fin N → Ω → Ξ} {z : ℝ → Ξ → ℝ} {t : ℝ}
    (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ) :
    MemLp (fun ω ↦ mcSampleMean z t (fun i ↦ X i ω)) 2 P := by
  simp_rw [mcSampleMean_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ (hX i).memLp_fun_comp hz).const_mul _

/-- Unbiasedness of the Monte Carlo sample mean: for $N \ge 1$ realizations $X_i \sim \mu$ and an
integrable observable $z(t, \cdot) \in L^1(\mu)$,
$\int_\Omega \mathbf{E}^*[z](t)\, \mathrm{d}P = \int_\Xi z(t, x)\, \mathrm{d}\mu(x)$. -/
theorem integral_mcSampleMean {N : ℕ} {P : Measure Ω} {μ : Measure Ξ}
    {X : Fin N → Ω → Ξ} {z : ℝ → Ξ → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : Integrable (z t) μ) :
    ∫ ω, mcSampleMean z t (fun i ↦ X i ω) ∂P = ∫ x, z t x ∂μ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [mcSampleMean_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_fun_comp hz]
  have hterm : ∀ i : Fin N, ∫ ω, z t (X i ω) ∂P = ∫ x, z t x ∂μ := fun i ↦
    (hX i).integral_comp hz.aestronglyMeasurable
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN0]

/-- Exact mean-square error of the Monte Carlo sample mean for $N \ge 1$ pairwise independent
realizations $X_i \sim \mu$ and $z(t, \cdot) \in L^2(\mu)$:
$\int_\Omega (\mathbf{E}^*[z](t) - \int_\Xi z(t, x)\,\mathrm{d}\mu)^2\,\mathrm{d}P
= \mathrm{Var}_\mu(z(t, \cdot)) / N$. -/
theorem integral_mcSampleMean_sub_sq {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} {X : Fin N → Ω → Ξ} {z : ℝ → Ξ → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∫ ω, (mcSampleMean z t (fun i ↦ X i ω) - ∫ x, z t x ∂μ) ^ 2 ∂P =
      variance (z t) μ / (N : ℝ) := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_meas : AEMeasurable (z t) μ := hz.aestronglyMeasurable.aemeasurable
  have hZ : ∀ i : Fin N, MemLp (fun ω ↦ z t (X i ω)) 2 P := fun i ↦ (hX i).memLp_fun_comp hz
  have hmean : ∀ i : Fin N, ∫ ω, z t (X i ω) ∂P = ∫ x, z t x ∂μ :=
    fun i ↦ (hX i).integral_comp hz.aestronglyMeasurable
  have hZindep : Pairwise fun i j ↦ (fun ω ↦ z t (X i ω)) ⟂ᵢ[P] (fun ω ↦ z t (X j ω)) := by
    intro i j hij
    exact (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable
      ((hX i).map_eq.symm ▸ hz_meas) ((hX j).map_eq.symm ▸ hz_meas)
  have hvar : ∀ i : Fin N,
      ∫ ω, (z t (X i ω) - ∫ x, z t x ∂μ) ^ 2 ∂P = variance (z t) μ := by
    intro i
    have hsq_meas : AEStronglyMeasurable (fun x : Ξ ↦ (z t x - ∫ y, z t y ∂μ) ^ 2) μ :=
      (hz.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2
    exact ((hX i).integral_comp hsq_meas).trans (variance_eq_integral hz_meas).symm
  simp_rw [mcSampleMean_eq_finiteMean]
  rw [TauCeti.integral_finiteMean_sub_sq hZ hmean hZindep]
  simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Root-mean-square $N^{-1/2}$ convergence rate of the Monte Carlo sample mean:
$\sqrt{\int_\Omega (\mathbf{E}^*[z](t) - \int_\Xi z(t, x)\,\mathrm{d}\mu)^2\,\mathrm{d}P}
= \sqrt{\mathrm{Var}_\mu(z(t, \cdot))} \cdot \sqrt{N^{-1}}$. -/
theorem sqrt_integral_mcSampleMean_sub_sq {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} {X : Fin N → Ω → Ξ} {z : ℝ → Ξ → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    Real.sqrt (∫ ω, (mcSampleMean z t (fun i ↦ X i ω) - ∫ x, z t x ∂μ) ^ 2 ∂P) =
      Real.sqrt (variance (z t) μ) * Real.sqrt ((N : ℝ)⁻¹) := by
  rw [integral_mcSampleMean_sub_sq hN hX hz hindep, div_eq_mul_inv,
    Real.sqrt_mul (variance_nonneg (z t) μ)]

/-- Exact unbiasedness of the Bessel-corrected Monte Carlo sample variance: for $N \ge 2$ pairwise
independent realizations $X_i \sim \mu$ and $z(t, \cdot) \in L^2(\mu)$,
$\int_\Omega \mathrm{Var}^*[z](t)\,\mathrm{d}P = \mathrm{Var}_\mu(z(t, \cdot))$. -/
theorem integral_mcSampleVariance {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} {X : Fin N → Ω → Ξ} {z : ℝ → Ξ → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∫ ω, mcSampleVariance z t (fun i ↦ X i ω) ∂P = variance (z t) μ := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNsub : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hN).ne'
  set c : ℝ := ∫ x, z t x ∂μ
  have hterm_int : ∀ i : Fin N, Integrable (fun ω ↦ (z t (X i ω) - c) ^ 2) P := fun i ↦
    ((hX i).memLp_fun_comp hz |>.sub (memLp_const c)).integrable_sq
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin N, (z t (X i ω) - c) ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  have hmean_sq_int :
      Integrable (fun ω ↦ (N : ℝ) * (mcSampleMean z t (fun i ↦ X i ω) - c) ^ 2) P :=
    ((memLp_mcSampleMean hX hz).sub (memLp_const c)).integrable_sq.const_mul (N : ℝ)
  have hvar : ∀ i : Fin N, ∫ ω, (z t (X i ω) - c) ^ 2 ∂P = variance (z t) μ := fun i ↦
    ((hX i).integral_comp ((hz.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)).trans
      (variance_eq_integral hz.aestronglyMeasurable.aemeasurable).symm
  have hdecomp : ∀ ω : Ω, mcSampleVariance z t (fun i ↦ X i ω) = ((N : ℝ) - 1)⁻¹ *
      ((∑ i : Fin N, (z t (X i ω) - c) ^ 2) -
        (N : ℝ) * (mcSampleMean z t (fun i ↦ X i ω) - c) ^ 2) := fun ω ↦ by
    rw [mcSampleVariance_def, sum_sub_mcSampleMean_sq z t (fun i ↦ X i ω) c]
  simp_rw [hdecomp]
  rw [integral_const_mul, integral_sub hsum_int hmean_sq_int,
    integral_finsetSum Finset.univ fun i _ ↦ hterm_int i, integral_const_mul,
    integral_mcSampleMean_sub_sq hN1 hX hz hindep]
  simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end MonteCarloConvergence

section DimensionIndependentConvergence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean-square error of `Papers.arxiv_2105_10544.mcSampleMean` on a $d$-dimensional random space
$\Xi = \mathrm{Fin}\, d \to \mathbb{R}$, exhibiting independence of the rate $1 / N$ from the
stochastic dimension $d$. -/
theorem integral_mcSampleMean_sub_sq_pi {d N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)} {X : Fin N → Ω → Fin d → ℝ} {z : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∫ ω, (mcSampleMean z t (fun i ↦ X i ω) - ∫ x, z t x ∂μ) ^ 2 ∂P =
      variance (z t) μ / (N : ℝ) :=
  integral_mcSampleMean_sub_sq hN hX hz hindep

/-- Dimension-independent $N^{-1/2}$ root-mean-square error of
`Papers.arxiv_2105_10544.mcSampleMean` on
$\Xi = \mathrm{Fin}\, d \to \mathbb{R}$: the convergence factor $\sqrt{N^{-1}}$ is independent of
$d$. -/
theorem sqrt_integral_mcSampleMean_sub_sq_pi {d N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)} {X : Fin N → Ω → Fin d → ℝ} {z : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    Real.sqrt (∫ ω, (mcSampleMean z t (fun i ↦ X i ω) - ∫ x, z t x ∂μ) ^ 2 ∂P) =
      Real.sqrt (variance (z t) μ) * Real.sqrt ((N : ℝ)⁻¹) :=
  sqrt_integral_mcSampleMean_sub_sq hN hX hz hindep

/-- Exact unbiasedness of `Papers.arxiv_2105_10544.mcSampleVariance` on a $d$-dimensional random
space
$\Xi = \mathrm{Fin}\, d \to \mathbb{R}$ for $N \ge 2$. -/
theorem integral_mcSampleVariance_pi {d N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)} {X : Fin N → Ω → Fin d → ℝ} {z : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hX : ∀ i, HasLaw (X i) μ P) (hz : MemLp (z t) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∫ ω, mcSampleVariance z t (fun i ↦ X i ω) ∂P = variance (z t) μ :=
  integral_mcSampleVariance hN hX hz hindep

end DimensionIndependentConvergence

/-! ### Four-parameter Beta distribution on $[a, b]$ and Gauss--Jacobi correspondence -/

section IntervalBeta

/-- Four-parameter Beta probability measure on $[a, b]$, defined as the affine pushforward of
`Papers.arxiv_2105_10544.betaMeasure α β` along $x \mapsto a + (b - a) x$. -/
def intervalBetaMeasure (a b α β : ℝ) : Measure ℝ :=
  (betaMeasure α β).map (fun x ↦ a + (b - a) * x)

/-- Definitional formula for `Papers.arxiv_2105_10544.intervalBetaMeasure`. -/
theorem intervalBetaMeasure_def (a b α β : ℝ) :
    intervalBetaMeasure a b α β = (betaMeasure α β).map (fun x ↦ a + (b - a) * x) := by
  rfl

/-- Real-valued Lebesgue probability density function of the four-parameter Beta distribution on
$(a, b)$:
$f(\xi) = (\xi - a)^{\alpha - 1} (b - \xi)^{\beta - 1}
/ ((b - a)^{\alpha + \beta - 1} \mathrm{B}(\alpha, \beta))$ for $a < \xi < b$, and $0$ else. -/
def intervalBetaPDFReal (a b α β ξ : ℝ) : ℝ :=
  if a < ξ ∧ ξ < b then
    (ξ - a) ^ (α - 1) * (b - ξ) ^ (β - 1) / ((b - a) ^ (α + β - 1) * beta α β)
  else
    0

/-- Definitional formula for `Papers.arxiv_2105_10544.intervalBetaPDFReal`. -/
theorem intervalBetaPDFReal_def (a b α β ξ : ℝ) :
    intervalBetaPDFReal a b α β ξ =
      if a < ξ ∧ ξ < b then
        (ξ - a) ^ (α - 1) * (b - ξ) ^ (β - 1) / ((b - a) ^ (α + β - 1) * beta α β)
      else
        0 := by
  rfl

@[simp, grind =]
theorem intervalBetaPDFReal_of_mem_Ioo {a b α β ξ : ℝ} (hξ : ξ ∈ Set.Ioo a b) :
    intervalBetaPDFReal a b α β ξ =
      (ξ - a) ^ (α - 1) * (b - ξ) ^ (β - 1) / ((b - a) ^ (α + β - 1) * beta α β) := by
  rw [intervalBetaPDFReal_def]; exact ite_eq_left hξ

@[simp, grind =]
theorem intervalBetaPDFReal_of_notMem_Ioo {a b α β ξ : ℝ} (hξ : ξ ∉ Set.Ioo a b) :
    intervalBetaPDFReal a b α β ξ = 0 := by
  rw [intervalBetaPDFReal_def]; exact ite_eq_right hξ

/-- Measurability of `Papers.arxiv_2105_10544.intervalBetaPDFReal`. -/
@[fun_prop]
theorem measurable_intervalBetaPDFReal (a b α β : ℝ) :
    Measurable (intervalBetaPDFReal a b α β) := by
  unfold intervalBetaPDFReal
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- For $a < b$ and positive shape parameters $\alpha, \beta > 0$,
`Papers.arxiv_2105_10544.intervalBetaPDFReal` is everywhere nonnegative. -/
theorem intervalBetaPDFReal_nonneg {a b α β : ℝ} (hab : a < b) (hα : 0 < α) (hβ : 0 < β)
    (ξ : ℝ) :
    0 ≤ intervalBetaPDFReal a b α β ξ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbeta : 0 < beta α β := beta_pos hα hβ
  rw [intervalBetaPDFReal_def]
  split_ifs with hξ
  · have h1 : 0 < ξ - a := sub_pos.mpr hξ.1
    have h2 : 0 < b - ξ := sub_pos.mpr hξ.2
    positivity
  · exact le_rfl

private lemma intervalBetaPDFReal_eq_affine_betaPDFReal {a b : ℝ} (hab : a < b) (α β ξ : ℝ) :
    intervalBetaPDFReal a b α β ξ =
      (b - a)⁻¹ * betaPDFReal α β ((ξ - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem : (a < ξ ∧ ξ < b) ↔ (0 < (ξ - a) / (b - a) ∧ (ξ - a) / (b - a) < 1) := by
    rw [div_pos_iff_of_pos_right hba, div_lt_one hba]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨sub_pos.mpr h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [intervalBetaPDFReal_def, betaPDFReal]
  by_cases hξ : a < ξ ∧ ξ < b
  · have hξ' : 0 < (ξ - a) / (b - a) ∧ (ξ - a) / (b - a) < 1 := hmem.mp hξ
    rw [ite_eq_left hξ, ite_eq_left hξ']
    have h1 : 0 < ξ - a := sub_pos.mpr hξ.1
    have h2 : 0 < b - ξ := sub_pos.mpr hξ.2
    have hsub : 1 - (ξ - a) / (b - a) = (b - ξ) / (b - a) := by field_simp [hba.ne']; ring
    have hpow : (b - a) * (b - a) ^ (α - 1) * (b - a) ^ (β - 1) = (b - a) ^ (α + β - 1) := by
      calc (b - a) * (b - a) ^ (α - 1) * (b - a) ^ (β - 1)
          = (b - a) ^ (1 : ℝ) * (b - a) ^ (α - 1) * (b - a) ^ (β - 1) := by rw [Real.rpow_one]
        _ = (b - a) ^ (1 + (α - 1) + (β - 1)) := by rw [← Real.rpow_add hba, ← Real.rpow_add hba]
        _ = (b - a) ^ (α + β - 1) := by congr 1; ring
    rw [hsub, Real.div_rpow h1.le hba.le, Real.div_rpow h2.le hba.le]
    have hpow_ne : (b - a) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    have hpow_ne' : (b - a) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    calc (ξ - a) ^ (α - 1) * (b - ξ) ^ (β - 1) / ((b - a) ^ (α + β - 1) * beta α β)
        = (ξ - a) ^ (α - 1) * (b - ξ) ^ (β - 1) /
            ((b - a) * (b - a) ^ (α - 1) * (b - a) ^ (β - 1) * beta α β) := by rw [hpow]
      _ = (b - a)⁻¹ * (1 / beta α β * ((ξ - a) ^ (α - 1) / (b - a) ^ (α - 1)) *
            ((b - ξ) ^ (β - 1) / (b - a) ^ (β - 1))) := by
          by_cases hb0 : beta α β = 0
          · simp [hb0]
          · field_simp [hba.ne', hpow_ne, hpow_ne', hb0]
  · rw [ite_eq_right hξ, ite_eq_right (mt hmem.mpr hξ), mul_zero]

/-- For positive shape parameters $\alpha, \beta > 0$,
`Papers.arxiv_2105_10544.intervalBetaMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_intervalBetaMeasure {a b α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (intervalBetaMeasure a b α β) := by
  rw [intervalBetaMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr (isProbabilityMeasureBeta hα hβ)

/-- Exact Lebesgue density presentation of `Papers.arxiv_2105_10544.intervalBetaMeasure` on a
nondegenerate interval $a < b$. -/
theorem intervalBetaMeasure_eq_withDensity {a b : ℝ} (hab : a < b) (α β : ℝ) :
    intervalBetaMeasure a b α β =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (intervalBetaPDFReal a b α β ξ)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [intervalBetaMeasure_def, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.map_affine_withDensity_volume _ hba.ne']
  refine withDensity_congr_ae (.of_forall fun ξ ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos hba,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hba.le),
    ← intervalBetaPDFReal_eq_affine_betaPDFReal hab α β ξ]

/-- Mean of the four-parameter Beta distribution on $[a, b]$ for $\alpha, \beta > 0$:
$\int \xi\, \mathrm{d}(\mathrm{Beta}_{[a, b]}(\alpha, \beta))(\xi)
= a + (b - a) \frac{\alpha}{\alpha + \beta}$. -/
theorem integral_id_intervalBetaMeasure {a b α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ ξ, ξ ∂(intervalBetaMeasure a b α β) = a + (b - a) * (α / (α + β)) := by
  have hprob : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hint : Integrable id (betaMeasure α β) := by
    have h1 := TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
    simp only [pow_one] at h1
    exact h1
  rw [intervalBetaMeasure_def, TauCeti.Probability.integral_id_map_affine hint,
    TauCeti.Probability.integral_id_betaMeasure hα hβ]

/-- Variance of the four-parameter Beta distribution on $[a, b]$ for $\alpha, \beta > 0$:
$\mathrm{Var}(\mathrm{Beta}_{[a, b]}(\alpha, \beta))
= (b - a)^2 \frac{\alpha \beta}{(\alpha + \beta)^2 (\alpha + \beta + 1)}$. -/
theorem variance_id_intervalBetaMeasure {a b α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (intervalBetaMeasure a b α β) =
      (b - a) ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) := by
  have hprob : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [intervalBetaMeasure_def, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_betaMeasure hα hβ]

/-- Gauss--Jacobi weight exponent correspondence on $(-1, 1)$: under the midpoint affine map
$\xi(s) = \frac{a + b}{2} + \frac{b - a}{2} s$ for $a < b$ and $s \in (-1, 1)$,
$(\xi(s) - a)^{\alpha - 1} (b - \xi(s))^{\beta - 1}
= (\frac{b - a}{2})^{\alpha + \beta - 2} (1 - s)^{\beta - 1} (1 + s)^{\alpha - 1}$,
identifying the Jacobi exponents $\alpha_J = \beta - 1$ and $\beta_J = \alpha - 1$. -/
theorem intervalBeta_gaussJacobi_kernel {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (α β : ℝ) :
    ((a + b) / 2 + (b - a) / 2 * s - a) ^ (α - 1) *
        (b - ((a + b) / 2 + (b - a) / 2 * s)) ^ (β - 1) =
      ((b - a) / 2) ^ (α + β - 2) * (1 - s) ^ (β - 1) * (1 + s) ^ (α - 1) := by
  have hhalf : 0 < (b - a) / 2 := by linarith
  have hs1 : 0 < 1 + s := by linarith [hs.1]
  have hs2 : 0 < 1 - s := by linarith [hs.2]
  have hleft : (a + b) / 2 + (b - a) / 2 * s - a = (b - a) / 2 * (1 + s) := by ring
  have hright : b - ((a + b) / 2 + (b - a) / 2 * s) = (b - a) / 2 * (1 - s) := by ring
  have hpow : ((b - a) / 2) ^ (α - 1) * ((b - a) / 2) ^ (β - 1) = ((b - a) / 2) ^ (α + β - 2) := by
    rw [← Real.rpow_add hhalf]
    congr 1; ring
  rw [hleft, hright, Real.mul_rpow hhalf.le hs1.le, Real.mul_rpow hhalf.le hs2.le]
  calc ((b - a) / 2) ^ (α - 1) * (1 + s) ^ (α - 1) *
        (((b - a) / 2) ^ (β - 1) * (1 - s) ^ (β - 1))
      = (((b - a) / 2) ^ (α - 1) * ((b - a) / 2) ^ (β - 1)) *
          (1 - s) ^ (β - 1) * (1 + s) ^ (α - 1) := by ring
    _ = ((b - a) / 2) ^ (α + β - 2) * (1 - s) ^ (β - 1) * (1 + s) ^ (α - 1) := by rw [hpow]

/-- Normalized Gauss--Jacobi pullback of `Papers.arxiv_2105_10544.intervalBetaPDFReal` on $(-1,
1)$
including the Jacobian factor $\frac{b - a}{2}$. -/
theorem intervalBetaPDFReal_gaussJacobi {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (α β : ℝ) :
    (b - a) / 2 * intervalBetaPDFReal a b α β ((a + b) / 2 + (b - a) / 2 * s) =
      (1 - s) ^ (β - 1) * (1 + s) ^ (α - 1) /
        ((2 : ℝ) ^ (α + β - 1) * beta α β) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hhalf : 0 < (b - a) / 2 := by linarith
  have hmem : (a + b) / 2 + (b - a) / 2 * s ∈ Set.Ioo a b :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  rw [intervalBetaPDFReal_of_mem_Ioo hmem, intervalBeta_gaussJacobi_kernel hab hs α β]
  have hscale : (b - a) / 2 * ((b - a) / 2) ^ (α + β - 2) =
      (b - a) ^ (α + β - 1) / (2 : ℝ) ^ (α + β - 1) := by
    calc (b - a) / 2 * ((b - a) / 2) ^ (α + β - 2)
        = ((b - a) / 2) ^ (1 : ℝ) * ((b - a) / 2) ^ (α + β - 2) := by rw [Real.rpow_one]
      _ = ((b - a) / 2) ^ (1 + (α + β - 2)) := by rw [← Real.rpow_add hhalf]
      _ = ((b - a) / 2) ^ (α + β - 1) := by congr 1; ring
      _ = (b - a) ^ (α + β - 1) / (2 : ℝ) ^ (α + β - 1) :=
        Real.div_rpow hba.le zero_le_two (α + β - 1)
  have hba_pow : (b - a) ^ (α + β - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  have htwo_pow : (2 : ℝ) ^ (α + β - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  calc (b - a) / 2 * (((b - a) / 2) ^ (α + β - 2) * (1 - s) ^ (β - 1) * (1 + s) ^ (α - 1) /
          ((b - a) ^ (α + β - 1) * beta α β))
      = ((b - a) / 2 * ((b - a) / 2) ^ (α + β - 2)) * ((1 - s) ^ (β - 1) * (1 + s) ^ (α - 1)) /
          ((b - a) ^ (α + β - 1) * beta α β) := by ring
    _ = ((b - a) ^ (α + β - 1) / (2 : ℝ) ^ (α + β - 1)) *
          ((1 - s) ^ (β - 1) * (1 + s) ^ (α - 1)) /
          ((b - a) ^ (α + β - 1) * beta α β) := by rw [hscale]
    _ = (1 - s) ^ (β - 1) * (1 + s) ^ (α - 1) / ((2 : ℝ) ^ (α + β - 1) * beta α β) := by
        by_cases hb0 : beta α β = 0
        · simp [hb0]
        · field_simp [hba_pow, htwo_pow, hb0]

end IntervalBeta

/-! ### Three-parameter shifted Gamma distribution on $[a, \infty)$ -/

section ShiftedGamma

/-- Three-parameter shifted Gamma probability measure on $[a, \infty)$, defined as the translation
pushforward of `Papers.arxiv_2105_10544.gammaMeasure α β` along $x \mapsto a + x$. -/
def shiftedGammaMeasure (a α β : ℝ) : Measure ℝ :=
  (gammaMeasure α β).map (fun x ↦ a + x)

/-- Definitional formula for `Papers.arxiv_2105_10544.shiftedGammaMeasure`. -/
theorem shiftedGammaMeasure_def (a α β : ℝ) :
    shiftedGammaMeasure a α β = (gammaMeasure α β).map (fun x ↦ a + x) := by
  rfl

/-- Real-valued Lebesgue probability density function of the shifted Gamma distribution on
$[a, \infty)$:
$f(\xi) = \frac{\beta^\alpha}{\Gamma(\alpha)} (\xi - a)^{\alpha - 1} \exp(-\beta (\xi - a))$ for
$a \le \xi$, and $0$ otherwise. -/
def shiftedGammaPDFReal (a α β ξ : ℝ) : ℝ :=
  if a ≤ ξ then
    β ^ α / Real.Gamma α * (ξ - a) ^ (α - 1) * Real.exp (-β * (ξ - a))
  else
    0

/-- Definitional formula for `Papers.arxiv_2105_10544.shiftedGammaPDFReal`. -/
theorem shiftedGammaPDFReal_def (a α β ξ : ℝ) :
    shiftedGammaPDFReal a α β ξ =
      if a ≤ ξ then
        β ^ α / Real.Gamma α * (ξ - a) ^ (α - 1) * Real.exp (-β * (ξ - a))
      else
        0 := by
  rfl

@[simp, grind =]
theorem shiftedGammaPDFReal_of_le {a α β ξ : ℝ} (hξ : a ≤ ξ) :
    shiftedGammaPDFReal a α β ξ =
      β ^ α / Real.Gamma α * (ξ - a) ^ (α - 1) * Real.exp (-β * (ξ - a)) := by
  rw [shiftedGammaPDFReal_def, ite_eq_left hξ]

@[simp, grind =]
theorem shiftedGammaPDFReal_of_lt {a α β ξ : ℝ} (hξ : ξ < a) :
    shiftedGammaPDFReal a α β ξ = 0 := by
  rw [shiftedGammaPDFReal_def, ite_eq_right (not_le.mpr hξ)]

/-- Measurability of `Papers.arxiv_2105_10544.shiftedGammaPDFReal`. -/
@[fun_prop]
theorem measurable_shiftedGammaPDFReal (a α β : ℝ) :
    Measurable (shiftedGammaPDFReal a α β) := by
  unfold shiftedGammaPDFReal
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- For positive shape $\alpha > 0$ and positive rate $\beta > 0$,
`Papers.arxiv_2105_10544.shiftedGammaPDFReal` is everywhere nonnegative. -/
theorem shiftedGammaPDFReal_nonneg {a α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : ℝ) :
    0 ≤ shiftedGammaPDFReal a α β ξ := by
  have hGamma : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [shiftedGammaPDFReal_def]
  split_ifs with hξ
  · have hsub : 0 ≤ ξ - a := sub_nonneg.mpr hξ
    positivity
  · exact le_rfl

private lemma shiftedGamma_map_eq_affine (a α β : ℝ) :
    shiftedGammaMeasure a α β = (gammaMeasure α β).map (fun x ↦ a + 1 * x) := by
  rw [shiftedGammaMeasure_def]
  congr 1; ext x; ring

/-- For positive shape $\alpha > 0$ and positive rate $\beta > 0$,
`Papers.arxiv_2105_10544.shiftedGammaMeasure` is a probability measure. -/
theorem isProbabilityMeasure_shiftedGammaMeasure {a α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (shiftedGammaMeasure a α β) := by
  rw [shiftedGammaMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (isProbabilityMeasure_gammaMeasure hα hβ)

/-- Exact Lebesgue density presentation of `Papers.arxiv_2105_10544.shiftedGammaMeasure`. -/
theorem shiftedGammaMeasure_eq_withDensity (a α β : ℝ) :
    shiftedGammaMeasure a α β =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (shiftedGammaPDFReal a α β ξ)) := by
  rw [shiftedGamma_map_eq_affine, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.map_affine_withDensity_volume _ one_ne_zero]
  refine withDensity_congr_ae (.of_forall fun ξ ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply, abs_one, inv_one, ENNReal.ofReal_one, one_mul,
    div_one]
  congr 1
  rw [gammaPDFReal, shiftedGammaPDFReal_def]
  by_cases hξ : a ≤ ξ
  · rw [ite_eq_left (sub_nonneg.mpr hξ), ite_eq_left hξ, neg_mul]
  · rw [ite_eq_right (fun h ↦ hξ (by linarith)), ite_eq_right hξ]

/-- Mean of the three-parameter shifted Gamma distribution on $[a, \infty)$ for $\alpha, \beta > 0$:
$\int \xi\, \mathrm{d}(\mathrm{Gamma}_{[a, \infty)}(\alpha, \beta))(\xi) = a + \alpha / \beta$. -/
theorem integral_id_shiftedGammaMeasure {a α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ ξ, ξ ∂(shiftedGammaMeasure a α β) = a + α / β := by
  have hprob : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hint : Integrable id (gammaMeasure α β) := by
    have h1 := TauCeti.Probability.integrable_pow_gammaMeasure hα hβ 1
    simp only [pow_one] at h1
    exact h1
  rw [shiftedGamma_map_eq_affine, TauCeti.Probability.integral_id_map_affine hint,
    TauCeti.Probability.integral_id_gammaMeasure hα hβ, one_mul]

/-- Variance of the three-parameter shifted Gamma distribution on $[a, \infty)$ for
$\alpha, \beta > 0$:
$\mathrm{Var}(\mathrm{Gamma}_{[a, \infty)}(\alpha, \beta)) = \alpha / \beta^2$. -/
theorem variance_id_shiftedGammaMeasure {a α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (shiftedGammaMeasure a α β) = α / β ^ 2 := by
  have hprob : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  rw [shiftedGamma_map_eq_affine, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_gammaMeasure hα hβ, one_pow, one_mul]

/-- Generalized Gauss--Laguerre weight exponent correspondence on $[0, \infty)$: under
$\xi(s) = a + s / \beta$ for $\beta > 0$ and $s \ge 0$,
$(\xi(s) - a)^{\alpha - 1} \exp(-\beta (\xi(s) - a)) = \beta^{1 - \alpha} s^{\alpha - 1} \exp(-s)$,
identifying the Laguerre exponent $\alpha_L = \alpha - 1$. -/
theorem shiftedGamma_gaussLaguerre_kernel {a α β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) :
    (a + s / β - a) ^ (α - 1) * Real.exp (-β * (a + s / β - a)) =
      β ^ (1 - α) * s ^ (α - 1) * Real.exp (-s) := by
  have hsub : a + s / β - a = s / β := by ring
  have hexp : -β * (s / β) = -s := by field_simp [hβ.ne']
  have hpow : β ^ (1 - α) * s ^ (α - 1) = s ^ (α - 1) / β ^ (α - 1) := by
    have hneg : 1 - α = -(α - 1) := by ring
    rw [hneg, Real.rpow_neg hβ.le, div_eq_inv_mul]
  rw [hsub, hexp, Real.div_rpow hs hβ.le, hpow]

end ShiftedGamma

/-! ### Concrete numerical benchmarks from the SDOF free, forced, and nonlinear vibration studies -/

section NumericalBenchmarks

/-- Probability-measure verification for Case 1 ($\mathrm{Uniform}(340, 460)$). -/
theorem caseStudy1_isProbabilityMeasure :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 340 460) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Exact mean $\mathbf{E}[\xi] = 400$ for Case 1 ($\mathrm{Uniform}(340, 460)$). -/
theorem caseStudy1_integral_id :
    ∫ ξ, ξ ∂(TauCeti.Probability.uniformMeasure 340 460) = 400 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; norm_num

/-- Exact variance $\mathrm{Var}[\xi] = 1200$ for Case 1 ($\mathrm{Uniform}(340, 460)$). -/
theorem caseStudy1_variance_id :
    variance id (TauCeti.Probability.uniformMeasure 340 460) = 1200 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]; norm_num

/-- Probability-measure verification for Case 2 ($\mathrm{Beta}(2, 5)$ on $[340, 460]$). -/
theorem caseStudy2_isProbabilityMeasure :
    IsProbabilityMeasure (intervalBetaMeasure 340 460 2 5) :=
  isProbabilityMeasure_intervalBetaMeasure (by norm_num) (by norm_num)

/-- Exact mean $\mathbf{E}[\xi] = 2620 / 7$ for Case 2 ($\mathrm{Beta}(2, 5)$ on $[340, 460]$). -/
theorem caseStudy2_integral_id :
    ∫ ξ, ξ ∂(intervalBetaMeasure 340 460 2 5) = 2620 / 7 := by
  rw [integral_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Decimal proximity $|\mathbf{E}[\xi] - 374.3| < 1 / 50$ for Case 2. -/
theorem caseStudy2_integral_id_approx :
    |(∫ ξ, ξ ∂(intervalBetaMeasure 340 460 2 5)) - 374.3| < 1 / 50 := by
  rw [caseStudy2_integral_id]; norm_num

/-- Exact variance $\mathrm{Var}[\xi] = 18000 / 49$ for Case 2 ($\mathrm{Beta}(2, 5)$). -/
theorem caseStudy2_variance_id :
    variance id (intervalBetaMeasure 340 460 2 5) = 18000 / 49 := by
  rw [variance_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Decimal proximity $|\mathrm{Var}[\xi] - 367.3| < 1 / 20$ for Case 2. -/
theorem caseStudy2_variance_id_approx :
    |variance id (intervalBetaMeasure 340 460 2 5) - 367.3| < 1 / 20 := by
  rw [caseStudy2_variance_id]; norm_num

/-- Gauss--Jacobi weight identity for Case 2 ($a = 340$, $b = 460$, $\alpha = 2$, $\beta = 5$),
confirming $\alpha_J = 4$ and $\beta_J = 1$. -/
theorem caseStudy2_gaussJacobi_exponents {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (400 + 60 * s - 340) ^ (1 : ℝ) * (460 - (400 + 60 * s)) ^ (4 : ℝ) =
      (60 : ℝ) ^ (5 : ℝ) * (1 - s) ^ (4 : ℝ) * (1 + s) ^ (1 : ℝ) := by
  have h := intervalBeta_gaussJacobi_kernel (a := 340) (b := 460) (s := s) (by norm_num) hs 2 5
  norm_num at h ⊢; exact h

/-- Probability-measure verification for Case 3 ($\mathrm{Gamma}(10, 1 / 10)$). -/
theorem caseStudy3_isProbabilityMeasure :
    IsProbabilityMeasure (shiftedGammaMeasure 340 10 (1 / 10)) :=
  isProbabilityMeasure_shiftedGammaMeasure (by norm_num) (by norm_num)

/-- Exact mean $\mathbf{E}[\xi] = 440$ for Case 3 ($\mathrm{Gamma}(10, 1 / 10)$). -/
theorem caseStudy3_integral_id :
    ∫ ξ, ξ ∂(shiftedGammaMeasure 340 10 (1 / 10)) = 440 := by
  rw [integral_id_shiftedGammaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Exact variance $\mathrm{Var}[\xi] = 1000$ for Case 3 ($\mathrm{Gamma}(10, 1 / 10)$). -/
theorem caseStudy3_variance_id :
    variance id (shiftedGammaMeasure 340 10 (1 / 10)) = 1000 := by
  rw [variance_id_shiftedGammaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Probability-measure verification for the forced-vibration amplitude ($\mathrm{Beta}(2, 5)$ on
$[51, 69]$). -/
theorem forcedAmpBeta_isProbabilityMeasure :
    IsProbabilityMeasure (intervalBetaMeasure 51 69 2 5) :=
  isProbabilityMeasure_intervalBetaMeasure (by norm_num) (by norm_num)

/-- Exact mean $\mathbf{E}[\xi^2] = 393 / 7$ for the forced-vibration amplitude. -/
theorem forcedAmpBeta_integral_id :
    ∫ ξ, ξ ∂(intervalBetaMeasure 51 69 2 5) = 393 / 7 := by
  rw [integral_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Decimal proximity $|\mathbf{E}[\xi^2] - 56.14| < 1 / 200$ for the forced-vibration amplitude. -/
theorem forcedAmpBeta_integral_id_approx :
    |(∫ ξ, ξ ∂(intervalBetaMeasure 51 69 2 5)) - 56.14| < 1 / 200 := by
  rw [forcedAmpBeta_integral_id]; norm_num

/-- Exact variance $\mathrm{Var}[\xi^2] = 405 / 49$ for the forced-vibration amplitude. -/
theorem forcedAmpBeta_variance_id :
    variance id (intervalBetaMeasure 51 69 2 5) = 405 / 49 := by
  rw [variance_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Decimal proximity $|\mathrm{Var}[\xi^2] - 8.265| < 1 / 2000$ for the forced-vibration
amplitude. -/
theorem forcedAmpBeta_variance_id_approx :
    |variance id (intervalBetaMeasure 51 69 2 5) - 8.265| < 1 / 2000 := by
  rw [forcedAmpBeta_variance_id]; norm_num

/-- Evaluation of `Papers.arxiv_2105_10544.jointProductCDF` at $\xi = (400, 69)$ for the
two-dimensional
forced-vibration law $\mathrm{Uniform}(340, 460) \otimes \mathrm{Beta}_{[51, 69]}(2, 5)$. -/
theorem forcedAmpBeta_jointProductCDF_midpoint :
    jointProductCDF
        ![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5]
        ![400, 69] = 1 / 2 := by
  have hprob : ∀ j : Fin 2, IsProbabilityMeasure
      (![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5] j) := by
    intro j; fin_cases j
    · exact caseStudy1_isProbabilityMeasure
    · exact forcedAmpBeta_isProbabilityMeasure
  rw [jointProductCDF_eq_prod_cdf, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcdf0 : cdf (TauCeti.Probability.uniformMeasure 340 460) 400 = 1 / 2 := by
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
  have hcdf1 : cdf (intervalBetaMeasure 51 69 2 5) 69 = 1 := by
    have hbprob : IsProbabilityMeasure (betaMeasure 2 5) :=
      isProbabilityMeasureBeta (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < 69 - 51 := by norm_num
    rw [intervalBetaMeasure_def, TauCeti.Probability.cdf_map_affine_of_pos hpos]
    have harg : (69 - 51) / (69 - 51 : ℝ) = 1 := by norm_num
    rw [harg, cdf_eq_real]
    have hcongr : (Set.Iic (1 : ℝ) : Set ℝ) =ᵐ[betaMeasure 2 5] Set.univ := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 2 5] with x hx
      simp [hx.2]
    rw [measureReal_congr hcongr, probReal_univ]
  rw [hcdf0, hcdf1]; norm_num

/-- Concrete intended-domain verification of
`Papers.arxiv_2105_10544.integral_mcSampleVariance_pi` for
$N = 10^6$ independent Monte Carlo realizations from the two-dimensional forced-vibration product
law $\mu = \mathrm{Uniform}(340, 460) \otimes \mathrm{Beta}_{[51, 69]}(2, 5)$ applied to the first
coordinate stiffness observable $z(t, \xi) = \xi_0$. -/
theorem forcedAmpBeta_mcSampleVariance_stiffness_million :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi ![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5]
    let P : Measure (Fin (10 ^ 6) → Fin 2 → ℝ) := Measure.pi fun _ ↦ μ
    ∫ ω, mcSampleVariance (fun _ (ξ : Fin 2 → ℝ) ↦ ξ 0) 0 (fun i ↦ ω i) ∂P = 1200 := by
  intro μ P
  have hmarg : ∀ j : Fin 2, IsProbabilityMeasure
      (![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5] j) := by
    intro j; fin_cases j
    · exact caseStudy1_isProbabilityMeasure
    · exact forcedAmpBeta_isProbabilityMeasure
  have hμprob : IsProbabilityMeasure μ := inferInstance
  have hPprob : IsProbabilityMeasure P := inferInstance
  have hX : ∀ i : Fin (10 ^ 6), HasLaw (fun ω : Fin (10 ^ 6) → Fin 2 → ℝ ↦ ω i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin (10 ^ 6) ↦ μ) i).hasLaw
  have hindep : Pairwise fun i j : Fin (10 ^ 6) ↦
      (fun ω : Fin (10 ^ 6) → Fin 2 → ℝ ↦ ω i) ⟂ᵢ[P] (fun ω ↦ ω j) := fun _ _ hij ↦
    (iIndepFun_pi (μ := fun _ : Fin (10 ^ 6) ↦ μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij
  have heval0 : HasLaw (fun ξ : Fin 2 → ℝ ↦ ξ 0)
      (TauCeti.Probability.uniformMeasure 340 460) μ :=
    (measurePreserving_eval
      ![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5] 0).hasLaw
  have hmem0 : MemLp id 2 (TauCeti.Probability.uniformMeasure 340 460) :=
    memLp_of_bounded
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Set.Ioc_subset_Icc_self h)
      measurable_id.aestronglyMeasurable 2
  have hz : MemLp (fun ξ : Fin 2 → ℝ ↦ ξ 0) 2 μ := heval0.memLp_fun_comp hmem0
  rw [integral_mcSampleVariance_pi (by norm_num : 2 ≤ 10 ^ 6) hX hz hindep,
    heval0.variance_eq, caseStudy1_variance_id]

/-- Probability-measure verification for the Duffing nonlinearity parameter $\rho$
($\mathrm{Uniform}(-30, -20)$). -/
theorem duffingRhoUniform_isProbabilityMeasure :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-30) (-20)) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Exact mean $\mathbf{E}[\xi^2] = -25$ for the Duffing nonlinearity parameter
($\mathrm{Uniform}(-30, -20)$). -/
theorem duffingRhoUniform_integral_id :
    ∫ ξ, ξ ∂(TauCeti.Probability.uniformMeasure (-30) (-20)) = -25 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; norm_num

/-- Exact variance $\mathrm{Var}[\xi^2] = 25 / 3$ for the Duffing nonlinearity parameter
($\mathrm{Uniform}(-30, -20)$). -/
theorem duffingRhoUniform_variance_id :
    variance id (TauCeti.Probability.uniformMeasure (-30) (-20)) = 25 / 3 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]; norm_num

/-- Decimal proximity $|\mathrm{Var}[\xi^2] - 8.333| < 1 / 2000$ for the Duffing nonlinearity
parameter. -/
theorem duffingRhoUniform_variance_id_approx :
    |variance id (TauCeti.Probability.uniformMeasure (-30) (-20)) - 8.333| < 1 / 2000 := by
  rw [duffingRhoUniform_variance_id]; norm_num

end NumericalBenchmarks

end Papers.arxiv_2105_10544

end
