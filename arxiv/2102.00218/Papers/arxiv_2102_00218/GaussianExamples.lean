module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pakman, Amin Nejatbakhsh, Dar Gilboa,
   Abdullah Makkeh, Luca Mazzucato, Michael Wibral, Elad Schneidman, "Estimating the Unique
   Information of Continuous Variables", arXiv:2102.00218 (v5),
   https://arxiv.org/abs/2102.00218. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00218.CopulaParametrization
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.Copula.Gaussian
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Gaussian Examples and Exact Trivariate BROJA Unique Information

This module formalizes the Gaussian examples from Section 4 and Appendix B of `arXiv:2102.00218`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_00218.gaussianCopulaDensity_eq_appendixB`,
  `Papers.arxiv_2102_00218.gaussianCondCdf`,
  `Papers.arxiv_2102_00218.gaussianCondInvCdf`,
  `Papers.arxiv_2102_00218.hasDerivAt_gaussianCondCdf`:
  Appendix B bivariate Gaussian copula density formula, conditional CDF `h(u₂, u₁)`, conditional
  inverse CDF `h⁻¹(v, u₁)`, derivative wrt `u₂`, and two-sided inverse identities on `(0, 1)`.
* `Papers.arxiv_2102_00218.trivariateCorrMatrix`,
  `Papers.arxiv_2102_00218.stdTrivariateGaussian`,
  `Papers.arxiv_2102_00218.stdTrivariateGaussianPDF`,
  `Papers.arxiv_2102_00218.mutualInfo_bivariateStdNormal`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne_stdTrivariateGaussian`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoTwo_stdTrivariateGaussian`:
  exact Section 4 3D Gaussian BROJA unique information formulas (Barrett 2015).
* `Papers.arxiv_2102_00218.paperLine839Formula`,
  `Papers.arxiv_2102_00218.paperLine839_neg_formula_erratum`,
  `Papers.arxiv_2102_00218.paperLine839_false_neg_zero`,
  `Papers.arxiv_2102_00218.brojaDensityFamily_min_not_attained_gaussian`:
  disproofs of the missing absolute-value condition at line 839 and of density-level infimum
  attainment in `brojaDensityFamily` (line 336).
-/

public section

namespace Papers.arxiv_2102_00218

open Filter Function MeasureTheory InformationTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section AppendixBGaussianCopula

/-- **Appendix B (`app:gaussian_copula`)**: closed-form bivariate Gaussian copula density formula
on `θ ∈ (-1, 1)` and `(u₁, u₂) ∈ (0, 1)²`. -/
theorem gaussianCopulaDensity_eq_appendixB {θ u₁ u₂ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianCopulaDensity θ u₁ u₂ =
      let x₁ := (gaussianReal 0 1).quantile u₁
      let x₂ := (gaussianReal 0 1).quantile u₂
      (1 / Real.sqrt (1 - θ ^ 2)) *
        Real.exp (-(θ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - 2 * θ * x₁ * x₂) / (2 * (1 - θ ^ 2))) := by
  rw [gaussianCopulaDensity_of_mem_Ioo hθ hu₁ hu₂, one_div]

/-- Conditional CDF `h(u₂, u₁) = ∂C(u₁, u₂) / ∂u₁` for the bivariate Gaussian copula with
correlation `θ ∈ (-1, 1)`, evaluated via `Φ((Φ⁻¹(u₂) - θ Φ⁻¹(u₁)) / √(1 - θ²))`. -/
noncomputable def gaussianCondCdf (θ u₂ u₁ : ℝ) : ℝ :=
  let x₁ := (gaussianReal 0 1).quantile u₁
  let x₂ := (gaussianReal 0 1).quantile u₂
  cdf (gaussianReal 0 1) ((x₂ - θ * x₁) / Real.sqrt (1 - θ ^ 2))

/-- Definitional unfolding of `gaussianCondCdf`. -/
theorem gaussianCondCdf_def (θ u₂ u₁ : ℝ) :
    gaussianCondCdf θ u₂ u₁ =
      let x₁ := (gaussianReal 0 1).quantile u₁
      let x₂ := (gaussianReal 0 1).quantile u₂
      cdf (gaussianReal 0 1) ((x₂ - θ * x₁) / Real.sqrt (1 - θ ^ 2)) :=
  (rfl)

/-- Application formula for `gaussianCondCdf`. -/
@[simp, grind =]
theorem gaussianCondCdf_apply (θ u₂ u₁ : ℝ) :
    gaussianCondCdf θ u₂ u₁ =
      cdf (gaussianReal 0 1)
        (((gaussianReal 0 1).quantile u₂ - θ * (gaussianReal 0 1).quantile u₁) /
          Real.sqrt (1 - θ ^ 2)) :=
  (rfl)

/-- Conditional inverse CDF `h⁻¹(v, u₁)` for the bivariate Gaussian copula with correlation `θ`,
given by `Φ(√(1 - θ²) Φ⁻¹(v) + θ Φ⁻¹(u₁))`. -/
noncomputable def gaussianCondInvCdf (θ v u₁ : ℝ) : ℝ :=
  let x₁ := (gaussianReal 0 1).quantile u₁
  let z := (gaussianReal 0 1).quantile v
  cdf (gaussianReal 0 1) (Real.sqrt (1 - θ ^ 2) * z + θ * x₁)

/-- Definitional unfolding of `gaussianCondInvCdf`. -/
theorem gaussianCondInvCdf_def (θ v u₁ : ℝ) :
    gaussianCondInvCdf θ v u₁ =
      let x₁ := (gaussianReal 0 1).quantile u₁
      let z := (gaussianReal 0 1).quantile v
      cdf (gaussianReal 0 1) (Real.sqrt (1 - θ ^ 2) * z + θ * x₁) :=
  (rfl)

/-- Application formula for `gaussianCondInvCdf`. -/
@[simp, grind =]
theorem gaussianCondInvCdf_apply (θ v u₁ : ℝ) :
    gaussianCondInvCdf θ v u₁ =
      cdf (gaussianReal 0 1)
        (Real.sqrt (1 - θ ^ 2) * (gaussianReal 0 1).quantile v +
          θ * (gaussianReal 0 1).quantile u₁) :=
  (rfl)

/-- Every value of `gaussianCondCdf` lies in `(0, 1)`. -/
theorem gaussianCondCdf_mem_Ioo (θ u₂ u₁ : ℝ) :
    gaussianCondCdf θ u₂ u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
  cdf_gaussianReal_zero_one_mem_Ioo _

/-- Every value of `gaussianCondInvCdf` lies in `(0, 1)`. -/
theorem gaussianCondInvCdf_mem_Ioo (θ v u₁ : ℝ) :
    gaussianCondInvCdf θ v u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
  cdf_gaussianReal_zero_one_mem_Ioo _

/-- Left inversion of `gaussianCondCdf θ · u₁` by `gaussianCondInvCdf θ · u₁` on `(0, 1)`. -/
theorem gaussianCondInvCdf_gaussianCondCdf {θ u₂ u₁ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianCondInvCdf θ (gaussianCondCdf θ u₂ u₁) u₁ = u₂ := by
  have hs : Real.sqrt (1 - θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [hθ.1, hθ.2])).ne'
  rw [gaussianCondInvCdf_apply, gaussianCondCdf_apply, quantile_cdf_gaussianReal_zero_one]
  rw [mul_div_cancel₀ _ hs, sub_add_cancel, cdf_quantile_gaussianReal_zero_one hu₂]

/-- Right inversion of `gaussianCondCdf θ · u₁` by `gaussianCondInvCdf θ · u₁` on `(0, 1)`. -/
theorem gaussianCondCdf_gaussianCondInvCdf {θ v u₁ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianCondCdf θ (gaussianCondInvCdf θ v u₁) u₁ = v := by
  have hs : Real.sqrt (1 - θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [hθ.1, hθ.2])).ne'
  rw [gaussianCondCdf_apply, gaussianCondInvCdf_apply, quantile_cdf_gaussianReal_zero_one]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hs, cdf_quantile_gaussianReal_zero_one hv]

private lemma hasDerivAt_quantile_gaussianReal_zero_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (gaussianReal 0 1).quantile
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u))⁻¹ u := by
  have hcontOn : ContinuousOn (gaussianReal 0 1).quantile (Set.Ioo (0 : ℝ) 1) :=
    (gaussianReal 0 1).continuousOn_quantile
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
  have hcontAt : ContinuousAt (gaussianReal 0 1).quantile u :=
    hcontOn.continuousAt (isOpen_Ioo.mem_nhds hu)
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u)) ((gaussianReal 0 1).quantile u) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _
  have hpdf_ne : gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hfg : ∀ᶠ y in nhds u, cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile y) = y :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hu) fun _ hy ↦
      cdf_quantile_gaussianReal_zero_one hy
  exact HasDerivAt.of_local_left_inverse hcontAt hcdf hpdf_ne hfg

/-- For `θ ∈ (-1, 1)` and `u₁, u₂ ∈ (0, 1)`, the `u₂`-derivative of `gaussianCondCdf θ u₂ u₁` is
the bivariate Gaussian copula density `gaussianCopulaDensity θ u₁ u₂`. -/
theorem hasDerivAt_gaussianCondCdf {θ u₁ u₂ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ gaussianCondCdf θ t u₁) (gaussianCopulaDensity θ u₁ u₂) u₂ := by
  set x₁ := (gaussianReal 0 1).quantile u₁
  set x₂ := (gaussianReal 0 1).quantile u₂
  set s := Real.sqrt (1 - θ ^ 2)
  have h1θ : 0 < 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1θ
  have hs_sq : s ^ 2 = 1 - θ ^ 2 := Real.sq_sqrt h1θ.le
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - θ * x₁) / s) (1 / s) x₂ :=
    ((hasDerivAt_id x₂).sub_const (θ * x₁)).div_const s
  have hcomp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((x₂ - θ * x₁) / s)).comp x₂ hlin
  have hderiv := hcomp.comp u₂ (hasDerivAt_quantile_gaussianReal_zero_one hu₂)
  change HasDerivAt (fun t ↦ gaussianCondCdf θ t u₁) _ u₂ at hderiv
  convert hderiv using 1
  rw [gaussianCopulaDensity_of_mem_Ioo hθ hu₁ hu₂]
  change _ =
    gaussianPDFReal 0 1 ((x₂ - θ * x₁) / s) * (1 / s) * (gaussianPDFReal 0 1 x₂)⁻¹
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hlin_sq : ((x₂ - θ * x₁) / s) ^ 2 / 2 = (x₂ - θ * x₁) ^ 2 / (2 * (1 - θ ^ 2)) := by
    rw [div_pow, hs_sq, div_div, mul_comm (1 - θ ^ 2) 2]
  rw [hlin_sq]
  have hexp :
      Real.exp (-((x₂ - θ * x₁) ^ 2 / (2 * (1 - θ ^ 2)))) * (Real.exp (-(x₂ ^ 2 / 2)))⁻¹ =
        Real.exp (-(θ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - 2 * θ * x₁ * x₂) / (2 * (1 - θ ^ 2))) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    have h2θ : 2 - θ ^ 2 * 2 ≠ 0 := by linarith
    field_simp [h1θ.ne', h2θ]
    ring
  calc s⁻¹ * Real.exp (-(θ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - 2 * θ * x₁ * x₂) / (2 * (1 - θ ^ 2)))
      = s⁻¹ * (Real.exp (-((x₂ - θ * x₁) ^ 2 / (2 * (1 - θ ^ 2)))) *
          (Real.exp (-(x₂ ^ 2 / 2)))⁻¹) := by rw [hexp]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x₂ - θ * x₁) ^ 2 / (2 * (1 - θ ^ 2)))) *
          (1 / s) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x₂ ^ 2 / 2)))⁻¹ := by
        rw [mul_inv]; field_simp [hpi, hs_pos.ne']

end AppendixBGaussianCopula

section GaussianPID

/-- Standard `3 × 3` correlation matrix for `(Y, X₁, X₂)` with target-source correlations `ρ₁, ρ₂`
and source-source correlation `ρ₁₂`. -/
def trivariateCorrMatrix (ρ₁ ρ₂ ρ₁₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, ρ₁, ρ₂; ρ₁, 1, ρ₁₂; ρ₂, ρ₁₂, 1]

/-- Definitional unfolding of `trivariateCorrMatrix`. -/
theorem trivariateCorrMatrix_def (ρ₁ ρ₂ ρ₁₂ : ℝ) :
    trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂ = !![1, ρ₁, ρ₂; ρ₁, 1, ρ₁₂; ρ₂, ρ₁₂, 1] :=
  (rfl)

/-- `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is symmetric (`IsHermitian`). -/
theorem trivariateCorrMatrix_isHermitian (ρ₁ ρ₂ ρ₁₂ : ℝ) :
    (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]

/-- Exact determinant of `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂`. -/
theorem trivariateCorrMatrix_det (ρ₁ ρ₂ ρ₁₂ : ℝ) :
    (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det =
      1 - ρ₁ ^ 2 - ρ₂ ^ 2 - ρ₁₂ ^ 2 + 2 * ρ₁ * ρ₂ * ρ₁₂ := by
  rw [trivariateCorrMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A `3 × 3` correlation matrix `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is positive definite whenever
`ρ₁ ∈ (-1, 1)` and its determinant is strictly positive. -/
theorem posDef_trivariateCorrMatrix_of_det_pos {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) (hdet : 0 < (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det) :
    (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨trivariateCorrMatrix_isHermitian ρ₁ ρ₂ ρ₁₂, fun x hx ↦ ?_⟩
  set u := 1 - ρ₁ ^ 2
  set D := (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det
  have hu : 0 < u := by nlinarith [hρ₁.1, hρ₁.2]
  have hquad :
      u * (star x ⬝ᵥ (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).mulVec x) =
        u * (x 0 + ρ₁ * x 1 + ρ₂ * x 2) ^ 2 +
          (u * x 1 + (ρ₁₂ - ρ₁ * ρ₂) * x 2) ^ 2 + D * x 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
      trivariateCorrMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show D = 1 - ρ₁ ^ 2 - ρ₂ ^ 2 - ρ₁₂ ^ 2 + 2 * ρ₁ * ρ₂ * ρ₁₂ from
      trivariateCorrMatrix_det ρ₁ ρ₂ ρ₁₂]
    dsimp only [u]; ring
  have hpos_prod : 0 < u * (star x ⬝ᵥ (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).mulVec x) := by
    rw [hquad]
    have hnn1 : 0 ≤ u * (x 0 + ρ₁ * x 1 + ρ₂ * x 2) ^ 2 :=
      mul_nonneg hu.le (sq_nonneg _)
    have hnn2 : 0 ≤ (u * x 1 + (ρ₁₂ - ρ₁ * ρ₂) * x 2) ^ 2 := sq_nonneg _
    have hnn3 : 0 ≤ D * x 2 ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
    by_cases hx2 : x 2 ≠ 0
    · have : 0 < D * x 2 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx2)
      linarith
    · push Not at hx2
      by_cases hx1 : x 1 ≠ 0
      · have : 0 < (u * x 1 + (ρ₁₂ - ρ₁ * ρ₂) * x 2) ^ 2 := by
          rw [hx2, mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero hu.ne' hx1)
        linarith
      · push Not at hx1
        have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i; fin_cases i <;> assumption
        have : 0 < u * (x 0 + ρ₁ * x 1 + ρ₂ * x 2) ^ 2 := by
          rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero]
          exact mul_pos hu (sq_pos_of_ne_zero hx0)
        linarith
  exact (mul_pos_iff_of_pos_left hu).mp hpos_prod

/-- Standard centered trivariate Gaussian measure on `ℝ × ℝ × ℝ` with correlation matrix
`trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂`. -/
noncomputable def stdTrivariateGaussian (ρ₁ ρ₂ ρ₁₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (multivariateGaussian 0 (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)).map
    fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2)

/-- Definitional unfolding of `stdTrivariateGaussian`. -/
theorem stdTrivariateGaussian_def (ρ₁ ρ₂ ρ₁₂ : ℝ) :
    stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂ =
      (multivariateGaussian 0 (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)).map
        fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2) :=
  (rfl)

/-- Every `stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` is a Borel probability measure on `ℝ × ℝ × ℝ`. -/
scoped instance instIsProbabilityMeasureStdTrivariateGaussian (ρ₁ ρ₂ ρ₁₂ : ℝ) :
    IsProbabilityMeasure (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂) := by
  rw [stdTrivariateGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma stdTrivariateGaussian_submatrix_bivariate {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) (f : Fin 2 → Fin 3)
    (ρ : ℝ) (hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix f f = corrMatrix ρ) :
    (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (fun p : ℝ × ℝ × ℝ ↦
      let z : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]
      (z (f 0), z (f 1))) = bivariateStdNormal ρ := by
  rw [stdTrivariateGaussian_def, bivariateStdNormal_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 3)) hS f
  rw [hsub] at hcomp
  have h0 : (WithLp.toLp 2 fun k : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 3)).ofLp (f k)) = 0 := by
    ext k; rfl
  rw [h0] at hcomp
  have hm := congrArg
    (Measure.map fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0, w 1)) hcomp
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hm
  have hfun :
      (fun p : ℝ × ℝ × ℝ ↦
        let z : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]
        (z (f 0), z (f 1))) ∘ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2)) =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0, w 1)) ∘
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 fun k ↦ x (f k)) := by
    funext x
    have hidx : ∀ k : Fin 3, (![x 0, x 1, x 2] k) = x k := fun k ↦ by fin_cases k <;> rfl
    simp [hidx]
  rw [hfun]
  exact hm

/-- When `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is positive semidefinite, the `(Y, X₁)` marginal of
`stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` is `bivariateStdNormal ρ₁`. -/
theorem map_fst_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) :
    (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (fun p ↦ (p.1, p.2.1)) = bivariateStdNormal ρ₁ := by
  have hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix ![0, 1] ![0, 1] = corrMatrix ρ₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
  simpa using stdTrivariateGaussian_submatrix_bivariate hS ![0, 1] ρ₁ hsub

/-- When `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is positive semidefinite, the `(Y, X₂)` marginal of
`stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` is `bivariateStdNormal ρ₂`. -/
theorem map_snd_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) :
    (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (fun p ↦ (p.1, p.2.2)) = bivariateStdNormal ρ₂ := by
  have hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix ![0, 2] ![0, 2] = corrMatrix ρ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
  simpa using stdTrivariateGaussian_submatrix_bivariate hS ![0, 2] ρ₂ hsub

/-- When `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is positive semidefinite, the `(X₁, X₂)` marginal of
`stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` is `bivariateStdNormal ρ₁₂`. -/
theorem map_sources_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) :
    (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (fun p ↦ (p.2.1, p.2.2)) =
      bivariateStdNormal ρ₁₂ := by
  have hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix ![1, 2] ![1, 2] = corrMatrix ρ₁₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
  simpa using stdTrivariateGaussian_submatrix_bivariate hS ![1, 2] ρ₁₂ hsub

/-- Swapping sources `(Y, X₁, X₂) ↦ (Y, X₂, X₁)` on `stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` yields
`stdTrivariateGaussian ρ₂ ρ₁ ρ₁₂`. -/
theorem map_swapSourcesEquiv_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) :
    (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (swapSourcesEquiv ℝ ℝ ℝ) =
      stdTrivariateGaussian ρ₂ ρ₁ ρ₁₂ := by
  have hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix ![0, 2, 1] ![0, 2, 1] =
      trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
  have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 3)) hS ![0, 2, 1]
  rw [hsub] at hcomp
  have h0 : (WithLp.toLp 2 fun k : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)).ofLp (![0, 2, 1] k)) =
      0 := by ext k; rfl
  rw [h0] at hcomp
  have hm := congrArg
    (Measure.map fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, w 1, w 2)) hcomp
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hm
  have hfun :
      (⇑(swapSourcesEquiv ℝ ℝ ℝ)) ∘ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2)) =
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, w 1, w 2)) ∘
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 fun k ↦ x (![0, 2, 1] k)) := by
    funext x; simp [swapSourcesEquiv_apply]
  rw [stdTrivariateGaussian_def, stdTrivariateGaussian_def,
    Measure.map_map (swapSourcesEquiv ℝ ℝ ℝ).measurable (by fun_prop), hfun]
  exact hm

private def euclideanFinTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma klDiv_map_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Mutual information of a standard bivariate Gaussian law with correlation `ρ ∈ (-1, 1)` equals
`ENNReal.ofReal (-1 / 2 * Real.log (1 - ρ ^ 2))`. -/
theorem mutualInfo_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    mutualInfo (bivariateStdNormal ρ) = ENNReal.ofReal (-1 / 2 * Real.log (1 - ρ ^ 2)) := by
  have hcorr0 : corrMatrix 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hprod :
      (bivariateStdNormal ρ).fst.prod (bivariateStdNormal ρ).snd =
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
          euclideanFinTwoEquivProd := by
    rw [fst_bivariateStdNormal_of_mem_Ioo hρ, snd_bivariateStdNormal_of_mem_Ioo hρ,
      ← bivariateStdNormal_zero, bivariateStdNormal_def, hcorr0]
    rfl
  have hstd :
      bivariateStdNormal ρ =
        (multivariateGaussian 0 (corrMatrix ρ)).map euclideanFinTwoEquivProd :=
    bivariateStdNormal_def ρ
  rw [mutualInfo_def, hprod, hstd, klDiv_map_measurableEquiv]
  have hpd_rho : (corrMatrix ρ).PosDef := posDef_corrMatrix_iff.mpr (abs_lt.mpr hρ)
  rw [klDiv_multivariateGaussian_same_mean 0 hpd_rho Matrix.PosDef.one]
  simp only [Matrix.det_one, inv_one, Matrix.one_mul, trace_corrMatrix, det_corrMatrix,
    Fintype.card_fin, Nat.cast_ofNat]
  norm_num

private lemma stdTrivariateGaussian_witness_of_abs_le {ρ₁ ρ₂ : ℝ}
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) (hle : |ρ₁| ≤ |ρ₂|) :
    let α : ℝ := if ρ₂ = 0 then 0 else ρ₁ / ρ₂
    (trivariateCorrMatrix ρ₁ ρ₂ α).PosSemidef ∧
      condIndepMutualInfo (stdTrivariateGaussian ρ₁ ρ₂ α) = 0 := by
  intro α
  have h1ρ₂ : 0 ≤ 1 - ρ₂ ^ 2 := by nlinarith [hρ₂.1, hρ₂.2]
  have hα_sq : α ^ 2 ≤ 1 := by
    dsimp [α]
    split_ifs with h0
    · norm_num
    · have : |ρ₁ / ρ₂| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr h0)]; exact hle
      nlinarith [abs_nonneg (ρ₁ / ρ₂), sq_abs (ρ₁ / ρ₂)]
  have h1α : 0 ≤ 1 - α ^ 2 := by linarith
  have hρα : ρ₂ * α = ρ₁ := by
    dsimp [α]
    split_ifs with h0
    · have : ρ₁ = 0 := abs_eq_zero.mp (le_antisymm (hle.trans (by simp [h0])) (abs_nonneg _))
      simp [h0, this]
    · exact mul_div_cancel₀ _ h0
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (1 - ρ₂ ^ 2), 0, ρ₂; 0, Real.sqrt (1 - α ^ 2), α; 0, 0, 1]
  have hLLt : L * 1 * L.transpose = trivariateCorrMatrix ρ₁ ρ₂ α := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply,
        Fin.sum_univ_three, Matrix.cons_val_one, mul_zero, add_zero, zero_mul, zero_add,
        one_mul, mul_one, Matrix.cons_val, trivariateCorrMatrix_def, L]
    · nlinarith [Real.mul_self_sqrt h1ρ₂]
    · exact hρα
    · linarith [hρα]
    · nlinarith [Real.mul_self_sqrt h1α]
  have hS_psd : (trivariateCorrMatrix ρ₁ ρ₂ α).PosSemidef := by
    rw [← hLLt]
    exact (Matrix.PosSemidef.one (n := Fin 3) (R := ℝ)).mul_mul_conjTranspose_same L
  refine ⟨hS_psd, ?_⟩
  let P : Measure (EuclideanSpace ℝ (Fin 3)) := multivariateGaussian 0 1
  let A : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ α * z 2 + Real.sqrt (1 - α ^ 2) * z 1
  let B : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ z 2
  let N : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ z 0
  let g : ℝ × ℝ → ℝ := fun p ↦ ρ₂ * p.1 + Real.sqrt (1 - ρ₂ ^ 2) * p.2
  have hind0 :
      IndepFun (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
        (fun z (i : {i : Fin 3 // i ≠ 0}) ↦ z i.1) P :=
    (indepFun_eval_rest_multivariateGaussian_iff (0 : EuclideanSpace ℝ (Fin 3))
      Matrix.PosSemidef.one 0).mpr fun i hi ↦ Matrix.one_apply_ne hi
  let φ : ({i : Fin 3 // i ≠ 0} → ℝ) → ℝ × ℝ :=
    fun r ↦ (α * r ⟨2, by decide⟩ + Real.sqrt (1 - α ^ 2) * r ⟨1, by decide⟩, r ⟨2, by decide⟩)
  have hφ_m : Measurable φ := by fun_prop
  have hind : IndepFun N (fun z ↦ (A z, B z)) P := hind0.comp measurable_id hφ_m
  have hcmi_rv : condMutualInfoRV (fun z ↦ g (B z, N z)) A B P = 0 := by
    rw [condMutualInfoRV_comm (by fun_prop) (by fun_prop) (by fun_prop)]
    exact condMutualInfoRV_eq_zero_of_indepFun_of_comp (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) hind
  have hmap_L :
      P.map (fun z ↦ (g (B z, N z), A z, B z)) = stdTrivariateGaussian ρ₁ ρ₂ α := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 3)) Matrix.PosSemidef.one L 0
    have h0L : (L.toEuclideanLin 0 + 0 : EuclideanSpace ℝ (Fin 3)) = 0 := by simp
    rw [h0L, hLLt] at haff
    have hcoord :
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ (g (B z, N z), A z, B z)) =
          (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, w 1, w 2)) ∘
            (fun z : EuclideanSpace ℝ (Fin 3) ↦ L.toEuclideanLin z + 0) := by
      ext z
      · simp [g, B, N, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · simp [A, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · simp [B, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hcoord, ← Measure.map_map (by fun_prop) (by fun_prop), haff, stdTrivariateGaussian_def]
  have hzero : condIndepMutualInfo (P.map fun z ↦ (g (B z, N z), A z, B z)) = 0 := by
    rw [condIndepMutualInfo_map_eq_condMutualInfoRV (by fun_prop) (by fun_prop) (by fun_prop),
      hcmi_rv]
  convert hzero using 2
  exact hmap_L.symm

/-- **Exact 3D Gaussian BROJA Unique Information (`U₁`)** (Barrett 2015, repaired form of line 839):
for any valid centered 3D Gaussian correlation matrix with `ρ₁, ρ₂ ∈ (-1, 1)`,
`U(Y : X₁ \ X₂) = (1 / 2) * log ((1 - ρ₂²) / (1 - ρ₁²))` when `|ρ₂| < |ρ₁|`, and `0` otherwise. -/
theorem brojaUniqueInfoOne_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) :
    brojaUniqueInfoOne (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂) =
      ENNReal.ofReal
        (if |ρ₂| < |ρ₁| then (1 / 2) * Real.log ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2)) else 0) := by
  have hmarg₁ : (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (fun p ↦ (p.1, p.2.1)) =
      bivariateStdNormal ρ₁ := map_fst_stdTrivariateGaussian hS
  have hmarg₂ : (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂).map (fun p ↦ (p.1, p.2.2)) =
      bivariateStdNormal ρ₂ := map_snd_stdTrivariateGaussian hS
  refine le_antisymm ?_ ?_
  · split_ifs with hlt
    · have hρ₁_ne : ρ₁ ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hlt
        exact absurd hlt (not_lt_of_ge (abs_nonneg _))
      let β := ρ₂ / ρ₁
      have hβ_le : |ρ₂| ≤ |ρ₁| := hlt.le
      obtain ⟨hS'_psd, hcmi_sw⟩ := stdTrivariateGaussian_witness_of_abs_le hρ₁ hβ_le
      simp only [hρ₁_ne, ↓reduceIte] at hS'_psd hcmi_sw
      have hS_opt_psd : (trivariateCorrMatrix ρ₁ ρ₂ β).PosSemidef := by
        have hsub : (trivariateCorrMatrix ρ₂ ρ₁ β).submatrix ![0, 2, 1] ![0, 2, 1] =
            trivariateCorrMatrix ρ₁ ρ₂ β := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
        rw [← hsub]
        exact hS'_psd.submatrix ![0, 2, 1]
      let q := stdTrivariateGaussian ρ₁ ρ₂ β
      have hq_mem : q ∈ brojaFamily (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂) :=
        mem_brojaFamily_iff.mpr ⟨inferInstance,
          (map_fst_stdTrivariateGaussian hS_opt_psd).trans hmarg₁.symm,
          (map_snd_stdTrivariateGaussian hS_opt_psd).trans hmarg₂.symm⟩
      have hq_sw : q.map (swapSourcesEquiv ℝ ℝ ℝ) = stdTrivariateGaussian ρ₂ ρ₁ β :=
        map_swapSourcesEquiv_stdTrivariateGaussian hS_opt_psd
      have hcmi_q_sw : condIndepMutualInfo (q.map (swapSourcesEquiv ℝ ℝ ℝ)) = 0 := by
        convert hcmi_sw using 2
      have hchain_q := mutualInfo_eq_add_condIndepMutualInfo q
      have hchain_sw := mutualInfo_eq_add_condIndepMutualInfo (q.map (swapSourcesEquiv ℝ ℝ ℝ))
      rw [mutualInfo_map_swapSourcesEquiv, map_swapSourcesEquiv_snd, hcmi_q_sw, add_zero]
        at hchain_sw
      rw [hchain_sw, map_fst_stdTrivariateGaussian hS_opt_psd,
        map_snd_stdTrivariateGaussian hS_opt_psd, mutualInfo_bivariateStdNormal hρ₁,
        mutualInfo_bivariateStdNormal hρ₂] at hchain_q
      have h1ρ₁ : 0 < 1 - ρ₁ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
      have h1ρ₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith [hρ₂.1, hρ₂.2]
      have hlog₂_nn : 0 ≤ -1 / 2 * Real.log (1 - ρ₂ ^ 2) := by
        have hle1 : 1 - ρ₂ ^ 2 ≤ 1 := by linarith [sq_nonneg ρ₂]
        have := Real.log_nonpos h1ρ₂.le hle1
        linarith
      have hcmi_q_eq : condIndepMutualInfo q =
          ENNReal.ofReal ((1 / 2) * Real.log ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2))) := by
        have hfin₂ : ENNReal.ofReal (-1 / 2 * Real.log (1 - ρ₂ ^ 2)) ≠ ∞ := ENNReal.ofReal_ne_top
        have hsub := congrArg (· - ENNReal.ofReal (-1 / 2 * Real.log (1 - ρ₂ ^ 2))) hchain_q
        rw [ENNReal.add_sub_cancel_left hfin₂,
          ← ENNReal.ofReal_sub (-1 / 2 * Real.log (1 - ρ₁ ^ 2)) hlog₂_nn] at hsub
        rw [← hsub]
        congr 1
        rw [Real.log_div h1ρ₂.ne' h1ρ₁.ne']
        ring
      rw [← hcmi_q_eq]
      exact brojaUniqueInfoOne_le hq_mem
    · have hle : |ρ₁| ≤ |ρ₂| := not_lt.mp hlt
      let α := if ρ₂ = 0 then 0 else ρ₁ / ρ₂
      obtain ⟨hS_opt_psd, hcmi_q⟩ := stdTrivariateGaussian_witness_of_abs_le hρ₂ hle
      let q := stdTrivariateGaussian ρ₁ ρ₂ α
      have hq_mem : q ∈ brojaFamily (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂) :=
        mem_brojaFamily_iff.mpr ⟨inferInstance,
          (map_fst_stdTrivariateGaussian hS_opt_psd).trans hmarg₁.symm,
          (map_snd_stdTrivariateGaussian hS_opt_psd).trans hmarg₂.symm⟩
      have hle0 := brojaUniqueInfoOne_le hq_mem
      rw [hcmi_q] at hle0
      simpa using hle0
  · split_ifs with hlt
    · refine le_brojaUniqueInfoOne fun q hq ↦ ?_
      intro _
      have hchain := mutualInfo_eq_add_condIndepMutualInfo q
      have hfst := mutualInfo_fst_le_mutualInfo q
      rw [(mem_brojaFamily_iff.mp hq).2.1, hmarg₁, mutualInfo_bivariateStdNormal hρ₁] at hfst
      rw [(mem_brojaFamily_iff.mp hq).2.2, hmarg₂, mutualInfo_bivariateStdNormal hρ₂] at hchain
      have h1ρ₁ : 0 < 1 - ρ₁ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
      have h1ρ₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith [hρ₂.1, hρ₂.2]
      have hlog₂_nn : 0 ≤ -1 / 2 * Real.log (1 - ρ₂ ^ 2) := by
        have hle1 : 1 - ρ₂ ^ 2 ≤ 1 := by linarith [sq_nonneg ρ₂]
        have := Real.log_nonpos h1ρ₂.le hle1
        linarith
      have hle_add : ENNReal.ofReal (-1 / 2 * Real.log (1 - ρ₁ ^ 2)) ≤
          ENNReal.ofReal (-1 / 2 * Real.log (1 - ρ₂ ^ 2)) + condIndepMutualInfo q :=
        hfst.trans hchain.le
      have hle_sub := tsub_le_iff_left.mpr hle_add
      rw [← ENNReal.ofReal_sub (-1 / 2 * Real.log (1 - ρ₁ ^ 2)) hlog₂_nn] at hle_sub
      convert hle_sub using 2
      rw [Real.log_div h1ρ₂.ne' h1ρ₁.ne']
      ring
    · simp

/-- **Exact 3D Gaussian BROJA Unique Information (`U₂`)**: by source-swap symmetry,
`U(Y : X₂ \ X₁) = (1 / 2) * log ((1 - ρ₁²) / (1 - ρ₂²))` when `|ρ₁| < |ρ₂|`, and `0` otherwise. -/
theorem brojaUniqueInfoTwo_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef) :
    brojaUniqueInfoTwo (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂) =
      ENNReal.ofReal
        (if |ρ₁| < |ρ₂| then (1 / 2) * Real.log ((1 - ρ₁ ^ 2) / (1 - ρ₂ ^ 2)) else 0) := by
  have hS_sw : (trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂).PosSemidef := by
    have hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix ![0, 2, 1] ![0, 2, 1] =
        trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
    rw [← hsub]; exact hS.submatrix ![0, 2, 1]
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv,
    map_swapSourcesEquiv_stdTrivariateGaussian hS]
  exact brojaUniqueInfoOne_stdTrivariateGaussian hρ₂ hρ₁ hS_sw

/-- Literal formula written at `unique_info_camera_ready.tex:839`, which omits the absolute values
around `ρ₁` and `ρ₂`. -/
noncomputable def paperLine839Formula (ρ₁ ρ₂ : ℝ) : ℝ :=
  1 / 2 * Real.log ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2)) * if ρ₂ < ρ₁ then 1 else 0

/-- Definitional unfolding of `paperLine839Formula`. -/
theorem paperLine839Formula_def (ρ₁ ρ₂ : ℝ) :
    paperLine839Formula ρ₁ ρ₂ =
      1 / 2 * Real.log ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2)) * if ρ₂ < ρ₁ then 1 else 0 :=
  (rfl)

/-- Application formula for `paperLine839Formula`. -/
@[simp, grind =]
theorem paperLine839Formula_apply (ρ₁ ρ₂ : ℝ) :
    paperLine839Formula ρ₁ ρ₂ =
      1 / 2 * Real.log ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2)) * if ρ₂ < ρ₁ then 1 else 0 :=
  (rfl)

/-- **Erratum (`unique_info_camera_ready.tex:839`, negative value counterexample)**: at
`ρ₁ = 1/4`, `ρ₂ = -1/2`, `ρ₁₂ = 0` (a nondegenerate `PosDef` 3D Gaussian), `paperLine839Formula`
evaluates to `(1/2) * log (4/5) < 0`, whereas `brojaUniqueInfoOne = 0`. -/
theorem paperLine839_neg_formula_erratum :
    (trivariateCorrMatrix (1 / 4) (-1 / 2) 0).PosDef ∧
      paperLine839Formula (1 / 4) (-1 / 2) < 0 ∧
      brojaUniqueInfoOne (stdTrivariateGaussian (1 / 4) (-1 / 2) 0) = 0 := by
  have hρ₁ : (1 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hρ₂ : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hdet : 0 < (trivariateCorrMatrix (1 / 4) (-1 / 2) 0).det := by
    rw [trivariateCorrMatrix_det]; norm_num
  have hpd := posDef_trivariateCorrMatrix_of_det_pos hρ₁ hdet
  refine ⟨hpd, ?_, ?_⟩
  · rw [paperLine839Formula_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]
    have hlog : Real.log ((1 - (-1 / 2 : ℝ) ^ 2) / (1 - (1 / 4 : ℝ) ^ 2)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  · rw [brojaUniqueInfoOne_stdTrivariateGaussian hρ₁ hρ₂ hpd.posSemidef,
      ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
    simp

/-- **Erratum (`unique_info_camera_ready.tex:839`, false-zero counterexample)**: at
`ρ₁ = -1/2`, `ρ₂ = 1/4`, `ρ₁₂ = 0` (a nondegenerate `PosDef` 3D Gaussian), `paperLine839Formula`
evaluates to `0`, whereas `brojaUniqueInfoOne = ENNReal.ofReal ((1/2) * log (5/4)) > 0`. -/
theorem paperLine839_false_neg_zero :
    (trivariateCorrMatrix (-1 / 2) (1 / 4) 0).PosDef ∧
      paperLine839Formula (-1 / 2) (1 / 4) = 0 ∧
      brojaUniqueInfoOne (stdTrivariateGaussian (-1 / 2) (1 / 4) 0) =
        ENNReal.ofReal (1 / 2 * Real.log (5 / 4)) ∧
      0 < brojaUniqueInfoOne (stdTrivariateGaussian (-1 / 2) (1 / 4) 0) := by
  have hρ₁ : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hρ₂ : (1 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hdet : 0 < (trivariateCorrMatrix (-1 / 2) (1 / 4) 0).det := by
    rw [trivariateCorrMatrix_det]; norm_num
  have hpd := posDef_trivariateCorrMatrix_of_det_pos hρ₁ hdet
  have hu : brojaUniqueInfoOne (stdTrivariateGaussian (-1 / 2) (1 / 4) 0) =
      ENNReal.ofReal (1 / 2 * Real.log (5 / 4)) := by
    rw [brojaUniqueInfoOne_stdTrivariateGaussian hρ₁ hρ₂ hpd.posSemidef,
      ite_eq_left_iff.mpr (fun h ↦ by norm_num at h)]
    norm_num
  refine ⟨hpd, ?_, hu, ?_⟩
  · rw [paperLine839Formula_apply, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]; norm_num
  · rw [hu, ENNReal.ofReal_pos]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end GaussianPID

section GaussianDensityAndErratum

open scoped Papers.arxiv_2102_00218

/-- Closed-form joint probability density of `stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` on `ℝ × ℝ × ℝ`. -/
noncomputable def stdTrivariateGaussianPDF (ρ₁ ρ₂ ρ₁₂ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)
    (WithLp.toLp 2 ![z.1, z.2.1, z.2.2])

/-- Definitional unfolding of `stdTrivariateGaussianPDF`. -/
theorem stdTrivariateGaussianPDF_def (ρ₁ ρ₂ ρ₁₂ : ℝ) :
    stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ = fun z : ℝ × ℝ × ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)
        (WithLp.toLp 2 ![z.1, z.2.1, z.2.2]) :=
  (rfl)

/-- Application formula for `stdTrivariateGaussianPDF`. -/
@[simp, grind =]
theorem stdTrivariateGaussianPDF_apply (ρ₁ ρ₂ ρ₁₂ : ℝ) (z : ℝ × ℝ × ℝ) :
    stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)
        (WithLp.toLp 2 ![z.1, z.2.1, z.2.2]) :=
  (rfl)

private def euclideanFinThreeEquivProd : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private lemma euclideanFinThreeEquivProd_symm_apply (z : ℝ × ℝ × ℝ) :
    euclideanFinThreeEquivProd.symm z = WithLp.toLp 2 ![z.1, z.2.1, z.2.2] := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_euclideanFinThreeEquivProd :
    MeasurePreserving euclideanFinThreeEquivProd volume volume := by
  have h1 := PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin 3 ↦ ℝ)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

/-- When `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is positive definite, `stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂`
has Lebesgue density `stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂`. -/
theorem stdTrivariateGaussian_eq_withDensity {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef) :
    stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z)) := by
  change (multivariateGaussian 0 (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)).map
    euclideanFinThreeEquivProd = _
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    euclideanFinThreeEquivProd.map_withDensity,
    volume_preserving_euclideanFinThreeEquivProd.map_eq]
  congr 1; ext z
  rw [TauCeti.Probability.multivariateGaussianPDF_def, euclideanFinThreeEquivProd_symm_apply,
    stdTrivariateGaussianPDF_apply]

/-- When `trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂` is positive definite, `stdTrivariateGaussianPDF` is a
valid trivariate joint probability density (`IsJointDensity₃`). -/
theorem isJointDensity₃_stdTrivariateGaussianPDF {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef) :
    IsJointDensity₃ (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂) := by
  have hm : Measurable (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂) := by
    rw [stdTrivariateGaussianPDF_def]
    exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _).comp (by fun_prop)
  have hnn : ∀ z, 0 ≤ stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z := fun z ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  have hl1 : ∫⁻ z : ℝ × ℝ × ℝ, ENNReal.ofReal (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z) = 1 := by
    have huniv := congrArg (fun μ : Measure (ℝ × ℝ × ℝ) ↦ μ Set.univ)
      (stdTrivariateGaussian_eq_withDensity hS)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact huniv.symm
  have hint : Integrable (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂) volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm,
      show (fun z ↦ ENNReal.ofReal ‖stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z‖) =
        fun z ↦ ENNReal.ofReal (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z) from funext fun z ↦ by
        rw [Real.norm_of_nonneg (hnn z)], hl1]
    exact ENNReal.one_lt_top
  have hofr : ENNReal.ofReal (∫ z, stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ z) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), hl1,
      ENNReal.ofReal_one]
  exact isJointDensity₃_iff.mpr
    ⟨hm, hnn, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hofr⟩

private lemma inv_trivariateCorrMatrix {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hdet : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det ≠ 0) :
    (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂)⁻¹ =
      (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det⁻¹ •
        !![1 - ρ₁₂ ^ 2, ρ₂ * ρ₁₂ - ρ₁, ρ₁ * ρ₁₂ - ρ₂;
           ρ₂ * ρ₁₂ - ρ₁, 1 - ρ₂ ^ 2, ρ₁ * ρ₂ - ρ₁₂;
           ρ₁ * ρ₁₂ - ρ₂, ρ₁ * ρ₂ - ρ₁₂, 1 - ρ₁ ^ 2] := by
  have hadj : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).adjugate =
      !![1 - ρ₁₂ ^ 2, ρ₂ * ρ₁₂ - ρ₁, ρ₁ * ρ₁₂ - ρ₂;
         ρ₂ * ρ₁₂ - ρ₁, 1 - ρ₂ ^ 2, ρ₁ * ρ₂ - ρ₁₂;
         ρ₁ * ρ₁₂ - ρ₂, ρ₁ * ρ₂ - ρ₁₂, 1 - ρ₁ ^ 2] := by
    rw [Matrix.adjugate_fin_three, trivariateCorrMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [← hadj]
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma inner_inv_trivariateCorrMatrix {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hdet : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det ≠ 0) (h1 : 1 - ρ₁ ^ 2 ≠ 0) (y x₁ x₂ : ℝ) :
    let S := trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂
    let u := 1 - ρ₁ ^ 2
    let m := ((ρ₁ * ρ₁₂ - ρ₂) * y + (ρ₁ * ρ₂ - ρ₁₂) * x₁) / u
    let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y, x₁, x₂]
    ⟪z, S⁻¹.toEuclideanLin z⟫ =
      (y ^ 2 - 2 * ρ₁ * y * x₁ + x₁ ^ 2) / u + (u / S.det) * (x₂ + m) ^ 2 := by
  intro S u m z
  have hmul : (S⁻¹.toEuclideanLin z).ofLp = S⁻¹.mulVec z.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ z
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change (S⁻¹.toEuclideanLin z).ofLp 0 * z.ofLp 0 + (S⁻¹.toEuclideanLin z).ofLp 1 * z.ofLp 1 +
    (S⁻¹.toEuclideanLin z).ofLp 2 * z.ofLp 2 = _
  rw [hmul, inv_trivariateCorrMatrix hdet]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, z]
  dsimp only [S, u, m]; field_simp [hdet, h1]; rw [trivariateCorrMatrix_det]; ring

private lemma stdTrivariateGaussianPDF_swap {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hdet : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det ≠ 0) (y x₁ x₂ : ℝ) :
    stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ (y, x₁, x₂) =
      stdTrivariateGaussianPDF ρ₂ ρ₁ ρ₁₂ (y, x₂, x₁) := by
  have hdet_eq : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det =
      (trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂).det := by
    rw [trivariateCorrMatrix_det, trivariateCorrMatrix_det]; ring
  set S := trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂
  set S' := trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂
  set z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y, x₁, x₂]
  set z' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y, x₂, x₁]
  have hmul : (S⁻¹.toEuclideanLin z).ofLp = S⁻¹.mulVec z.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ z
  have hmul' : (S'⁻¹.toEuclideanLin z').ofLp = S'⁻¹.mulVec z'.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S'⁻¹ z'
  have hquad : ⟪z, S⁻¹.toEuclideanLin z⟫ = ⟪z', S'⁻¹.toEuclideanLin z'⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    change (S⁻¹.toEuclideanLin z).ofLp 0 * z.ofLp 0 + (S⁻¹.toEuclideanLin z).ofLp 1 * z.ofLp 1 +
      (S⁻¹.toEuclideanLin z).ofLp 2 * z.ofLp 2 =
      (S'⁻¹.toEuclideanLin z').ofLp 0 * z'.ofLp 0 + (S'⁻¹.toEuclideanLin z').ofLp 1 * z'.ofLp 1 +
      (S'⁻¹.toEuclideanLin z').ofLp 2 * z'.ofLp 2
    rw [hmul, hmul', inv_trivariateCorrMatrix hdet, inv_trivariateCorrMatrix (hdet_eq ▸ hdet)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, z, z']
    rw [hdet_eq]; ring
  rw [stdTrivariateGaussianPDF_apply, stdTrivariateGaussianPDF_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪z - 0, S⁻¹.toEuclideanLin (z - 0)⟫ / 2) =
    (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * S'.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪z' - 0, S'⁻¹.toEuclideanLin (z' - 0)⟫ / 2)
  rw [sub_zero, sub_zero, hdet_eq, hquad]

private lemma integral_snd_stdTrivariateGaussianPDF {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef) (y x₁ : ℝ) :
    ∫ x₂ : ℝ, stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ (y, x₁, x₂) =
      (2 * Real.pi * Real.sqrt (1 - ρ₁ ^ 2))⁻¹ *
        Real.exp (-(y ^ 2 - 2 * ρ₁ * y * x₁ + x₁ ^ 2) / (2 * (1 - ρ₁ ^ 2))) := by
  set S := trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂
  set u := 1 - ρ₁ ^ 2
  set m := ((ρ₁ * ρ₁₂ - ρ₂) * y + (ρ₁ * ρ₂ - ρ₁₂) * x₁) / u
  have hu : 0 < u := by nlinarith [hρ₁.1, hρ₁.2]
  have hD : 0 < S.det := hS.det_pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hconst : (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.sqrt (Real.pi / (u / (2 * S.det))) = (2 * Real.pi * Real.sqrt u)⁻¹ := by
    have h3 : (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) =
        (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Fintype.card_fin, Nat.cast_ofNat, show -(3 : ℝ) / 2 = -1 + -(1 / 2 : ℝ) by norm_num,
        Real.rpow_add hpi, Real.rpow_neg_one, Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]
    have hDr : S.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S.det)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hD.le, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (Real.pi / (u / (2 * S.det))) =
        Real.sqrt (2 * Real.pi) * Real.sqrt S.det * (Real.sqrt u)⁻¹ := by
      rw [show Real.pi / (u / (2 * S.det)) = (2 * Real.pi) * S.det * u⁻¹ from by field_simp,
        Real.sqrt_mul (mul_nonneg hpi.le hD.le), Real.sqrt_mul hpi.le, Real.sqrt_inv]
    rw [h3, hDr, hsq]
    field_simp [hpi.ne', (Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr hD).ne',
      (Real.sqrt_pos.mpr hu).ne']
  have hfun : (fun x₂ : ℝ ↦ stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ (y, x₁, x₂)) = fun x₂ ↦
      ((2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(y ^ 2 - 2 * ρ₁ * y * x₁ + x₁ ^ 2) / (2 * u))) *
      Real.exp (-(u / (2 * S.det)) * (x₂ + m) ^ 2) := by
    funext x₂
    simp only [stdTrivariateGaussianPDF_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
    rw [inner_inv_trivariateCorrMatrix hD.ne' hu.ne' y x₁ x₂,
      show -((y ^ 2 - 2 * ρ₁ * y * x₁ + x₁ ^ 2) / u + u / S.det * (x₂ + m) ^ 2) / 2 =
        -(y ^ 2 - 2 * ρ₁ * y * x₁ + x₁ ^ 2) / (2 * u) + -(u / (2 * S.det)) * (x₂ + m) ^ 2 by
        field_simp [hu.ne', hD.ne']; ring, Real.exp_add]
    ring
  rw [hfun, integral_const_mul,
    integral_add_right_eq_self (fun t : ℝ ↦ Real.exp (-(u / (2 * S.det)) * t ^ 2)) m,
    integral_gaussian]
  calc _ = ((2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.sqrt (Real.pi / (u / (2 * S.det)))) *
          Real.exp (-(y ^ 2 - 2 * ρ₁ * y * x₁ + x₁ ^ 2) / (2 * u)) := by ring
    _ = _ := by rw [hconst]

private lemma integral_fst_stdTrivariateGaussianPDF {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef) (y x₂ : ℝ) :
    ∫ x₁ : ℝ, stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ (y, x₁, x₂) =
      (2 * Real.pi * Real.sqrt (1 - ρ₂ ^ 2))⁻¹ *
        Real.exp (-(y ^ 2 - 2 * ρ₂ * y * x₂ + x₂ ^ 2) / (2 * (1 - ρ₂ ^ 2))) := by
  have hS_sw : (trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂).PosDef := by
    have hsub : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).submatrix ![0, 2, 1] ![0, 2, 1] =
        trivariateCorrMatrix ρ₂ ρ₁ ρ₁₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [trivariateCorrMatrix_def]
    rw [← hsub]; exact hS.submatrix (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  rw [show (fun x₁ : ℝ ↦ stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂ (y, x₁, x₂)) =
      fun x₁ ↦ stdTrivariateGaussianPDF ρ₂ ρ₁ ρ₁₂ (y, x₂, x₁) from
    funext fun x₁ ↦ stdTrivariateGaussianPDF_swap hS.det_pos.ne' y x₁ x₂]
  exact integral_snd_stdTrivariateGaussianPDF hρ₂ hS_sw y x₂

private lemma stdTrivariateGaussianPDF_mem_brojaDensityFamily {ρ₁ ρ₂ ρ₁₂ ρ₁₂' : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef)
    (hS' : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂').PosDef) :
    stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂' ∈
      brojaDensityFamily (stdTrivariateGaussianPDF ρ₁ ρ₂ ρ₁₂) :=
  mem_brojaDensityFamily_iff.mpr
    ⟨isJointDensity₃_stdTrivariateGaussianPDF hS',
      fun y x₁ ↦ by rw [integral_snd_stdTrivariateGaussianPDF hρ₁ hS' y x₁,
        integral_snd_stdTrivariateGaussianPDF hρ₁ hS y x₁],
      fun y x₂ ↦ by rw [integral_fst_stdTrivariateGaussianPDF hρ₂ hS' y x₂,
        integral_fst_stdTrivariateGaussianPDF hρ₂ hS y x₂]⟩

/-- Exact closed-form conditional mutual information `I(Y : X₁ | X₂)` for a nondegenerate centered
3D Gaussian law `stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂` with `ρ₂, ρ₁₂ ∈ (-1, 1)`. -/
theorem condIndepMutualInfo_stdTrivariateGaussian {ρ₁ ρ₂ ρ₁₂ : ℝ}
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁₂ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hS : (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosDef) :
    condIndepMutualInfo (stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂) =
      ENNReal.ofReal
        (2⁻¹ * Real.log (((1 - ρ₂ ^ 2) * (1 - ρ₁₂ ^ 2)) /
          (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).det)) := by
  set S := trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂
  set S₀ := trivariateCorrMatrix 0 0 ρ₁₂
  have h1ρ₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith [hρ₂.1, hρ₂.2]
  have h1ρ₁₂ : 0 < 1 - ρ₁₂ ^ 2 := by nlinarith [hρ₁₂.1, hρ₁₂.2]
  have hS₀_det : S₀.det = 1 - ρ₁₂ ^ 2 := by rw [trivariateCorrMatrix_det]; ring
  have hS₀ : S₀.PosDef := posDef_trivariateCorrMatrix_of_det_pos (by norm_num) (hS₀_det ▸ h1ρ₁₂)
  let μ := stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂
  have hS00 : (S 0 0).toNNReal = 1 := by simp [S, trivariateCorrMatrix_def]
  have hS₀00 : (S₀ 0 0).toNNReal = 1 := by simp [S₀, trivariateCorrMatrix_def]
  have hfst : μ.fst = gaussianReal 0 1 := by
    dsimp only [μ]
    rw [Measure.fst, stdTrivariateGaussian_def, Measure.map_map measurable_fst (by fun_prop)]
    have hmp := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 3))) hS.posSemidef (i := 0)).map_eq
    simpa [Function.comp_def, hS00] using hmp
  have hsnd : μ.snd = bivariateStdNormal ρ₁₂ := by
    dsimp only [μ]; rw [Measure.snd, ← map_sources_stdTrivariateGaussian hS.posSemidef]
  have hind0 :
      IndepFun (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
        (fun z (i : {i : Fin 3 // i ≠ 0}) ↦ z i.1) (multivariateGaussian 0 S₀) :=
    (indepFun_eval_rest_multivariateGaussian_iff (0 : EuclideanSpace ℝ (Fin 3))
      hS₀.posSemidef 0).mpr fun i hi ↦ by
        fin_cases i <;> simp [S₀, trivariateCorrMatrix_def] at hi ⊢
  let φ : ({i : Fin 3 // i ≠ 0} → ℝ) → ℝ × ℝ := fun r ↦ (r ⟨1, by decide⟩, r ⟨2, by decide⟩)
  have hind : IndepFun (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 1, z 2)) (multivariateGaussian 0 S₀) :=
    hind0.comp measurable_id (by fun_prop : Measurable φ)
  have hprod0 :
      μ.fst.prod μ.snd = (multivariateGaussian 0 S₀).map euclideanFinThreeEquivProd := by
    have hev0 : (multivariateGaussian 0 S₀).map (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) =
        gaussianReal 0 1 := by
      have hmp := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 3))) hS₀.posSemidef (i := 0)).map_eq
      simpa [hS₀00] using hmp
    have hev12 :
        (multivariateGaussian 0 S₀).map (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 1, z 2)) =
          bivariateStdNormal ρ₁₂ := by
      rw [← map_sources_stdTrivariateGaussian hS₀.posSemidef, stdTrivariateGaussian_def,
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hfst, hsnd, ← hev0, ← hev12,
      ← (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind]; rfl
  have hmi_eq : mutualInfo μ = klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 S₀) := by
    rw [mutualInfo_def, hprod0]
    exact klDiv_map_measurableEquiv _ _ euclideanFinThreeEquivProd
  have htrace : (S₀⁻¹ * S).trace = (Fintype.card (Fin 3) : ℝ) := by
    rw [inv_trivariateCorrMatrix hS₀.det_pos.ne', hS₀_det, Fintype.card_fin]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Fin.sum_univ_three,
      S, trivariateCorrMatrix_def]
    field_simp [h1ρ₁₂.ne']; ring
  have hmi_ne_top : mutualInfo μ ≠ ∞ := hmi_eq ▸ klDiv_multivariateGaussian_ne_top hS hS₀
  have hmi_toReal : (mutualInfo μ).toReal = 2⁻¹ * Real.log ((1 - ρ₁₂ ^ 2) / S.det) := by
    rw [hmi_eq, toReal_klDiv_multivariateGaussian_same_mean 0 hS hS₀, htrace, sub_add_cancel,
      hS₀_det]
  have hchain := toReal_condIndepMutualInfo_eq_sub hmi_ne_top
  rw [hmi_toReal, map_snd_stdTrivariateGaussian hS.posSemidef,
    mutualInfo_bivariateStdNormal hρ₂,
    ENNReal.toReal_ofReal (by
      linarith [Real.log_nonpos h1ρ₂.le (by linarith [sq_nonneg ρ₂] : 1 - ρ₂ ^ 2 ≤ 1)])] at hchain
  have hcmi_ne_top : condIndepMutualInfo μ ≠ ∞ :=
    ne_top_of_le_ne_top hmi_ne_top (condIndepMutualInfo_le_mutualInfo μ)
  rw [← ENNReal.ofReal_toReal hcmi_ne_top, hchain]
  congr 1
  rw [Real.log_div h1ρ₁₂.ne' hS.det_pos.ne', Real.log_div (mul_pos h1ρ₂ h1ρ₁₂).ne' hS.det_pos.ne',
    Real.log_mul h1ρ₂.ne' h1ρ₁₂.ne']
  ring

/-- For `p = stdTrivariateGaussianPDF (1/2) (1/2) (1/4)`, the density-level BROJA infimum
`brojaUniqueInfoOneDensity p` is `0` (approached as `ρ₁₂' = 1 - ε → 1⁻`). -/
theorem brojaUniqueInfoOneDensity_gaussian_half_eq_zero :
    brojaUniqueInfoOneDensity (stdTrivariateGaussianPDF (1 / 2) (1 / 2) (1 / 4)) = 0 := by
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hS_p : (trivariateCorrMatrix (1 / 2) (1 / 2) (1 / 4)).PosDef :=
    posDef_trivariateCorrMatrix_of_det_pos hρ (by rw [trivariateCorrMatrix_det]; norm_num)
  refine le_antisymm ?_ bot_le
  by_contra hlt; push Not at hlt
  obtain ⟨r, _, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  let ε : ℝ := min (1 / 4) r
  have hε_pos : 0 < ε := lt_min (by norm_num) (ENNReal.ofReal_pos.mp hr0)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have h1ε_mem : (1 - ε : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdet_q : (trivariateCorrMatrix (1 / 2) (1 / 2) (1 - ε)).det = ε * (3 / 2 - ε) := by
    rw [trivariateCorrMatrix_det]; ring
  have hS_q : (trivariateCorrMatrix (1 / 2) (1 / 2) (1 - ε)).PosDef :=
    posDef_trivariateCorrMatrix_of_det_pos hρ (hdet_q ▸ mul_pos hε_pos (by linarith))
  have _ : IsProbabilityMeasure
      (volume.withDensity fun z ↦
        ENNReal.ofReal (stdTrivariateGaussianPDF (1 / 2) (1 / 2) (1 - ε) z)) :=
    (isJointDensity₃_stdTrivariateGaussianPDF hS_q).isProbabilityMeasure_withDensity
  have hle := brojaUniqueInfoOneDensity_le
    (stdTrivariateGaussianPDF_mem_brojaDensityFamily hρ hρ hS_p hS_q)
  have hcmi :
      condIndepMutualInfo (volume.withDensity fun z ↦
        ENNReal.ofReal (stdTrivariateGaussianPDF (1 / 2) (1 / 2) (1 - ε) z)) =
        ENNReal.ofReal
          (2⁻¹ * Real.log (((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 - ε) ^ 2)) / (ε * (3 / 2 - ε)))) := by
    have h0 := condIndepMutualInfo_stdTrivariateGaussian hρ h1ε_mem hS_q
    rw [hdet_q] at h0
    convert h0 using 2
    exact (stdTrivariateGaussian_eq_withDensity hS_q).symm
  have harg : ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 - ε) ^ 2)) / (ε * (3 / 2 - ε)) =
      (3 / 4 * (2 - ε)) / (3 / 2 - ε) := by field_simp [hε_pos.ne']; ring
  have hlog_le : Real.log ((3 / 4 * (2 - ε)) / (3 / 2 - ε)) ≤ ε / 4 := by
    have hden : 3 / 2 - ε ≠ 0 := by linarith
    have hden2 : 3 - 2 * ε ≠ 0 := by linarith
    have hpos : 0 < (3 / 4 * (2 - ε)) / (3 / 2 - ε) := by
      have : 0 < 2 - ε := by linarith
      have : 0 < 3 / 2 - ε := by linarith
      positivity
    have hsub : (3 / 4 * (2 - ε)) / (3 / 2 - ε) - 1 = (ε / 4) / (3 / 2 - ε) := by
      field_simp [hden, hden2]; ring
    exact (Real.log_le_sub_one_of_pos hpos).trans
      (hsub ▸ div_le_self (by positivity) (by linarith))
  have hbound :
      ENNReal.ofReal (2⁻¹ * Real.log
          (((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 - ε) ^ 2)) / (ε * (3 / 2 - ε)))) ≤
        ENNReal.ofReal r := by
    rw [harg]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans (by linarith [min_le_right (1/4) r]))
  exact absurd ((hle.trans hcmi.le).trans hbound) (not_le_of_gt hr_lt)

private lemma memLp_of_map_eq_gaussian {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hmap : μ.map f = gaussianReal 0 1) : MemLp f 2 μ :=
  (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving ⟨hf, hmap⟩

private lemma integral_sq_of_map_eq_gaussian {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hmap : μ.map f = gaussianReal 0 1) :
    ∫ x, f x ^ 2 ∂μ = 1 := by
  have hvar := ProbabilityTheory.variance_eq_sub (μ := gaussianReal 0 1)
    (ProbabilityTheory.memLp_id_gaussianReal 2)
  simp only [Pi.pow_apply, id_eq, ProbabilityTheory.variance_id_gaussianReal,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by norm_num at hvar; exact hvar.symm
  rwa [← hmap, integral_map hf.aemeasurable (by fun_prop)] at h1

private lemma integral_sub_mul_indicator_bivariateStdNormal {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ p : ℝ × ℝ, (p.2 - ρ * p.1) * s.indicator (fun _ ↦ (1 : ℝ)) p.1
      ∂bivariateStdNormal ρ = 0 := by
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal (abs_lt.mpr hρ).le,
    integral_map (by fun_prop) ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (p.2 - ρ * p.1) * s.indicator (fun _ ↦ (1 : ℝ)) p.1).aestronglyMeasurable)]
  dsimp only
  rw [show (fun z : ℝ × ℝ ↦ ((ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2) - ρ * z.1) *
      s.indicator (fun _ ↦ (1 : ℝ)) z.1) =
    fun z : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) z.1 * (Real.sqrt (1 - ρ ^ 2) * z.2) from by
    funext z; ring,
    integral_prod_mul (f := s.indicator (fun _ ↦ (1 : ℝ)))
      (g := fun y ↦ Real.sqrt (1 - ρ ^ 2) * y),
    integral_const_mul, ProbabilityTheory.integral_id_gaussianReal, mul_zero, mul_zero]

private lemma integral_mul_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂bivariateStdNormal ρ = ρ := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hm1 : MemLp Prod.fst 2 P := memLp_of_map_eq_gaussian measurable_fst
    (by rw [Measure.map_fst_prod, measure_univ, one_smul])
  have hm2 : MemLp Prod.snd 2 P := memLp_of_map_eq_gaussian measurable_snd
    (by rw [Measure.map_snd_prod, measure_univ, one_smul])
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal (abs_lt.mpr hρ).le,
    integral_map (by fun_prop) (by fun_prop)]
  dsimp only
  rw [show (fun z : ℝ × ℝ ↦ z.1 * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) =
      fun z : ℝ × ℝ ↦ ρ * z.1 ^ 2 + Real.sqrt (1 - ρ ^ 2) * (z.1 * z.2) from by funext z; ring,
    integral_add (by simpa [Pi.mul_def, sq] using (hm1.integrable_mul hm1).const_mul ρ)
      (by simpa [Pi.mul_def] using (hm1.integrable_mul hm2).const_mul (Real.sqrt (1 - ρ ^ 2))),
    integral_const_mul, integral_const_mul]
  have hsq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂P = 1 := by
    have h1 := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
    have h1sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 :=
      integral_sq_of_map_eq_gaussian measurable_id Measure.map_id
    simpa [h1sq] using h1
  have hcross : ∫ z : ℝ × ℝ, z.1 * z.2 ∂P = 0 := by
    rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
      ProbabilityTheory.integral_id_gaussianReal, mul_zero]
  rw [hsq, hcross, mul_one, mul_zero, add_zero]

/-- **Erratum (`unique_info_camera_ready.tex:336`, density-level minimum non-attainment)**:
for the smooth nondegenerate 3D Gaussian joint density
`p = stdTrivariateGaussianPDF (1/2) (1/2) (1/4)` (with `det Σ = 9/16 > 0`),
`brojaUniqueInfoOneDensity p = 0`, yet no joint density `q ∈ brojaDensityFamily p` achieves
`condIndepMutualInfo (volume.withDensity (ofReal ∘ q)) = 0`. -/
theorem brojaDensityFamily_min_not_attained_gaussian :
    let p := stdTrivariateGaussianPDF (1 / 2) (1 / 2) (1 / 4)
    IsJointDensity₃ p ∧
      brojaUniqueInfoOneDensity p = 0 ∧
      ¬ ∃ (q : ℝ × ℝ × ℝ → ℝ) (hq : q ∈ brojaDensityFamily p),
        let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
          (isJointDensity₃_of_mem_brojaDensityFamily hq).isProbabilityMeasure_withDensity
        condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) =
          brojaUniqueInfoOneDensity p := by
  intro p
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hS_p : (trivariateCorrMatrix (1 / 2) (1 / 2) (1 / 4)).PosDef :=
    posDef_trivariateCorrMatrix_of_det_pos hρ (by rw [trivariateCorrMatrix_det]; norm_num)
  have hp_dens : IsJointDensity₃ p := isJointDensity₃_stdTrivariateGaussianPDF hS_p
  refine ⟨hp_dens, brojaUniqueInfoOneDensity_gaussian_half_eq_zero, ?_⟩
  rintro ⟨q, hq_mem, hcmi⟩
  have hq_prob : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
    (isJointDensity₃_of_mem_brojaDensityFamily hq_mem).isProbabilityMeasure_withDensity
  let μ_q : Measure (ℝ × ℝ × ℝ) := volume.withDensity fun z ↦ ENNReal.ofReal (q z)
  have hci : μ_q = condIndepProduct μ_q :=
    (condIndepMutualInfo_eq_zero_iff).mp
      (hcmi.trans brojaUniqueInfoOneDensity_gaussian_half_eq_zero)
  have hq_fam := withDensity_mem_brojaFamily_of_mem_brojaDensityFamily hp_dens hq_mem
  have hmarg₁ : μ_q.map (fun z ↦ (z.1, z.2.1)) = bivariateStdNormal (1 / 2) := by
    rw [(mem_brojaFamily_iff.mp hq_fam).2.1, ← stdTrivariateGaussian_eq_withDensity hS_p]
    exact map_fst_stdTrivariateGaussian hS_p.posSemidef
  have hmarg₂ : μ_q.map (fun z ↦ (z.1, z.2.2)) = bivariateStdNormal (1 / 2) := by
    rw [(mem_brojaFamily_iff.mp hq_fam).2.2, ← stdTrivariateGaussian_eq_withDensity hS_p]
    exact map_snd_stdTrivariateGaussian hS_p.posSemidef
  have hmap_x₁ : μ_q.map (fun z : ℝ × ℝ × ℝ ↦ z.2.1) = gaussianReal 0 1 := by
    have h := congrArg (Measure.map Prod.snd) hmarg₁
    rw [Measure.map_map measurable_snd (by fun_prop)] at h
    exact h.trans (snd_bivariateStdNormal_of_mem_Ioo hρ)
  have hmap_x₂ : μ_q.map (fun z : ℝ × ℝ × ℝ ↦ z.2.2) = gaussianReal 0 1 := by
    have h := congrArg (Measure.map Prod.snd) hmarg₂
    rw [Measure.map_map measurable_snd (by fun_prop)] at h
    exact h.trans (snd_bivariateStdNormal_of_mem_Ioo hρ)
  have hmap_y : μ_q.map (fun z : ℝ × ℝ × ℝ ↦ z.1) = gaussianReal 0 1 := by
    have h := congrArg (Measure.map Prod.fst) hmarg₁
    rw [Measure.map_map measurable_fst (by fun_prop)] at h
    exact h.trans (fst_bivariateStdNormal_of_mem_Ioo hρ)
  have hx₁_memLp := memLp_of_map_eq_gaussian (by fun_prop) hmap_x₁
  have hx₂_memLp := memLp_of_map_eq_gaussian (by fun_prop) hmap_x₂
  have hy_memLp := memLp_of_map_eq_gaussian (by fun_prop) hmap_y
  let ν₂ : Measure ℝ := μ_q.map fun p ↦ p.2.2
  let κ₁ : Kernel ℝ ℝ := condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ_q
  let κ₂ : Kernel ℝ ℝ := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ_q
  let g : ℝ × ℝ → ℝ := fun q ↦ q.2 - (1 / 2 : ℝ) * q.1
  have hg_int : Integrable g (ν₂.compProd κ₁) := by
    rw [compProd_map_condDistrib (μ := μ_q) (by fun_prop) (by fun_prop)]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      ((hy_memLp.sub (hx₂_memLp.const_mul (1 / 2))).integrable one_le_two)
  obtain ⟨_, hg_int_norm⟩ :=
    (Measure.integrable_compProd_iff (by fun_prop : Measurable g).aestronglyMeasurable).mp hg_int
  have hh_sm : StronglyMeasurable (fun x₂ ↦ ∫ y, (y - (1 / 2 : ℝ) * x₂) ∂(κ₁ x₂)) :=
    StronglyMeasurable.integral_kernel_prod_left
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - (1 / 2 : ℝ) * p.2).stronglyMeasurable
  have hae_cond : (fun x₂ ↦ ∫ y, (y - (1 / 2 : ℝ) * x₂) ∂(κ₁ x₂)) =ᵐ[ν₂] 0 := by
    classical
    have hh_int : Integrable (fun x₂ ↦ ∫ y, (y - (1 / 2 : ℝ) * x₂) ∂(κ₁ x₂)) ν₂ :=
      hg_int_norm.mono' hh_sm.aestronglyMeasurable
        (Eventually.of_forall fun x₂ ↦ norm_integral_le_integral_norm _)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hh_int.integrableOn) (fun _ _ _ ↦ integrableOn_zero) fun s hs _ ↦ ?_
    rw [show (∫ x in s, (0 : ℝ → ℝ) x ∂ν₂) = 0 from by simp, ← integral_indicator hs]
    have h1 :
        (fun x₂ ↦ s.indicator (fun x₂ ↦ ∫ y, (y - (1 / 2 : ℝ) * x₂) ∂(κ₁ x₂)) x₂) =
          fun x₂ ↦ ∫ y, ((s ×ˢ Set.univ).indicator g) (x₂, y) ∂(κ₁ x₂) :=
      funext fun x₂ ↦ by by_cases hx : x₂ ∈ s <;> simp [hx, g]
    have hg_ind : Integrable ((s ×ˢ Set.univ).indicator g) (ν₂.compProd κ₁) :=
      hg_int.indicator (hs.prod MeasurableSet.univ)
    rw [h1, ← Measure.integral_compProd hg_ind,
      compProd_map_condDistrib (μ := μ_q) (by fun_prop) (by fun_prop),
      show μ_q.map (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.1)) =
          (bivariateStdNormal (1 / 2)).map Prod.swap from by
        rw [← hmarg₂, Measure.map_map measurable_swap (by fun_prop)]; rfl,
      bivariateStdGaussian_map_swap,
      show (fun p : ℝ × ℝ ↦ ((s ×ˢ Set.univ).indicator g) p) =
          fun p : ℝ × ℝ ↦ (p.2 - (1 / 2 : ℝ) * p.1) * s.indicator (fun _ ↦ (1 : ℝ)) p.1 from by
        funext p; by_cases hp : p.1 ∈ s <;> simp [hp, g],
      integral_sub_mul_indicator_bivariateStdNormal hρ hs]
  have hprod_zero : ∫ z : ℝ × ℝ × ℝ, (z.1 - (1 / 2 : ℝ) * z.2.2) * z.2.1 ∂μ_q = 0 := by
    have hf_int : Integrable (fun z : ℝ × ℝ × ℝ ↦ (z.1 - (1 / 2 : ℝ) * z.2.2) * z.2.1) μ_q := by
      simpa [Pi.mul_def, Pi.sub_def] using
        (hy_memLp.sub (hx₂_memLp.const_mul (1 / 2))).integrable_mul hx₁_memLp
    have hmap_ci : (ν₂.compProd (κ₁ ×ₖ κ₂)).map (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.2.2, q.1)) =
        μ_q := by
      rw [← condIndepProduct_def, ← hci]
    have hf_int_cp :
        Integrable (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 - (1 / 2 : ℝ) * q.1) * q.2.2)
          (ν₂.compProd (κ₁ ×ₖ κ₂)) :=
      (integrable_map_measure
        (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ ↦
          (z.1 - (1 / 2 : ℝ) * z.2.2) * z.2.1).aestronglyMeasurable
        (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.2.2, q.1)).aemeasurable).mp
        (hmap_ci ▸ hf_int)
    conv_lhs => rw [hci, condIndepProduct_def]
    rw [integral_map]
    · dsimp only; rw [Measure.integral_compProd hf_int_cp]
      have hsplit : (fun x₂ : ℝ ↦
          ∫ yx₁ : ℝ × ℝ, (yx₁.1 - (1 / 2 : ℝ) * x₂) * yx₁.2 ∂(κ₁ ×ₖ κ₂) x₂) =ᵐ[ν₂]
          fun _ ↦ 0 := by
        filter_upwards [hae_cond] with x₂ hx₂
        rw [Kernel.prod_apply, integral_prod_mul (fun y ↦ y - (1 / 2 : ℝ) * x₂) (fun x₁ ↦ x₁),
          hx₂, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hsplit, integral_zero]
    · fun_prop
    · fun_prop
  have hyx₁ : ∫ z : ℝ × ℝ × ℝ, z.1 * z.2.1 ∂μ_q = 1 / 2 := by
    have h := integral_mul_bivariateStdNormal hρ
    rw [← hmarg₁, integral_map (f := fun p : ℝ × ℝ ↦ p.1 * p.2)] at h
    · exact h
    · fun_prop
    · fun_prop
  have hx₁x₂ : ∫ z : ℝ × ℝ × ℝ, z.2.1 * z.2.2 ∂μ_q = 1 := by
    have h1 : Integrable (fun z : ℝ × ℝ × ℝ ↦ z.1 * z.2.1) μ_q := by
      simpa [Pi.mul_def] using hy_memLp.integrable_mul hx₁_memLp
    have h2 : Integrable (fun z : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * (z.2.1 * z.2.2)) μ_q := by
      simpa [Pi.mul_def] using (hx₁_memLp.integrable_mul hx₂_memLp).const_mul (1 / 2)
    rw [show (fun z : ℝ × ℝ × ℝ ↦ (z.1 - (1 / 2 : ℝ) * z.2.2) * z.2.1) =
        fun z ↦ z.1 * z.2.1 - (1 / 2 : ℝ) * (z.2.1 * z.2.2) from by funext z; ring,
      integral_sub h1 h2, integral_const_mul, hyx₁] at hprod_zero
    linarith
  have hx₁_sq : Integrable (fun z : ℝ × ℝ × ℝ ↦ z.2.1 ^ 2) μ_q := by
    simpa [Pi.mul_def, sq] using hx₁_memLp.integrable_mul hx₁_memLp
  have hx₂_sq : Integrable (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2) μ_q := by
    simpa [Pi.mul_def, sq] using hx₂_memLp.integrable_mul hx₂_memLp
  have hx₁₂_int : Integrable (fun z : ℝ × ℝ × ℝ ↦ 2 * (z.2.1 * z.2.2)) μ_q := by
    simpa [Pi.mul_def] using (hx₁_memLp.integrable_mul hx₂_memLp).const_mul 2
  have h12_sub : Integrable (fun z : ℝ × ℝ × ℝ ↦ z.2.1 ^ 2 - 2 * (z.2.1 * z.2.2)) μ_q := by
    simpa [Pi.sub_def] using hx₁_sq.sub hx₁₂_int
  have hdiff_sq : ∫ z : ℝ × ℝ × ℝ, (z.2.1 - z.2.2) ^ 2 ∂μ_q = 0 := by
    rw [show (fun z : ℝ × ℝ × ℝ ↦ (z.2.1 - z.2.2) ^ 2) =
        fun z ↦ (z.2.1 ^ 2 - 2 * (z.2.1 * z.2.2)) + z.2.2 ^ 2 from by funext z; ring,
      integral_add h12_sub hx₂_sq, integral_sub hx₁_sq hx₁₂_int,
      integral_const_mul, integral_sq_of_map_eq_gaussian (by fun_prop) hmap_x₁,
      integral_sq_of_map_eq_gaussian (by fun_prop) hmap_x₂, hx₁x₂]
    norm_num
  have hae_eq : ∀ᵐ z : ℝ × ℝ × ℝ ∂μ_q, z.2.1 = z.2.2 := by
    have hm := hx₁_memLp.sub hx₂_memLp
    have hint : Integrable (fun z : ℝ × ℝ × ℝ ↦ (z.2.1 - z.2.2) ^ 2) μ_q := by
      simpa [Pi.mul_def, Pi.sub_def, sq] using hm.integrable_mul hm
    have h0 := (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hint).mp hdiff_sq
    filter_upwards [h0] with z hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hne_zero : μ_q {z : ℝ × ℝ × ℝ | z.2.1 ≠ z.2.2} = 0 := ae_iff.mp hae_eq
  have hdiag_vol : (volume : Measure (ℝ × ℝ × ℝ)) {z : ℝ × ℝ × ℝ | z.2.1 = z.2.2} = 0 := by
    have hdiag2 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod,
        Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have h0 : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
        fun x ↦ by rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from by
          ext y; simp [eq_comm]]; simp
      simp only [h0, lintegral_zero]
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    simp [show ∀ y : ℝ, Prod.mk y ⁻¹' {z : ℝ × ℝ × ℝ | z.2.1 = z.2.2} = {p | p.1 = p.2} from
      fun _ ↦ rfl, hdiag2]
  have huniv : μ_q Set.univ = 0 := by
    have hle : μ_q Set.univ ≤
        μ_q {z : ℝ × ℝ × ℝ | z.2.1 ≠ z.2.2} + μ_q {z : ℝ × ℝ × ℝ | z.2.1 = z.2.2} :=
      (measure_mono (μ := μ_q) (show (Set.univ : Set (ℝ × ℝ × ℝ)) ⊆
        {z | z.2.1 ≠ z.2.2} ∪ {z | z.2.1 = z.2.2} from fun z _ ↦ ne_or_eq z.2.1 z.2.2)).trans
        (measure_union_le _ _)
    rw [hne_zero,
      withDensity_absolutelyContinuous volume (fun z ↦ ENNReal.ofReal (q z)) hdiag_vol,
      add_zero] at hle
    exact le_antisymm hle bot_le
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

end GaussianDensityAndErratum

end Papers.arxiv_2102_00218
