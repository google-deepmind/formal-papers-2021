module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Moments.SampleMean

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Parameter-Free Optimal Scaling of the Gaussian Sample Variance

This module formalizes Section II.E of Z. Burda and A. Jarosz, *"Cleaning large-dimensional
covariance matrices for correlated samples"* (`arXiv:2107.01352`,
DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms.

For $T \ge 2$ independent observations $Y_1, \dots, Y_T \sim \mathcal{N}(\mu_0, \sigma^2)$ with
unknown mean $\mu_0$ and variance $\sigma^2 > 0$, we formalize the biased maximum-likelihood
sample variance estimator $V = \frac{1}{T} \sum_{t=1}^T (Y_t - \bar{Y})^2$ around the sample
mean $\bar{Y} = \frac{1}{T} \sum_{t=1}^T Y_t$, prove its chi-squared distribution
$\frac{T}{\sigma^2} V \sim \chi^2_{T-1}$ via orthogonal projection onto the hyperplane
$\{ z \in \mathbb{R}^T : \sum_{t=1}^T z_t = 0 \}$ (Cochran's theorem), compute its exact
first and second moments $\langle V \rangle = \frac{T - 1}{T} \sigma^2$ and
$\langle V^2 \rangle = \frac{(T - 1)(T + 1)}{T^2} \sigma^4$, and show that the MSE
$\langle (c V - \sigma^2)^2 \rangle$ is uniquely minimized at $c^* = \frac{T}{T + 1}$,
independent of both $\mu_0$ and $\sigma^2$, strictly beating both $c = 1$ (MLE) and
$c = \frac{T}{T - 1}$ (Bessel unbiased estimator).

## Main declarations

* `Papers.arxiv_2107_01352.sampleVariance`,
  `Papers.arxiv_2107_01352.sampleVariance_add_const`,
  `Papers.arxiv_2107_01352.sampleVariance_const_mul`.
* `Papers.arxiv_2107_01352.hasLaw_scaled_sampleVariance_chiSquared`,
  `Papers.arxiv_2107_01352.integral_sampleVariance_gaussian`,
  `Papers.arxiv_2107_01352.integral_sq_sampleVariance_gaussian`.
* `Papers.arxiv_2107_01352.mse_scaled_sampleVariance_gaussian`,
  `Papers.arxiv_2107_01352.sampleVariance_mse_min_iff`,
  `Papers.arxiv_2107_01352.mse_opt_sampleVariance_lt_unbiased`,
  `Papers.arxiv_2107_01352.mse_opt_sampleVariance_lt_mle`.

## Source correspondence

Corresponds to `main.tex` lines 145–158 (Section II.E).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_01352

/-- Sample variance estimator $V = \frac{1}{T} \sum_{t=1}^T (Y_t - \bar{Y})^2$ with unknown sample
mean $\bar{Y} = \frac{1}{T} \sum_{t=1}^T Y_t$ (Section II.E, line 153). -/
def sampleVariance {T : ℕ} (y : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (y t - TauCeti.finiteMean ℝ y) ^ 2

theorem sampleVariance_def {T : ℕ} (y : Fin T → ℝ) :
    sampleVariance y = (T : ℝ)⁻¹ * ∑ t : Fin T, (y t - TauCeti.finiteMean ℝ y) ^ 2 := by
  rw [sampleVariance]

theorem sampleVariance_nonneg {T : ℕ} (y : Fin T → ℝ) : 0 ≤ sampleVariance y := by
  rw [sampleVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Shift-invariance of `sampleVariance` for `1 ≤ T`: adding a constant `μ₀` to every sample
leaves `sampleVariance` unchanged. -/
theorem sampleVariance_add_const {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℝ) (μ₀ : ℝ) :
    sampleVariance (fun t ↦ μ₀ + y t) = sampleVariance y := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp (by omega)
  have hmean : TauCeti.finiteMean ℝ (fun t ↦ μ₀ + y t) = μ₀ + TauCeti.finiteMean ℝ y := by
    have hsub := TauCeti.finiteMean_sub_const (R := ℝ) (fun t ↦ μ₀ + y t) μ₀
    simpa [sub_eq_add_neg] using eq_add_of_sub_eq' hsub.symm
  simp_rw [sampleVariance_def, hmean]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; ring

/-- Quadratic scaling of `sampleVariance`: scaling every observation by `c` scales
`sampleVariance` by `c ^ 2`. -/
theorem sampleVariance_const_mul {T : ℕ} (c : ℝ) (y : Fin T → ℝ) :
    sampleVariance (fun t ↦ c * y t) = c ^ 2 * sampleVariance y := by
  have hmean : TauCeti.finiteMean ℝ (fun t ↦ c * y t) = c * TauCeti.finiteMean ℝ y := by
    simp only [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [sampleVariance_def, hmean]
  calc
    (T : ℝ)⁻¹ * ∑ t : Fin T, (c * y t - c * TauCeti.finiteMean ℝ y) ^ 2 =
        (T : ℝ)⁻¹ * ∑ t : Fin T, c ^ 2 * (y t - TauCeti.finiteMean ℝ y) ^ 2 := by
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
    _ = c ^ 2 * ((T : ℝ)⁻¹ * ∑ t : Fin T, (y t - TauCeti.finiteMean ℝ y) ^ 2) := by
      rw [← Finset.mul_sum]; ring

private lemma gaussian_centered_sampleVariance_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 1 ≤ T) {Z : Fin T → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ t, HasLaw (Z t) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (T : ℝ) * sampleVariance (fun t ↦ Z t ω))
      (TauCeti.Probability.chiSquaredMeasure ((T : ℝ) - 1)) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Zvec : Ω → EuclideanSpace ℝ (Fin T) := fun ω ↦ WithLp.toLp 2 (fun t ↦ Z t ω)
  have hZpi_meas : AEMeasurable (fun ω (t : Fin T) ↦ Z t ω) P :=
    AEMeasurable.of_eval (fun t ↦ (hlaw t).aemeasurable)
  have hZvec_meas : AEMeasurable Zvec P :=
    (WithLp.measurable_toLp 2 (Fin T → ℝ)).comp_aemeasurable hZpi_meas
  have hZvec_law : HasLaw Zvec (stdGaussian (EuclideanSpace ℝ (Fin T))) P := by
    refine ⟨hZvec_meas, ?_⟩
    have hpi : P.map (fun ω t ↦ Z t ω) = Measure.pi fun _ : Fin T ↦ gaussianReal 0 1 := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun t ↦ (hlaw t).aemeasurable).mp hindep]
      congr 1; ext t s _; exact congrArg (· s) (hlaw t).map_eq
    have hmap : P.map Zvec =
        (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      rw [← hpi, AEMeasurable.map_map_of_aemeasurable
        (WithLp.measurable_toLp 2 (Fin T → ℝ)).aemeasurable hZpi_meas]
      rfl
    rw [hmap, map_pi_eq_stdGaussian]
  let oneVec : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun _ : Fin T ↦ (T : ℝ)⁻¹.sqrt)
  have honeVec_norm : ‖oneVec‖ = 1 := by
    have hsq : ‖oneVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [oneVec, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg T)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hT_ne]
    nlinarith [norm_nonneg oneVec, hsq]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin T)) := Submodule.span ℝ {oneVec}
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin T)) := Sᗮ
  have hK_dim : Module.finrank ℝ K = T - 1 := by
    have hfin := S.finrank_add_finrank_orthogonal
    have hS_dim : Module.finrank ℝ S = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [honeVec_norm]; norm_num))
    rw [finrank_euclideanSpace_fin, hS_dim] at hfin
    change 1 + Module.finrank ℝ K = T at hfin
    omega
  have hK_cast : ((Module.finrank ℝ K : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [hK_dim, Nat.cast_sub hT, Nat.cast_one]
  have hnorm_eq (v : EuclideanSpace ℝ (Fin T)) :
      ‖K.orthogonalProjectionOnto v‖ ^ 2 = (T : ℝ) * sampleVariance (fun t ↦ v t) := by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_projection v S
    have hS_proj : S.starProjection v = ⟪oneVec, v⟫ • oneVec :=
      Submodule.starProjection_unit_singleton (𝕜 := ℝ) (v := oneVec) honeVec_norm v
    have hinner : ⟪oneVec, v⟫ = (T : ℝ).sqrt * TauCeti.finiteMean ℝ (fun t ↦ v t) := by
      have hsqrt : (T : ℝ)⁻¹.sqrt = (T : ℝ).sqrt * (T : ℝ)⁻¹ := by
        rw [Real.sqrt_inv]
        field_simp [Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < T)]
        rw [Real.sq_sqrt (Nat.cast_nonneg T)]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, oneVec,
        TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]
      rw [← Finset.sum_mul]
      calc
        (∑ i : Fin T, v i) * (T : ℝ)⁻¹.sqrt =
            (∑ i : Fin T, v i) * ((T : ℝ).sqrt * (T : ℝ)⁻¹) := by rw [hsqrt]
        _ = (T : ℝ).sqrt * ((T : ℝ)⁻¹ * ∑ t : Fin T, v t) := by ring
    have hS_norm :
        ‖S.orthogonalProjectionOnto v‖ ^ 2 =
          (T : ℝ) * (TauCeti.finiteMean ℝ (fun t ↦ v t)) ^ 2 := by
      have hsub : (S.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin T)) = S.starProjection v :=
        rfl
      rw [← Submodule.norm_coe, hsub, hS_proj, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, honeVec_norm, one_pow, mul_one, hinner, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    have hK_norm :
        ‖K.orthogonalProjectionOnto v‖ ^ 2 = ‖Sᗮ.orthogonalProjectionOnto v‖ ^ 2 := rfl
    have hsum_v : ‖v‖ ^ 2 = ∑ t : Fin T, v t ^ 2 := EuclideanSpace.real_norm_sq_eq v
    have hsv_expand : (T : ℝ) * sampleVariance (fun t ↦ v t) =
        ∑ t : Fin T, v t ^ 2 - (T : ℝ) * (TauCeti.finiteMean ℝ (fun t ↦ v t)) ^ 2 := by
      rw [sampleVariance_def, ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
      have hmean_sum : ∑ t : Fin T, v t = (T : ℝ) * TauCeti.finiteMean ℝ (fun t ↦ v t) := by
        simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, hT_ne]
      calc
        ∑ t : Fin T, (v t - TauCeti.finiteMean ℝ (fun t ↦ v t)) ^ 2 =
            ∑ t : Fin T, (v t ^ 2 - 2 * TauCeti.finiteMean ℝ (fun t ↦ v t) * v t +
              (TauCeti.finiteMean ℝ (fun t ↦ v t)) ^ 2) :=
          Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ t : Fin T, v t ^ 2 -
              2 * TauCeti.finiteMean ℝ (fun t ↦ v t) * ∑ t : Fin T, v t +
              (T : ℝ) * (TauCeti.finiteMean ℝ (fun t ↦ v t)) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ t : Fin T, v t ^ 2 - (T : ℝ) * (TauCeti.finiteMean ℝ (fun t ↦ v t)) ^ 2 := by
          rw [hmean_sum]; ring
    linarith [hpyth, hS_norm, hK_norm, hsum_v, hsv_expand]
  have hlaw_proj := hZvec_law.norm_sq_orthogonalProjectionOnto_stdGaussian K
  rw [hK_cast] at hlaw_proj
  refine hlaw_proj.congr (ae_of_all _ fun ω ↦ ?_)
  exact (hnorm_eq (Zvec ω)).symm

/-- For $1 \le T$ independent observations $Y_t \sim \mathcal{N}(\mu_0, \sigma^2)$ with
$\sigma > 0$, the rescaled sample variance $\frac{T}{\sigma^2} V$ has the chi-squared
distribution $\chi^2_{T - 1}$ (`HasLaw`). -/
theorem hasLaw_scaled_sampleVariance_chiSquared {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 1 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (T : ℝ) / σ ^ 2 * sampleVariance (fun t ↦ Y t ω))
      (TauCeti.Probability.chiSquaredMeasure ((T : ℝ) - 1)) P := by
  let Z : Fin T → Ω → ℝ := fun t ω ↦ (Y t ω - μ₀) / σ
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ y ↦ (y - μ₀) / σ) (fun _ ↦ by fun_prop)
  have hZ_law (t : Fin T) : HasLaw (Z t) (gaussianReal 0 1) P := by
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hmap : (gaussianReal μ₀ v).map (fun y ↦ (y - μ₀) / σ) = gaussianReal 0 1 := by
      have hm : (fun y : ℝ ↦ (y - μ₀) / σ) = (· / σ) ∘ (· - μ₀) := rfl
      rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const, sub_self,
        gaussianReal_map_div_const]
      congr 1
      · ring
      · ext; change (v : ℝ) / (σ ^ 2) = 1; dsimp [v]; exact div_self (sq_pos_of_pos hσ).ne'
    refine ⟨((hlaw t).aemeasurable.sub_const μ₀).div_const σ, ?_⟩
    have hcomp : P.map (Z t) = (gaussianReal μ₀ v).map (fun y ↦ (y - μ₀) / σ) := by
      rw [← (hlaw t).map_eq]
      exact (AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : Measurable (fun y : ℝ ↦ (y - μ₀) / σ)).aemeasurable
        (hlaw t).aemeasurable).symm
    exact hcomp.trans hmap
  have hlaw_Z := gaussian_centered_sampleVariance_law P hT hZ_indep hZ_law
  refine hlaw_Z.congr (ae_of_all _ fun ω ↦ ?_)
  have hshift : sampleVariance (fun t ↦ Y t ω - μ₀) = sampleVariance (fun t ↦ Y t ω) := by
    have hadd := sampleVariance_add_const hT (fun t ↦ Y t ω) (-μ₀)
    refine Eq.trans ?_ hadd
    congr 1; ext t; ring
  have hscale : sampleVariance (fun t ↦ Z t ω) = (σ⁻¹) ^ 2 * sampleVariance (fun t ↦ Y t ω) := by
    simp_rw [Z, div_eq_inv_mul, sampleVariance_const_mul]
    rw [hshift]
  dsimp only
  rw [hscale]
  field_simp [hσ_ne]

/-- Exact first moment of the sample variance under $T \ge 1$ independent
$\mathcal{N}(\mu_0, \sigma^2)$ observations: $\mathbb{E}[V] = \frac{T - 1}{T} \sigma^2$. -/
theorem integral_sampleVariance_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 1 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sampleVariance (fun t ↦ Y t ω) ∂P = ((T : ℝ) - 1) / (T : ℝ) * σ ^ 2 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hchi := hasLaw_scaled_sampleVariance_chiSquared P hT hσ hindep hlaw
  have hk0 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hint : ∫ ω, ((T : ℝ) / σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) ∂P = (T : ℝ) - 1 := by
    rw [hchi.integral_eq, TauCeti.Probability.integral_id_chiSquaredMeasure hk0]
  rw [integral_const_mul] at hint
  calc
    ∫ ω, sampleVariance (fun t ↦ Y t ω) ∂P =
        (σ ^ 2 / (T : ℝ)) * ((T : ℝ) / σ ^ 2 * ∫ ω, sampleVariance (fun t ↦ Y t ω) ∂P) := by
      field_simp [hT_ne, hσ_ne]
    _ = (σ ^ 2 / (T : ℝ)) * ((T : ℝ) - 1) := by rw [hint]
    _ = ((T : ℝ) - 1) / (T : ℝ) * σ ^ 2 := by ring

/-- Exact second moment of the sample variance under $T \ge 1$ independent
$\mathcal{N}(\mu_0, \sigma^2)$ observations:
$\mathbb{E}[V^2] = \frac{(T - 1)(T + 1)}{T^2} \sigma^4$. -/
theorem integral_sq_sampleVariance_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 1 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sampleVariance (fun t ↦ Y t ω) ^ 2 ∂P =
      ((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2 * σ ^ 4 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hchi := hasLaw_scaled_sampleVariance_chiSquared P hT hσ hindep hlaw
  have hk0 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  let μχ := TauCeti.Probability.chiSquaredMeasure ((T : ℝ) - 1)
  have : IsProbabilityMeasure μχ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk0
  have hvar : variance id μχ = 2 * ((T : ℝ) - 1) :=
    TauCeti.Probability.variance_id_chiSquaredMeasure hk0
  have hint_id : ∫ x, x ∂μχ = (T : ℝ) - 1 :=
    TauCeti.Probability.integral_id_chiSquaredMeasure hk0
  have hmemLp2 : MemLp id 2 μχ := by
    rcases hk0.eq_or_lt' with h0 | hk
    · rw [show μχ = TauCeti.Probability.chiSquaredMeasure ((T : ℝ) - 1) from rfl, h0,
        TauCeti.Probability.chiSquaredMeasure_zero]
      exact memLp_dirac (p := 2) (by norm_num)
    · have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μχ := by
        simpa [Real.rpow_two] using
          (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk 2).2 (by linarith)
      rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
      simpa [Real.norm_eq_abs, sq_abs] using h2
  have hsq_μχ : ∫ x : ℝ, x ^ 2 ∂μχ = ((T : ℝ) - 1) * ((T : ℝ) + 1) := by
    have hv := variance_eq_sub hmemLp2
    rw [hvar] at hv
    simp only [Pi.pow_apply, id_eq, hint_id] at hv
    linarith
  have hsq_P :
      ∫ ω, ((T : ℝ) / σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) ^ 2 ∂P =
        ((T : ℝ) - 1) * ((T : ℝ) + 1) := by
    simpa [Function.comp_def] using
      (hchi.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans hsq_μχ
  have hpull :
      ∫ ω, ((T : ℝ) / σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) ^ 2 ∂P =
        ((T : ℝ) / σ ^ 2) ^ 2 * ∫ ω, sampleVariance (fun t ↦ Y t ω) ^ 2 ∂P := by
    simp_rw [mul_pow, integral_const_mul]
  rw [hpull] at hsq_P
  calc
    ∫ ω, sampleVariance (fun t ↦ Y t ω) ^ 2 ∂P =
        (σ ^ 4 / (T : ℝ) ^ 2) *
          (((T : ℝ) / σ ^ 2) ^ 2 * ∫ ω, sampleVariance (fun t ↦ Y t ω) ^ 2 ∂P) := by
      field_simp [hT_ne, hσ_ne]
    _ = (σ ^ 4 / (T : ℝ) ^ 2) * (((T : ℝ) - 1) * ((T : ℝ) + 1)) := by rw [hsq_P]
    _ = ((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2 * σ ^ 4 := by ring

/-- Exact MSE of any rescaled sample variance estimator `c * V` relative to `σ^2`:
$\mathbb{E}[(c V - \sigma^2)^2] = \left(c^2 \frac{(T - 1)(T + 1)}{T^2} - 2 c \frac{T - 1}{T}
+ 1\right) \sigma^4$. -/
theorem mse_scaled_sampleVariance_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 1 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, (c * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P =
      (c ^ 2 * (((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2) -
        2 * c * (((T : ℝ) - 1) / (T : ℝ)) + 1) * σ ^ 4 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hchi := hasLaw_scaled_sampleVariance_chiSquared P hT hσ hindep hlaw
  have hk0 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hint_V : Integrable (fun ω ↦ sampleVariance (fun t ↦ Y t ω)) P := by
    have h1 : Integrable (fun ω ↦ (T : ℝ) / σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) P := by
      rcases hk0.eq_or_lt' with h0 | hk
      · exact hchi.integrable_comp (f := fun x : ℝ ↦ x)
          (by rw [h0, TauCeti.Probability.chiSquaredMeasure_zero]; exact integrable_dirac (by simp))
      · have hgi : Integrable (fun x : ℝ ↦ x)
            (TauCeti.Probability.chiSquaredMeasure ((T : ℝ) - 1)) := by
          have h := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk 1).2 (by linarith)
          exact h.congr (ae_of_all _ fun x ↦ by simp)
        exact hchi.integrable_comp hgi
    have hmul := h1.const_mul (σ ^ 2 / (T : ℝ))
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hσ_ne : σ ≠ 0 := hσ.ne'
    exact hmul.congr (ae_of_all _ fun ω ↦ by field_simp [hT_ne, hσ_ne])
  have hint_V2 : Integrable (fun ω ↦ sampleVariance (fun t ↦ Y t ω) ^ 2) P := by
    have h2 : Integrable (fun ω ↦ ((T : ℝ) / σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) ^ 2) P := by
      rcases hk0.eq_or_lt' with h0 | hk
      · exact hchi.integrable_comp (f := fun x : ℝ ↦ x ^ 2)
          (by rw [h0, TauCeti.Probability.chiSquaredMeasure_zero]; exact integrable_dirac (by simp))
      · have hg2 : Integrable (fun x : ℝ ↦ x ^ 2)
            (TauCeti.Probability.chiSquaredMeasure ((T : ℝ) - 1)) := by
          have h := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk 2).2 (by linarith)
          exact h.congr (ae_of_all _ fun x ↦ by simp)
        exact hchi.integrable_comp hg2
    have hmul := h2.const_mul (σ ^ 4 / (T : ℝ) ^ 2)
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hσ_ne : σ ≠ 0 := hσ.ne'
    exact hmul.congr (ae_of_all _ fun ω ↦ by field_simp [hT_ne, hσ_ne])
  simp_rw [show ∀ ω, (c * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 =
      (c ^ 2 * sampleVariance (fun t ↦ Y t ω) ^ 2 -
        2 * c * σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) + σ ^ 4 from fun _ ↦ by ring]
  rw [integral_add (f := fun ω ↦ c ^ 2 * sampleVariance (fun t ↦ Y t ω) ^ 2 -
        2 * c * σ ^ 2 * sampleVariance (fun t ↦ Y t ω)) (g := fun _ ↦ σ ^ 4)
      ((hint_V2.const_mul _).sub (hint_V.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω ↦ c ^ 2 * sampleVariance (fun t ↦ Y t ω) ^ 2)
      (g := fun ω ↦ 2 * c * σ ^ 2 * sampleVariance (fun t ↦ Y t ω))
      (hint_V2.const_mul _) (hint_V.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sq_sampleVariance_gaussian P hT hσ hindep hlaw,
    integral_sampleVariance_gaussian P hT hσ hindep hlaw]
  ring

/-- **Parameter-free unique optimal scaling of the Gaussian sample variance** (Section II.E,
line 153): for $T \ge 2$ independent observations $Y_t \sim \mathcal{N}(\mu_0, \sigma^2)$ with
$\sigma > 0$, the MSE $\langle (c V - \sigma^2)^2 \rangle$ is uniquely minimized at
$c^* = \frac{T}{T + 1}$, independent of both $\mu_0$ and $\sigma^2$. -/
theorem sampleVariance_mse_min_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 2 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    (∀ c' : ℝ,
      ∫ ω, (c * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P ≤
        ∫ ω, (c' * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P) ↔
      c = (T : ℝ) / ((T : ℝ) + 1) := by
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hTp1 : (0 : ℝ) < (T : ℝ) + 1 := by linarith
  have ha : 0 < ((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2 * σ ^ 4 := by positivity
  let a : ℝ := ((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2 * σ ^ 4
  let b : ℝ := ((T : ℝ) - 1) / (T : ℝ) * σ ^ 4
  have hrw (x : ℝ) :
      ∫ ω, (x * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P =
        (a * x ^ 2 - 2 * b * x) + σ ^ 4 := by
    rw [mse_scaled_sampleVariance_gaussian P hT1 hσ hindep hlaw x]
    dsimp [a, b]; ring
  simp_rw [hrw, add_le_add_iff_right]
  let x₀ : ℝ := (T : ℝ) / ((T : ℝ) + 1)
  have hba : b / a = x₀ := by
    dsimp [a, b, x₀]
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hTm1_ne : (T : ℝ) - 1 ≠ 0 := hTm1.ne'
    have hTp1_ne : (T : ℝ) + 1 ≠ 0 := hTp1.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp [hT_ne, hTm1_ne, hTp1_ne, hσ_ne]
  have hident (u : ℝ) : a * u ^ 2 - 2 * b * u = a * (u - x₀) ^ 2 - b ^ 2 / a := by
    have hne : a ≠ 0 := ha.ne'
    rw [← hba]; field_simp [hne]; ring
  constructor
  · intro h
    have hle := h x₀
    rw [hident c, hident x₀, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub] at hle
    have h0 : a * (c - x₀) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h0 ha) (sq_nonneg _)))
  · rintro rfl c'
    rw [hident x₀, hident c', sub_self, zero_pow two_ne_zero, mul_zero, zero_sub]
    have hnn : 0 ≤ a * (c' - x₀) ^ 2 := by positivity
    linarith

/-- For $T \ge 2$, the optimal scaling $c^* = \frac{T}{T + 1}$ strictly reduces MSE compared to
the Bessel unbiased scaling $c = \frac{T}{T - 1}$. -/
theorem mse_opt_sampleVariance_lt_unbiased {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 2 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ((T : ℝ) / ((T : ℝ) + 1) * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P <
      ∫ ω, ((T : ℝ) / ((T : ℝ) - 1) * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P := by
  have hT1 : 1 ≤ T := by omega
  rw [mse_scaled_sampleVariance_gaussian P hT1 hσ hindep hlaw,
    mse_scaled_sampleVariance_gaussian P hT1 hσ hindep hlaw]
  have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hTp1 : (0 : ℝ) < (T : ℝ) + 1 := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlhs : (((T : ℝ) / ((T : ℝ) + 1)) ^ 2 * (((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2) -
      2 * ((T : ℝ) / ((T : ℝ) + 1)) * (((T : ℝ) - 1) / (T : ℝ)) + 1) =
      2 / ((T : ℝ) + 1) := by
    field_simp [hT_pos.ne', hTp1.ne']; ring
  have hrhs : (((T : ℝ) / ((T : ℝ) - 1)) ^ 2 * (((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2) -
      2 * ((T : ℝ) / ((T : ℝ) - 1)) * (((T : ℝ) - 1) / (T : ℝ)) + 1) =
      2 / ((T : ℝ) - 1) := by
    field_simp [hT_pos.ne', hTm1.ne']; ring
  rw [hlhs, hrhs]
  refine mul_lt_mul_of_pos_right ?_ (pow_pos hσ 4)
  exact div_lt_div_of_pos_left two_pos hTm1 (by linarith)

/-- For $T \ge 2$, the optimal scaling $c^* = \frac{T}{T + 1}$ strictly reduces MSE compared to
the unscaled MLE $c = 1$. -/
theorem mse_opt_sampleVariance_lt_mle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (hT : 2 ≤ T) {Y : Fin T → Ω → ℝ} {μ₀ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ t, HasLaw (Y t) (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ((T : ℝ) / ((T : ℝ) + 1) * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P <
      ∫ ω, (1 * sampleVariance (fun t ↦ Y t ω) - σ ^ 2) ^ 2 ∂P := by
  have hT1 : 1 ≤ T := by omega
  rw [mse_scaled_sampleVariance_gaussian P hT1 hσ hindep hlaw,
    mse_scaled_sampleVariance_gaussian P hT1 hσ hindep hlaw]
  have hTp1 : (0 : ℝ) < (T : ℝ) + 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlhs : (((T : ℝ) / ((T : ℝ) + 1)) ^ 2 * (((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2) -
      2 * ((T : ℝ) / ((T : ℝ) + 1)) * (((T : ℝ) - 1) / (T : ℝ)) + 1) =
      2 / ((T : ℝ) + 1) := by
    field_simp [hT_pos.ne', hTp1.ne']; ring
  have hrhs : ((1 : ℝ) ^ 2 * (((T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ) ^ 2) -
      2 * (1 : ℝ) * (((T : ℝ) - 1) / (T : ℝ)) + 1) =
      (2 * (T : ℝ) - 1) / (T : ℝ) ^ 2 := by
    field_simp [hT_pos.ne']; ring
  rw [hlhs, hrhs]
  refine mul_lt_mul_of_pos_right ?_ (pow_pos hσ 4)
  rw [div_lt_div_iff₀ hTp1 (pow_pos hT_pos 2)]
  have hT_ge2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  nlinarith

end Papers.arxiv_2107_01352
