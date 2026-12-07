module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieao Zhu, Zijian Zhang, Zhongzhichao Wan,
   Linglong Dai, "Finite-Time Capacity: Making Exceed-Shannon Possible?", arXiv:2111.00444 (v3),
   https://arxiv.org/abs/2111.00444. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_00444.Defs

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Section II Finite-Sample Gaussian Discretization, Entropy, Mutual Information, and DPI

This module proves the Section II and Appendix A finite-sample stochastic-process results of
Jieao Zhu, Zijian Zhang, Zhongzhichao Wan, and Linglong Dai, *"Finite-Time Capacity: Making
Exceed-Shannon Possible?"* (`arXiv:2111.00444v3`, `journal.tex`):

1. **Kolmogorov realization of stationary additive Gaussian waveform channels**:
   `Papers.arxiv_2111_00444.exists_stationary_additiveGaussianChannel`.
2. **Finite-sample Gaussian laws and covariance additivity (`L125–133`)**:
   `Papers.arxiv_2111_00444.IsZeroMeanGaussianProcess.hasLaw_toLp_sampleVec`,
   `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel.processAutocorr_receivedProcess`,
   `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel.sampleCovMatrix_receivedProcess`.
3. **Differential entropy (Eq. (4)) and log-determinant mutual information (Eq. (5)) (`L134–143`)**:
   `Papers.arxiv_2111_00444.gaussianVec_diffEntropy_eq`,
   `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel.sampleMutualInfo_eq_half_log_det_div`,
   `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel.sampleMutualInfo_eq_sub_diffEntropy`,
   `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel.sampleMutualInfo_eq_awgnSampleMutualInfo`.
4. **Data processing inequality, doubling monotonicity (`L144`), and Eq. (7) `sinc` Fourier
   transform**:
   `Papers.arxiv_2111_00444.sampleMutualInfo_subgrid_le`,
   `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel.sampleMutualInfo_uniformGrid_le_double`,
   `Papers.arxiv_2111_00444.integral_bandlimitedRectPSD_mul_cos`.
-/

public section

noncomputable section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Real
  TauCeti.Probability Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2111_00444

/-! ### 1. Zero-mean Gaussian process moments and canonical channel realization -/

theorem IsZeroMeanGaussianProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsZeroMeanGaussianProcess X P) :
    IsProbabilityMeasure P :=
  hX.isGaussianProcess.isProbabilityMeasure

theorem IsZeroMeanGaussianProcess.memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsZeroMeanGaussianProcess X P) (t : ℝ) :
    MemLp (X t) 2 P :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- For a zero-mean Gaussian process `X`, `processAutocorr X P t₁ t₂` equals `cov[X t₁, X t₂; P]`.
-/
theorem IsZeroMeanGaussianProcess.cov_eq_processAutocorr {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsZeroMeanGaussianProcess X P) (t₁ t₂ : ℝ) :
    cov[X t₁, X t₂; P] = processAutocorr X P t₁ t₂ := by
  have := hX.isProbabilityMeasure
  rw [covariance_eq_sub (hX.memLp_two t₁) (hX.memLp_two t₂), processAutocorr_apply]
  change (∫ ω, X t₁ ω * X t₂ ω ∂P) - (∫ ω, X t₁ ω ∂P) * (∫ ω, X t₂ ω ∂P) =
    ∫ ω, X t₁ ω * X t₂ ω ∂P
  rw [hX.integral_eq_zero t₁, hX.integral_eq_zero t₂, mul_zero, sub_zero]

theorem IsZeroMeanGaussianProcess.isCovarianceKernel_processAutocorr {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsZeroMeanGaussianProcess X P) :
    IsCovarianceKernel (processAutocorr X P) := by
  have := hX.isProbabilityMeasure
  have heq : processAutocorr X P = fun t₁ t₂ ↦ cov[X t₁, X t₂; P] :=
    funext fun t₁ ↦ funext fun t₂ ↦ (hX.cov_eq_processAutocorr t₁ t₂).symm
  rw [heq]
  exact isCovarianceKernel_covariance P hX.memLp_two

/-- Canonical Kolmogorov product-space realization of an independent stationary additive Gaussian
waveform channel for any stationary covariance kernels `(t₁, t₂) ↦ rX (t₁ - t₂)` and
`(t₁, t₂) ↦ rN (t₁ - t₂)`. -/
theorem exists_stationary_additiveGaussianChannel {rX rN : ℝ → ℝ}
    (hKX : IsCovarianceKernel fun t₁ t₂ ↦ rX (t₁ - t₂))
    (hKN : IsCovarianceKernel fun t₁ t₂ ↦ rN (t₁ - t₂)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X N : ℝ → Ω → ℝ),
      IsStationaryGaussianProcess X P rX ∧
        IsStationaryGaussianProcess N P rN ∧
        IsAdditiveGaussianChannel X N P := by
  let μX : Measure (ℝ → ℝ) := gaussianProcessLaw 0 (fun t₁ t₂ ↦ rX (t₁ - t₂)) hKX
  let μN : Measure (ℝ → ℝ) := gaussianProcessLaw 0 (fun t₁ t₂ ↦ rN (t₁ - t₂)) hKN
  let P : Measure ((ℝ → ℝ) × (ℝ → ℝ)) := μX.prod μN
  let X : ℝ → (ℝ → ℝ) × (ℝ → ℝ) → ℝ := fun t p ↦ p.1 t
  let N : ℝ → (ℝ → ℝ) × (ℝ → ℝ) → ℝ := fun t p ↦ p.2 t
  have hfst : HasLaw Prod.fst μX P := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd μN P := measurePreserving_snd.hasLaw
  have hindep : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  have hX_gp : IsGaussianProcess X P := ⟨fun I ↦
    ⟨((Finset.measurable_restrict I).comp measurable_fst).aemeasurable, by
      have hI := (isGaussianProcess_eval_gaussianProcessLaw 0 _ hKX).hasGaussianLaw I
      have hmap : P.map (fun p ↦ I.restrict (X · p)) = μX.map I.restrict := by
        rw [← hfst.map_eq, Measure.map_map (Finset.measurable_restrict I) measurable_fst]
        rfl
      rw [hmap]
      exact hI.isGaussian_map⟩⟩
  have hN_gp : IsGaussianProcess N P := ⟨fun I ↦
    ⟨((Finset.measurable_restrict I).comp measurable_snd).aemeasurable, by
      have hI := (isGaussianProcess_eval_gaussianProcessLaw 0 _ hKN).hasGaussianLaw I
      have hmap : P.map (fun p ↦ I.restrict (N · p)) = μN.map I.restrict := by
        rw [← hsnd.map_eq, Measure.map_map (Finset.measurable_restrict I) measurable_snd]
        rfl
      rw [hmap]
      exact hI.isGaussian_map⟩⟩
  have hX_zm : IsZeroMeanGaussianProcess X P := by
    refine ⟨fun t ↦ (measurable_pi_apply t).comp measurable_fst, hX_gp, fun t ↦ ?_⟩
    have h : ∫ ω, ω t ∂μX = (0 : ℝ → ℝ) t :=
      integral_eval_gaussianProcessLaw 0 (fun t₁ t₂ ↦ rX (t₁ - t₂)) hKX t
    rw [← hfst.map_eq, integral_map measurable_fst.aemeasurable (f := fun ω : ℝ → ℝ ↦ ω t)
      ((measurable_pi_apply t).aestronglyMeasurable)] at h
    exact h
  have hN_zm : IsZeroMeanGaussianProcess N P := by
    refine ⟨fun t ↦ (measurable_pi_apply t).comp measurable_snd, hN_gp, fun t ↦ ?_⟩
    have h : ∫ ω, ω t ∂μN = (0 : ℝ → ℝ) t :=
      integral_eval_gaussianProcessLaw 0 (fun t₁ t₂ ↦ rN (t₁ - t₂)) hKN t
    rw [← hsnd.map_eq, integral_map measurable_snd.aemeasurable (f := fun ω : ℝ → ℝ ↦ ω t)
      ((measurable_pi_apply t).aestronglyMeasurable)] at h
    exact h
  have hX_stat : IsStationaryGaussianProcess X P rX := by
    refine ⟨hX_zm, fun t₁ t₂ ↦ ?_⟩
    rw [← hX_zm.cov_eq_processAutocorr]
    have h : cov[fun ω ↦ ω t₁, fun ω ↦ ω t₂; μX] = rX (t₁ - t₂) :=
      covariance_eval_gaussianProcessLaw 0 (fun s₁ s₂ ↦ rX (s₁ - s₂)) hKX t₁ t₂
    rw [← hfst.map_eq, covariance_map (measurable_pi_apply t₁).aestronglyMeasurable
      (measurable_pi_apply t₂).aestronglyMeasurable measurable_fst.aemeasurable] at h
    exact h
  have hN_stat : IsStationaryGaussianProcess N P rN := by
    refine ⟨hN_zm, fun t₁ t₂ ↦ ?_⟩
    rw [← hN_zm.cov_eq_processAutocorr]
    have h : cov[fun ω ↦ ω t₁, fun ω ↦ ω t₂; μN] = rN (t₁ - t₂) :=
      covariance_eval_gaussianProcessLaw 0 (fun s₁ s₂ ↦ rN (s₁ - s₂)) hKN t₁ t₂
    rw [← hsnd.map_eq, covariance_map (measurable_pi_apply t₁).aestronglyMeasurable
      (measurable_pi_apply t₂).aestronglyMeasurable measurable_snd.aemeasurable] at h
    exact h
  exact ⟨(ℝ → ℝ) × (ℝ → ℝ), inferInstance, P, inferInstance, X, N, hX_stat, hN_stat,
    ⟨hX_zm, hN_zm, hindep⟩⟩

/-! ### 2. Finite-sample multivariate Gaussian laws and covariance additivity -/

/-- Finite-sample law of a zero-mean Gaussian process: `WithLp.toLp 2 (sampleVec X t ·)` has law
`multivariateGaussian 0 (sampleCovMatrix (processAutocorr X P) t)`. -/
theorem IsZeroMeanGaussianProcess.hasLaw_toLp_sampleVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsZeroMeanGaussianProcess X P)
    {n : ℕ} (t : Fin n → ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω))
      (multivariateGaussian 0 (sampleCovMatrix (processAutocorr X P) t)) P := by
  have := hX.isProbabilityMeasure
  have hK : (sampleCovMatrix (processAutocorr X P) t).PosSemidef :=
    posSemidef_sampleCovMatrix_of_isCovarianceKernel hX.isCovarianceKernel_processAutocorr t
  have hY_gp : IsGaussianProcess (fun i : Fin n ↦ X (t i)) P :=
    IsGaussianProcess.of_isGaussianProcess hX.isGaussianProcess fun i ↦
      ⟨{t i}, ContinuousLinearMap.proj (R := ℝ) ⟨t i, Finset.mem_singleton_self _⟩, fun _ ↦ rfl⟩
  let eUniv : (↥(Finset.univ : Finset (Fin n)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i : Fin n ↦
        ContinuousLinearMap.proj (R := ℝ) (⟨i, Finset.mem_univ i⟩ :
          ↥(Finset.univ : Finset (Fin n))))
  have h_gauss_law : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω)) P := by
    have h1 := HasGaussianLaw.map_fun (hY_gp.hasGaussianLaw Finset.univ) eUniv
    have heq_fn : (fun ω ↦ eUniv ((Finset.univ : Finset (Fin n)).restrict (fun i ↦ X (t i) ω))) =
        fun ω ↦ WithLp.toLp 2 (sampleVec X t ω) := by
      ext ω i
      simp [eUniv, sampleVec_apply]
    rwa [heq_fn] at h1
  have hm_vec : Measurable (sampleVec X t) := by
    rw [sampleVec_def]
    exact measurable_pi_iff.2 fun i ↦ hX.measurable (t i)
  have hm_lp : Measurable (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp hm_vec
  refine ⟨hm_lp.aemeasurable, ?_⟩
  have : IsGaussian (P.map (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω))) :=
    h_gauss_law.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_map hm_lp.aemeasurable (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) (by fun_prop),
      integral_id_multivariateGaussian]
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    have heq : (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω)) = fun ω ↦ eLp (sampleVec X t ω) := rfl
    rw [heq, ContinuousLinearEquiv.integral_comp_comm]
    have hint_zero : ∫ ω, sampleVec X t ω ∂P = 0 := by
      ext i
      rw [sampleVec_def, eval_integral (fun j ↦ (hX.memLp_two (t j)).integrable one_le_two),
        Pi.zero_apply]
      exact hX.integral_eq_zero (t i)
    rw [hint_zero, map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hK,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hm_lp.aemeasurable]
    have hproj (k : Fin n) :
        (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis k, u⟫_ℝ) ∘
          (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω)) = X (t k) := by
      ext ω; simp [PiLp.inner_apply, sampleVec_apply]
    rw [hproj i, hproj j, hX.cov_eq_processAutocorr]
    simp [sampleCovMatrix_apply]

/-- Independence of `sampleVec X t` and `sampleVec N t` under `IsAdditiveGaussianChannel`. -/
theorem IsAdditiveGaussianChannel.indepFun_sampleVec {Ω : Type*} [MeasurableSpace Ω]
    {X N : ℝ → Ω → ℝ} {P : Measure Ω} (hch : IsAdditiveGaussianChannel X N P)
    {n : ℕ} (t : Fin n → ℝ) :
    IndepFun (sampleVec X t) (sampleVec N t) P := by
  have hm : Measurable (fun (f : ℝ → ℝ) (i : Fin n) ↦ f (t i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (t i)
  rw [sampleVec_def, sampleVec_def]
  exact hch.indepFun.comp hm hm

/-- Additivity of autocorrelation `R_Y(t₁, t₂) = R_X(t₁, t₂) + R_N(t₁, t₂)` for independent
zero-mean signal and noise (`journal.tex`, `L132`). -/
theorem IsAdditiveGaussianChannel.processAutocorr_receivedProcess {Ω : Type*} [MeasurableSpace Ω]
    {X N : ℝ → Ω → ℝ} {P : Measure Ω} (hch : IsAdditiveGaussianChannel X N P) (t₁ t₂ : ℝ) :
    processAutocorr (receivedProcess X N) P t₁ t₂ =
      processAutocorr X P t₁ t₂ + processAutocorr N P t₁ t₂ := by
  have := hch.signal.isProbabilityMeasure
  have hind₁₂ : IndepFun (X t₁) (N t₂) P :=
    hch.indepFun.comp (measurable_pi_apply t₁) (measurable_pi_apply t₂)
  have hind₂₁ : IndepFun (N t₁) (X t₂) P :=
    hch.indepFun.symm.comp (measurable_pi_apply t₁) (measurable_pi_apply t₂)
  have hX₁ := hch.signal.memLp_two t₁
  have hX₂ := hch.signal.memLp_two t₂
  have hN₁ := hch.noise.memLp_two t₁
  have hN₂ := hch.noise.memLp_two t₂
  have hcross₁₂ : ∫ ω, X t₁ ω * N t₂ ω ∂P = 0 := by
    have hc := hind₁₂.covariance_eq_zero hX₁ hN₂
    rw [covariance_eq_sub hX₁ hN₂] at hc
    change (∫ ω, X t₁ ω * N t₂ ω ∂P) - (∫ ω, X t₁ ω ∂P) * (∫ ω, N t₂ ω ∂P) = 0 at hc
    rw [hch.signal.integral_eq_zero t₁, zero_mul, sub_zero] at hc
    exact hc
  have hcross₂₁ : ∫ ω, N t₁ ω * X t₂ ω ∂P = 0 := by
    have hc := hind₂₁.covariance_eq_zero hN₁ hX₂
    rw [covariance_eq_sub hN₁ hX₂] at hc
    change (∫ ω, N t₁ ω * X t₂ ω ∂P) - (∫ ω, N t₁ ω ∂P) * (∫ ω, X t₂ ω ∂P) = 0 at hc
    rw [hch.noise.integral_eq_zero t₁, zero_mul, sub_zero] at hc
    exact hc
  have hint_XX : Integrable (fun ω ↦ X t₁ ω * X t₂ ω) P := hX₁.integrable_mul hX₂
  have hint_NN : Integrable (fun ω ↦ N t₁ ω * N t₂ ω) P := hN₁.integrable_mul hN₂
  have hint_XN : Integrable (fun ω ↦ X t₁ ω * N t₂ ω) P := hX₁.integrable_mul hN₂
  have hint_NX : Integrable (fun ω ↦ N t₁ ω * X t₂ ω) P := hN₁.integrable_mul hX₂
  have hexp : (fun ω ↦ receivedProcess X N t₁ ω * receivedProcess X N t₂ ω) =
      fun ω ↦ (X t₁ ω * X t₂ ω + N t₁ ω * N t₂ ω) + (X t₁ ω * N t₂ ω + N t₁ ω * X t₂ ω) := by
    ext ω; simp only [receivedProcess_apply]; ring
  rw [processAutocorr_apply, hexp,
    integral_add (hint_XX.fun_add hint_NN) (hint_XN.fun_add hint_NX),
    integral_add hint_XX hint_NN, integral_add hint_XN hint_NX,
    hcross₁₂, hcross₂₁, add_zero, add_zero]
  simp only [processAutocorr_apply]

/-- Additivity of sample covariance matrices `𝐊_Y = 𝐊_X + 𝐊_N` (`journal.tex`, `L132`). -/
theorem IsAdditiveGaussianChannel.sampleCovMatrix_receivedProcess {Ω : Type*} [MeasurableSpace Ω]
    {X N : ℝ → Ω → ℝ} {P : Measure Ω} (hch : IsAdditiveGaussianChannel X N P)
    {n : ℕ} (t : Fin n → ℝ) :
    sampleCovMatrix (processAutocorr (receivedProcess X N) P) t =
      sampleCovMatrix (processAutocorr X P) t + sampleCovMatrix (processAutocorr N P) t := by
  ext i j
  simp only [sampleCovMatrix_apply, Matrix.add_apply, hch.processAutocorr_receivedProcess]

/-! ### 3. Differential entropy (Eq. (4)), log-det mutual information (Eq. (5)), and DPI -/

/-- **Eq. (4)** (`\label{eq_grv_diff_entropy}`, `L136`): differential entropy of an `n`-dimensional
zero-mean Gaussian vector with positive-definite covariance matrix `𝐊`:
`h(𝐔) = (1 / 2) log ((2 π e)ⁿ det 𝐊)`. -/
theorem gaussianVec_diffEntropy_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    (relDiffEntropy volume (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) K)).toReal =
      (1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ n * K.det) := by
  simpa [Fintype.card_fin] using
    toReal_relDiffEntropy_volume_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) hK

/-- **Eq. (5)** (`\label{eq_I_expression}`, `L141`): for an independent zero-mean additive Gaussian
channel `(X, N)` and sampling instants `t : Fin n → ℝ` with positive-definite noise covariance
`𝐊_N`, `I(t₁ⁿ) = (1 / 2) log (det (𝐊_X + 𝐊_N) / det 𝐊_N)`. -/
theorem IsAdditiveGaussianChannel.sampleMutualInfo_eq_half_log_det_div
    {Ω : Type*} [MeasurableSpace Ω] {X N : ℝ → Ω → ℝ} {P : Measure Ω}
    (hch : IsAdditiveGaussianChannel X N P) {n : ℕ} (t : Fin n → ℝ)
    (hKN : (sampleCovMatrix (processAutocorr N P) t).PosDef) :
    sampleMutualInfo X (receivedProcess X N) P t =
      (1 / 2 : ℝ) * Real.log
        ((sampleCovMatrix (processAutocorr X P) t +
            sampleCovMatrix (processAutocorr N P) t).det /
          (sampleCovMatrix (processAutocorr N P) t).det) := by
  have := hch.signal.isProbabilityMeasure
  have hSX : (sampleCovMatrix (processAutocorr X P) t).PosSemidef :=
    posSemidef_sampleCovMatrix_of_isCovarianceKernel hch.signal.isCovarianceKernel_processAutocorr t
  have hY : sampleVec (receivedProcess X N) t = fun ω ↦ sampleVec X t ω + sampleVec N t ω := by
    ext ω i; simp [sampleVec_apply]
  rw [sampleMutualInfo_apply, hY]
  exact toReal_mutualInfoRV_add_pi_gaussian hSX hKN
    (hch.signal.hasLaw_toLp_sampleVec t) (hch.noise.hasLaw_toLp_sampleVec t)
    (hch.indepFun_sampleVec t)

/-- Differential-entropy difference form `I(t₁ⁿ) = h(𝐘(t₁ⁿ)) - h(𝐍(t₁ⁿ))` (`journal.tex`, `L134`).
-/
theorem IsAdditiveGaussianChannel.sampleMutualInfo_eq_sub_diffEntropy
    {Ω : Type*} [MeasurableSpace Ω] {X N : ℝ → Ω → ℝ} {P : Measure Ω}
    (hch : IsAdditiveGaussianChannel X N P) {n : ℕ} (t : Fin n → ℝ)
    (hKN : (sampleCovMatrix (processAutocorr N P) t).PosDef) :
    sampleMutualInfo X (receivedProcess X N) P t =
      (relDiffEntropy volume
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (sampleCovMatrix (processAutocorr (receivedProcess X N) P) t))).toReal -
        (relDiffEntropy volume
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (sampleCovMatrix (processAutocorr N P) t))).toReal := by
  have := hch.signal.isProbabilityMeasure
  have hSX : (sampleCovMatrix (processAutocorr X P) t).PosSemidef :=
    posSemidef_sampleCovMatrix_of_isCovarianceKernel hch.signal.isCovarianceKernel_processAutocorr t
  have hXN_lp : IndepFun (fun ω ↦ WithLp.toLp 2 (sampleVec X t ω))
      (fun ω ↦ WithLp.toLp 2 (sampleVec N t ω)) P :=
    (hch.indepFun_sampleVec t).comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  have hmi_eq := toReal_mutualInfoRV_add_eq_sub_relDiffEntropy hSX hKN
    (hch.signal.hasLaw_toLp_sampleVec t) (hch.noise.hasLaw_toLp_sampleVec t) hXN_lp
  have hmi_lp := toReal_mutualInfoRV_add_multivariateGaussian hSX hKN
    (hch.signal.hasLaw_toLp_sampleVec t) (hch.noise.hasLaw_toLp_sampleVec t) hXN_lp
  rw [hch.sampleMutualInfo_eq_half_log_det_div t hKN, ← hmi_lp, hmi_eq, add_zero,
    hch.sampleCovMatrix_receivedProcess t]

/-- **Data processing inequality on subgrids**: if `t : Fin m → ℝ` factors as `s ∘ σ` for
`σ : Fin m → Fin n`, then `I(t) ≤ I(s)` whenever `I(s) < ∞` (`journal.tex`, `L144`). -/
theorem sampleMutualInfo_subgrid_le {Ω : Type*} [MeasurableSpace Ω] {X Y : ℝ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ u, Measurable (X u)) (hY : ∀ u, Measurable (Y u))
    {m n : ℕ} (s : Fin n → ℝ) (σ : Fin m → Fin n)
    (hfin : mutualInfoRV (sampleVec X s) (sampleVec Y s) P ≠ ∞) :
    sampleMutualInfo X Y P (s ∘ σ) ≤ sampleMutualInfo X Y P s := by
  let proj : (Fin n → ℝ) → (Fin m → ℝ) := fun v j ↦ v (σ j)
  have hproj : Measurable proj := measurable_pi_iff.2 fun j ↦ measurable_pi_apply (σ j)
  have hXs : AEMeasurable (sampleVec X s) P := by
    rw [sampleVec_def]
    exact (measurable_pi_iff.2 fun i ↦ hX (s i)).aemeasurable
  have hYs : AEMeasurable (sampleVec Y s) P := by
    rw [sampleVec_def]
    exact (measurable_pi_iff.2 fun i ↦ hY (s i)).aemeasurable
  have hcompX : sampleVec X (s ∘ σ) = proj ∘ sampleVec X s := by
    ext ω j; simp [proj, sampleVec_apply]
  have hcompY : sampleVec Y (s ∘ σ) = proj ∘ sampleVec Y s := by
    ext ω j; simp [proj, sampleVec_apply]
  rw [sampleMutualInfo_apply, sampleMutualInfo_apply, hcompX, hcompY]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_comp_le hXs hYs hproj hproj)

/-- **Dyadic doubling monotonicity of `I(t₁ⁿ)` (`journal.tex`, `L144`)**: on the uniform grid
`uniformGrid T n`, doubling `n ↦ 2 * n` monotonically increases `sampleMutualInfo` via the data
processing inequality. -/
theorem IsAdditiveGaussianChannel.sampleMutualInfo_uniformGrid_le_double
    {Ω : Type*} [MeasurableSpace Ω] {X N : ℝ → Ω → ℝ} {P : Measure Ω}
    (hch : IsAdditiveGaussianChannel X N P) (T : ℝ) (n : ℕ)
    (hKN₂ : (sampleCovMatrix (processAutocorr N P) (uniformGrid T (2 * n))).PosDef) :
    sampleMutualInfo X (receivedProcess X N) P (uniformGrid T n) ≤
      sampleMutualInfo X (receivedProcess X N) P (uniformGrid T (2 * n)) := by
  have := hch.signal.isProbabilityMeasure
  let σ : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.1, by omega⟩
  have hgrid : uniformGrid T n = uniformGrid T (2 * n) ∘ σ := by
    ext i
    simp only [Function.comp_apply, uniformGrid_apply, σ]
    push_cast
    rcases eq_or_ne n 0 with rfl | hn
    · exact Fin.elim0 i
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      field_simp [hn']
  have hSX₂ : (sampleCovMatrix (processAutocorr X P) (uniformGrid T (2 * n))).PosSemidef :=
    posSemidef_sampleCovMatrix_of_isCovarianceKernel hch.signal.isCovarianceKernel_processAutocorr _
  have hfin : mutualInfoRV (sampleVec X (uniformGrid T (2 * n)))
      (sampleVec (receivedProcess X N) (uniformGrid T (2 * n))) P ≠ ∞ := by
    let e : (Fin (2 * n) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (2 * n)) :=
      MeasurableEquiv.toLp 2 (Fin (2 * n) → ℝ)
    have hX_meas : Measurable (sampleVec X (uniformGrid T (2 * n))) := by
      rw [sampleVec_def]
      exact measurable_pi_iff.2 fun i ↦ hch.signal.measurable _
    have hN_meas : Measurable (sampleVec N (uniformGrid T (2 * n))) := by
      rw [sampleVec_def]
      exact measurable_pi_iff.2 fun i ↦ hch.noise.measurable _
    have hXN_lp : IndepFun
        (fun ω ↦ WithLp.toLp 2 (sampleVec X (uniformGrid T (2 * n)) ω))
        (fun ω ↦ WithLp.toLp 2 (sampleVec N (uniformGrid T (2 * n)) ω)) P :=
      (hch.indepFun_sampleVec _).comp e.measurable e.measurable
    have hle : mutualInfoRV (sampleVec X (uniformGrid T (2 * n)))
        (sampleVec (receivedProcess X N) (uniformGrid T (2 * n))) P ≤
        mutualInfoRV (fun ω ↦ WithLp.toLp 2 (sampleVec X (uniformGrid T (2 * n)) ω))
          (fun ω ↦ WithLp.toLp 2 (sampleVec X (uniformGrid T (2 * n)) ω) +
            WithLp.toLp 2 (sampleVec N (uniformGrid T (2 * n)) ω)) P := by
      have h1 : sampleVec X (uniformGrid T (2 * n)) =
          e.symm ∘ fun ω ↦ WithLp.toLp 2 (sampleVec X (uniformGrid T (2 * n)) ω) := by
        ext ω i; simp [e, sampleVec_apply]
      have h2 : sampleVec (receivedProcess X N) (uniformGrid T (2 * n)) =
          e.symm ∘ fun ω ↦ WithLp.toLp 2 (sampleVec X (uniformGrid T (2 * n)) ω) +
            WithLp.toLp 2 (sampleVec N (uniformGrid T (2 * n)) ω) := by
        ext ω i; simp [e, sampleVec_apply]
      rw [h1, h2]
      exact mutualInfoRV_comp_le (e.measurable.comp hX_meas).aemeasurable
        ((e.measurable.comp hX_meas).add (e.measurable.comp hN_meas)).aemeasurable
        e.symm.measurable e.symm.measurable
    refine ne_top_of_le_ne_top ?_ hle
    rw [mutualInfoRV_add_multivariateGaussian hSX₂ hKN₂
      (hch.signal.hasLaw_toLp_sampleVec _) (hch.noise.hasLaw_toLp_sampleVec _) hXN_lp]
    exact ENNReal.ofReal_ne_top
  rw [hgrid]
  have hY_meas : ∀ u, Measurable (receivedProcess X N u) := fun u ↦ by
    have heq : receivedProcess X N u = fun ω ↦ X u ω + N u ω := funext fun ω ↦
      receivedProcess_apply X N u ω
    rw [heq]
    exact (hch.signal.measurable u).add (hch.noise.measurable u)
  exact sampleMutualInfo_subgrid_le hch.signal.measurable hY_meas
    (uniformGrid T (2 * n)) σ hfin

/-- Equivalence of the exact channel `sampleMutualInfo` under isotropic filtered AWGN covariance
`𝐊_N = ((n₀ / 2) (n / T)) I_n` (`L422`, `L428`) and `awgnSampleMutualInfo` (`L429`). -/
theorem IsAdditiveGaussianChannel.sampleMutualInfo_eq_awgnSampleMutualInfo
    {Ω : Type*} [MeasurableSpace Ω] {X N : ℝ → Ω → ℝ} {P : Measure Ω}
    (hch : IsAdditiveGaussianChannel X N P) {T n₀ : ℝ} {n : ℕ}
    (hT : 0 < T) (hn₀ : 0 < n₀) (hn : 0 < n)
    (hKN_iso : sampleCovMatrix (processAutocorr N P) (uniformGrid T n) =
      ((n₀ / 2) * ((n : ℝ) / T)) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    sampleMutualInfo X (receivedProcess X N) P (uniformGrid T n) =
      awgnSampleMutualInfo (processAutocorr X P) T n₀ n := by
  have := hch.signal.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  set σ2 : ℝ := (n₀ / 2) * ((n : ℝ) / T)
  have hσ2_pos : 0 < σ2 := by positivity
  have hSX : (sampleCovMatrix (processAutocorr X P) (uniformGrid T n)).PosSemidef :=
    posSemidef_sampleCovMatrix_of_isCovarianceKernel hch.signal.isCovarianceKernel_processAutocorr _
  have hN_law : HasLaw (fun ω ↦ WithLp.toLp 2 (sampleVec N (uniformGrid T n) ω))
      (multivariateGaussian 0 (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
    rw [← hKN_iso]
    exact hch.noise.hasLaw_toLp_sampleVec (uniformGrid T n)
  have hKN_pd : (sampleCovMatrix (processAutocorr N P) (uniformGrid T n)).PosDef := by
    rw [hKN_iso]
    exact Matrix.PosDef.one.smul hσ2_pos
  have hXN_lp : IndepFun (fun ω ↦ WithLp.toLp 2 (sampleVec X (uniformGrid T n) ω))
      (fun ω ↦ WithLp.toLp 2 (sampleVec N (uniformGrid T n) ω)) P :=
    (hch.indepFun_sampleVec _).comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  rw [hch.sampleMutualInfo_eq_half_log_det_div (uniformGrid T n) hKN_pd,
    ← toReal_mutualInfoRV_add_multivariateGaussian hSX hKN_pd
      (hch.signal.hasLaw_toLp_sampleVec _) (hch.noise.hasLaw_toLp_sampleVec _) hXN_lp,
    toReal_mutualInfoRV_add_smul_one_multivariateGaussian hσ2_pos hSX
      (hch.signal.hasLaw_toLp_sampleVec _) hN_law hXN_lp,
    awgnSampleMutualInfo_apply]
  have hinv : σ2⁻¹ = (2 * T) / ((n : ℝ) * n₀) := by
    dsimp only [σ2]
    field_simp [hT.ne', hn₀.ne', hn_pos.ne']
  rw [hinv]

/-- **Eq. (7)** (`\label{eq_correlation_examples_1}`, `L155`, `L157`): Wiener–Khinchin cosine
transform identity `∫_{-∞}^{+∞} S_X(f) cos(2 π f (t₁ - t₂)) df = sinc(10 (t₁ - t₂))` for the
Section II-C band-limited `sinc` signal model. -/
theorem integral_bandlimitedRectPSD_mul_cos (t₁ t₂ : ℝ) :
    (∫ f : ℝ, bandlimitedRectPSD f * Real.cos (2 * Real.pi * f * (t₁ - t₂))) =
      bandlimitedSincAutocorr t₁ t₂ := by
  set τ : ℝ := t₁ - t₂
  rw [show (fun f : ℝ ↦ bandlimitedRectPSD f * Real.cos (2 * Real.pi * f * τ)) =
      Set.indicator (Set.Icc (-5 : ℝ) 5) (fun f ↦ (1 / 10 : ℝ) * Real.cos (2 * Real.pi * τ * f))
      by ext f; simp [bandlimitedRectPSD_apply, Set.indicator_apply, mul_comm f τ, mul_assoc],
    integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-5 : ℝ) ≤ 5), bandlimitedSincAutocorr_apply]
  rcases eq_or_ne τ 0 with hτ | hτ
  · simp [hτ, show t₁ - t₂ = 0 from hτ, Real.sinc_zero]; norm_num
  · have hF : ∀ f ∈ Set.uIcc (-5 : ℝ) 5,
        HasDerivAt (fun x ↦ Real.sin (2 * Real.pi * τ * x) / (20 * Real.pi * τ))
          ((1 / 10 : ℝ) * Real.cos (2 * Real.pi * τ * f)) f := fun f _ ↦ by
      have hmul : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * τ * x) (2 * Real.pi * τ) f := by
        simpa using (hasDerivAt_id f).const_mul (2 * Real.pi * τ)
      exact ((hmul.sin).div_const (20 * Real.pi * τ)).congr_deriv
        (by field_simp [Real.pi_ne_zero, hτ]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous _
        ).intervalIntegrable (-5) 5), Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero
        (mul_ne_zero (by norm_num) hτ)), show 2 * Real.pi * τ * (-5 : ℝ) = -(10 * Real.pi * τ) by
        ring, Real.sin_neg, show 2 * Real.pi * τ * (5 : ℝ) = 10 * Real.pi * τ by ring,
      show Real.pi * (10 * τ) = 10 * Real.pi * τ by ring]
    field_simp [Real.pi_ne_zero, hτ]; ring

end Papers.arxiv_2111_00444

end
