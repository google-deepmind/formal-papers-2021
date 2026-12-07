module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (v1), https://arxiv.org/abs/2111.08630, DOI: https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_08630.FourierPDM

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Single-User Achievable SNR and Finite-Mode Truncation Loss Analysis

This module analyzes the single-user continuous-aperture MIMO (CAP-MIMO) downlink channel,
establishes the closed-form optimal eigenbeam pattern and receiver polarization combiner via
spatial Cauchy–Schwarz and Hermitian Rayleigh-quotient maximization, rewrites the optimal SNR in
the wavenumber domain via Parseval's transform, and proves the explicit analytical upper bound and
asymptotic vanishing of the finite-mode SNR truncation loss under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08630.singleUserSNR`, `userRate_singleUser_eq`,
  `isGreatest_singleUserSNR_combiner`, `userRate_singleUser_le_iff`: single-user decoding SNR and
  its exact equivalence with single-user achievable rate maximization.
* `Papers.arxiv_2111_08630.channelGramMat`, `isHermitian_channelGramMat`,
  `inner_channelGramMat_re`, `posSemidef_channelGramMat`, `trace_channelGramMat_re`,
  `channelGramMat_eq_zero_iff`: spatial channel Gram matrix `∫ G(s) G(s)ᴴ dμ(s)` and its
  Hermitian, positive-semidefinite, quadratic-form, and Frobenius-trace properties.
* `Papers.arxiv_2111_08630.maxEigenvalue`, `principalEigenvector`, `norm_principalEigenvector`,
  `matAct_principalEigenvector`, `rayleigh_le_maxEigenvalue`, `maxEigenvalue_nonneg`,
  `maxEigenvalue_eq_zero_iff`: principal eigenvalue and unit principal eigenvector API for
  `3 × 3` Hermitian matrices.
* `Papers.arxiv_2111_08630.optimalSingleUserSNR`, `optimalSingleUserCombiner`,
  `optimalSingleUserPattern`, `singleUserSNR_le_rayleigh`, `singleUserSNR_le_optimal`,
  `memLp_optimalSingleUserPattern`, `userPower_optimalSingleUserPattern_le`,
  `singleUserSNR_optimal_eq`, `isGreatest_singleUserSNR`, `optimalSingleUserSNR_const_channel`:
  closed-form optimal single-user SNR, optimal eigenbeam pattern and combiner attainment, and
  spatially constant far-field channel specialization.
* `Papers.arxiv_2111_08630.optimalSingleUserSNR_eq_wavenumber_tsum`, `truncatedSingleUserSNR`,
  `snrLoss`, `wavenumberEnergyRatio`, `wavenumberEnergyRatio_mem_Icc`, `snrLoss_le_upperBound`,
  `snrLoss_nonneg`, `tendsto_wavenumberEnergyRatio_one`, `tendsto_snrLoss_upperBound_zero`,
  `tendsto_snrLoss_zero`: wavenumber-series representation of optimal SNR, finite-mode SNR loss
  upper bound in terms of captured wavenumber channel energy, and asymptotic zero-loss
  convergence.

## Source correspondence

* `arXiv:2111.08630v3`, Section III-B:
  - Problem `\mathcal{P}_s` and equation `\label{eqn:snr_max}`: `singleUserSNR`,
    `userRate_singleUser_eq`, `isGreatest_singleUserSNR_combiner`, and
    `userRate_singleUser_le_iff`.
  - Lemma 3, equations `\label{eqn:optimal_gamma}` and `\label{eqn:single_user_beam}`, and
    Appendix B: `channelGramMat`, `optimalSingleUserSNR`,
    `optimalSingleUserCombiner`, `optimalSingleUserPattern`, `singleUserSNR_le_rayleigh`,
    `singleUserSNR_le_optimal`, `singleUserSNR_optimal_eq`, and `isGreatest_singleUserSNR`.
  - Remark 2: `optimalSingleUserSNR_const_channel`.
  - Equations `\label{eqn:gamma_e_opt}` and `\label{eqn:non-ideal-gamma}`:
    `optimalSingleUserSNR_eq_wavenumber_tsum`, `truncatedSingleUserSNR`, and `snrLoss`.
  - Lemma 4, equation `\label{eqn:upper-bound}`, and Appendix C:
    `wavenumberEnergyRatio`, `wavenumberEnergyRatio_mem_Icc`, and `snrLoss_le_upperBound`.
  - Remark 3: `tendsto_wavenumberEnergyRatio_one`, `tendsto_snrLoss_upperBound_zero`, and
    `tendsto_snrLoss_zero`.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal ComplexOrder Matrix.Norms.Frobenius

public section

/-! ### Single-User SNR and Spatial Channel Gram Matrix -/

/-- Achievable single-user signal-to-noise ratio
`γ = ‖⟪ψ, ∫ G(s) θ(s) dμ(s)⟫‖² / (‖ψ‖² σ²)` for combiner `ψ ∈ ℂ³` and pattern `θ`. -/
noncomputable def singleUserSNR (μ : Measure Space3) (σ : ℝ) (G : Space3 → ChannelMat)
    (ψ : FieldVec) (θ : Space3 → FieldVec) : ℝ :=
  ‖inner ℂ ψ (∫ s, matAct (G s) (θ s) ∂μ)‖ ^ 2 / (‖ψ‖ ^ 2 * σ ^ 2)

lemma singleUserSNR_def (μ : Measure Space3) (σ : ℝ) (G : Space3 → ChannelMat)
    (ψ : FieldVec) (θ : Space3 → FieldVec) :
    singleUserSNR μ σ G ψ θ =
      ‖inner ℂ ψ (∫ s, matAct (G s) (θ s) ∂μ)‖ ^ 2 / (‖ψ‖ ^ 2 * σ ^ 2) := by rfl

/-- Nonnegativity of the single-user SNR `singleUserSNR μ σ G ψ θ`. -/
theorem singleUserSNR_nonneg (μ : Measure Space3) (σ : ℝ) (G : Space3 → ChannelMat)
    (ψ : FieldVec) (θ : Space3 → FieldVec) :
    0 ≤ singleUserSNR μ σ G ψ θ := by
  rw [singleUserSNR_def]
  positivity

@[simp]
theorem singleUserSNR_zero_combiner (μ : Measure Space3) (σ : ℝ) (G : Space3 → ChannelMat)
    (θ : Space3 → FieldVec) :
    singleUserSNR μ σ G 0 θ = 0 := by
  simp [singleUserSNR_def]

/-- Scale invariance of `singleUserSNR` under nonzero complex rescaling of the combiner `ψ`. -/
theorem singleUserSNR_smul_combiner (μ : Measure Space3) (σ : ℝ) (G : Space3 → ChannelMat)
    {c : ℂ} (hc : c ≠ 0) (ψ : FieldVec) (θ : Space3 → FieldVec) :
    singleUserSNR μ σ G (c • ψ) θ = singleUserSNR μ σ G ψ θ := by
  have hcn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [singleUserSNR_def, singleUserSNR_def, inner_smul_left, norm_mul, RCLike.norm_conj,
    norm_smul, mul_pow, mul_pow, mul_assoc (‖c‖ ^ 2), mul_div_mul_left _ _ hcn]

/-- For any combiner `ψ`, `singleUserSNR μ σ G ψ θ` is bounded above by the matched-filter SNR
`‖∫ G(s) θ(s) dμ(s)‖² / σ²`. -/
theorem singleUserSNR_le_norm_sq_div (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Space3 → ChannelMat) (ψ : FieldVec) (θ : Space3 → FieldVec) :
    singleUserSNR μ σ G ψ θ ≤ ‖∫ s, matAct (G s) (θ s) ∂μ‖ ^ 2 / σ ^ 2 := by
  by_cases hψ : ψ = 0
  · subst hψ
    rw [singleUserSNR_zero_combiner]
    positivity
  · have hψ2 : 0 < ‖ψ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψ)
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    rw [singleUserSNR_def, div_le_div_iff₀ (mul_pos hψ2 hσ2) hσ2]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ (∫ s, matAct (G s) (θ s) ∂μ)
    have hsq : ‖inner ℂ ψ (∫ s, matAct (G s) (θ s) ∂μ)‖ ^ 2 ≤
        (‖ψ‖ * ‖∫ s, matAct (G s) (θ s) ∂μ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    nlinarith

/-- Over all nonzero combiners `ψ ∈ ℂ³`, the maximum of `singleUserSNR μ σ G ψ θ` equals
`‖∫ G(s) θ(s) dμ(s)‖² / σ²`. -/
theorem isGreatest_singleUserSNR_combiner (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Space3 → ChannelMat) (θ : Space3 → FieldVec) :
    IsGreatest {γ : ℝ | ∃ ψ : FieldVec, ψ ≠ 0 ∧ γ = singleUserSNR μ σ G ψ θ}
      (‖∫ s, matAct (G s) (θ s) ∂μ‖ ^ 2 / σ ^ 2) := by
  let α : FieldVec := ∫ s, matAct (G s) (θ s) ∂μ
  constructor
  · by_cases hα : α = 0
    · refine ⟨EuclideanSpace.single 0 (1 : ℂ), ?_, ?_⟩
      · intro h0
        have h1 : (EuclideanSpace.single 0 (1 : ℂ) : FieldVec) 0 = 0 := by rw [h0]; rfl
        simp at h1
      · simp [singleUserSNR_def, α, hα]
    · refine ⟨α, hα, ?_⟩
      have hα2 : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      rw [singleUserSNR_def]
      change ‖α‖ ^ 2 / σ ^ 2 = ‖inner ℂ α α‖ ^ 2 / (‖α‖ ^ 2 * σ ^ 2)
      have hnorm : ‖inner ℂ α α‖ = ‖α‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg α)]
      rw [hnorm]
      field_simp [hα2, hσ2]
  · rintro _ ⟨ψ, _, rfl⟩
    exact singleUserSNR_le_norm_sq_div μ hσ G ψ θ

/-- In a single-user (`K = 1`) system with `σ ≠ 0`, the achievable rate `userRate μ σ G₁ θ₁ 0`
simplifies to `log₂(1 + ‖∫ G₁(0, s) θ₁(0, s) dμ(s)‖² / σ²)`. -/
theorem userRate_singleUser_eq (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G₁ : Fin 1 → Space3 → ChannelMat) (θ₁ : Fin 1 → Space3 → FieldVec) :
    userRate μ σ G₁ θ₁ 0 =
      Real.logb 2 (1 + ‖∫ s, matAct (G₁ 0 s) (θ₁ 0 s) ∂μ‖ ^ 2 / σ ^ 2) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hc : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ2
  have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by
    ext j
    simp [Fin.eq_zero j]
  have hJ : interferenceCovariance μ σ G₁ θ₁ 0 = ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat) := by
    rw [interferenceCovariance_def, herase, Finset.sum_empty, zero_add]
  have hJinv : (interferenceCovariance μ σ G₁ θ₁ 0)⁻¹ =
      (((σ ^ 2 : ℝ) : ℂ)⁻¹) • (1 : ChannelMat) := by
    rw [hJ]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul]
  let α : FieldVec := ∫ s, matAct (G₁ 0 s) (θ₁ 0 s) ∂μ
  have hα : desiredChannel μ G₁ θ₁ 0 = α := by
    rw [desiredChannel_def, effectiveChannel_def]
  rw [userRate_def, hα, hJinv, det_one_add_outerMat_mul, matAct_smul_left, matAct_one,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hdet : (1 : ℂ) + ((σ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖α‖ : ℂ) ^ 2) =
      ((1 + ‖α‖ ^ 2 / σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdet, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- In a single-user (`K = 1`) system, the sum-rate equals User `0`'s rate. -/
theorem sumRate_singleUser_eq (μ : Measure Space3) (σ : ℝ)
    (G₁ : Fin 1 → Space3 → ChannelMat) (θ₁ : Fin 1 → Space3 → FieldVec) :
    sumRate μ σ G₁ θ₁ = userRate μ σ G₁ θ₁ 0 := by
  rw [sumRate_def, Fin.sum_univ_one]

/-- Equivalence between maximizing single-user achievable rate and maximizing `singleUserSNR`:
for `σ ≠ 0`, pattern `θ₂` achieves at least the single-user rate of `θ₁` if and only if there is a
combiner for `θ₂` dominating `singleUserSNR` against every combiner for `θ₁`. -/
theorem userRate_singleUser_le_iff (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G₁ : Fin 1 → Space3 → ChannelMat) (θ₁ θ₂ : Fin 1 → Space3 → FieldVec) :
    userRate μ σ G₁ θ₁ 0 ≤ userRate μ σ G₁ θ₂ 0 ↔
      ∃ ψ₂ : FieldVec, ψ₂ ≠ 0 ∧
        ∀ ψ₁ : FieldVec,
          singleUserSNR μ σ (G₁ 0) ψ₁ (θ₁ 0) ≤ singleUserSNR μ σ (G₁ 0) ψ₂ (θ₂ 0) := by
  rw [userRate_singleUser_eq μ hσ G₁ θ₁, userRate_singleUser_eq μ hσ G₁ θ₂]
  have h1 : 0 < 1 + ‖∫ s, matAct (G₁ 0 s) (θ₁ 0 s) ∂μ‖ ^ 2 / σ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖∫ s, matAct (G₁ 0 s) (θ₂ 0 s) ∂μ‖ ^ 2 / σ ^ 2 := by positivity
  rw [Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) h1 h2, add_le_add_iff_left]
  obtain ⟨⟨ψ₁_opt, hψ₁_ne, hψ₁_eq⟩, _⟩ :=
    isGreatest_singleUserSNR_combiner μ hσ (G₁ 0) (θ₁ 0)
  obtain ⟨⟨ψ₂_opt, hψ₂_ne, hψ₂_eq⟩, hψ₂_ub⟩ :=
    isGreatest_singleUserSNR_combiner μ hσ (G₁ 0) (θ₂ 0)
  constructor
  · intro hle
    refine ⟨ψ₂_opt, hψ₂_ne, fun ψ₁ ↦ ?_⟩
    rw [← hψ₂_eq]
    exact (singleUserSNR_le_norm_sq_div μ hσ (G₁ 0) ψ₁ (θ₁ 0)).trans hle
  · rintro ⟨ψ₂, hψ₂_ne', hdom⟩
    calc
      ‖∫ s, matAct (G₁ 0 s) (θ₁ 0 s) ∂μ‖ ^ 2 / σ ^ 2
        = singleUserSNR μ σ (G₁ 0) ψ₁_opt (θ₁ 0) := hψ₁_eq
      _ ≤ singleUserSNR μ σ (G₁ 0) ψ₂ (θ₂ 0) := hdom ψ₁_opt
      _ ≤ ‖∫ s, matAct (G₁ 0 s) (θ₂ 0 s) ∂μ‖ ^ 2 / σ ^ 2 :=
          hψ₂_ub ⟨ψ₂, hψ₂_ne', rfl⟩

/-- Spatial channel Gram matrix `∫ G(s) G(s)ᴴ dμ(s) ∈ ℂ^{3×3}`. -/
noncomputable def channelGramMat (μ : Measure Space3) (G : Space3 → ChannelMat) : ChannelMat :=
  Matrix.of fun p q ↦ ∫ s, (G s * (G s)ᴴ) p q ∂μ

lemma channelGramMat_def (μ : Measure Space3) (G : Space3 → ChannelMat) :
    channelGramMat μ G = Matrix.of fun p q ↦ ∫ s, (G s * (G s)ᴴ) p q ∂μ := by rfl

@[simp]
lemma channelGramMat_apply (μ : Measure Space3) (G : Space3 → ChannelMat) (p q : Fin 3) :
    channelGramMat μ G p q = ∫ s, (G s * (G s)ᴴ) p q ∂μ := by rfl

/-- The spatial channel Gram matrix `channelGramMat μ G` is Hermitian for any `μ` and `G`. -/
theorem isHermitian_channelGramMat (μ : Measure Space3) (G : Space3 → ChannelMat) :
    (channelGramMat μ G).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, channelGramMat_apply]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have hGs : (G s * (G s)ᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self (G s)
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hGs p) q

private lemma memLp_conj_entry {μ : Measure Space3} {f : Space3 → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun s ↦ conj (f s)) 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma integrable_mul_conjTranspose_entry {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (p q : Fin 3) :
    Integrable (fun s ↦ (G s * (G s)ᴴ) p q) μ := by
  have heq : (fun s ↦ (G s * (G s)ᴴ) p q) =
      fun s ↦ ∑ r : Fin 3, G s p r * conj (G s q r) := by
    ext s
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    (hG p r).integrable_mul (memLp_conj_entry (hG q r))

private lemma fieldVec_eq_sum_basis (v : FieldVec) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  simp [Pi.single_apply]

private lemma integrable_fieldVec_iff_coord {μ : Measure Space3} {F : Space3 → FieldVec}
    (h : ∀ i : Fin 3, Integrable (fun s ↦ F s i) μ) : Integrable F μ := by
  have hF : F = fun s ↦ ∑ i : Fin 3, F s i • EuclideanSpace.single i (1 : ℂ) :=
    funext fun s ↦ fieldVec_eq_sum_basis (F s)
  rw [hF]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (h i).smul_const _

private lemma integral_fieldVec_coord {μ : Measure Space3} {F : Space3 → FieldVec}
    (hF : Integrable F μ) (i : Fin 3) :
    (∫ s, F s ∂μ) i = ∫ s, F s i ∂μ :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i : FieldVec →L[ℂ] ℂ).integral_comp_comm hF).symm

private lemma memLp_matAct_conjTranspose {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (ψ : FieldVec) :
    MemLp (fun s ↦ matAct (G s)ᴴ ψ) 2 μ := by
  have heq : (fun s ↦ matAct (G s)ᴴ ψ) =
      fun s ↦ ∑ p : Fin 3,
        ((ContinuousLinearMap.id ℂ ℂ).smulRight
          (EuclideanSpace.single p (1 : ℂ)))
          (∑ q : Fin 3, conj (G s q p) * ψ q) := by
    ext s p
    simp [matAct_def, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine memLp_finsetSum Finset.univ fun p _ ↦ ?_
  refine ((ContinuousLinearMap.id ℂ ℂ).smulRight
    (EuclideanSpace.single p (1 : ℂ))).comp_memLp' ?_
  exact memLp_finsetSum Finset.univ fun q _ ↦ (memLp_conj_entry (hG q p)).mul_const (ψ q)

private lemma matAct_mul_conjTranspose_coord (M : ChannelMat) (v : FieldVec) (p : Fin 3) :
    (matAct M (matAct Mᴴ v)) p = ∑ q : Fin 3, (M * Mᴴ) p q * v q := by
  rw [← matAct_mul]
  change (matAct (M * Mᴴ) v).ofLp p = _
  rw [matAct_ofLp]
  simp [Matrix.mulVec, dotProduct]

private lemma integrable_matAct_mul_conjTranspose {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (v : FieldVec) :
    Integrable (fun s ↦ matAct (G s) (matAct (G s)ᴴ v)) μ := by
  refine integrable_fieldVec_iff_coord fun p ↦ ?_
  have heq : (fun s ↦ (matAct (G s) (matAct (G s)ᴴ v)) p) =
      fun s ↦ ∑ q : Fin 3, (G s * (G s)ᴴ) p q * v q :=
    funext fun s ↦ matAct_mul_conjTranspose_coord (G s) v p
  rw [heq]
  exact integrable_finsetSum Finset.univ fun q _ ↦
    (integrable_mul_conjTranspose_entry hG p q).mul_const (v q)

private lemma integral_matAct_mul_conjTranspose {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (v : FieldVec) :
    (∫ s, matAct (G s) (matAct (G s)ᴴ v) ∂μ) = matAct (channelGramMat μ G) v := by
  ext p
  rw [integral_fieldVec_coord (integrable_matAct_mul_conjTranspose hG v) p]
  have heq : (fun s ↦ (matAct (G s) (matAct (G s)ᴴ v)) p) =
      fun s ↦ ∑ q : Fin 3, (G s * (G s)ᴴ) p q * v q :=
    funext fun s ↦ matAct_mul_conjTranspose_coord (G s) v p
  rw [heq, integral_finsetSum Finset.univ fun q _ ↦
    (integrable_mul_conjTranspose_entry hG p q).mul_const (v q)]
  simp_rw [integral_mul_const, ← channelGramMat_apply]
  simp [matAct_def, Matrix.mulVec, dotProduct]

private lemma inner_channelGramMat_eq {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (ψ : FieldVec) :
    inner ℂ ψ (matAct (channelGramMat μ G) ψ) =
      ((∫ s, ‖matAct (G s)ᴴ ψ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_matAct_mul_conjTranspose hG ψ,
    ← integral_inner (integrable_matAct_mul_conjTranspose hG ψ) ψ]
  have heq : (fun s ↦ inner ℂ ψ (matAct (G s) (matAct (G s)ᴴ ψ))) =
      fun s ↦ (RCLike.ofReal (‖matAct (G s)ᴴ ψ‖ ^ 2) : ℂ) := by
    ext s
    rw [inner_matAct_adj, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal]

/-- Quadratic-form identity `Re ⟪ψ, (∫ G(s) G(s)ᴴ dμ(s)) ψ⟫ = ∫ ‖G(s)ᴴ ψ‖² dμ(s)` for any
entrywise square-integrable channel `G`. -/
theorem inner_channelGramMat_re {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (ψ : FieldVec) :
    (inner ℂ ψ (matAct (channelGramMat μ G) ψ)).re = ∫ s, ‖matAct (G s)ᴴ ψ‖ ^ 2 ∂μ := by
  rw [inner_channelGramMat_eq hG ψ, Complex.ofReal_re]

/-- Positive semidefiniteness of `channelGramMat μ G` for entrywise square-integrable `G`. -/
theorem posSemidef_channelGramMat {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    (channelGramMat μ G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_channelGramMat μ G) fun x ↦ ?_
  let ψ : FieldVec := WithLp.toLp 2 x
  have hx : star x ⬝ᵥ (channelGramMat μ G *ᵥ x) =
      inner ℂ ψ (matAct (channelGramMat μ G) ψ) :=
    (inner_matAct_right ψ (channelGramMat μ G) ψ).symm
  rw [hx, inner_channelGramMat_eq hG ψ]
  simpa using integral_nonneg fun _ ↦ sq_nonneg _

private lemma frobenius_sq_eq_sum (A : ChannelMat) :
    ‖A‖ ^ 2 = ∑ p : Fin 3, ∑ q : Fin 3, ‖A p q‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

private lemma trace_channelGramMat_eq {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    (channelGramMat μ G).trace = ((∫ s, ‖G s‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hint : ∀ p q : Fin 3, Integrable (fun s ↦ ‖G s p q‖ ^ 2) μ := by
    intro p q
    simpa using (hG p q).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, channelGramMat_apply]
  have hdiag : ∀ p : Fin 3,
      (∫ s, (G s * (G s)ᴴ) p p ∂μ) =
        ((∫ s, (∑ q : Fin 3, ‖G s p q‖ ^ 2) ∂μ : ℝ) : ℂ) := by
    intro p
    have hp : (fun s ↦ (G s * (G s)ᴴ) p p) =
        fun s ↦ (RCLike.ofReal (∑ q : Fin 3, ‖G s p q‖ ^ 2) : ℂ) := by
      ext s
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_conj,
        Complex.normSq_eq_norm_sq, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum]
    rw [hp, integral_ofReal, RCLike.ofReal_eq_complex_ofReal]
  simp_rw [hdiag, ← Complex.ofReal_sum]
  congr 1
  rw [← integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (frobenius_sq_eq_sum (G s)).symm

/-- Trace identity `Re(tr(∫ G(s) G(s)ᴴ dμ(s))) = ∫ ‖G(s)‖_F² dμ(s)` under Frobenius norm. -/
theorem trace_channelGramMat_re {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    ((channelGramMat μ G).trace).re = ∫ s, ‖G s‖ ^ 2 ∂μ := by
  rw [trace_channelGramMat_eq hG, Complex.ofReal_re]

/-- Characterization `channelGramMat μ G = 0 ↔ ∫ ‖G(s)‖_F² dμ(s) = 0` for entrywise
square-integrable `G`. -/
theorem channelGramMat_eq_zero_iff {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    channelGramMat μ G = 0 ↔ ∫ s, ‖G s‖ ^ 2 ∂μ = 0 := by
  rw [← (posSemidef_channelGramMat hG).trace_eq_zero_iff, trace_channelGramMat_eq hG,
    Complex.ofReal_eq_zero]

/-! ### Principal Eigenvalue and Rayleigh Quotient API for `3 × 3` Hermitian Matrices -/

/-- Principal (maximum) eigenvalue `λ_max(M) ∈ ℝ` of a `3 × 3` Hermitian matrix `M`. -/
noncomputable def maxEigenvalue (M : ChannelMat) (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ 0

lemma maxEigenvalue_def (M : ChannelMat) (hM : M.IsHermitian) :
    maxEigenvalue M hM = hM.eigenvalues₀ 0 := by rfl

/-- Unit principal eigenvector `ξ_max(M) ∈ ℂ³` associated with `maxEigenvalue M hM`. -/
noncomputable def principalEigenvector (M : ChannelMat) (hM : M.IsHermitian) : FieldVec :=
  hM.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))) 0)

lemma principalEigenvector_def (M : ChannelMat) (hM : M.IsHermitian) :
    principalEigenvector M hM =
      hM.eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))) 0) := by
  rfl

/-- Unit Euclidean norm `‖ξ_max(M)‖ = 1` of the principal eigenvector. -/
@[simp]
theorem norm_principalEigenvector (M : ChannelMat) (hM : M.IsHermitian) :
    ‖principalEigenvector M hM‖ = 1 := by
  rw [principalEigenvector_def]
  exact hM.eigenvectorBasis.orthonormal.1 _

/-- Nonvanishing `ξ_max(M) ≠ 0` of the principal eigenvector. -/
theorem principalEigenvector_ne_zero (M : ChannelMat) (hM : M.IsHermitian) :
    principalEigenvector M hM ≠ 0 := by
  intro h0
  have h1 := norm_principalEigenvector M hM
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma matAct_eigenvectorBasis (M : ChannelMat) (hM : M.IsHermitian) (j : Fin 3) :
    matAct M (hM.eigenvectorBasis j) = (hM.eigenvalues j : ℂ) • hM.eigenvectorBasis j := by
  ext i
  have h := congr_fun (hM.mulVec_eigenvectorBasis j) i
  simpa [matAct_def, Complex.real_smul] using h

/-- Eigenvalue equation `M ξ_max(M) = λ_max(M) • ξ_max(M)` for the principal eigenvector. -/
theorem matAct_principalEigenvector (M : ChannelMat) (hM : M.IsHermitian) :
    matAct M (principalEigenvector M hM) =
      (maxEigenvalue M hM : ℂ) • principalEigenvector M hM := by
  rw [principalEigenvector_def, matAct_eigenvectorBasis,
    hM.eigenvalues_apply_equivOfCardEq 0, maxEigenvalue_def]

/-- Inner product `⟪ξ_max(M), M ξ_max(M)⟫ = λ_max(M)` at the unit principal eigenvector. -/
theorem inner_principalEigenvector_matAct (M : ChannelMat) (hM : M.IsHermitian) :
    inner ℂ (principalEigenvector M hM) (matAct M (principalEigenvector M hM)) =
      (maxEigenvalue M hM : ℂ) := by
  rw [matAct_principalEigenvector, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_principalEigenvector]
  simp

private lemma eigenvalues_le_maxEigenvalue (M : ChannelMat) (hM : M.IsHermitian) (i : Fin 3) :
    hM.eigenvalues i ≤ maxEigenvalue M hM := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
  rw [hi, hM.eigenvalues_apply_equivOfCardEq (e.symm i), maxEigenvalue_def]
  exact hM.eigenvalues₀_antitone (Fin.zero_le (e.symm i))

/-- Rayleigh-quotient upper bound `Re ⟪ψ, M ψ⟫ ≤ λ_max(M) ‖ψ‖²` for every `ψ ∈ ℂ³`. -/
theorem rayleigh_le_maxEigenvalue (M : ChannelMat) (hM : M.IsHermitian) (ψ : FieldVec) :
    (inner ℂ ψ (matAct M ψ)).re ≤ maxEigenvalue M hM * ‖ψ‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  have hψ : ψ = ∑ i : Fin 3, b.repr ψ i • b i := (b.sum_repr ψ).symm
  have hMψ : matAct M ψ = ∑ j : Fin 3, (b.repr ψ j * (hM.eigenvalues j : ℂ)) • b j := by
    conv_lhs => rw [hψ]
    rw [matAct_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← matAct_def, matAct_eigenvectorBasis, smul_smul]
  have hinner : inner ℂ ψ (matAct M ψ) =
      ∑ i : Fin 3, (((hM.eigenvalues i * ‖b.repr ψ i‖ ^ 2 : ℝ) : ℂ)) := by
    have hexp : inner ℂ ψ (matAct M ψ) =
        inner ℂ (∑ i : Fin 3, b.repr ψ i • b i)
          (∑ j : Fin 3, (b.repr ψ j * (hM.eigenvalues j : ℂ)) • b j) := by
      rw [← hψ, ← hMψ]
    rw [hexp, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin 3,
        inner ℂ (b.repr ψ i • b i) ((b.repr ψ j * (hM.eigenvalues j : ℂ)) • b j) =
          if i = j then (((hM.eigenvalues i * ‖b.repr ψ i‖ ^ 2 : ℝ) : ℂ)) else 0 := by
      intro j
      rw [inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with hij
      · subst hij
        rw [mul_one, ← mul_assoc, conj_mul']
        push_cast
        ring
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
    simp
  have hre : (inner ℂ ψ (matAct M ψ)).re =
      ∑ i : Fin 3, hM.eigenvalues i * ‖b.repr ψ i‖ ^ 2 := by
    rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hnorm : ‖ψ‖ ^ 2 = ∑ i : Fin 3, ‖b.repr ψ i‖ ^ 2 := by
    rw [← b.repr.norm_map ψ, PiLp.norm_sq_eq_of_L2]
  rw [hre, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigenvalue M hM i) (sq_nonneg _)

/-- Nonnegativity `0 ≤ maxEigenvalue M hM.isHermitian` for positive-semidefinite `M`. -/
theorem maxEigenvalue_nonneg {M : ChannelMat} (hM : M.PosSemidef) :
    0 ≤ maxEigenvalue M hM.isHermitian :=
  hM.eigenvalues₀_nonneg 0

/-- For positive-semidefinite `M`, `maxEigenvalue M hM.isHermitian = 0 ↔ M = 0`. -/
theorem maxEigenvalue_eq_zero_iff {M : ChannelMat} (hM : M.PosSemidef) :
    maxEigenvalue M hM.isHermitian = 0 ↔ M = 0 := by
  constructor
  · intro h0
    rw [← hM.isHermitian.eigenvalues_eq_zero_iff]
    ext i
    exact le_antisymm
      ((eigenvalues_le_maxEigenvalue M hM.isHermitian i).trans h0.le)
      (hM.eigenvalues_nonneg i)
  · rintro rfl
    have h := congr_arg Complex.re
      (inner_principalEigenvector_matAct (0 : ChannelMat) Matrix.PosSemidef.zero.isHermitian)
    simpa using h.symm

/-- Nonnegative scalar homogeneity `maxEigenvalue ((c : ℂ) • M) _ = c * maxEigenvalue M hM` for
`0 ≤ c`. -/
theorem maxEigenvalue_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {M : ChannelMat} (hM : M.IsHermitian)
    (hcM : (((c : ℝ) : ℂ) • M).IsHermitian) :
    maxEigenvalue (((c : ℝ) : ℂ) • M) hcM = c * maxEigenvalue M hM := by
  apply le_antisymm
  · let η := principalEigenvector (((c : ℝ) : ℂ) • M) hcM
    have h1 := congr_arg Complex.re (inner_principalEigenvector_matAct (((c : ℝ) : ℂ) • M) hcM)
    simp only [Complex.ofReal_re] at h1
    have h2 : (inner ℂ η (matAct (((c : ℝ) : ℂ) • M) η)).re =
        c * (inner ℂ η (matAct M η)).re := by
      rw [matAct_smul_left, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [← h1, h2]
    have h3 := rayleigh_le_maxEigenvalue M hM η
    rw [norm_principalEigenvector, one_pow, mul_one] at h3
    exact mul_le_mul_of_nonneg_left h3 hc
  · let ξ := principalEigenvector M hM
    have h1 := rayleigh_le_maxEigenvalue (((c : ℝ) : ℂ) • M) hcM ξ
    rw [norm_principalEigenvector, one_pow, mul_one, matAct_smul_left, inner_smul_right,
      inner_principalEigenvector_matAct, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
    exact h1

/-! ### Optimal Single-User SNR and Eigenbeam Attainment -/

/-- Closed-form maximum achievable single-user SNR
`γ^opt = (P_T / σ²) λ_max(∫ G(s) G(s)ᴴ dμ(s))`. -/
noncomputable def optimalSingleUserSNR (μ : Measure Space3) (σ P_T : ℝ)
    (G : Space3 → ChannelMat) : ℝ :=
  (P_T / σ ^ 2) * maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G)

lemma optimalSingleUserSNR_def (μ : Measure Space3) (σ P_T : ℝ) (G : Space3 → ChannelMat) :
    optimalSingleUserSNR μ σ P_T G =
      (P_T / σ ^ 2) *
        maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) := by rfl

/-- Optimal unit-norm receiver polarization combiner
`ψ^opt = ξ_max(∫ G(s) G(s)ᴴ dμ(s))`. -/
noncomputable def optimalSingleUserCombiner (μ : Measure Space3)
    (G : Space3 → ChannelMat) : FieldVec :=
  principalEigenvector (channelGramMat μ G) (isHermitian_channelGramMat μ G)

lemma optimalSingleUserCombiner_def (μ : Measure Space3) (G : Space3 → ChannelMat) :
    optimalSingleUserCombiner μ G =
      principalEigenvector (channelGramMat μ G) (isHermitian_channelGramMat μ G) := by rfl

/-- Unit Euclidean norm `‖ψ^opt‖ = 1` of the optimal single-user combiner. -/
@[simp]
theorem norm_optimalSingleUserCombiner (μ : Measure Space3) (G : Space3 → ChannelMat) :
    ‖optimalSingleUserCombiner μ G‖ = 1 := by
  rw [optimalSingleUserCombiner_def, norm_principalEigenvector]

/-- Nonvanishing `ψ^opt ≠ 0` of the optimal single-user combiner. -/
theorem optimalSingleUserCombiner_ne_zero (μ : Measure Space3) (G : Space3 → ChannelMat) :
    optimalSingleUserCombiner μ G ≠ 0 := by
  rw [optimalSingleUserCombiner_def]
  exact principalEigenvector_ne_zero _ _

/-- Normalized-eigenvector quotient representation
`ψ^opt = ξ_max(M) / ‖ξ_max(M)‖` where `M = channelGramMat μ G`. -/
theorem optimalSingleUserCombiner_eq_div_norm (μ : Measure Space3) (G : Space3 → ChannelMat) :
    optimalSingleUserCombiner μ G =
      ((‖principalEigenvector (channelGramMat μ G)
          (isHermitian_channelGramMat μ G)‖ : ℝ) : ℂ)⁻¹ •
        principalEigenvector (channelGramMat μ G) (isHermitian_channelGramMat μ G) := by
  rw [optimalSingleUserCombiner_def, norm_principalEigenvector]
  simp

/-- Optimal single-user transmit pattern
`θ^opt(s) = (√P_T / √(∫ ‖G(s')ᴴ ψ^opt‖² dμ(s'))) G(s)ᴴ ψ^opt` (returning `0` if the
denominator vanishes). -/
noncomputable def optimalSingleUserPattern (μ : Measure Space3) (P_T : ℝ)
    (G : Space3 → ChannelMat) (s : Space3) : FieldVec :=
  let ξ := optimalSingleUserCombiner μ G
  let denom := Real.sqrt (∫ s', ‖matAct (G s')ᴴ ξ‖ ^ 2 ∂μ)
  if denom = 0 then 0 else ((Real.sqrt P_T / denom : ℝ) : ℂ) • matAct (G s)ᴴ ξ

lemma optimalSingleUserPattern_def (μ : Measure Space3) (P_T : ℝ)
    (G : Space3 → ChannelMat) (s : Space3) :
    optimalSingleUserPattern μ P_T G s =
      let ξ := optimalSingleUserCombiner μ G
      let denom := Real.sqrt (∫ s', ‖matAct (G s')ᴴ ξ‖ ^ 2 ∂μ)
      if denom = 0 then 0
      else ((Real.sqrt P_T / denom : ℝ) : ℂ) • matAct (G s)ᴴ ξ := by rfl

private lemma integrable_matAct_channel_pattern {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) {θ : Space3 → FieldVec}
    (hθ : MemLp θ 2 μ) :
    Integrable (fun s ↦ matAct (G s) (θ s)) μ := by
  refine integrable_fieldVec_iff_coord fun p ↦ ?_
  have heq : (fun s ↦ (matAct (G s) (θ s)) p) =
      fun s ↦ ∑ q : Fin 3, G s p q * θ s q := by
    ext s
    simp [matAct_def, Matrix.mulVec, dotProduct]
  rw [heq]
  refine integrable_finsetSum Finset.univ fun q _ ↦ ?_
  have hθq : MemLp (fun s ↦ θ s q) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℂ) q : FieldVec →L[ℂ] ℂ).comp_memLp' hθ
  exact (hG p q).integrable_mul hθq

private lemma norm_sq_inner_integral_le {μ : Measure Space3} {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) (ψ : FieldVec)
    {θ : Space3 → FieldVec} (hθ : MemLp θ 2 μ) :
    ‖inner ℂ ψ (∫ s, matAct (G s) (θ s) ∂μ)‖ ^ 2 ≤
      (∫ s, ‖matAct (G s)ᴴ ψ‖ ^ 2 ∂μ) * userPower μ θ := by
  have hu : MemLp (fun s ↦ matAct (G s)ᴴ ψ) 2 μ := memLp_matAct_conjTranspose hG ψ
  have hint := integrable_matAct_channel_pattern hG hθ
  have hinner_eq : inner ℂ ψ (∫ s, matAct (G s) (θ s) ∂μ) =
      inner ℂ (hu.toLp fun s ↦ matAct (G s)ᴴ ψ) (hθ.toLp θ) := by
    rw [← integral_inner hint ψ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hu, MemLp.coeFn_toLp hθ] with s hus hθs
    rw [hus, hθs, inner_matAct_adj]
  rw [hinner_eq, userPower_def, ← hu.norm_toLp_sq, ← hθ.norm_toLp_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Spatial Cauchy–Schwarz reduction bounding `singleUserSNR` for any nonzero combiner `ψ` and
power-feasible pattern `θ` by `(P_T / σ²) * (Re ⟪ψ, (channelGramMat μ G) ψ⟫ / ‖ψ‖²)`. -/
theorem singleUserSNR_le_rayleigh {μ : Measure Space3} {σ P_T : ℝ} (hσ : σ ≠ 0)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ)
    {ψ : FieldVec} (hψ : ψ ≠ 0) {θ : Space3 → FieldVec} (hθ : MemLp θ 2 μ)
    (hpow : userPower μ θ ≤ P_T) :
    singleUserSNR μ σ G ψ θ ≤
      (P_T / σ ^ 2) * ((inner ℂ ψ (matAct (channelGramMat μ G) ψ)).re / ‖ψ‖ ^ 2) := by
  have hψ2 : 0 < ‖ψ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψ)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hint_nonneg : 0 ≤ ∫ s, ‖matAct (G s)ᴴ ψ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnum : ‖inner ℂ ψ (∫ s, matAct (G s) (θ s) ∂μ)‖ ^ 2 ≤
      P_T * (inner ℂ ψ (matAct (channelGramMat μ G) ψ)).re := by
    rw [inner_channelGramMat_re hG ψ, mul_comm P_T]
    exact (norm_sq_inner_integral_le hG ψ hθ).trans
      (mul_le_mul_of_nonneg_left hpow hint_nonneg)
  have hrhs : (P_T / σ ^ 2) * ((inner ℂ ψ (matAct (channelGramMat μ G) ψ)).re / ‖ψ‖ ^ 2) =
      (P_T * (inner ℂ ψ (matAct (channelGramMat μ G) ψ)).re) / (‖ψ‖ ^ 2 * σ ^ 2) := by
    ring
  rw [singleUserSNR_def, hrhs]
  exact div_le_div_of_nonneg_right hnum (mul_pos hψ2 hσ2).le

/-- Every square-integrable pattern `θ` satisfying `userPower μ θ ≤ P_T` and every combiner `ψ`
has `singleUserSNR μ σ G ψ θ ≤ optimalSingleUserSNR μ σ P_T G`. -/
theorem singleUserSNR_le_optimal {μ : Measure Space3} {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ)
    (ψ : FieldVec) {θ : Space3 → FieldVec} (hθ : MemLp θ 2 μ)
    (hpow : userPower μ θ ≤ P_T) :
    singleUserSNR μ σ G ψ θ ≤ optimalSingleUserSNR μ σ P_T G := by
  by_cases hψ : ψ = 0
  · subst hψ
    rw [singleUserSNR_zero_combiner, optimalSingleUserSNR_def]
    have hlam : 0 ≤ maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) :=
      maxEigenvalue_nonneg (posSemidef_channelGramMat hG)
    positivity
  · refine (singleUserSNR_le_rayleigh hσ hG hψ hθ hpow).trans ?_
    rw [optimalSingleUserSNR_def]
    have hψ2 : 0 < ‖ψ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψ)
    have hray : (inner ℂ ψ (matAct (channelGramMat μ G) ψ)).re / ‖ψ‖ ^ 2 ≤
        maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) :=
      (div_le_iff₀ hψ2).mpr
        (rayleigh_le_maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) ψ)
    exact mul_le_mul_of_nonneg_left hray (by positivity)

private lemma integral_norm_sq_optimalSingleUserCombiner {μ : Measure Space3}
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    (∫ s, ‖matAct (G s)ᴴ (optimalSingleUserCombiner μ G)‖ ^ 2 ∂μ) =
      maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) := by
  rw [← inner_channelGramMat_re hG, optimalSingleUserCombiner_def,
    inner_principalEigenvector_matAct, Complex.ofReal_re]

/-- Square-integrability of `optimalSingleUserPattern μ P_T G` for entrywise square-integrable
channel `G`. -/
theorem memLp_optimalSingleUserPattern {μ : Measure Space3} (P_T : ℝ)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    MemLp (optimalSingleUserPattern μ P_T G) 2 μ := by
  let ξ := optimalSingleUserCombiner μ G
  let denom := Real.sqrt (∫ s', ‖matAct (G s')ᴴ ξ‖ ^ 2 ∂μ)
  by_cases hd : denom = 0
  · have hzero : optimalSingleUserPattern μ P_T G = 0 := by
      ext s i
      simp [optimalSingleUserPattern_def, ξ, denom, hd]
    rw [hzero]
    exact MemLp.zero
  · have heq : optimalSingleUserPattern μ P_T G =
        fun s ↦ ((Real.sqrt P_T / denom : ℝ) : ℂ) • matAct (G s)ᴴ ξ := by
      ext s i
      simp [optimalSingleUserPattern_def, ξ, denom, hd]
    rw [heq]
    exact (memLp_matAct_conjTranspose hG ξ).const_smul (((Real.sqrt P_T / denom : ℝ) : ℂ))

/-- Exact transmit power `userPower μ (optimalSingleUserPattern μ P_T G) = P_T` when
`channelGramMat μ G ≠ 0` and `0 ≤ P_T`. -/
theorem userPower_optimalSingleUserPattern_eq {μ : Measure Space3} {P_T : ℝ} (hP : 0 ≤ P_T)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ)
    (hne : channelGramMat μ G ≠ 0) :
    userPower μ (optimalSingleUserPattern μ P_T G) = P_T := by
  let hpsd := posSemidef_channelGramMat hG
  let lam := maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G)
  have hlam_pos : 0 < lam :=
    lt_of_le_of_ne (maxEigenvalue_nonneg hpsd) fun h0 ↦
      hne ((maxEigenvalue_eq_zero_iff hpsd).mp h0.symm)
  have hd_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hint_eq := integral_norm_sq_optimalSingleUserCombiner hG
  have hpat : ∀ s : Space3,
      optimalSingleUserPattern μ P_T G s =
        ((Real.sqrt P_T / Real.sqrt lam : ℝ) : ℂ) •
          matAct (G s)ᴴ (optimalSingleUserCombiner μ G) := by
    intro s
    rw [optimalSingleUserPattern_def]
    dsimp only
    rw [hint_eq]
    exact ite_eq_right_iff.mpr fun h ↦ (hd_pos.ne' h).elim
  rw [userPower_def]
  have hnorm : (fun s ↦ ‖optimalSingleUserPattern μ P_T G s‖ ^ 2) =
      fun s ↦ (P_T / lam) * ‖matAct (G s)ᴴ (optimalSingleUserCombiner μ G)‖ ^ 2 := by
    ext s
    rw [hpat s, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg P_T) hd_pos.le), mul_pow,
      div_pow, Real.sq_sqrt hP, Real.sq_sqrt hlam_pos.le]
  rw [hnorm, integral_const_mul, hint_eq]
  exact div_mul_cancel₀ P_T hlam_pos.ne'

/-- Power budget feasibility `userPower μ (optimalSingleUserPattern μ P_T G) ≤ P_T` for
`0 ≤ P_T`. -/
theorem userPower_optimalSingleUserPattern_le {μ : Measure Space3} {P_T : ℝ} (hP : 0 ≤ P_T)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    userPower μ (optimalSingleUserPattern μ P_T G) ≤ P_T := by
  by_cases hzero : channelGramMat μ G = 0
  · have hlam0 : maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) = 0 :=
      (maxEigenvalue_eq_zero_iff (posSemidef_channelGramMat hG)).mpr hzero
    have hpat0 : optimalSingleUserPattern μ P_T G = 0 := by
      ext s i
      rw [optimalSingleUserPattern_def]
      simp [integral_norm_sq_optimalSingleUserCombiner hG, hlam0]
    rw [hpat0, userPower_def]
    simp [hP]
  · exact (userPower_optimalSingleUserPattern_eq hP hG hzero).le

private lemma integral_optimalSingleUserPattern_eq {μ : Measure Space3} {P_T : ℝ}
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    (∫ s, matAct (G s) (optimalSingleUserPattern μ P_T G s) ∂μ) =
      ((Real.sqrt P_T *
          Real.sqrt (maxEigenvalue (channelGramMat μ G)
            (isHermitian_channelGramMat μ G)) : ℝ) : ℂ) •
        optimalSingleUserCombiner μ G := by
  let hpsd := posSemidef_channelGramMat hG
  have hint_eq := integral_norm_sq_optimalSingleUserCombiner hG
  by_cases hzero : channelGramMat μ G = 0
  · have hlam0 : maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) = 0 :=
      (maxEigenvalue_eq_zero_iff hpsd).mpr hzero
    have hpat0 : ∀ s : Space3, optimalSingleUserPattern μ P_T G s = 0 := by
      intro s
      rw [optimalSingleUserPattern_def]
      simp [hint_eq, hlam0]
    simp [hpat0, hlam0]
  · let lam := maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G)
    have hlam_pos : 0 < lam :=
      lt_of_le_of_ne (maxEigenvalue_nonneg hpsd) fun h0 ↦
        hzero ((maxEigenvalue_eq_zero_iff hpsd).mp h0.symm)
    have hd_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hpat : (fun s ↦ matAct (G s) (optimalSingleUserPattern μ P_T G s)) =
        fun s ↦ ((Real.sqrt P_T / Real.sqrt lam : ℝ) : ℂ) •
          matAct (G s) (matAct (G s)ᴴ (optimalSingleUserCombiner μ G)) := by
      ext s
      have hs : optimalSingleUserPattern μ P_T G s =
          ((Real.sqrt P_T / Real.sqrt lam : ℝ) : ℂ) •
            matAct (G s)ᴴ (optimalSingleUserCombiner μ G) := by
        rw [optimalSingleUserPattern_def]
        dsimp only
        rw [hint_eq]
        exact ite_eq_right_iff.mpr fun h ↦ (hd_pos.ne' h).elim
      rw [hs, matAct_smul_right]
    rw [hpat, integral_smul, integral_matAct_mul_conjTranspose hG,
      optimalSingleUserCombiner_def, matAct_principalEigenvector, smul_smul]
    congr 1
    have hmul : (Real.sqrt P_T / Real.sqrt lam) * lam = Real.sqrt P_T * Real.sqrt lam := by
      rw [div_mul_eq_mul_div, div_eq_iff hd_pos.ne', mul_assoc, Real.mul_self_sqrt hlam_pos.le]
    exact_mod_cast hmul

private lemma norm_sq_integral_optimalSingleUserPattern {μ : Measure Space3} {P_T : ℝ}
    (hP : 0 ≤ P_T) {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    ‖∫ s, matAct (G s) (optimalSingleUserPattern μ P_T G s) ∂μ‖ ^ 2 =
      P_T * maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) := by
  have hlam_nonneg : 0 ≤ maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) :=
    maxEigenvalue_nonneg (posSemidef_channelGramMat hG)
  rw [integral_optimalSingleUserPattern_eq hG, norm_smul, norm_optimalSingleUserCombiner,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    Real.sq_sqrt hP, Real.sq_sqrt hlam_nonneg]

/-- Exact attainment `singleUserSNR μ σ G ψ^opt θ^opt = optimalSingleUserSNR μ σ P_T G` by the
optimal combiner and eigenbeam pattern. -/
theorem singleUserSNR_optimal_eq {μ : Measure Space3} {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    singleUserSNR μ σ G (optimalSingleUserCombiner μ G) (optimalSingleUserPattern μ P_T G) =
      optimalSingleUserSNR μ σ P_T G := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hlam_nonneg : 0 ≤ maxEigenvalue (channelGramMat μ G) (isHermitian_channelGramMat μ G) :=
    maxEigenvalue_nonneg (posSemidef_channelGramMat hG)
  rw [singleUserSNR_def, integral_optimalSingleUserPattern_eq hG, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_optimalSingleUserCombiner]
  simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg P_T) (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hlam_nonneg, optimalSingleUserSNR_def]
  field_simp [hσ2]

/-- Variational optimality: `optimalSingleUserSNR μ σ P_T G` is the greatest single-user SNR
achievable over all nonzero combiners `ψ` and power-feasible square-integrable patterns `θ`. -/
theorem isGreatest_singleUserSNR {μ : Measure Space3} {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T)
    {G : Space3 → ChannelMat} (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 μ) :
    IsGreatest
      {γ : ℝ | ∃ (ψ : FieldVec) (θ : Space3 → FieldVec),
        ψ ≠ 0 ∧ MemLp θ 2 μ ∧ userPower μ θ ≤ P_T ∧ γ = singleUserSNR μ σ G ψ θ}
      (optimalSingleUserSNR μ σ P_T G) := by
  refine ⟨⟨optimalSingleUserCombiner μ G, optimalSingleUserPattern μ P_T G,
      optimalSingleUserCombiner_ne_zero μ G, memLp_optimalSingleUserPattern P_T hG,
      userPower_optimalSingleUserPattern_le hP hG,
      (singleUserSNR_optimal_eq hσ hP hG).symm⟩, ?_⟩
  rintro _ ⟨ψ, θ, _, hθ, hpow, rfl⟩
  exact singleUserSNR_le_optimal hσ hP hG ψ hθ hpow

/-- In a single-user (`K = 1`) system, `log₂(1 + optimalSingleUserSNR μ σ P_T (G₁ 0))` is the
maximum achievable sum-rate over all power-feasible patterns `IsPowerFeasible μ P_T θ₁`. -/
theorem isGreatest_sumRate_singleUser {μ : Measure Space3} {σ P_T : ℝ} (hσ : σ ≠ 0)
    (hP : 0 ≤ P_T) {G₁ : Fin 1 → Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G₁ 0 s p q) 2 μ) :
    IsGreatest
      {R : ℝ | ∃ θ₁ : Fin 1 → Space3 → FieldVec,
        IsPowerFeasible μ P_T θ₁ ∧ R = sumRate μ σ G₁ θ₁}
      (Real.logb 2 (1 + optimalSingleUserSNR μ σ P_T (G₁ 0))) := by
  constructor
  · refine ⟨fun _ ↦ optimalSingleUserPattern μ P_T (G₁ 0), ?_, ?_⟩
    · rw [isPowerFeasible_iff, transmitPower_def, Fin.sum_univ_one, ← userPower_def]
      exact ⟨fun _ ↦ memLp_optimalSingleUserPattern P_T hG,
        userPower_optimalSingleUserPattern_le hP hG⟩
    · rw [sumRate_singleUser_eq, userRate_singleUser_eq μ hσ,
        norm_sq_integral_optimalSingleUserPattern hP hG, optimalSingleUserSNR_def]
      congr 1
      ring
  · rintro _ ⟨θ₁, hfeas, rfl⟩
    rw [isPowerFeasible_iff, transmitPower_def, Fin.sum_univ_one, ← userPower_def] at hfeas
    rw [sumRate_singleUser_eq, userRate_singleUser_eq μ hσ]
    obtain ⟨⟨ψ, _, hψ_eq⟩, _⟩ := isGreatest_singleUserSNR_combiner μ hσ (G₁ 0) (θ₁ 0)
    have hsnr : ‖∫ s, matAct (G₁ 0 s) (θ₁ 0 s) ∂μ‖ ^ 2 / σ ^ 2 ≤
        optimalSingleUserSNR μ σ P_T (G₁ 0) := by
      rw [hψ_eq]
      exact singleUserSNR_le_optimal hσ hP hG ψ (hfeas.1 0) hfeas.2
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)

/-- Spatially constant far-field channel specialization: for aperture measure `μ` and constant
channel matrix `G₀`, `optimalSingleUserSNR` scales proportionally with `P_T / σ²`, aperture
measure `μ.real Set.univ`, and `maxEigenvalue (G₀ * G₀ᴴ) _`. -/
theorem optimalSingleUserSNR_const_channel (μ : Measure Space3)
    (σ P_T : ℝ) (G₀ : ChannelMat) :
    optimalSingleUserSNR μ σ P_T (fun _ ↦ G₀) =
      (P_T / σ ^ 2) * μ.real Set.univ *
        maxEigenvalue (G₀ * G₀ᴴ) (Matrix.isHermitian_mul_conjTranspose_self G₀) := by
  have hgram : channelGramMat μ (fun _ ↦ G₀) =
      ((μ.real Set.univ : ℝ) : ℂ) • (G₀ * G₀ᴴ) := by
    ext p q
    rw [channelGramMat_apply, integral_const, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
  have hM : (((μ.real Set.univ : ℝ) : ℂ) • (G₀ * G₀ᴴ)).IsHermitian := by
    rw [← hgram]
    exact isHermitian_channelGramMat μ (fun _ ↦ G₀)
  have heig : maxEigenvalue (channelGramMat μ (fun _ ↦ G₀))
      (isHermitian_channelGramMat μ (fun _ ↦ G₀)) =
      maxEigenvalue (((μ.real Set.univ : ℝ) : ℂ) • (G₀ * G₀ᴴ)) hM := by
    congr 1
  rw [optimalSingleUserSNR_def, heig,
    maxEigenvalue_smul_of_nonneg measureReal_nonneg
      (Matrix.isHermitian_mul_conjTranspose_self G₀) hM]
  ring

/-- On the rectangular aperture `apertureBox c L` with positive side lengths `L`, a spatially
constant channel `G₀` achieves `optimalSingleUserSNR = (P_T / σ²) * apertureVolume L *
maxEigenvalue (G₀ * G₀ᴴ) _`. -/
theorem optimalSingleUserSNR_const_aperture {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (σ P_T : ℝ) (G₀ : ChannelMat) :
    optimalSingleUserSNR (apertureMeasure c L) σ P_T (fun _ ↦ G₀) =
      (P_T / σ ^ 2) * apertureVolume L *
        maxEigenvalue (G₀ * G₀ᴴ) (Matrix.isHermitian_mul_conjTranspose_self G₀) := by
  have hvol : (apertureMeasure c L).real Set.univ = apertureVolume L := by
    rw [apertureMeasure_def, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
      volume_apertureBox hL]
  rw [optimalSingleUserSNR_const_channel, hvol]

/-! ### Wavenumber-Domain Optimal SNR and Finite-Mode Truncation Loss Upper Bound -/

/-- Wavenumber-series representation of `optimalSingleUserSNR` on `apertureBox c L`. -/
theorem optimalSingleUserSNR_eq_wavenumber_tsum {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T) {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L)) :
    optimalSingleUserSNR (apertureMeasure c L) σ P_T G =
      (1 / σ ^ 2) *
        ‖∑' n : Fin 3 → ℤ,
          matAct (wavenumberChannel c L G n)
            (patternCoeff c L
              (optimalSingleUserPattern (apertureMeasure c L) P_T G) n)‖ ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hθ := memLp_optimalSingleUserPattern P_T hG
  rw [← integral_matAct_eq_tsum_wavenumberChannel hL hG hθ, ← apertureMeasure_def,
    norm_sq_integral_optimalSingleUserPattern hP hG, optimalSingleUserSNR_def]
  field_simp [hσ2]

/-- Non-ideal single-user SNR achieved by truncating the optimal wavenumber series to
`wavenumberBox N`. -/
noncomputable def truncatedSingleUserSNR (c L : Space3) (σ P_T : ℝ)
    (G : Space3 → ChannelMat) (N : Fin 3 → ℕ) : ℝ :=
  (1 / σ ^ 2) *
    ‖∑ n ∈ wavenumberBox N,
      matAct (wavenumberChannel c L G n)
        (patternCoeff c L (optimalSingleUserPattern (apertureMeasure c L) P_T G) n)‖ ^ 2

lemma truncatedSingleUserSNR_def (c L : Space3) (σ P_T : ℝ)
    (G : Space3 → ChannelMat) (N : Fin 3 → ℕ) :
    truncatedSingleUserSNR c L σ P_T G N =
      (1 / σ ^ 2) *
        ‖∑ n ∈ wavenumberBox N,
          matAct (wavenumberChannel c L G n)
            (patternCoeff c L
              (optimalSingleUserPattern (apertureMeasure c L) P_T G) n)‖ ^ 2 := by rfl

/-- Single-user SNR truncation loss `Δ = γ^opt - γ̂` caused by finite-mode approximation. -/
noncomputable def snrLoss (c L : Space3) (σ P_T : ℝ)
    (G : Space3 → ChannelMat) (N : Fin 3 → ℕ) : ℝ :=
  optimalSingleUserSNR (apertureMeasure c L) σ P_T G -
    truncatedSingleUserSNR c L σ P_T G N

lemma snrLoss_def (c L : Space3) (σ P_T : ℝ)
    (G : Space3 → ChannelMat) (N : Fin 3 → ℕ) :
    snrLoss c L σ P_T G N =
      optimalSingleUserSNR (apertureMeasure c L) σ P_T G -
        truncatedSingleUserSNR c L σ P_T G N := by rfl

/-- Wavenumber channel energy capture ratio
`η = (∑_{n ∈ wavenumberBox N} ‖Ω_n‖_F²) / (∑'_n ‖Ω_n‖_F²)`. -/
noncomputable def wavenumberEnergyRatio (c L : Space3) (G : Space3 → ChannelMat)
    (N : Fin 3 → ℕ) : ℝ :=
  (∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L G n‖ ^ 2) /
    (∑' n : Fin 3 → ℤ, ‖wavenumberChannel c L G n‖ ^ 2)

lemma wavenumberEnergyRatio_def (c L : Space3) (G : Space3 → ChannelMat)
    (N : Fin 3 → ℕ) :
    wavenumberEnergyRatio c L G N =
      (∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L G n‖ ^ 2) /
        (∑' n : Fin 3 → ℤ, ‖wavenumberChannel c L G n‖ ^ 2) := by rfl

/-- Spatial-denominator form of `wavenumberEnergyRatio` via Parseval's Frobenius identity. -/
theorem wavenumberEnergyRatio_eq_div_integral {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L))
    (N : Fin 3 → ℕ) :
    wavenumberEnergyRatio c L G N =
      (∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L G n‖ ^ 2) /
        (∫ s in apertureBox c L, ‖G s‖ ^ 2) := by
  rw [wavenumberEnergyRatio_def, ← integral_frobenius_sq_eq_tsum_wavenumberChannel hL hG]

/-- Nonvanishing positivity of the denominator `∑'_n ‖Ω_n‖_F²` whenever the spatial channel energy
`∫_{s ∈ S_T} ‖G(s)‖_F² ds` is positive. -/
theorem tsum_wavenumberChannel_pos_of_integral_pos {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L))
    (hpos : 0 < ∫ s in apertureBox c L, ‖G s‖ ^ 2) :
    0 < ∑' n : Fin 3 → ℤ, ‖wavenumberChannel c L G n‖ ^ 2 := by
  rwa [← integral_frobenius_sq_eq_tsum_wavenumberChannel hL hG]

/-- The wavenumber energy capture ratio `wavenumberEnergyRatio c L G N` lies in `[0, 1]`. -/
theorem wavenumberEnergyRatio_mem_Icc {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L))
    (N : Fin 3 → ℕ) :
    wavenumberEnergyRatio c L G N ∈ Set.Icc 0 1 := by
  rw [wavenumberEnergyRatio_def]
  have hnum_nonneg : 0 ≤ ∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L G n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_nonneg : 0 ≤ ∑' n : Fin 3 → ℤ, ‖wavenumberChannel c L G n‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨div_nonneg hnum_nonneg hden_nonneg, ?_⟩
  rcases eq_or_lt_of_le hden_nonneg with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr
      ((summable_wavenumberChannel_frobenius_sq hL hG).sum_le_tsum (wavenumberBox N)
        fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity `0 ≤ snrLoss c L σ P_T G N` of the single-user SNR truncation loss: truncating
the optimal wavenumber series corresponds to the power-feasible finite-mode pattern
`reconstructPattern L N (patternCoeff c L θ^opt)`, whose SNR cannot exceed `γ^opt`. -/
theorem snrLoss_nonneg {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T) {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L))
    (N : Fin 3 → ℕ) :
    0 ≤ snrLoss c L σ P_T G N := by
  let θ_opt := optimalSingleUserPattern (apertureMeasure c L) P_T G
  let w := patternCoeff c L θ_opt
  let θ_N := reconstructPattern L N w
  have hθ_opt := memLp_optimalSingleUserPattern P_T hG
  have hθ_N := memLp_reconstructPattern c L N w
  have hpow_N : userPower (apertureMeasure c L) θ_N ≤ P_T := by
    rw [userPower_reconstructPattern hL N w]
    exact (sum_wavenumberBox_patternCoeff_norm_sq_le hL hθ_opt N).trans
      (userPower_optimalSingleUserPattern_le hP hG)
  have hint_G : ∀ p q : Fin 3, Integrable (fun s ↦ G s p q) (apertureMeasure c L) :=
    fun p q ↦ (hG p q).integrable one_le_two
  have hfield : (∫ s, matAct (G s) (θ_N s) ∂apertureMeasure c L) =
      ∑ n ∈ wavenumberBox N, matAct (wavenumberChannel c L G n) (w n) := by
    rw [apertureMeasure_def, integral_matAct_reconstructPattern hint_G N w]
  obtain ⟨⟨ψ_N, _, hψ_eq⟩, _⟩ :=
    isGreatest_singleUserSNR_combiner (apertureMeasure c L) hσ G θ_N
  have htrunc_eq : truncatedSingleUserSNR c L σ P_T G N =
      singleUserSNR (apertureMeasure c L) σ G ψ_N θ_N := by
    rw [← hψ_eq, hfield, truncatedSingleUserSNR_def, one_div_mul_eq_div]
  rw [snrLoss_def, sub_nonneg, htrunc_eq]
  exact singleUserSNR_le_optimal hσ hP hG ψ_N hθ_N hpow_N

private lemma norm_matAct_le_frobenius (A : ChannelMat) (v : FieldVec) :
    ‖matAct A v‖ ≤ ‖A‖ * ‖v‖ := by
  have hsq : ‖matAct A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, frobenius_sq_eq_sum, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hp : (matAct A v) p = ∑ q : Fin 3, A p q * v q := by
      simp [matAct_def, Matrix.mulVec, dotProduct]
    have htri : ‖(matAct A v) p‖ ≤ ∑ q : Fin 3, ‖A p q‖ * ‖v q‖ := by
      rw [hp]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ le_of_eq (norm_mul _ _))
    have h1 : ‖(matAct A v) p‖ ^ 2 ≤ (∑ q : Fin 3, ‖A p q‖ * ‖v q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine h1.trans ?_
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖A p 0‖ * ‖v 1‖ - ‖A p 1‖ * ‖v 0‖),
      sq_nonneg (‖A p 0‖ * ‖v 2‖ - ‖A p 2‖ * ‖v 0‖),
      sq_nonneg (‖A p 1‖ * ‖v 2‖ - ‖A p 2‖ * ‖v 1‖)]
  nlinarith [norm_nonneg (matAct A v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hab : Summable fun i ↦ a i * b i := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) (fun i ↦ ?_)
      (ha.add hb)
    nlinarith [sq_nonneg (a i - b i)]
  let A := Real.sqrt (∑' i, a i ^ 2)
  let B := Real.sqrt (∑' i, b i ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have ha_tsum0 : (∑' i, a i ^ 2) = 0 := by
      have hnonneg : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      have hsq := congr_arg (· ^ 2) hA_eq.symm
      simpa [A, Real.sq_sqrt hnonneg] using hsq
    have ha_zero : ∀ i, a i = 0 := by
      intro i
      have hle : a i ^ 2 ≤ 0 := ha_tsum0 ▸ ha.le_tsum i fun j _ ↦ sq_nonneg (a j)
      nlinarith [sq_nonneg (a i), ha0 i]
    simp [ha_zero]
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have hb_tsum0 : (∑' i, b i ^ 2) = 0 := by
        have hnonneg : 0 ≤ ∑' i, b i ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
        have hsq := congr_arg (· ^ 2) hB_eq.symm
        simpa [B, Real.sq_sqrt hnonneg] using hsq
      have hb_zero : ∀ i, b i = 0 := by
        intro i
        have hle : b i ^ 2 ≤ 0 := hb_tsum0 ▸ hb.le_tsum i fun j _ ↦ sq_nonneg (b j)
        nlinarith [sq_nonneg (b i), hb0 i]
      simp [hb_zero]
    · have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
      rw [← div_le_one hAB_pos, ← tsum_div_const]
      have hdom : Summable fun i ↦ (a i ^ 2 / A ^ 2 + b i ^ 2 / B ^ 2) / 2 :=
        ((ha.div_const (A ^ 2)).add (hb.div_const (B ^ 2))).div_const 2
      have hpt : ∀ i, (a i * b i) / (A * B) ≤ (a i ^ 2 / A ^ 2 + b i ^ 2 / B ^ 2) / 2 := by
        intro i
        have hrew : (a i * b i) / (A * B) = (a i / A) * (b i / B) := by ring
        have hrew2 : (a i ^ 2 / A ^ 2 + b i ^ 2 / B ^ 2) / 2 =
            ((a i / A) ^ 2 + (b i / B) ^ 2) / 2 := by ring
        rw [hrew, hrew2]
        nlinarith [sq_nonneg (a i / A - b i / B)]
      refine (hab.div_const (A * B)).tsum_le_tsum hpt hdom |>.trans_eq ?_
      rw [tsum_div_const,
        (ha.div_const (A ^ 2)).tsum_add (hb.div_const (B ^ 2)),
        tsum_div_const, tsum_div_const]
      have hAsq : A ^ 2 = ∑' i, a i ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
      have hBsq : B ^ 2 = ∑' i, b i ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
      have hAne : A ^ 2 ≠ 0 := pow_ne_zero 2 hA_pos.ne'
      have hBne : B ^ 2 ≠ 0 := pow_ne_zero 2 hB_pos.ne'
      rw [← hAsq, ← hBsq, div_self hAne, div_self hBne]
      norm_num

private lemma tsum_ite_mem_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {ι : Type*} (s : Finset ι) [DecidablePred (· ∈ s)] (g : ι → E) :
    (∑' i, if i ∈ s then g i else 0) = ∑ i ∈ s, g i := by
  rw [tsum_eq_sum (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
  exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim

private lemma summable_and_tsum_ite_notMem {ι : Type*} (s : Finset ι) [DecidablePred (· ∈ s)]
    {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i) (hg : Summable g) :
    Summable (fun i ↦ if i ∈ s then 0 else g i) ∧
      (∑' i, if i ∈ s then 0 else g i) = (∑' i, g i) - ∑ i ∈ s, g i := by
  have hhead : Summable fun i ↦ if i ∈ s then g i else 0 :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hg0 i; exact le_rfl])
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact hg0 i]) hg
  have htail : Summable fun i ↦ if i ∈ s then 0 else g i :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact le_rfl; exact hg0 i])
      (fun i ↦ by split_ifs <;> [exact hg0 i; exact le_rfl]) hg
  refine ⟨htail, ?_⟩
  have hsplit : g = fun i ↦ (if i ∈ s then g i else 0) + (if i ∈ s then 0 else g i) := by
    ext i
    split_ifs <;> simp
  have htot : (∑' i, g i) = (∑ i ∈ s, g i) + ∑' i, if i ∈ s then 0 else g i := by
    conv_lhs => rw [hsplit]
    rw [hhead.tsum_add htail, tsum_ite_mem_eq_sum]
  linarith

/-- Analytical upper bound on the single-user SNR truncation loss `snrLoss c L σ P_T G N` in
terms of the transmit SNR `P_T / σ²`, the captured wavenumber energy ratio
`η = wavenumberEnergyRatio c L G N`, and the spatial Frobenius channel gain
`∫_{s ∈ S_T} ‖G(s)‖_F² ds`. -/
theorem snrLoss_le_upperBound {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T)
    {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L))
    (N : Fin 3 → ℕ) :
    snrLoss c L σ P_T G N ≤
      (P_T / σ ^ 2) * Real.sqrt (1 - wavenumberEnergyRatio c L G N) *
        (1 + Real.sqrt (wavenumberEnergyRatio c L G N)) *
        (∫ s in apertureBox c L, ‖G s‖ ^ 2) := by
  classical
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  let sbox := wavenumberBox N
  let θ_opt := optimalSingleUserPattern (apertureMeasure c L) P_T G
  have hθ : MemLp θ_opt 2 (apertureMeasure c L) := memLp_optimalSingleUserPattern P_T hG
  let f : (Fin 3 → ℤ) → FieldVec := fun n ↦
    matAct (wavenumberChannel c L G n) (patternCoeff c L θ_opt n)
  let f_head : (Fin 3 → ℤ) → FieldVec := fun n ↦ if n ∈ sbox then f n else 0
  let f_tail : (Fin 3 → ℤ) → FieldVec := fun n ↦ if n ∈ sbox then 0 else f n
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    summable_norm_wavenumberChannel_matAct_patternCoeff hL hG hθ
  have hhead_norm : Summable fun n ↦ ‖f_head n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by dsimp [f_head]; split_ifs <;> simp) hf_norm
  have htail_norm : Summable fun n ↦ ‖f_tail n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by dsimp [f_tail]; split_ifs <;> simp) hf_norm
  let u : FieldVec := ∑' n, f n
  let u_head : FieldVec := ∑ n ∈ sbox, f n
  let u_tail : FieldVec := ∑' n, f_tail n
  have hu_split : u = u_head + u_tail := by
    have hf_eq : f = fun n ↦ f_head n + f_tail n := by
      ext n i
      dsimp [f_head, f_tail]
      split_ifs <;> simp
    change (∑' n, f n) = u_head + ∑' n, f_tail n
    rw [hf_eq, hhead_norm.of_norm.tsum_add htail_norm.of_norm,
      tsum_ite_mem_eq_sum sbox f]
  have hdiff_sq : ‖u‖ ^ 2 - ‖u_head‖ ^ 2 ≤ (‖u‖ + ‖u_head‖) * ‖u_tail‖ := by
    have htri : ‖u‖ - ‖u_head‖ ≤ ‖u_tail‖ := by
      rw [hu_split]
      linarith [norm_add_le u_head u_tail]
    have halg : ‖u‖ ^ 2 - ‖u_head‖ ^ 2 = (‖u‖ + ‖u_head‖) * (‖u‖ - ‖u_head‖) := by ring
    rw [halg]
    exact mul_le_mul_of_nonneg_left htri (by positivity)
  have hΩ_sum : Summable fun n : Fin 3 → ℤ ↦ ‖wavenumberChannel c L G n‖ ^ 2 :=
    summable_wavenumberChannel_frobenius_sq hL hG
  have hw_sum : Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θ_opt n‖ ^ 2 :=
    summable_patternCoeff_norm_sq hL hθ
  have hw_le : (∑' n : Fin 3 → ℤ, ‖patternCoeff c L θ_opt n‖ ^ 2) ≤ P_T := by
    rw [← userPower_eq_tsum_patternCoeff_norm_sq hL hθ]
    exact userPower_optimalSingleUserPattern_le hP hG
  let S : ℝ := ∑' n : Fin 3 → ℤ, ‖wavenumberChannel c L G n‖ ^ 2
  have hS_eq : (∫ s in apertureBox c L, ‖G s‖ ^ 2) = S :=
    integral_frobenius_sq_eq_tsum_wavenumberChannel hL hG
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have hu_le : ‖u‖ ≤ Real.sqrt S * Real.sqrt P_T := by
    have h1 : ‖u‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf_norm
    have h2 : (∑' n, ‖f n‖) ≤
        ∑' n, ‖wavenumberChannel c L G n‖ * ‖patternCoeff c L θ_opt n‖ := by
      refine hf_norm.tsum_le_tsum (fun n ↦ norm_matAct_le_frobenius _ _) ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hΩ_sum.add hw_sum)
      nlinarith [sq_nonneg (‖wavenumberChannel c L G n‖ - ‖patternCoeff c L θ_opt n‖)]
    have h3 := tsum_mul_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      hΩ_sum hw_sum
    exact (h1.trans h2).trans (h3.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg S)))
  let S_head : ℝ := ∑ n ∈ sbox, ‖wavenumberChannel c L G n‖ ^ 2
  have hhead_le : ‖u_head‖ ≤ Real.sqrt S_head * Real.sqrt P_T := by
    let a_h : (Fin 3 → ℤ) → ℝ := fun n ↦
      if n ∈ sbox then ‖wavenumberChannel c L G n‖ else 0
    have ha_h_sq : (fun n ↦ a_h n ^ 2) =
        fun n ↦ if n ∈ sbox then ‖wavenumberChannel c L G n‖ ^ 2 else 0 := by
      ext n; dsimp [a_h]; split_ifs <;> simp
    have ha_h_sum : Summable fun n ↦ a_h n ^ 2 := by
      rw [ha_h_sq]
      exact Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hΩ_sum
    have ha_h_tsum : (∑' n, a_h n ^ 2) = S_head := by
      rw [ha_h_sq, tsum_ite_mem_eq_sum sbox]
    have h1 : ‖u_head‖ ≤ ∑' n, a_h n * ‖patternCoeff c L θ_opt n‖ := by
      have htr : ‖u_head‖ ≤ ∑ n ∈ sbox, ‖f n‖ := norm_sum_le _ _
      have heq_s : (fun n ↦ a_h n * ‖patternCoeff c L θ_opt n‖) =
          fun n ↦ if n ∈ sbox then
            ‖wavenumberChannel c L G n‖ * ‖patternCoeff c L θ_opt n‖ else 0 := by
        ext n; dsimp [a_h]; split_ifs <;> simp
      rw [heq_s, tsum_ite_mem_eq_sum sbox]
      exact htr.trans (Finset.sum_le_sum fun n _ ↦ norm_matAct_le_frobenius _ _)
    have h2 := tsum_mul_le_sqrt_mul_sqrt
      (fun n ↦ by dsimp [a_h]; split_ifs <;> positivity)
      (fun _ ↦ norm_nonneg _) ha_h_sum hw_sum
    rw [ha_h_tsum] at h2
    exact h1.trans (h2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg S_head)))
  let a_t : (Fin 3 → ℤ) → ℝ := fun n ↦
    if n ∈ sbox then 0 else ‖wavenumberChannel c L G n‖
  have ha_t_sq : (fun n ↦ a_t n ^ 2) =
      fun n ↦ if n ∈ sbox then 0 else ‖wavenumberChannel c L G n‖ ^ 2 := by
    ext n; dsimp [a_t]; split_ifs <;> simp
  obtain ⟨ha_t_sum', ha_t_tsum'⟩ :=
    summable_and_tsum_ite_notMem sbox (fun _ ↦ sq_nonneg _) hΩ_sum
  have ha_t_sum : Summable fun n ↦ a_t n ^ 2 := ha_t_sq ▸ ha_t_sum'
  have ha_t_tsum : (∑' n, a_t n ^ 2) = S - S_head := by
    rw [ha_t_sq]
    exact ha_t_tsum'
  have htail_le : ‖u_tail‖ ≤ Real.sqrt (S - S_head) * Real.sqrt P_T := by
    have h1 : ‖u_tail‖ ≤ ∑' n, ‖f_tail n‖ := norm_tsum_le_tsum_norm htail_norm
    have h2 : (∑' n, ‖f_tail n‖) ≤ ∑' n, a_t n * ‖patternCoeff c L θ_opt n‖ := by
      refine htail_norm.tsum_le_tsum (fun n ↦ ?_) ?_
      · dsimp [f_tail, a_t]
        split_ifs
        · simp
        · exact norm_matAct_le_frobenius _ _
      · refine Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (by dsimp [a_t]; split_ifs <;> positivity) (norm_nonneg _))
          (fun n ↦ ?_) (ha_t_sum.add hw_sum)
        nlinarith [sq_nonneg (a_t n - ‖patternCoeff c L θ_opt n‖)]
    have h3 := tsum_mul_le_sqrt_mul_sqrt
      (fun n ↦ by dsimp [a_t]; split_ifs <;> positivity)
      (fun _ ↦ norm_nonneg _) ha_t_sum hw_sum
    rw [ha_t_tsum] at h3
    exact (h1.trans h2).trans (h3.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _)))
  rw [snrLoss_def, optimalSingleUserSNR_eq_wavenumber_tsum hL hσ hP hG,
    truncatedSingleUserSNR_def, hS_eq]
  change (1 / σ ^ 2) * ‖u‖ ^ 2 - (1 / σ ^ 2) * ‖u_head‖ ^ 2 ≤
    (P_T / σ ^ 2) * Real.sqrt (1 - wavenumberEnergyRatio c L G N) *
      (1 + Real.sqrt (wavenumberEnergyRatio c L G N)) * S
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hS_head0 : S_head = 0 := by
      have hle := hΩ_sum.sum_le_tsum sbox fun _ _ ↦ sq_nonneg _
      have hge : 0 ≤ S_head := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hu0 : ‖u‖ ≤ 0 := by simpa [← hS0] using hu_le
    have hu_eq0 : ‖u‖ = 0 := le_antisymm hu0 (norm_nonneg u)
    have hhead0 : ‖u_head‖ ≤ 0 := by simpa [hS_head0] using hhead_le
    have hhead_eq0 : ‖u_head‖ = 0 := le_antisymm hhead0 (norm_nonneg u_head)
    simp [← hS0, hu_eq0, hhead_eq0]
  · let η := wavenumberEnergyRatio c L G N
    have hη_mem := wavenumberEnergyRatio_mem_Icc hL hG N
    have hη_nonneg : 0 ≤ η := hη_mem.1
    have h1η_nonneg : 0 ≤ 1 - η := sub_nonneg.mpr hη_mem.2
    have hS_head_eq : S_head = η * S := by
      dsimp [η]
      rw [wavenumberEnergyRatio_def]
      exact (div_mul_cancel₀ S_head hS_pos.ne').symm
    have hS_tail_eq : S - S_head = (1 - η) * S := by
      rw [hS_head_eq]
      ring
    have hhead_η : ‖u_head‖ ≤ Real.sqrt η * Real.sqrt S * Real.sqrt P_T := by
      rw [hS_head_eq, Real.sqrt_mul hη_nonneg] at hhead_le
      exact hhead_le
    have htail_η : ‖u_tail‖ ≤ Real.sqrt (1 - η) * Real.sqrt S * Real.sqrt P_T := by
      rw [hS_tail_eq, Real.sqrt_mul h1η_nonneg] at htail_le
      exact htail_le
    have hsum_le : ‖u‖ + ‖u_head‖ ≤ (1 + Real.sqrt η) * Real.sqrt S * Real.sqrt P_T := by
      linarith
    have hprod_le : (‖u‖ + ‖u_head‖) * ‖u_tail‖ ≤
        P_T * Real.sqrt (1 - η) * (1 + Real.sqrt η) * S := by
      have hm := mul_le_mul hsum_le htail_η (norm_nonneg u_tail) (by positivity)
      refine hm.trans_eq ?_
      have hsqS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nonneg
      have hsqP : Real.sqrt P_T * Real.sqrt P_T = P_T := Real.mul_self_sqrt hP
      calc
        ((1 + Real.sqrt η) * Real.sqrt S * Real.sqrt P_T) *
            (Real.sqrt (1 - η) * Real.sqrt S * Real.sqrt P_T)
          = (Real.sqrt P_T * Real.sqrt P_T) * Real.sqrt (1 - η) * (1 + Real.sqrt η) *
              (Real.sqrt S * Real.sqrt S) := by ring
        _ = P_T * Real.sqrt (1 - η) * (1 + Real.sqrt η) * S := by rw [hsqP, hsqS]
    have hmain := hdiff_sq.trans hprod_le
    have hdiv := mul_le_mul_of_nonneg_left hmain (one_div_pos.mpr hσ2).le
    calc
      (1 / σ ^ 2) * ‖u‖ ^ 2 - (1 / σ ^ 2) * ‖u_head‖ ^ 2
        = (1 / σ ^ 2) * (‖u‖ ^ 2 - ‖u_head‖ ^ 2) := by ring
      _ ≤ (1 / σ ^ 2) * (P_T * Real.sqrt (1 - η) * (1 + Real.sqrt η) * S) := hdiv
      _ = (P_T / σ ^ 2) * Real.sqrt (1 - η) * (1 + Real.sqrt η) * S := by ring

/-! ### Asymptotic Convergence of Energy Capture Ratio and SNR Loss -/

/-- When the spatial Frobenius channel energy `∫_{s ∈ S_T} ‖G(s)‖_F² ds` is positive, the
captured wavenumber energy ratio `wavenumberEnergyRatio c L G N` converges to `1` as `N → ∞`. -/
theorem tendsto_wavenumberEnergyRatio_one {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L))
    (hpos : 0 < ∫ s in apertureBox c L, ‖G s‖ ^ 2) :
    Filter.Tendsto (wavenumberEnergyRatio c L G) Filter.atTop (nhds 1) := by
  have heq : wavenumberEnergyRatio c L G =
      fun N : Fin 3 → ℕ ↦
        (∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L G n‖ ^ 2) /
          (∫ s in apertureBox c L, ‖G s‖ ^ 2) :=
    funext fun N ↦ wavenumberEnergyRatio_eq_div_integral hL hG N
  rw [heq, ← div_self hpos.ne']
  exact (tendsto_wavenumberBox_frobenius_sq hL hG).div_const _

/-- As `N → ∞`, the analytical SNR truncation loss upper bound converges to `0`. -/
theorem tendsto_snrLoss_upperBound_zero {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (σ P_T : ℝ) {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L)) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦
        (P_T / σ ^ 2) * Real.sqrt (1 - wavenumberEnergyRatio c L G N) *
          (1 + Real.sqrt (wavenumberEnergyRatio c L G N)) *
          (∫ s in apertureBox c L, ‖G s‖ ^ 2))
      Filter.atTop (nhds 0) := by
  have hS_nonneg : 0 ≤ ∫ s in apertureBox c L, ‖G s‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with h0 | hpos
  · simp_rw [← h0, mul_zero]
    exact tendsto_const_nhds
  · have hη := tendsto_wavenumberEnergyRatio_one hL hG hpos
    have h1 : Filter.Tendsto
        (fun N : Fin 3 → ℕ ↦ Real.sqrt (1 - wavenumberEnergyRatio c L G N))
        Filter.atTop (nhds (Real.sqrt (1 - 1))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub hη)
    have h2 : Filter.Tendsto
        (fun N : Fin 3 → ℕ ↦ 1 + Real.sqrt (wavenumberEnergyRatio c L G N))
        Filter.atTop (nhds (1 + Real.sqrt 1)) :=
      tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp hη)
    have hprod := ((tendsto_const_nhds (x := P_T / σ ^ 2)).mul h1).mul h2 |>.mul
      (tendsto_const_nhds (x := ∫ s in apertureBox c L, ‖G s‖ ^ 2))
    simpa using hprod

/-- Asymptotic optimality of finite-mode PDM: as `N → ∞`, the single-user SNR truncation loss
`snrLoss c L σ P_T G N` converges to `0`. -/
theorem tendsto_snrLoss_zero {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {σ P_T : ℝ} (hσ : σ ≠ 0) (hP : 0 ≤ P_T) {G : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ G s p q) 2 (apertureMeasure c L)) :
    Filter.Tendsto (snrLoss c L σ P_T G) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (tendsto_snrLoss_upperBound_zero hL σ P_T hG)
    (fun N ↦ snrLoss_nonneg hL hσ hP hG N)
    (fun N ↦ snrLoss_le_upperBound hL hσ hP hG N)

end

end Papers.arxiv_2111_08630
