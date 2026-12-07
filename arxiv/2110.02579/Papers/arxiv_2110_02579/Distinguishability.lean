module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Marchioni, Andriy Enttsel, Mauro
   Mangia, Riccardo Rovatti, Gianluca Setti, "Anomaly Detection based on Compressed Data: an
   Information Theoretic Characterization", arXiv:2110.02579 (v3),
   https://arxiv.org/abs/2110.02579. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2110_02579.RateDistortion

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Anomalies and Information-Theoretic Distinguishability Measures

This module formalizes Section III (``), Lemma 2
(``), Lemma 3 (``), and the Appendix proofs of Lemma 2 and
Lemma 3 of Marchioni, Enttsel, Mangia, Rovatti, and Setti (`arXiv:2110.02579v3`), under standard
Lean axioms:

1. **Compressed anomalous Gaussian distribution**: output covariance
   $\Sigma^{\mathrm{ko}}_{\hat{x}} = S_\theta \Sigma^{\mathrm{ko}} S_\theta + \theta S_\theta$,
   positive semidefiniteness, marginal law, integral-density identity in the low-distortion regime,
   and zero-distortion / no-anomaly corner cases.
2. **Cross-entropy functional and Gaussian evaluation**: bit-valued cross-entropy on densities and
   measures, self-cross-entropy as differential entropy, and centered Gaussian closed form.
3. **Active subspace and reduced covariances**: active coordinate count $n_\theta$, monotone
   embedding, principal submatrices $\hat{\Sigma}_\theta^{\mathrm{ok}}$,
   $\hat{\Sigma}_\theta^{\mathrm{ko}}$, and ratio matrix $\tilde{\Sigma}_\theta$.
4. **Distinguishability measures $\zeta$ and $\kappa$**: integral and trace formulas, affinity of
   $\zeta$, white-normal vanishing, cross-entropy and trace forms for $\kappa$, nonnegativity, exact
   vanishing criterion, convexity of $\kappa$ via Schur complement, and a two-dimensional witness.

## Main declarations

* `Papers.arxiv_2110_02579.anomalousOutCov`,
  `Papers.arxiv_2110_02579.anomalousOutCov_posSemidef`,
  `Papers.arxiv_2110_02579.lemma2_anomalous_dist`,
  `Papers.arxiv_2110_02579.lemma2_anomalous_pdf_integral`,
  `Papers.arxiv_2110_02579.lemma2_corner_zero_distortion`,
  `Papers.arxiv_2110_02579.lemma2_corner_no_anomaly`.
* `Papers.arxiv_2110_02579.crossEntropyPDFBits`,
  `Papers.arxiv_2110_02579.crossEntropyMeasBits`,
  `Papers.arxiv_2110_02579.crossEntropyMeasBits_self_eq_diffEntropy`,
  `Papers.arxiv_2110_02579.lemma3_gaussian_crossEntropy_meas`,
  `Papers.arxiv_2110_02579.lemma3_gaussian_crossEntropy_pdf`.
* `Papers.arxiv_2110_02579.activeDim`, `Papers.arxiv_2110_02579.activeEmb`,
  `Papers.arxiv_2110_02579.activeSubmatrix`, `Papers.arxiv_2110_02579.covOkHat`,
  `Papers.arxiv_2110_02579.covKoHat`, `Papers.arxiv_2110_02579.covRatioMat`,
  `Papers.arxiv_2110_02579.covOkHat_posDef`, `Papers.arxiv_2110_02579.covKoHat_posDef`,
  `Papers.arxiv_2110_02579.covRatioMat_eq_activeSubmatrix`.
* `Papers.arxiv_2110_02579.zetaAgnostic`, `Papers.arxiv_2110_02579.kappaAware`,
  `Papers.arxiv_2110_02579.codingCostPDFBits`,
  `Papers.arxiv_2110_02579.abnormalityScorePDFBits`,
  `Papers.arxiv_2110_02579.zetaAgnostic_eq_integral`,
  `Papers.arxiv_2110_02579.zetaAgnostic_eq_expected_codingCost`,
  `Papers.arxiv_2110_02579.zetaAgnostic_eq_trace`,
  `Papers.arxiv_2110_02579.zetaAgnostic_affine_in_covKo`,
  `Papers.arxiv_2110_02579.zetaAgnostic_eq_zero_of_white_normal`,
  `Papers.arxiv_2110_02579.kappaAware_eq_crossEntropy`,
  `Papers.arxiv_2110_02579.kappaAware_eq_expected_abnormalityScore`,
  `Papers.arxiv_2110_02579.kappaAware_eq_integral`,
  `Papers.arxiv_2110_02579.kappaAware_eq_klDiv_add`,
  `Papers.arxiv_2110_02579.kappaAware_eq_trace`,
  `Papers.arxiv_2110_02579.kappaAware_nonneg`,
  `Papers.arxiv_2110_02579.kappaAware_eq_zero_iff`,
  `Papers.arxiv_2110_02579.kappaAware_convex_in_covKo`.

## Source correspondence

* `` (`\eqref{eq:Gfkoxh}`, `\eqref{eq:fkoxh}`,
  ``): `anomalousOutCov`, `anomalousOutCov_posSemidef`,
  `lemma2_anomalous_dist`, `lemma2_anomalous_pdf_integral`, `lemma2_corner_zero_distortion`,
  `lemma2_corner_no_anomaly`.
* `` (`\eqref{eq:Gell}`, ``):
  `crossEntropyPDFBits`, `crossEntropyMeasBits`, `crossEntropyMeasBits_self_eq_diffEntropy`,
  `lemma3_gaussian_crossEntropy_meas`, `lemma3_gaussian_crossEntropy_pdf`.
* `` (`\eqref{eq:z-ell}`–`\eqref{eq:Gzeta}`): `activeDim`,
  `activeEmb`, `activeSubmatrix`, `covOkHat`, `covKoHat`, `covRatioMat`, `covOkHat_posDef`,
  `covKoHat_posDef`, `covRatioMat_eq_activeSubmatrix`, `codingCostPDFBits`, `zetaAgnostic`,
  `zetaAgnostic_eq_integral`, `zetaAgnostic_eq_expected_codingCost`, `zetaAgnostic_eq_trace`,
  `zetaAgnostic_trace_formula_linear`, `zetaAgnostic_affine_in_covKo`,
  `zetaAgnostic_eq_zero_of_covHat_eq`, `zetaAgnostic_eq_zero_of_no_anomaly`,
  `zetaAgnostic_eq_zero_of_white_normal`.
* `` (`\eqref{eq:kappa-Exp}`–`\eqref{eq:Gkfn}`):
  `abnormalityScorePDFBits`, `kappaAware`, `kappaAware_eq_expected_abnormalityScore`,
  `kappaAware_eq_integral`, `kappaAware_eq_crossEntropy`, `kappaAware_eq_klDiv_add`,
  `kappaAware_eq_trace`, `kappaAware_nonneg`, `kappaAware_eq_zero_iff`,
  `kappaAware_convex_in_covKo`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2110_02579

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Pair (n : ℕ) := Vec n × Vec n

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma rwfSurvive_nonneg_of_theta_nonneg {n : ℕ} (lamOk : Fin n → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (j : Fin n) : 0 ≤ rwfSurvive lamOk θ j := by
  rw [rwfSurvive_apply, rwfTau_apply]; split_ifs with h
  · linarith
  · have hlt := not_le.mp h
    exact sub_nonneg.mpr ((div_le_one (hθ.trans_lt hlt)).mpr hlt.le)

private lemma rwfSurvive_pos_of_lt {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) {j : Fin n} (hj : θ < lamOk j) : 0 < rwfSurvive lamOk θ j := by
  rw [rwfSurvive_apply, rwfTau_apply]; split_ifs with h
  · exact absurd hj (not_lt.mpr h)
  · rw [sub_pos, div_lt_one (hθ.trans_lt hj)]; exact hj

private lemma isHermitian_rwfSurviveMat {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    (rwfSurviveMat lamOk θ).IsHermitian := by
  rw [rwfSurviveMat_def]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ rfl

private lemma posSemidef_survive_conj {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    (rwfSurviveMat lamOk θ * M * rwfSurviveMat lamOk θ).PosSemidef := by
  have hconj : (rwfSurviveMat lamOk θ)ᴴ = rwfSurviveMat lamOk θ :=
    (isHermitian_rwfSurviveMat lamOk θ).eq
  simpa only [hconj] using hM.mul_mul_conjTranspose_same (rwfSurviveMat lamOk θ)

private lemma dotProduct_mulVec_toEuclideanLin {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (t : Vec n) :
    (A.toEuclideanLin t) ⬝ᵥ B *ᵥ (A.toEuclideanLin t) = t ⬝ᵥ (A * B * A) *ᵥ t := by
  have hAt : (A.toEuclideanLin t).ofLp = A.mulVec t.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A t
  have hAT : Aᵀ = A := by simpa using hA.eq
  change (A.toEuclideanLin t).ofLp ⬝ᵥ B *ᵥ (A.toEuclideanLin t).ofLp =
    t.ofLp ⬝ᵥ (A * B * A) *ᵥ t.ofLp
  rw [hAt]; nth_rw 1 [← hAT]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma submatrix_diagonal_of_injective {m n : ℕ} (d : Fin n → ℝ)
    {e : Fin m → Fin n} (he : Function.Injective e) :
    (Matrix.diagonal d).submatrix e e = Matrix.diagonal (d ∘ e) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, he.ne hij]

/-! ### 1. Compressed Anomalous Distribution and Corner Cases -/

section Lemma2

/-- Covariance matrix $\Sigma_\theta^{\mathrm{ko}} = S_\theta \Sigma^{\mathrm{ko}} S_\theta +
\theta S_\theta$ of a compressed zero-mean Gaussian anomalous signal. -/
noncomputable def anomalousOutCov {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  rwfSurviveMat lamOk θ * covKo * rwfSurviveMat lamOk θ + θ • rwfSurviveMat lamOk θ

/-- Definitional unfolding of `anomalousOutCov`. -/
theorem anomalousOutCov_def {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    anomalousOutCov lamOk covKo θ =
      rwfSurviveMat lamOk θ * covKo * rwfSurviveMat lamOk θ + θ • rwfSurviveMat lamOk θ := rfl

/-- `anomalousOutCov lamOk covKo θ` is positive semidefinite for `0 ≤ θ` and `covKo.PosSemidef`. -/
theorem anomalousOutCov_posSemidef {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hcovKo : covKo.PosSemidef) :
    (anomalousOutCov lamOk covKo θ).PosSemidef := by
  rw [anomalousOutCov_def]
  refine (posSemidef_survive_conj lamOk θ hcovKo).add ?_
  rw [rwfSurviveMat_def]
  exact (Matrix.PosSemidef.diagonal (rwfSurvive_nonneg_of_theta_nonneg lamOk hθ)).smul hθ

/-- `anomalousOutCov lamOk covKo θ` is positive definite when `0 < θ`, `∀ j, θ < lamOk j`, and
`covKo.PosSemidef`. -/
theorem anomalousOutCov_posDef {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, θ < lamOk j) (hcovKo : covKo.PosSemidef) :
    (anomalousOutCov lamOk covKo θ).PosDef := by
  rw [anomalousOutCov_def]
  refine Matrix.PosDef.posSemidef_add (posSemidef_survive_conj lamOk θ hcovKo) ?_
  rw [rwfSurviveMat_def]
  exact (Matrix.PosDef.diagonal (fun j ↦ rwfSurvive_pos_of_lt hθ.le (hlam j))).smul hθ

/-- Marginal law of an anomalous zero-mean Gaussian source $\mathcal{N}(0, \Sigma^{\mathrm{ko}})$
encoded by `rdcEncoderKernel lamOk θ`. -/
theorem lemma2_anomalous_dist {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lamOk j) (hcovKo : covKo.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian 0 covKo ⊗ₘ rdcEncoderKernel lamOk θ).snd =
      ProbabilityTheory.multivariateGaussian 0 (anomalousOutCov lamOk covKo θ) := by
  set μ := ProbabilityTheory.multivariateGaussian 0 covKo
  set κ := rdcEncoderKernel lamOk θ
  set S := rwfSurviveMat lamOk θ
  apply Measure.ext_of_charFun; ext t
  have hint_exp : Integrable (fun p : Pair n ↦ Complex.exp (⟪p.2, t⟫ * Complex.I)) (μ ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hchar_snd : charFun ((μ ⊗ₘ κ).snd) t = ∫ x, charFun (κ x) t ∂μ := by
    rw [Measure.snd, charFun_apply, integral_map measurable_snd.aemeasurable (by fun_prop),
      Measure.integral_compProd hint_exp]; rfl
  have hinner_symm : ∀ x : Vec n, ⟪t, S.toEuclideanLin x⟫ = ⟪x, S.toEuclideanLin t⟫ := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, S, rwfSurviveMat_def,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hchar_kx : ∀ x : Vec n, charFun (κ x) t =
      Complex.exp (⟪x, S.toEuclideanLin t⟫ * Complex.I) *
        Complex.exp (-((t ⬝ᵥ (rdcChannelCov lamOk θ) *ᵥ t : ℝ) : ℂ) / 2) := fun x ↦ by
    rw [rdc_encoder_kernel_apply,
      charFun_multivariateGaussian (rdcChannelCov_posSemidef hθ hlam),
      hinner_symm, sub_eq_add_neg, Complex.exp_add, neg_div]
  rw [hchar_snd]; simp_rw [hchar_kx]; rw [integral_mul_const]
  change charFun μ (S.toEuclideanLin t) * _ = _
  rw [charFun_multivariateGaussian hcovKo,
    charFun_multivariateGaussian (anomalousOutCov_posSemidef hθ hcovKo)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  have hquad : (S.toEuclideanLin t) ⬝ᵥ covKo *ᵥ (S.toEuclideanLin t) +
      t ⬝ᵥ (rdcChannelCov lamOk θ) *ᵥ t = t ⬝ᵥ (anomalousOutCov lamOk covKo θ) *ᵥ t := by
    rw [dotProduct_mulVec_toEuclideanLin S covKo (isHermitian_rwfSurviveMat lamOk θ) t,
      rdcChannelCov_eq_smul_survive hθ hlam, anomalousOutCov_def, Matrix.add_mulVec, dotProduct_add]
  have hquadC : (((S.toEuclideanLin t) ⬝ᵥ covKo *ᵥ (S.toEuclideanLin t) : ℝ) : ℂ) +
      ((t ⬝ᵥ (rdcChannelCov lamOk θ) *ᵥ t : ℝ) : ℂ) =
      ((t ⬝ᵥ (anomalousOutCov lamOk covKo θ) *ᵥ t : ℝ) : ℂ) := by exact_mod_cast hquad
  linear_combination -hquadC / 2

private lemma continuous_multivariateGaussianPDFReal_comp {X : Type*} [TopologicalSpace X]
    {n : ℕ} {m a : X → Vec n} (hm : Continuous m) (ha : Continuous a)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal (m x) S (a x) := by
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hlin : Continuous (S⁻¹.toEuclideanLin : Vec n → Vec n) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  exact continuous_const.mul (Real.continuous_exp.comp
    (((ha.sub hm).inner (hlin.comp (ha.sub hm))).neg.div_const 2))

private lemma measurable_prod_multivariateGaussianPDF {n : ℕ} (S C : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun p : Vec n × Vec n ↦
      TauCeti.Probability.multivariateGaussianPDF (S.toEuclideanLin p.2) C p.1 := by
  have hcont := continuous_multivariateGaussianPDFReal_comp
    (S.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd) continuous_fst C
  simp only [TauCeti.Probability.multivariateGaussianPDF_def]
  exact hcont.measurable.ennreal_ofReal

private lemma integrable_multivariateGaussianPDFReal {n : ℕ} (m : Vec n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  refine (Measure.integrable_toReal_rnDeriv (μ := ProbabilityTheory.multivariateGaussian m S)
    (ν := volume)).congr ?_
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]

private lemma isOpenPosMeasure_volume_euclideanSpace (n : ℕ) :
    Measure.IsOpenPosMeasure (volume : Measure (Vec n)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).isOpenPosMeasure_map fun x ↦ ⟨x.ofLp, rfl⟩

/-- Marginal density integral formula for an anomalous zero-mean Gaussian source encoded by
`rdcEncoderKernel lamOk θ` in the strictly positive low-distortion regime. -/
theorem lemma2_anomalous_pdf_integral {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, θ < lamOk j) (hcovKo : covKo.PosDef)
    (α : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (anomalousOutCov lamOk covKo θ) α =
      ∫ β : EuclideanSpace ℝ (Fin n),
        TauCeti.Probability.multivariateGaussianPDFReal
            ((rwfSurviveMat lamOk θ).toEuclideanLin β) (rdcChannelCov lamOk θ) α *
          TauCeti.Probability.multivariateGaussianPDFReal 0 covKo β ∂volume := by
  set S := rwfSurviveMat lamOk θ
  set C := rdcChannelCov lamOk θ
  set K := anomalousOutCov lamOk covKo θ
  have hlam0 : ∀ j, 0 ≤ lamOk j := fun j ↦ (hθ.trans (hlam j)).le
  have hC_pd := rdcChannelCov_posDef hθ hlam
  have hK_pd := anomalousOutCov_posDef hθ hlam hcovKo.posSemidef
  let f : Vec n → Vec n → ℝ := fun x β ↦
    TauCeti.Probability.multivariateGaussianPDFReal (S.toEuclideanLin β) C x *
      TauCeti.Probability.multivariateGaussianPDFReal 0 covKo β
  have hf_nonneg : ∀ x β, 0 ≤ f x β := fun _ _ ↦
    mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  let M : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  have hM_nonneg : 0 ≤ M := by have hdet := hC_pd.det_pos; positivity
  have hbound : ∀ x β, ‖f x β‖ ≤ M * TauCeti.Probability.multivariateGaussianPDFReal 0 covKo β :=
    fun x β ↦ by
      rw [Real.norm_of_nonneg (hf_nonneg x β)]
      refine mul_le_mul_of_nonneg_right ?_
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
      set z := x - S.toEuclideanLin β
      have hz := hC_pd.inv.posSemidef.dotProduct_mulVec_nonneg z.ofLp
      have hlin : (C⁻¹.toEuclideanLin z).ofLp = C⁻¹.mulVec z.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) C⁻¹ z
      have hquad : 0 ≤ ⟪z, C⁻¹.toEuclideanLin z⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hlin]
        rw [dotProduct] at hz; simp only [star_trivial] at hz; simpa only [mul_comm] using hz
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hM_nonneg
  have hbound_int := (integrable_multivariateGaussianPDFReal 0 hcovKo).const_mul M
  have hf_meas : ∀ x, AEStronglyMeasurable (f x) volume := fun x ↦
    ((continuous_multivariateGaussianPDFReal_comp
      S.toEuclideanLin.toContinuousLinearMap.continuous continuous_const C).mul
      (continuous_multivariateGaussianPDFReal_comp continuous_const continuous_id
        covKo)).measurable.aestronglyMeasurable
  have hf_int : ∀ x, Integrable (f x) volume :=
    fun x ↦ hbound_int.mono' (hf_meas x) (ae_of_all _ fun β ↦ hbound x β)
  let g : Vec n → ℝ := fun x ↦ ∫ β, f x β ∂volume
  have hg_cont : Continuous g := continuous_of_dominated hf_meas
    (fun x ↦ ae_of_all _ fun β ↦ hbound x β) hbound_int (ae_of_all _ fun β ↦
      (continuous_multivariateGaussianPDFReal_comp continuous_const continuous_id C).mul
        continuous_const)
  have hmeas_un : Measurable (Function.uncurry fun β x : Vec n ↦
      TauCeti.Probability.multivariateGaussianPDF (S.toEuclideanLin β) C x) := by
    change Measurable ((fun p : Vec n × Vec n ↦
      TauCeti.Probability.multivariateGaussianPDF (S.toEuclideanLin p.2) C p.1) ∘ Prod.swap)
    exact (measurable_prod_multivariateGaussianPDF S C).comp measurable_swap
  have hmeas_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 K) := by
    ext s hs
    have hK_meas : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 K)) s =
        ((ProbabilityTheory.multivariateGaussian 0 covKo ⊗ₘ
          rdcEncoderKernel lamOk θ).snd) s := by
      rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hK_pd,
        lemma2_anomalous_dist hθ.le hlam0 hcovKo.posSemidef]
    rw [withDensity_apply _ hs, hK_meas, Measure.snd_apply hs,
      Measure.compProd_apply (measurable_snd hs)]
    have hstep1 : ∫⁻ β, rdcEncoderKernel lamOk θ β (Prod.mk β ⁻¹' (Prod.snd ⁻¹' s))
          ∂(ProbabilityTheory.multivariateGaussian 0 covKo) =
        ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF 0 covKo β *
          ∫⁻ x in s, TauCeti.Probability.multivariateGaussianPDF
            (S.toEuclideanLin β) C x ∂volume ∂volume := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hcovKo,
        lintegral_withDensity_eq_lintegral_mul _
          (TauCeti.Probability.measurable_multivariateGaussianPDF 0 covKo)]
      · refine lintegral_congr fun β ↦ ?_
        change TauCeti.Probability.multivariateGaussianPDF 0 covKo β *
            rdcEncoderKernel lamOk θ β s = _
        rw [rdc_encoder_kernel_eq_withDensity hθ hlam β, withDensity_apply _ hs]
      · have hpre : ∀ β : Vec n, Prod.mk β ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ ↦ rfl
        simp_rw [hpre]
        exact (rdcEncoderKernel lamOk θ).measurable_coe hs
    have hstep2 : ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF 0 covKo β *
          ∫⁻ x in s, TauCeti.Probability.multivariateGaussianPDF
            (S.toEuclideanLin β) C x ∂volume ∂volume =
        ∫⁻ x in s, ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF
            (S.toEuclideanLin β) C x *
          TauCeti.Probability.multivariateGaussianPDF 0 covKo β ∂volume ∂volume := by
      have hmul_in : ∀ β, TauCeti.Probability.multivariateGaussianPDF 0 covKo β *
            ∫⁻ x in s, TauCeti.Probability.multivariateGaussianPDF
              (S.toEuclideanLin β) C x ∂volume =
          ∫⁻ x in s, TauCeti.Probability.multivariateGaussianPDF (S.toEuclideanLin β) C x *
            TauCeti.Probability.multivariateGaussianPDF 0 covKo β ∂volume := fun β ↦ by
        rw [mul_comm, lintegral_mul_const _
          (TauCeti.Probability.measurable_multivariateGaussianPDF (S.toEuclideanLin β) C)]
      simp_rw [hmul_in]
      rw [lintegral_lintegral_swap]
      exact (hmeas_un.mul
        ((TauCeti.Probability.measurable_multivariateGaussianPDF 0 covKo).comp
          measurable_fst)).aemeasurable
    have hg_eq : ∀ x, ENNReal.ofReal (g x) =
        ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF (S.toEuclideanLin β) C x *
          TauCeti.Probability.multivariateGaussianPDF 0 covKo β ∂volume := fun x ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hf_int x) (ae_of_all _ (hf_nonneg x))]
      refine lintegral_congr fun β ↦ ?_
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDF_def,
        ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    exact (setLIntegral_congr_fun hs fun x _ ↦ hg_eq x).trans (hstep1.trans hstep2).symm
  have hae : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDF 0 K := by
    have h1 := Measure.rnDeriv_withDensity (volume : Measure (Vec n))
      hg_cont.measurable.ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity (volume : Measure (Vec n))
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 K)
    rw [hmeas_eq] at h1; exact h1.symm.trans h2
  have hae_real : g =ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal 0 K := by
    filter_upwards [hae] with x hx
    have h := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (integral_nonneg (hf_nonneg x)),
      TauCeti.Probability.toReal_multivariateGaussianPDF] at h
  have _ := isOpenPosMeasure_volume_euclideanSpace n
  exact (congrFun ((Continuous.ae_eq_iff_eq volume hg_cont
    (continuous_multivariateGaussianPDFReal_comp continuous_const continuous_id K)).mp
      hae_real) α).symm

/-- Zero-distortion corner case: when $\theta = 0$ and all normal eigenvalues are strictly
positive, the output anomalous covariance equals $\Sigma^{\mathrm{ko}}$. -/
theorem lemma2_corner_zero_distortion {n : ℕ} {lamOk : Fin n → ℝ}
    (covKo : Matrix (Fin n) (Fin n) ℝ) (hlam : ∀ j, 0 < lamOk j) :
    anomalousOutCov lamOk covKo 0 = covKo := by
  have hS : rwfSurviveMat lamOk 0 = 1 := by
    rw [rwfSurviveMat_def]; ext i j; by_cases hij : i = j
    · subst hij; simp [rwfSurvive_apply, rwfTau_apply, not_le.mpr (hlam i)]
    · simp [hij]
  rw [anomalousOutCov_def, hS, Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero]

/-- No-anomaly corner case: when $\Sigma^{\mathrm{ko}} = \mathrm{diag}(\lambda^{\mathrm{ok}})$,
the output anomalous covariance equals $\mathrm{diag}(\lambda^{\mathrm{ok}}) S_\theta$. -/
theorem lemma2_corner_no_anomaly {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lamOk j) :
    anomalousOutCov lamOk (Matrix.diagonal lamOk) θ =
      Matrix.diagonal lamOk * rwfSurviveMat lamOk θ := by
  rw [anomalousOutCov_def, ← rdcChannelCov_eq_smul_survive hθ hlam, rdcChannelCov_def,
    rwfSurviveMat_def, rwfTauMat_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, rwfSurvive_apply]; ring
  · simp [hij]

end Lemma2

/-! ### 2. Cross-Entropy Functional and Gaussian Evaluation -/

section Lemma3

/-- Differential cross-entropy in bits between two densities on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def crossEntropyPDFBits {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  -∫ α, f₁ α * Real.logb 2 (f₂ α) ∂volume

/-- Definitional unfolding of `crossEntropyPDFBits`. -/
theorem crossEntropyPDFBits_def {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    crossEntropyPDFBits f₁ f₂ = -∫ α, f₁ α * Real.logb 2 (f₂ α) ∂volume := rfl

/-- Differential cross-entropy in bits from measure `P` to `Q` relative to Lebesgue measure. -/
noncomputable def crossEntropyMeasBits {n : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  -∫ α, Real.logb 2 ((Q.rnDeriv volume α).toReal) ∂P

/-- Definitional unfolding of `crossEntropyMeasBits`. -/
theorem crossEntropyMeasBits_def {n : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin n))) :
    crossEntropyMeasBits P Q = -∫ α, Real.logb 2 ((Q.rnDeriv volume α).toReal) ∂P := rfl

private lemma neg_logb_multivariateGaussianPDFReal {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (α : Vec n) :
    -Real.logb 2 (TauCeti.Probability.multivariateGaussianPDFReal 0 S α) =
      (1 / (2 * Real.log 2)) *
        (Real.log ((2 * Real.pi) ^ n * S.det) + ⟪α, S⁻¹.toEuclideanLin α⟫) := by
  have hdet := hS.det_pos; have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Real.logb]; dsimp only
  rw [Fintype.card_fin, sub_zero, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow hpi, Real.log_rpow hdet, Real.log_exp,
    Real.log_mul (pow_ne_zero n hpi.ne') hdet.ne', Real.log_pow]
  field_simp [log_two_pos.ne']; ring

private lemma integrable_mul_logb_multivariateGaussianPDFReal {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Integrable (fun α : Vec n ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S₁ α *
      Real.logb 2 (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ α)) volume := by
  have hquad : Integrable (fun α : Vec n ↦ ⟪α, S₂⁻¹.toEuclideanLin α⟫)
      (ProbabilityTheory.multivariateGaussian 0 S₁) := by
    simpa only [sub_zero] using InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      IsGaussian.memLp_two_id S₂⁻¹ 0
  have hlog : Integrable
      (fun α : Vec n ↦ Real.logb 2 (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ α))
      (ProbabilityTheory.multivariateGaussian 0 S₁) := by
    have hneg : Integrable (fun α : Vec n ↦ (1 / (2 * Real.log 2)) *
        (Real.log ((2 * Real.pi) ^ n * S₂.det) + ⟪α, S₂⁻¹.toEuclideanLin α⟫))
        (ProbabilityTheory.multivariateGaussian 0 S₁) :=
      ((integrable_const (Real.log ((2 * Real.pi) ^ n * S₂.det))).add hquad).const_mul _
    have hneg' : Integrable (fun α : Vec n ↦
        -Real.logb 2 (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ α))
        (ProbabilityTheory.multivariateGaussian 0 S₁) :=
      hneg.congr (ae_of_all _ fun α ↦ (neg_logb_multivariateGaussianPDFReal hS₂ α).symm)
    simpa using hneg'.neg
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁, integrable_withDensity_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₁)
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 _))] at hlog
  refine hlog.congr (ae_of_all _ fun α ↦ ?_)
  dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm]

/-- Closed-form evaluation of `crossEntropyMeasBits` for centered nondegenerate Gaussians. -/
theorem lemma3_gaussian_crossEntropy_meas {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 S₁)
        (ProbabilityTheory.multivariateGaussian 0 S₂) =
      (1 / (2 * Real.log 2)) * (Real.log ((2 * Real.pi) ^ n * S₂.det) + (S₂⁻¹ * S₁).trace) := by
  set P₁ := ProbabilityTheory.multivariateGaussian (0 : Vec n) S₁
  set P₂ := ProbabilityTheory.multivariateGaussian (0 : Vec n) S₂
  have hac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hS₁
  have hae : (fun α ↦ -Real.logb 2 ((P₂.rnDeriv volume α).toReal)) =ᵐ[P₁]
      fun α ↦ (1 / (2 * Real.log 2)) *
        (Real.log ((2 * Real.pi) ^ n * S₂.det) + ⟪α, S₂⁻¹.toEuclideanLin α⟫) := by
    filter_upwards [hac.ae_le (TauCeti.Probability.rnDeriv_multivariateGaussian hS₂ 0)] with α hα
    rw [hα, TauCeti.Probability.toReal_multivariateGaussianPDF,
      neg_logb_multivariateGaussianPDFReal hS₂ α]
  have hquad_int : Integrable (fun α : Vec n ↦ ⟪α, S₂⁻¹.toEuclideanLin α⟫) P₁ := by
    simpa only [sub_zero] using InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := P₁) IsGaussian.memLp_two_id S₂⁻¹ 0
  have hquad_val : ∫ α : Vec n, ⟪α, S₂⁻¹.toEuclideanLin α⟫ ∂P₁ = (S₂⁻¹ * S₁).trace := by
    simpa [P₁, sub_zero, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef] using
      InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
        (P := P₁) IsGaussian.memLp_two_id hS₂.inv.isHermitian 0
  rw [crossEntropyMeasBits_def, ← integral_neg, integral_congr_ae hae, integral_const_mul,
    integral_add (integrable_const _) hquad_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hquad_val]

/-- Equivalence between `crossEntropyMeasBits` and `crossEntropyPDFBits` for centered
nondegenerate multivariate Gaussians. -/
theorem crossEntropyMeasBits_multivariateGaussian_eq_pdf {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 S₁)
        (ProbabilityTheory.multivariateGaussian 0 S₂) =
      crossEntropyPDFBits (TauCeti.Probability.multivariateGaussianPDFReal 0 S₁)
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂) := by
  set P₁ := ProbabilityTheory.multivariateGaussian (0 : Vec n) S₁
  set P₂ := ProbabilityTheory.multivariateGaussian (0 : Vec n) S₂
  have hac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hS₁
  have hae : (fun α ↦ -Real.logb 2 ((P₂.rnDeriv volume α).toReal)) =ᵐ[P₁]
      fun α ↦ -Real.logb 2 (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ α) := by
    filter_upwards [hac.ae_le (TauCeti.Probability.rnDeriv_multivariateGaussian hS₂ 0)] with α hα
    rw [hα, TauCeti.Probability.toReal_multivariateGaussianPDF]
  rw [crossEntropyMeasBits_def, ← integral_neg, integral_congr_ae hae]
  dsimp only [P₁]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₁)
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S₁)),
    crossEntropyPDFBits_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul]; ring

/-- Closed-form evaluation of `crossEntropyPDFBits` for centered nondegenerate Gaussians. -/
theorem lemma3_gaussian_crossEntropy_pdf {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    crossEntropyPDFBits (TauCeti.Probability.multivariateGaussianPDFReal 0 S₁)
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂) =
      (1 / (2 * Real.log 2)) * (Real.log ((2 * Real.pi) ^ n * S₂.det) + (S₂⁻¹ * S₁).trace) :=
  (crossEntropyMeasBits_multivariateGaussian_eq_pdf hS₁ hS₂).symm.trans
    (lemma3_gaussian_crossEntropy_meas hS₁ hS₂)

/-- Self-cross-entropy in bits equals differential entropy divided by $\ln 2$ for every
nondegenerate centered multivariate Gaussian. -/
theorem crossEntropyMeasBits_self_eq_diffEntropy {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 S)
        (ProbabilityTheory.multivariateGaussian 0 S) =
      (InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian 0 S)).toReal / Real.log 2 := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [lemma3_gaussian_crossEntropy_meas hS hS, hinv, Matrix.trace_one, Fintype.card_fin,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian 0 hS, EReal.toReal_coe,
    Fintype.card_fin, Real.log_mul (pow_ne_zero n (by positivity)) hS.det_pos.ne',
    Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

end Lemma3

/-! ### 3. Active Subspace Dimension and Active Covariance Submatrices -/

section ActiveSubspace

/-- Number of active signal coordinates $n_\theta = \#\{j : \theta < \lambda_j^{\mathrm{ok}}\}$. -/
noncomputable def activeDim {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) : ℕ :=
  (Finset.univ.filter fun j ↦ θ < lamOk j).card

/-- Definitional unfolding of `activeDim`. -/
theorem activeDim_def {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    activeDim lamOk θ = (Finset.univ.filter fun j ↦ θ < lamOk j).card := rfl

/-- Order-preserving embedding of active coordinates into `Fin n`. -/
noncomputable def activeEmb {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    Fin (activeDim lamOk θ) ↪ Fin n :=
  ((Finset.univ.filter fun j ↦ θ < lamOk j).orderEmbOfFin rfl).toEmbedding

/-- Definitional unfolding of `activeEmb`. -/
theorem activeEmb_def {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    activeEmb lamOk θ =
      ((Finset.univ.filter fun j ↦ θ < lamOk j).orderEmbOfFin rfl).toEmbedding := rfl

/-- The active subspace dimension never exceeds `n`. -/
theorem activeDim_le {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) : activeDim lamOk θ ≤ n := by
  rw [activeDim_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- `activeEmb lamOk θ` is strictly monotone. -/
theorem activeEmb_strictMono {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    StrictMono (activeEmb lamOk θ) :=
  ((Finset.univ.filter fun j ↦ θ < lamOk j).orderEmbOfFin rfl).strictMono

/-- Every coordinate selected by `activeEmb lamOk θ` satisfies
$\theta < \lambda_j^{\mathrm{ok}}$. -/
theorem lt_lamOk_activeEmb {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) (i : Fin (activeDim lamOk θ)) :
    θ < lamOk (activeEmb lamOk θ i) :=
  (Finset.mem_filter.mp
    (Finset.orderEmbOfFin_mem (Finset.univ.filter fun j ↦ θ < lamOk j) rfl i)).2

/-- When $\lambda^{\mathrm{ok}}$ is antitone, `activeEmb` selects the prefix `0, ..., n_θ - 1`. -/
theorem activeEmb_eq_castLE {n : ℕ} {lamOk : Fin n → ℝ} (hanti : Antitone lamOk)
    (θ : ℝ) (i : Fin (activeDim lamOk θ)) : (activeEmb lamOk θ i : ℕ) = i.1 := by
  let s := Finset.univ.filter fun j : Fin n ↦ θ < lamOk j
  let f : Fin (activeDim lamOk θ) → Fin n := Fin.castLE (activeDim_le lamOk θ)
  have hfs : ∀ x, f x ∈ s := fun x ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; by_contra hle
    have hsub : s ⊆ Finset.Iio (f x) := fun y hy ↦ Finset.mem_Iio.mpr (lt_of_not_ge fun hge ↦
      not_lt.mpr ((hanti hge).trans (not_lt.mp hle)) (Finset.mem_filter.mp hy).2)
    have hcard : activeDim lamOk θ ≤ x.1 :=
      (Finset.card_le_card hsub).trans_eq (Fin.card_Iio (f x))
    exact (not_le.mpr x.isLt) hcard
  have hfun := Finset.orderEmbOfFin_unique (s := s) (k := activeDim lamOk θ) rfl hfs
    (fun _ _ h ↦ h)
  rw [activeEmb_def]; exact (congrArg Fin.val (congrFun hfun i)).symm

/-- When $\theta < \lambda_j^{\mathrm{ok}}$ for all $j$, `activeDim lamOk θ = n`. -/
theorem activeDim_eq_n_of_lt {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hlt : ∀ j, θ < lamOk j) : activeDim lamOk θ = n := by
  rw [activeDim_def, Finset.filter_true_of_mem fun j _ ↦ hlt j, Finset.card_fin]

/-- Principal submatrix extracted on the active coordinates. -/
noncomputable def activeSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lamOk : Fin n → ℝ) (θ : ℝ) :
    Matrix (Fin (activeDim lamOk θ)) (Fin (activeDim lamOk θ)) ℝ :=
  A.submatrix (activeEmb lamOk θ) (activeEmb lamOk θ)

/-- Definitional unfolding of `activeSubmatrix`. -/
theorem activeSubmatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lamOk : Fin n → ℝ)
    (θ : ℝ) : activeSubmatrix A lamOk θ = A.submatrix (activeEmb lamOk θ) (activeEmb lamOk θ) :=
  rfl

/-- Entrywise evaluation of `activeSubmatrix`. -/
@[simp, grind =]
theorem activeSubmatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lamOk : Fin n → ℝ) (θ : ℝ) (i j : Fin (activeDim lamOk θ)) :
    activeSubmatrix A lamOk θ i j = A (activeEmb lamOk θ i) (activeEmb lamOk θ j) := rfl

/-- Active-subspace covariance $\hat{\Sigma}_\theta^{\mathrm{ok}}$ of the compressed normal
signal. -/
noncomputable def covOkHat {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    Matrix (Fin (activeDim lamOk θ)) (Fin (activeDim lamOk θ)) ℝ :=
  activeSubmatrix (Matrix.diagonal lamOk * rwfSurviveMat lamOk θ) lamOk θ

/-- Definitional unfolding of `covOkHat`. -/
theorem covOkHat_def {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    covOkHat lamOk θ =
      activeSubmatrix (Matrix.diagonal lamOk * rwfSurviveMat lamOk θ) lamOk θ := rfl

/-- Active-subspace covariance $\hat{\Sigma}_\theta^{\mathrm{ko}}$ of the compressed anomalous
signal. -/
noncomputable def covKoHat {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    Matrix (Fin (activeDim lamOk θ)) (Fin (activeDim lamOk θ)) ℝ :=
  activeSubmatrix (anomalousOutCov lamOk covKo θ) lamOk θ

/-- Definitional unfolding of `covKoHat`. -/
theorem covKoHat_def {n : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) :
    covKoHat lamOk covKo θ = activeSubmatrix (anomalousOutCov lamOk covKo θ) lamOk θ := rfl

/-- Active-subspace ratio matrix
$\tilde{\Sigma}_\theta =
(\hat{\Sigma}_\theta^{\mathrm{ok}})^{-1}\hat{\Sigma}_\theta^{\mathrm{ko}}$. -/
noncomputable def covRatioMat {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    Matrix (Fin (activeDim lamOk θ)) (Fin (activeDim lamOk θ)) ℝ :=
  (covOkHat lamOk θ)⁻¹ * covKoHat lamOk covKo θ

/-- Definitional unfolding of `covRatioMat`. -/
theorem covRatioMat_def {n : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) :
    covRatioMat lamOk covKo θ = (covOkHat lamOk θ)⁻¹ * covKoHat lamOk covKo θ := rfl

private lemma rwfTau_of_lt {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ} {j : Fin n}
    (h : θ < lamOk j) : rwfTau lamOk θ j = θ / lamOk j := by
  rw [rwfTau_apply]; split_ifs with hle
  · exact absurd hle (not_le.mpr h)
  · rfl

private lemma covOkHat_eq_diagonal {n : ℕ} (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    covOkHat lamOk θ =
      Matrix.diagonal (fun i : Fin (activeDim lamOk θ) ↦ lamOk (activeEmb lamOk θ i) - θ) := by
  rw [covOkHat_def, activeSubmatrix_def, rwfSurviveMat_def, Matrix.diagonal_mul_diagonal,
    submatrix_diagonal_of_injective _ (activeEmb lamOk θ).injective]
  congr 1; funext i
  have hlt := lt_lamOk_activeEmb lamOk θ i
  rw [Function.comp_apply, rwfSurvive_apply, rwfTau_of_lt hlt]
  field_simp [(hθ.trans_lt hlt).ne']

/-- `covOkHat lamOk θ` is positive definite whenever `0 ≤ θ`. -/
theorem covOkHat_posDef {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) :
    (covOkHat lamOk θ).PosDef := by
  rw [covOkHat_eq_diagonal lamOk hθ]
  exact Matrix.PosDef.diagonal fun i ↦ sub_pos.mpr (lt_lamOk_activeEmb lamOk θ i)

/-- `covKoHat lamOk covKo θ` is positive definite whenever `0 < θ` and `covKo.PosSemidef`. -/
theorem covKoHat_posDef {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    (covKoHat lamOk covKo θ).PosDef := by
  have h1 := (posSemidef_survive_conj lamOk θ hcovKo).submatrix (activeEmb lamOk θ)
  have h2 : (activeSubmatrix (θ • rwfSurviveMat lamOk θ) lamOk θ).PosDef := by
    have hdiag : activeSubmatrix (θ • rwfSurviveMat lamOk θ) lamOk θ =
        Matrix.diagonal (fun i ↦ θ * rwfSurvive lamOk θ (activeEmb lamOk θ i)) := by
      rw [activeSubmatrix_def, rwfSurviveMat_def, ← Matrix.diagonal_smul,
        submatrix_diagonal_of_injective _ (activeEmb lamOk θ).injective]; rfl
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦
      mul_pos hθ (rwfSurvive_pos_of_lt hθ.le (lt_lamOk_activeEmb lamOk θ i))
  have hsplit : covKoHat lamOk covKo θ =
      activeSubmatrix (θ • rwfSurviveMat lamOk θ) lamOk θ +
        activeSubmatrix (rwfSurviveMat lamOk θ * covKo * rwfSurviveMat lamOk θ) lamOk θ := by
    ext i j; simp [covKoHat_def, anomalousOutCov_def, add_comm]
  rw [hsplit]; exact h2.add_posSemidef h1

/-- Active-submatrix representation of $\tilde{\Sigma}_\theta$ as the active principal submatrix
of $(\mathrm{diag}(\lambda^{\mathrm{ok}}))^{-1}\Sigma^{\mathrm{ko}} S_\theta + T_\theta$. -/
theorem covRatioMat_eq_activeSubmatrix {n : ℕ} {lamOk : Fin n → ℝ}
    (covKo : Matrix (Fin n) (Fin n) ℝ) {θ : ℝ} (hlam : ∀ j, 0 < lamOk j) :
    covRatioMat lamOk covKo θ =
      activeSubmatrix ((Matrix.diagonal lamOk)⁻¹ * covKo * rwfSurviveMat lamOk θ +
        rwfTauMat lamOk θ) lamOk θ := by
  let e := activeEmb lamOk θ
  let d : Fin (activeDim lamOk θ) → ℝ := fun i ↦ lamOk (e i) * rwfSurvive lamOk θ (e i)
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ by
    have hlt := lt_lamOk_activeEmb lamOk θ i
    dsimp only [d]; rw [rwfSurvive_apply, rwfTau_of_lt hlt]
    have hval : lamOk (e i) * (1 - θ / lamOk (e i)) = lamOk (e i) - θ := by
      field_simp [(hlam (e i)).ne']
    rw [hval]; exact sub_ne_zero.mpr hlt.ne'
  have hcovOk_inv : (covOkHat lamOk θ)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    rw [show covOkHat lamOk θ = Matrix.diagonal d from by
      rw [covOkHat_def, activeSubmatrix_def, rwfSurviveMat_def, Matrix.diagonal_mul_diagonal,
        submatrix_diagonal_of_injective _ e.injective]; rfl]
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, hd_ne, Matrix.one_apply]
  have hdiag_inv : (Matrix.diagonal lamOk)⁻¹ = Matrix.diagonal (fun j ↦ (lamOk j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, (hlam _).ne', Matrix.one_apply]
  rw [covRatioMat_def, hcovOk_inv]; ext i j
  have hsurv_i : rwfSurvive lamOk θ (e i) ≠ 0 := fun hs ↦
    hd_ne i (by dsimp only [d]; rw [hs, mul_zero])
  have hlam_i : lamOk (e i) ≠ 0 := (hlam (e i)).ne'
  have htau_i : θ = lamOk (e i) * rwfTau lamOk θ (e i) := by
    rw [rwfTau_of_lt (lt_lamOk_activeEmb lamOk θ i)]
    dsimp only [e]; field_simp [(hlam (activeEmb lamOk θ i)).ne']
  rw [Matrix.diagonal_mul, covKoHat_def, activeSubmatrix_apply, activeSubmatrix_apply,
    anomalousOutCov_def, hdiag_inv, rwfSurviveMat_def, rwfTauMat_def,
    Matrix.add_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : e i = e j
  · have heq : i = j := e.injective hij
    subst heq
    simp only [d, ↓reduceIte]
    change (lamOk (e i) * rwfSurvive lamOk θ (e i))⁻¹ *
        (rwfSurvive lamOk θ (e i) * covKo (e i) (e i) * rwfSurvive lamOk θ (e i) +
          θ * rwfSurvive lamOk θ (e i)) =
      (lamOk (e i))⁻¹ * covKo (e i) (e i) * rwfSurvive lamOk θ (e i) + rwfTau lamOk θ (e i)
    have hmul_tau : θ * rwfSurvive lamOk θ (e i) =
        lamOk (e i) * rwfTau lamOk θ (e i) * rwfSurvive lamOk θ (e i) := by
      rw [← htau_i]
    rw [hmul_tau]; field_simp [hlam_i, hsurv_i]
  · simp only [d, show activeEmb lamOk θ = e from rfl, hij, ↓reduceIte, mul_zero, add_zero]
    field_simp [hlam_i, hsurv_i]

end ActiveSubspace

/-! ### 4. Anomaly-Agnostic $\zeta$ and Anomaly-Aware $\kappa$ -/

section DistinguishabilityMeasures

/-- Anomaly-agnostic distinguishability $\zeta$ on the active subspace,
$L(\hat{x}^{\mathrm{ko}};\hat{x}^{\mathrm{ok}}) - L(\hat{x}^{\mathrm{ok}};\hat{x}^{\mathrm{ok}})$.
-/
noncomputable def zetaAgnostic {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : ℝ :=
  crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
      (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) -
    crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))
      (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))

/-- Definitional unfolding of `zetaAgnostic`. -/
theorem zetaAgnostic_def {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    zetaAgnostic lamOk covKo θ =
      crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) -
        crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) := rfl

/-- Anomaly-aware distinguishability $\kappa$ on the active subspace, given by the Jeffreys
divergence in bits between the compressed anomalous and normal laws. -/
noncomputable def kappaAware {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : ℝ :=
  (InformationTheory.jeffreysDiv
      (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
      (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))).toReal / Real.log 2

/-- Definitional unfolding of `kappaAware`. -/
theorem kappaAware_def {n : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    kappaAware lamOk covKo θ =
      (InformationTheory.jeffreysDiv
          (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))).toReal /
        Real.log 2 := rfl

/-- Coding cost (negative log-likelihood in bits) $\ell_x(\alpha) = -\log_2 f_x(\alpha)$
associated with a probability density `f`. -/
noncomputable def codingCostPDFBits {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : EuclideanSpace ℝ (Fin k)) : ℝ :=
  -Real.logb 2 (f α)

/-- Definitional unfolding of `codingCostPDFBits`. -/
theorem codingCostPDFBits_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : EuclideanSpace ℝ (Fin k)) :
    codingCostPDFBits f α = -Real.logb 2 (f α) := rfl

/-- Neyman–Pearson log-likelihood ratio score in bits
$r(\alpha) = \log_2(f^{\mathrm{ko}}(\alpha) / f^{\mathrm{ok}}(\alpha))$. -/
noncomputable def abnormalityScorePDFBits {k : ℕ}
    (fOk fKo : EuclideanSpace ℝ (Fin k) → ℝ) (α : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.logb 2 (fKo α / fOk α)

/-- Definitional unfolding of `abnormalityScorePDFBits`. -/
theorem abnormalityScorePDFBits_def {k : ℕ}
    (fOk fKo : EuclideanSpace ℝ (Fin k) → ℝ) (α : EuclideanSpace ℝ (Fin k)) :
    abnormalityScorePDFBits fOk fKo α = Real.logb 2 (fKo α / fOk α) := rfl

/-- Integral representation of $\zeta$ on the active subspace. -/
theorem zetaAgnostic_eq_integral {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    zetaAgnostic lamOk covKo θ =
      ∫ α : EuclideanSpace ℝ (Fin (activeDim lamOk θ)),
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ) α -
          TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ) α) *
          Real.logb 2
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ) α) ∂volume := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  rw [zetaAgnostic_def, crossEntropyMeasBits_multivariateGaussian_eq_pdf hKo hOk,
    crossEntropyMeasBits_multivariateGaussian_eq_pdf hOk hOk, crossEntropyPDFBits_def,
    crossEntropyPDFBits_def, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg,
    ← integral_sub (integrable_mul_logb_multivariateGaussianPDFReal hOk hOk)
      (integrable_mul_logb_multivariateGaussianPDFReal hKo hOk)]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_); ring

/-- Closed-form trace formula for $\zeta$ in terms of $\tilde{\Sigma}_\theta$. -/
theorem zetaAgnostic_eq_trace {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    zetaAgnostic lamOk covKo θ =
      (1 / (2 * Real.log 2)) * (covRatioMat lamOk covKo θ - 1).trace := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  have hinv : (covOkHat lamOk θ)⁻¹ * covOkHat lamOk θ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hOk.det_pos.ne')
  rw [zetaAgnostic_def, lemma3_gaussian_crossEntropy_meas hKo hOk,
    lemma3_gaussian_crossEntropy_meas hOk hOk, hinv, covRatioMat_def, Matrix.trace_sub]
  ring

private lemma covKoHat_affine {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo₁ covKo₂ : Matrix (Fin n) (Fin n) ℝ) {θ a b : ℝ} (hab : a + b = 1) :
    covKoHat lamOk (a • covKo₁ + b • covKo₂) θ =
      a • covKoHat lamOk covKo₁ θ + b • covKoHat lamOk covKo₂ θ := by
  have hanom : anomalousOutCov lamOk (a • covKo₁ + b • covKo₂) θ =
      a • anomalousOutCov lamOk covKo₁ θ + b • anomalousOutCov lamOk covKo₂ θ := by
    rw [anomalousOutCov_def, anomalousOutCov_def, anomalousOutCov_def,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_add]
    have hconst : θ • rwfSurviveMat lamOk θ =
        a • (θ • rwfSurviveMat lamOk θ) + b • (θ • rwfSurviveMat lamOk θ) := by
      rw [← add_smul, hab, one_smul]
    nth_rw 1 [hconst]; abel
  rw [covKoHat_def, covKoHat_def, covKoHat_def, hanom]; rfl

/-- The trace expression for $\zeta$ is affine in $\Sigma^{\mathrm{ko}}$ across all matrices. -/
theorem zetaAgnostic_trace_formula_linear {n : ℕ} {lamOk : Fin n → ℝ}
    (covKo₁ covKo₂ : Matrix (Fin n) (Fin n) ℝ) {θ a b : ℝ} (hab : a + b = 1) :
    (1 / (2 * Real.log 2)) * (covRatioMat lamOk (a • covKo₁ + b • covKo₂) θ - 1).trace =
      a * ((1 / (2 * Real.log 2)) * (covRatioMat lamOk covKo₁ θ - 1).trace) +
        b * ((1 / (2 * Real.log 2)) * (covRatioMat lamOk covKo₂ θ - 1).trace) := by
  have hratio : covRatioMat lamOk (a • covKo₁ + b • covKo₂) θ =
      a • covRatioMat lamOk covKo₁ θ + b • covRatioMat lamOk covKo₂ θ := by
    rw [covRatioMat_def, covRatioMat_def, covRatioMat_def, covKoHat_affine lamOk covKo₁ covKo₂ hab,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hsub : covRatioMat lamOk (a • covKo₁ + b • covKo₂) θ - 1 =
      a • (covRatioMat lamOk covKo₁ θ - 1) + b • (covRatioMat lamOk covKo₂ θ - 1) := by
    rw [hratio, smul_sub, smul_sub]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have h1 : (if i = j then (1 : ℝ) else 0) =
        a * (if i = j then 1 else 0) + b * (if i = j then 1 else 0) := by split_ifs <;> linarith
    linarith
  rw [hsub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Convex-combination affinity of $\zeta$ in $\Sigma^{\mathrm{ko}}$. -/
theorem zetaAgnostic_affine_in_covKo {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo₁ covKo₂ : Matrix (Fin n) (Fin n) ℝ} {θ a b : ℝ}
    (hθ : 0 < θ) (hcovKo₁ : covKo₁.PosSemidef) (hcovKo₂ : covKo₂.PosSemidef)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    zetaAgnostic lamOk (a • covKo₁ + b • covKo₂) θ =
      a * zetaAgnostic lamOk covKo₁ θ + b * zetaAgnostic lamOk covKo₂ θ := by
  have hmix : (a • covKo₁ + b • covKo₂).PosSemidef := (hcovKo₁.smul ha).add (hcovKo₂.smul hb)
  rw [zetaAgnostic_eq_trace hθ hmix, zetaAgnostic_eq_trace hθ hcovKo₁,
    zetaAgnostic_eq_trace hθ hcovKo₂]
  exact zetaAgnostic_trace_formula_linear covKo₁ covKo₂ hab

/-- $\zeta$ vanishes whenever the active normal and anomalous covariances coincide. -/
theorem zetaAgnostic_eq_zero_of_covHat_eq {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (h : covOkHat lamOk θ = covKoHat lamOk covKo θ) :
    zetaAgnostic lamOk covKo θ = 0 := by rw [zetaAgnostic_def, h, sub_self]

/-- $\zeta$ vanishes in the no-anomaly case
$\Sigma^{\mathrm{ko}} = \mathrm{diag}(\lambda^{\mathrm{ok}})$. -/
theorem zetaAgnostic_eq_zero_of_no_anomaly {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lamOk j) :
    zetaAgnostic lamOk (Matrix.diagonal lamOk) θ = 0 :=
  zetaAgnostic_eq_zero_of_covHat_eq
    (by rw [covOkHat_def, covKoHat_def, lemma2_corner_no_anomaly hθ hlam])

/-- For a white normal signal ($\lambda_j^{\mathrm{ok}} = 1$), any unit-average-energy anomaly
($\mathrm{tr}(\Sigma^{\mathrm{ko}}) = n$) satisfies $\zeta = 0$ when $0 < \theta < 1$. -/
theorem zetaAgnostic_eq_zero_of_white_normal {n : ℕ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcovKo : covKo.PosSemidef) (htr : covKo.trace = n) :
    zetaAgnostic (fun _ : Fin n ↦ 1) covKo θ = 0 := by
  let lamOk : Fin n → ℝ := fun _ ↦ 1
  have hlam : ∀ j, 0 < lamOk j := fun _ ↦ zero_lt_one
  have hdim : activeDim lamOk θ = n := activeDim_eq_n_of_lt fun _ ↦ hθ1
  have hbij : Function.Bijective (activeEmb lamOk θ) :=
    (Fintype.bijective_iff_injective_and_card (activeEmb lamOk θ)).mpr
      ⟨(activeEmb lamOk θ).injective, by simp [hdim]⟩
  have hsum_diag : ∑ i : Fin (activeDim lamOk θ),
      covKo (activeEmb lamOk θ i) (activeEmb lamOk θ i) = covKo.trace := by
    change ∑ i, covKo (activeEmb lamOk θ i) (activeEmb lamOk θ i) = ∑ j, covKo j j
    exact Fintype.sum_bijective (activeEmb lamOk θ) hbij _ _ (fun _ ↦ rfl)
  have hdiag : ∀ i : Fin (activeDim lamOk θ),
      activeSubmatrix ((Matrix.diagonal lamOk)⁻¹ * covKo * rwfSurviveMat lamOk θ +
        rwfTauMat lamOk θ) lamOk θ i i =
        (1 - θ) * covKo (activeEmb lamOk θ i) (activeEmb lamOk θ i) + θ := fun i ↦ by
    have hinv : (Matrix.diagonal lamOk)⁻¹ = 1 := by
      have h1 : Matrix.diagonal lamOk = (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.diagonal_one
      rw [h1, inv_one]
    rw [activeSubmatrix_apply, Matrix.add_apply, hinv, Matrix.one_mul, rwfSurviveMat_def,
      rwfTauMat_def, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
      rwfSurvive_apply, rwfTau_of_lt hθ1]
    simp only [lamOk, div_one]; ring
  have htr_ratio : (activeSubmatrix ((Matrix.diagonal lamOk)⁻¹ * covKo * rwfSurviveMat lamOk θ +
      rwfTauMat lamOk θ) lamOk θ).trace = (activeDim lamOk θ : ℝ) := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, hdiag, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_diag, htr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hdim]
    ring
  rw [zetaAgnostic_eq_trace hθ0 hcovKo, covRatioMat_eq_activeSubmatrix covKo hlam,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_ratio, sub_self, mul_zero]

private lemma inv_covRatioMat {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    (covRatioMat lamOk covKo θ)⁻¹ = (covKoHat lamOk covKo θ)⁻¹ * covOkHat lamOk θ := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  rw [covRatioMat_def]; refine Matrix.inv_eq_right_inv ?_
  have h1 : covKoHat lamOk covKo θ * (covKoHat lamOk covKo θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hKo.det_pos.ne')
  have h2 : (covOkHat lamOk θ)⁻¹ * covOkHat lamOk θ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hOk.det_pos.ne')
  calc
    ((covOkHat lamOk θ)⁻¹ * covKoHat lamOk covKo θ) *
        ((covKoHat lamOk covKo θ)⁻¹ * covOkHat lamOk θ)
      = (covOkHat lamOk θ)⁻¹ *
          ((covKoHat lamOk covKo θ * (covKoHat lamOk covKo θ)⁻¹) * covOkHat lamOk θ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.one_mul, h2]

private lemma trace_two_smul_one (k : ℕ) :
    ((2 : ℕ) • (1 : Matrix (Fin k) (Fin k) ℝ)).trace = 2 * (k : ℝ) := by
  rw [show (2 : ℕ) • (1 : Matrix (Fin k) (Fin k) ℝ) = (2 : ℝ) • 1 from by
    ext i j; simp [Matrix.one_apply],
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

/-- Closed-form trace formula for $\kappa$ in terms of $\tilde{\Sigma}_\theta$. -/
theorem kappaAware_eq_trace {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ =
      (1 / (2 * Real.log 2)) *
        (covRatioMat lamOk covKo θ + (covRatioMat lamOk covKo θ)⁻¹ - 2 • 1).trace := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  rw [kappaAware_def, InformationTheory.toReal_jeffreysDiv_multivariateGaussian 0 0 hKo hOk,
    sub_self, map_zero, inner_zero_right, add_zero, Fintype.card_fin,
    Matrix.trace_sub, Matrix.trace_add, inv_covRatioMat hθ hcovKo, covRatioMat_def,
    trace_two_smul_one]
  ring

/-- Cross-entropy decomposition of $\kappa$. -/
theorem kappaAware_eq_crossEntropy {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ =
      crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) -
        crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
          (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ)) +
        crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))
          (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ)) -
        crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  have hinv_Ok : (covOkHat lamOk θ)⁻¹ * covOkHat lamOk θ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hOk.det_pos.ne')
  have hinv_Ko : (covKoHat lamOk covKo θ)⁻¹ * covKoHat lamOk covKo θ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hKo.det_pos.ne')
  rw [kappaAware_eq_trace hθ hcovKo, Matrix.trace_sub, Matrix.trace_add,
    inv_covRatioMat hθ hcovKo, covRatioMat_def, trace_two_smul_one,
    lemma3_gaussian_crossEntropy_meas hKo hOk, lemma3_gaussian_crossEntropy_meas hKo hKo,
    lemma3_gaussian_crossEntropy_meas hOk hKo, lemma3_gaussian_crossEntropy_meas hOk hOk,
    hinv_Ok, hinv_Ko, Matrix.trace_one, Fintype.card_fin]
  ring

private lemma multivariateGaussianPDFReal_pos {k : ℕ} (m : Vec k)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (α : Vec k) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal m S α := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hdet := hS.det_pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  positivity

private lemma integrable_codingCost_multivariateGaussian {k : ℕ}
    {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Integrable (codingCostPDFBits (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂))
      (ProbabilityTheory.multivariateGaussian 0 S₁) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁, integrable_withDensity_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₁)
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 _))]
  refine (integrable_mul_logb_multivariateGaussianPDFReal hS₁ hS₂).neg.congr
    (ae_of_all _ fun α ↦ ?_)
  simp only [Pi.neg_apply, TauCeti.Probability.toReal_multivariateGaussianPDF,
    codingCostPDFBits_def]
  ring

private lemma integral_codingCost_multivariateGaussian {k : ℕ}
    {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ α : Vec k,
        codingCostPDFBits (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂) α
        ∂ProbabilityTheory.multivariateGaussian 0 S₁ =
      crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 S₁)
        (ProbabilityTheory.multivariateGaussian 0 S₂) := by
  rw [crossEntropyMeasBits_multivariateGaussian_eq_pdf hS₁ hS₂, crossEntropyPDFBits_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₁)
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S₁)),
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF, codingCostPDFBits_def, smul_eq_mul]
  ring

/-- Expectation difference of the coding cost $\ell^{\mathrm{ok}}_{\hat{x}}(\alpha)$:
$\zeta = \mathbb{E}[\ell^{\mathrm{ok}}_{\hat{x}} \mid \hat{x}^{\mathrm{ko}}] -
\mathbb{E}[\ell^{\mathrm{ok}}_{\hat{x}} \mid \hat{x}^{\mathrm{ok}}]$. -/
theorem zetaAgnostic_eq_expected_codingCost {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    zetaAgnostic lamOk covKo θ =
      (∫ α, codingCostPDFBits
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ)) α
          ∂ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ)) -
        (∫ α, codingCostPDFBits
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ)) α
          ∂ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  rw [zetaAgnostic_def, integral_codingCost_multivariateGaussian hKo hOk,
    integral_codingCost_multivariateGaussian hOk hOk]

/-- Expectation difference of the Neyman–Pearson score $r(\alpha)$:
$\kappa = \mathbb{E}[r \mid \hat{x}^{\mathrm{ko}}] -
\mathbb{E}[r \mid \hat{x}^{\mathrm{ok}}]$. -/
theorem kappaAware_eq_expected_abnormalityScore {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ =
      (∫ α, abnormalityScorePDFBits
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ))
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ)) α
          ∂ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ)) -
        (∫ α, abnormalityScorePDFBits
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ))
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ)) α
          ∂ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ)) := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  have heq : ∀ α : Vec (activeDim lamOk θ),
      abnormalityScorePDFBits
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ))
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ)) α =
        codingCostPDFBits
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ)) α -
          codingCostPDFBits
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ)) α :=
    fun α ↦ by
      rw [abnormalityScorePDFBits_def, codingCostPDFBits_def, codingCostPDFBits_def,
        Real.logb_div (multivariateGaussianPDFReal_pos 0 hKo α).ne'
          (multivariateGaussianPDFReal_pos 0 hOk α).ne']
      ring
  simp_rw [heq]
  rw [integral_sub (integrable_codingCost_multivariateGaussian hKo hOk)
      (integrable_codingCost_multivariateGaussian hKo hKo),
    integral_sub (integrable_codingCost_multivariateGaussian hOk hOk)
      (integrable_codingCost_multivariateGaussian hOk hKo),
    integral_codingCost_multivariateGaussian hKo hOk,
    integral_codingCost_multivariateGaussian hKo hKo,
    integral_codingCost_multivariateGaussian hOk hOk,
    integral_codingCost_multivariateGaussian hOk hKo,
    kappaAware_eq_crossEntropy hθ hcovKo]
  ring

/-- Lebesgue integral representation of $\kappa$ on the active subspace. -/
theorem kappaAware_eq_integral {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ =
      (∫ α : EuclideanSpace ℝ (Fin (activeDim lamOk θ)),
        TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ) α *
          Real.logb 2
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ) α /
              TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ) α) ∂volume) +
      (∫ α : EuclideanSpace ℝ (Fin (activeDim lamOk θ)),
        TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ) α *
          Real.logb 2
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ) α /
              TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ) α)
          ∂volume) := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  set fOk := TauCeti.Probability.multivariateGaussianPDFReal 0 (covOkHat lamOk θ)
  set fKo := TauCeti.Probability.multivariateGaussianPDFReal 0 (covKoHat lamOk covKo θ)
  have h1 : ∀ α, fKo α * Real.logb 2 (fKo α / fOk α) =
      fKo α * Real.logb 2 (fKo α) - fKo α * Real.logb 2 (fOk α) := fun α ↦ by
    rw [Real.logb_div (multivariateGaussianPDFReal_pos 0 hKo α).ne'
      (multivariateGaussianPDFReal_pos 0 hOk α).ne']; ring
  have h2 : ∀ α, fOk α * Real.logb 2 (fOk α / fKo α) =
      fOk α * Real.logb 2 (fOk α) - fOk α * Real.logb 2 (fKo α) := fun α ↦ by
    rw [Real.logb_div (multivariateGaussianPDFReal_pos 0 hOk α).ne'
      (multivariateGaussianPDFReal_pos 0 hKo α).ne']; ring
  simp_rw [h1, h2]
  rw [integral_sub (integrable_mul_logb_multivariateGaussianPDFReal hKo hKo)
      (integrable_mul_logb_multivariateGaussianPDFReal hKo hOk),
    integral_sub (integrable_mul_logb_multivariateGaussianPDFReal hOk hOk)
      (integrable_mul_logb_multivariateGaussianPDFReal hOk hKo),
    kappaAware_eq_crossEntropy hθ hcovKo,
    crossEntropyMeasBits_multivariateGaussian_eq_pdf hKo hOk,
    crossEntropyMeasBits_multivariateGaussian_eq_pdf hKo hKo,
    crossEntropyMeasBits_multivariateGaussian_eq_pdf hOk hKo,
    crossEntropyMeasBits_multivariateGaussian_eq_pdf hOk hOk,
    crossEntropyPDFBits_def, crossEntropyPDFBits_def,
    crossEntropyPDFBits_def, crossEntropyPDFBits_def]
  ring

/-- Kullback–Leibler decomposition
$\kappa = \mathcal{D}_{\mathrm{KL}}(\hat{x}^{\mathrm{ko}} \Vert \hat{x}^{\mathrm{ok}}) +
\mathcal{D}_{\mathrm{KL}}(\hat{x}^{\mathrm{ok}} \Vert \hat{x}^{\mathrm{ko}})$ in bits. -/
theorem kappaAware_eq_klDiv_add {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ =
      (InformationTheory.klDiv
          (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))).toReal /
          Real.log 2 +
        (InformationTheory.klDiv
          (ProbabilityTheory.multivariateGaussian 0 (covOkHat lamOk θ))
          (ProbabilityTheory.multivariateGaussian 0 (covKoHat lamOk covKo θ))).toReal /
          Real.log 2 := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  have hne := InformationTheory.jeffreysDiv_multivariateGaussian_ne_top (m₁ := 0) (m₂ := 0) hKo hOk
  rw [InformationTheory.jeffreysDiv_def, ENNReal.add_ne_top] at hne
  rw [kappaAware_def, InformationTheory.jeffreysDiv_def, ENNReal.toReal_add hne.1 hne.2, add_div]

/-- $\kappa$ is always nonnegative. -/
theorem kappaAware_nonneg {n : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) : 0 ≤ kappaAware lamOk covKo θ := by
  rw [kappaAware_def]; exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- $\kappa = 0$ if and only if the active-subspace compressed covariances coincide. -/
theorem kappaAware_eq_zero_iff {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ = 0 ↔ covOkHat lamOk θ = covKoHat lamOk covKo θ := by
  have hOk := covOkHat_posDef (lamOk := lamOk) hθ.le
  have hKo := covKoHat_posDef (lamOk := lamOk) hθ hcovKo
  have hne := InformationTheory.jeffreysDiv_multivariateGaussian_ne_top (m₁ := 0) (m₂ := 0) hKo hOk
  rw [kappaAware_def, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left hne, InformationTheory.jeffreysDiv_def, add_eq_zero,
    InformationTheory.klDiv_eq_zero_iff, InformationTheory.klDiv_eq_zero_iff]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩⟩
  have hcov := congrArg TauCeti.covMatrix h
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hKo.posSemidef,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hOk.posSemidef] at hcov
  exact hcov.symm

/-- Convexity of $\kappa$ in $\Sigma^{\mathrm{ko}}$, proved via the $2 \times 2$ Schur complement.
-/
theorem kappaAware_convex_in_covKo {n : ℕ} {lamOk : Fin n → ℝ}
    {covKo₁ covKo₂ : Matrix (Fin n) (Fin n) ℝ} {θ a b : ℝ}
    (hθ : 0 < θ) (hcovKo₁ : covKo₁.PosSemidef) (hcovKo₂ : covKo₂.PosSemidef)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    kappaAware lamOk (a • covKo₁ + b • covKo₂) θ ≤
      a * kappaAware lamOk covKo₁ θ + b * kappaAware lamOk covKo₂ θ := by
  let k := activeDim lamOk θ
  let A₁ := covKoHat lamOk covKo₁ θ
  let A₂ := covKoHat lamOk covKo₂ θ
  let B := covOkHat lamOk θ
  let Am := a • A₁ + b • A₂
  have hcov_mix : (a • covKo₁ + b • covKo₂).PosSemidef := (hcovKo₁.smul ha).add (hcovKo₂.smul hb)
  have hA₁ := covKoHat_posDef (lamOk := lamOk) hθ hcovKo₁
  have hA₂ := covKoHat_posDef (lamOk := lamOk) hθ hcovKo₂
  have hAm_eq : covKoHat lamOk (a • covKo₁ + b • covKo₂) θ = Am :=
    covKoHat_affine lamOk covKo₁ covKo₂ hab
  have hAm : Am.PosDef := by rw [← hAm_eq]; exact covKoHat_posDef hθ hcov_mix
  let _ := hA₁.isUnit.invertible; let _ := hA₂.isUnit.invertible; let _ := hAm.isUnit.invertible
  let I : Matrix (Fin k) (Fin k) ℝ := 1
  have hM₁ : (Matrix.fromBlocks A₁ I Iᴴ A₁⁻¹).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ I A₁⁻¹ hA₁).mpr (by
      dsimp only [I]
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
      rw [sub_self]
      exact (Matrix.PosSemidef.zero : (0 : Matrix (Fin k) (Fin k) ℝ).PosSemidef))
  have hM₂ : (Matrix.fromBlocks A₂ I Iᴴ A₂⁻¹).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ I A₂⁻¹ hA₂).mpr (by
      dsimp only [I]
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
      rw [sub_self]
      exact (Matrix.PosSemidef.zero : (0 : Matrix (Fin k) (Fin k) ℝ).PosSemidef))
  have hM_comb := (hM₁.smul ha).add (hM₂.smul hb)
  have hM_eq : a • Matrix.fromBlocks A₁ I Iᴴ A₁⁻¹ + b • Matrix.fromBlocks A₂ I Iᴴ A₂⁻¹ =
      Matrix.fromBlocks Am I Iᴴ (a • A₁⁻¹ + b • A₂⁻¹) := by
    ext (i | i) (j | j)
    · simp [Am]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₁₂, I, Matrix.one_apply]; split_ifs <;> linarith
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_one, I, Matrix.one_apply]
      split_ifs <;> linarith
    · simp
  rw [hM_eq] at hM_comb
  have hSchur : (a • A₁⁻¹ + b • A₂⁻¹ - Am⁻¹).PosSemidef := by
    simpa [I] using (Matrix.PosDef.fromBlocks₁₁ I (a • A₁⁻¹ + b • A₂⁻¹) hAm).mp hM_comb
  have htr_nonneg : 0 ≤ ((a • A₁⁻¹ + b • A₂⁻¹ - Am⁻¹) * B).trace := by
    rw [show B = Matrix.diagonal (fun i : Fin k ↦ lamOk (activeEmb lamOk θ i) - θ) from
      covOkHat_eq_diagonal lamOk hθ.le, Matrix.trace]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
    exact mul_nonneg hSchur.diag_nonneg (sub_nonneg.mpr (lt_lamOk_activeEmb lamOk θ i).le)
  have htr_inv_le : (Am⁻¹ * B).trace ≤ a * (A₁⁻¹ * B).trace + b * (A₂⁻¹ * B).trace := by
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      at htr_nonneg
    linarith
  have hκ_eq : ∀ {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef),
      kappaAware lamOk C θ = (1 / (2 * Real.log 2)) *
        ((B⁻¹ * covKoHat lamOk C θ).trace + ((covKoHat lamOk C θ)⁻¹ * B).trace -
          2 * (k : ℝ)) := fun hC ↦ by
    rw [kappaAware_eq_trace hθ hC, inv_covRatioMat hθ hC, covRatioMat_def,
      Matrix.trace_sub, Matrix.trace_add, trace_two_smul_one]
  rw [hκ_eq hcov_mix, hκ_eq hcovKo₁, hκ_eq hcovKo₂, hAm_eq]
  have hlin_tr : (B⁻¹ * Am).trace = a * (B⁻¹ * A₁).trace + b * (B⁻¹ * A₂).trace := by
    dsimp only [Am]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hpos_c : 0 ≤ 1 / (2 * Real.log 2) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two log_two_pos.le)
  have hcomb : (B⁻¹ * Am).trace + (Am⁻¹ * B).trace - 2 * (k : ℝ) ≤
      a * ((B⁻¹ * A₁).trace + (A₁⁻¹ * B).trace - 2 * (k : ℝ)) +
        b * ((B⁻¹ * A₂).trace + (A₂⁻¹ * B).trace - 2 * (k : ℝ)) := by
    rw [hlin_tr]; nlinarith [hab]
  calc
    (1 / (2 * Real.log 2)) * ((B⁻¹ * Am).trace + (Am⁻¹ * B).trace - 2 * (k : ℝ))
      ≤ (1 / (2 * Real.log 2)) *
          (a * ((B⁻¹ * A₁).trace + (A₁⁻¹ * B).trace - 2 * (k : ℝ)) +
            b * ((B⁻¹ * A₂).trace + (A₂⁻¹ * B).trace - 2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomb hpos_c
    _ = _ := by ring

/-! ### Non-Vacuity Benchmark Witness -/

private lemma benchmarkCovKo_posSemidef :
    (Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1]]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]

/-- Non-vacuity benchmark: for `lamOk = ![2, 1 / 2]`,
`covKo = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]`, and `θ = 1 / 4`, the anomaly-aware
distinguishability is strictly positive. -/
theorem benchmark_kappaAware_pos :
    0 < kappaAware ![2, 1 / 2] (Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]) (1 / 4) := by
  have hθ : (0 : ℝ) < 1 / 4 := by norm_num
  have hne : covOkHat ![2, 1 / 2] (1 / 4) ≠
      covKoHat ![2, 1 / 2] (Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]) (1 / 4) := by
    have hlam : ∀ j : Fin 2, (1 / 4 : ℝ) < (![2, 1 / 2] : Fin 2 → ℝ) j :=
      fun j ↦ by fin_cases j <;> norm_num
    have hdim : activeDim ![2, 1 / 2] (1 / 4) = 2 := activeDim_eq_n_of_lt hlam
    have hanti : Antitone (![2, 1 / 2] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all; norm_num
    let i0 : Fin (activeDim ![2, 1 / 2] (1 / 4)) := ⟨0, by omega⟩
    let i1 : Fin (activeDim ![2, 1 / 2] (1 / 4)) := ⟨1, by omega⟩
    have hi0 : activeEmb ![2, 1 / 2] (1 / 4) i0 = 0 := by
      ext; exact activeEmb_eq_castLE hanti (1 / 4) i0
    have hi1 : activeEmb ![2, 1 / 2] (1 / 4) i1 = 1 := by
      ext; exact activeEmb_eq_castLE hanti (1 / 4) i1
    intro heq; have hent := congrArg (fun M ↦ M i0 i1) heq
    rw [covOkHat_def, covKoHat_def, activeSubmatrix_apply, activeSubmatrix_apply, hi0, hi1]
      at hent
    simp [anomalousOutCov_def, Matrix.mul_apply, rwfSurviveMat_apply, rwfSurvive_apply,
      rwfTau_apply] at hent
    norm_num at hent
  have hnz : kappaAware ![2, 1 / 2] (Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]) (1 / 4) ≠ 0 := by
    rwa [ne_eq, kappaAware_eq_zero_iff hθ benchmarkCovKo_posSemidef]
  exact lt_of_le_of_ne (kappaAware_nonneg _ _ _) hnz.symm

end DistinguishabilityMeasures

end Papers.arxiv_2110_02579
