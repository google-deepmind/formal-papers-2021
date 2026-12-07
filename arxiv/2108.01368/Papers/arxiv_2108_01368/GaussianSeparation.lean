/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01368.MixtureTV

public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Gaussian Measurement Total Variation Separation

This module formalizes Appendix B.1 (`\label{lemma: ajil2}`, `main.tex:952-972`) of Jalal et al.
(`arXiv:2108.01368v2`) together with the shared Gaussian measurement mixture density API used in
Appendix B.1:

* `mixtureMeasDensity`, `mixtureMeasDensity_pos`, `bind_gaussianMeasKernel_eq_withDensity`,
  `stronglyMeasurable_mixtureMeasDensity_uncurry`: mixture density `p_P(y | A)` of
  `P.bind (gaussianMeasKernel A σ)` relative to Lebesgue measure on `ℝ^m`.
* `gaussian_measurement_tv_separation` (Lemma B.3, `\label{lemma: ajil2}`): for distributions
  `P_xTilde` supported in the closed `η`-ball around `xTilde` and `P_out` supported outside
  radius `c * (η + σ)` around `xTilde` with `c ≥ 4 * exp 2`, the Gaussian measurement mixtures
  satisfy `E_A[TV(H_xTilde, H_out)] ≥ 1 - 4 * exp(-(m / 2) * log(c / (4 * exp 2)))`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2108_01368

/-! ### Shared Gaussian Measurement Density and Total Variation API -/

lemma scalar_cov_posDef {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Matrix.PosDef.one.smul hv

private lemma scalar_cov_posSemidef {m : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hv

lemma continuous_toEuclideanLin_uncurry (m n : ℕ) :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.toEuclideanLin p.1 p.2) := by
  have hpi : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      fun i : Fin m => ∑ j : Fin n, p.1 i j * p.2 j) := by
    refine continuous_pi fun i => ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      refine Continuous.add ?_ ih
      exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
          continuous_snd))
  have heq : (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.toEuclideanLin p.1 p.2) =
      fun p => (EuclideanSpace.equiv (Fin m) ℝ).symm
        (fun i => ∑ j : Fin n, p.1 i j * p.2 j) := by
    ext p i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp hpi

lemma measurable_toEuclideanLin_uncurry (m n : ℕ) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.toEuclideanLin p.1 p.2) :=
  (continuous_toEuclideanLin_uncurry m n).measurable

lemma measurable_toEuclideanLin_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => Matrix.toEuclideanLin A x) := by
  let evalX : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun A => Matrix.toEuclideanLin A x
      map_add' := fun A B => by simp [map_add]
      map_smul' := fun r A => by simp [map_smul] }
  exact evalX.continuous_of_finiteDimensional.measurable

lemma gaussianMeasKernel_eq_withDensity {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianMeasKernel A σ x =
      volume.withDensity (fun y => TauCeti.Probability.multivariateGaussianPDF
        (Matrix.toEuclideanLin A x)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_pos : 0 < σ ^ 2 / (m : ℝ) := by positivity
  rw [gaussianMeasKernel_apply]
  exact TauCeti.Probability.multivariateGaussian_eq_withDensity (scalar_cov_posDef hm hv_pos) _

lemma multivariateGaussianPDFReal_scalar_pos {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (μ y : EuclideanSpace ℝ (Fin m)) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal μ
      ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_pos : 0 < σ ^ 2 / (m : ℝ) := by positivity
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos
    (scalar_cov_posDef hm hv_pos).det_pos μ y

lemma multivariateGaussianPDFReal_scalar_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (μ y : EuclideanSpace ℝ (Fin m)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ
      ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y ≤
      (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
        (((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).det) ^ (-(1 : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_pos : 0 < σ ^ 2 / (m : ℝ) := by positivity
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hS : S.PosDef := scalar_cov_posDef hm hv_pos
  have hS_inv : S⁻¹.PosSemidef := hS.inv.posSemidef
  have hquad_nn : 0 ≤ ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ := by
    have h := hS_inv.dotProduct_mulVec_nonneg (y - μ).ofLp
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, mul_comm] using h
  have hexp : Real.exp (-⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hpref : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < S.det := hS.det_pos
    positivity
  simpa [S] using mul_le_of_le_one_right hpref hexp

lemma continuous_multivariateGaussianPDFReal_scalar (m n : ℕ) (σ : ℝ) :
    Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin q.1.1 q.2)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) q.1.2) := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hdiff : Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n) =>
      q.1.2 - Matrix.toEuclideanLin q.1.1 q.2) :=
    (continuous_snd.comp continuous_fst).sub
      ((continuous_toEuclideanLin_uncurry m n).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hquad : Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n) =>
      ⟪q.1.2 - Matrix.toEuclideanLin q.1.1 q.2,
        S⁻¹.toEuclideanLin (q.1.2 - Matrix.toEuclideanLin q.1.1 q.2)⟫) :=
    hdiff.inner ((Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap.continuous.comp hdiff)
  have heq : (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin q.1.1 q.2)
        S q.1.2) =
      fun q => ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-⟪q.1.2 - Matrix.toEuclideanLin q.1.1 q.2,
          S⁻¹.toEuclideanLin (q.1.2 - Matrix.toEuclideanLin q.1.1 q.2)⟫ / 2) := by
    ext q
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [show ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) = S from rfl, heq]
  exact continuous_const.mul (Real.continuous_exp.comp ((hquad.neg).div_const 2))

private lemma isFiniteMeasure_withDensity_ofReal_of_integrable {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h : α → ℝ} (hnn : ∀ y, 0 ≤ h y) (hint : Integrable h ρ) :
    IsFiniteMeasure (ρ.withDensity fun y => ENNReal.ofReal (h y)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have heq : (fun x => ENNReal.ofReal (h x)) = fun x => ‖h x‖ₑ := by
    ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (hnn x)]
  rw [heq]
  exact hint.2

private lemma withDensity_ofReal_real_apply {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h : α → ℝ} (hnn : ∀ y, 0 ≤ h y) (hint : Integrable h ρ)
    {s : Set α} (hs : MeasurableSet s) :
    (ρ.withDensity fun y => ENNReal.ofReal (h y)).real s = ∫ y in s, h y ∂ρ := by
  rw [Measure.real, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma tvDist_withDensity_ofReal_eq_integral_abs {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h₀ h₁ : α → ℝ} (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    (hnn₀ : ∀ y, 0 ≤ h₀ y) (hnn₁ : ∀ y, 0 ≤ h₁ y)
    (hint₀ : Integrable h₀ ρ) (hint₁ : Integrable h₁ ρ) :
    MeasureTheory.tvDist
      (ρ.withDensity fun y => ENNReal.ofReal (h₀ y))
      (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)) =
      ∫ y, |h₀ y - h₁ y| ∂ρ := by
  let H₀ := ρ.withDensity fun y => ENNReal.ofReal (h₀ y)
  let H₁ := ρ.withDensity fun y => ENNReal.ofReal (h₁ y)
  have : IsFiniteMeasure H₀ := isFiniteMeasure_withDensity_ofReal_of_integrable hnn₀ hint₀
  have : IsFiniteMeasure H₁ := isFiniteMeasure_withDensity_ofReal_of_integrable hnn₁ hint₁
  let s : Set α := {y | h₀ y ≤ h₁ y}
  have hs : MeasurableSet s := measurableSet_le hm₀ hm₁
  have hHahn : IsHahnDecomposition H₀ H₁ s := by
    refine ⟨hs, ?_, ?_⟩
    · rw [Measure.le_iff]
      intro t ht
      simp only [H₀, H₁, Measure.restrict_apply ht, withDensity_apply _ (ht.inter hs)]
      exact setLIntegral_mono' (ht.inter hs) fun y hy => ENNReal.ofReal_le_ofReal hy.2
    · rw [Measure.le_iff]
      intro t ht
      simp only [H₀, H₁, Measure.restrict_apply ht, withDensity_apply _ (ht.inter hs.compl)]
      exact setLIntegral_mono' (ht.inter hs.compl) fun y hy =>
        ENNReal.ofReal_le_ofReal (le_of_not_ge hy.2)
  rw [hHahn.tvDist_eq,
    withDensity_ofReal_real_apply hnn₁ hint₁ hs,
    withDensity_ofReal_real_apply hnn₀ hint₀ hs,
    withDensity_ofReal_real_apply hnn₀ hint₀ hs.compl,
    withDensity_ofReal_real_apply hnn₁ hint₁ hs.compl,
    ← integral_sub hint₁.integrableOn hint₀.integrableOn,
    ← integral_sub hint₀.integrableOn hint₁.integrableOn]
  have h1 : ∫ y in s, (h₁ y - h₀ y) ∂ρ = ∫ y in s, |h₀ y - h₁ y| ∂ρ := by
    refine setIntegral_congr_fun hs fun y hy => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub]
  have h2 : ∫ y in sᶜ, (h₀ y - h₁ y) ∂ρ = ∫ y in sᶜ, |h₀ y - h₁ y| ∂ρ := by
    refine setIntegral_congr_fun hs.compl fun y hy => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
  rw [h1, h2]
  exact integral_add_compl hs (hint₀.sub hint₁).abs

private lemma one_sub_tvDistHalf_le_of_withDensity {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h₀ h₁ : α → ℝ} (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    (hnn₀ : ∀ y, 0 ≤ h₀ y) (hnn₁ : ∀ y, 0 ≤ h₁ y)
    (hint₀ : Integrable h₀ ρ) (hint₁ : Integrable h₁ ρ)
    (hone₀ : ∫ y, h₀ y ∂ρ = 1) (hone₁ : ∫ y, h₁ y ∂ρ = 1)
    {s : Set α} (hs : MeasurableSet s) :
    1 - tvDistHalf
      (ρ.withDensity fun y => ENNReal.ofReal (h₀ y))
      (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)) ≤
      (ρ.withDensity fun y => ENNReal.ofReal (h₀ y)).real sᶜ +
      (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)).real s := by
  rw [tvDistHalf_def, tvDist_withDensity_ofReal_eq_integral_abs hm₀ hm₁ hnn₀ hnn₁ hint₀ hint₁,
    withDensity_ofReal_real_apply hnn₀ hint₀ hs.compl,
    withDensity_ofReal_real_apply hnn₁ hint₁ hs]
  have hsplit : ∫ y, |h₀ y - h₁ y| ∂ρ =
      ∫ y in s, |h₀ y - h₁ y| ∂ρ + ∫ y in sᶜ, |h₀ y - h₁ y| ∂ρ :=
    (integral_add_compl hs (hint₀.sub hint₁).abs).symm
  have hge1 : ∫ y in s, (h₀ y - h₁ y) ∂ρ ≤ ∫ y in s, |h₀ y - h₁ y| ∂ρ :=
    setIntegral_mono_on (hint₀.sub hint₁).integrableOn (hint₀.sub hint₁).abs.integrableOn hs
      fun y _ => le_abs_self _
  have hge2 : ∫ y in sᶜ, (h₁ y - h₀ y) ∂ρ ≤ ∫ y in sᶜ, |h₀ y - h₁ y| ∂ρ :=
    setIntegral_mono_on (hint₁.sub hint₀).integrableOn (hint₀.sub hint₁).abs.integrableOn hs.compl
      fun y _ => by simpa [abs_sub_comm] using le_abs_self (h₁ y - h₀ y)
  have hs0 : ∫ y in s, h₀ y ∂ρ + ∫ y in sᶜ, h₀ y ∂ρ = 1 :=
    (integral_add_compl hs hint₀).trans hone₀
  have hs1 : ∫ y in s, h₁ y ∂ρ + ∫ y in sᶜ, h₁ y ∂ρ = 1 :=
    (integral_add_compl hs hint₁).trans hone₁
  have hsub1 : ∫ y in s, (h₀ y - h₁ y) ∂ρ = ∫ y in s, h₀ y ∂ρ - ∫ y in s, h₁ y ∂ρ :=
    integral_sub hint₀.integrableOn hint₁.integrableOn
  have hsub2 : ∫ y in sᶜ, (h₁ y - h₀ y) ∂ρ = ∫ y in sᶜ, h₁ y ∂ρ - ∫ y in sᶜ, h₀ y ∂ρ :=
    integral_sub hint₁.integrableOn hint₀.integrableOn
  linarith

/-- Marginal Lebesgue density `p_P(y | A) = ∫ N(y; A x, (σ^2 / m) I_m) dP(x)` of the Gaussian
measurement mixture `P.bind (gaussianMeasKernel A σ)`. -/
def mixtureMeasDensity {m n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
    ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y ∂P

lemma mixtureMeasDensity_def {m n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    mixtureMeasDensity P σ A = fun y =>
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y ∂P := by
  unfold mixtureMeasDensity
  rfl

lemma mixtureMeasDensity_apply {m n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    mixtureMeasDensity P σ A y =
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y ∂P := by
  unfold mixtureMeasDensity
  rfl

lemma mixtureMeasDensity_nonneg {m n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ mixtureMeasDensity P σ A y :=
  integral_nonneg fun _ => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

private lemma integrable_gaussianPDF_fixed {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y) P := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hdiff : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      y - Matrix.toEuclideanLin A x) :=
    continuous_const.sub (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous
  have hquad : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪y - Matrix.toEuclideanLin A x, S⁻¹.toEuclideanLin (y - Matrix.toEuclideanLin A x)⟫) :=
    hdiff.inner ((Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap.continuous.comp hdiff)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y) =
        fun x => ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-⟪y - Matrix.toEuclideanLin A x,
            S⁻¹.toEuclideanLin (y - Matrix.toEuclideanLin A x)⟫ / 2) := by
      ext x
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [heq]
    exact continuous_const.mul (Real.continuous_exp.comp ((hquad.neg).div_const 2))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
      (((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).det) ^ (-(1 : ℝ) / 2))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  exact multivariateGaussianPDFReal_scalar_le hm hσ _ _

lemma mixtureMeasDensity_pos {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    0 < mixtureMeasDensity P σ A y := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hint := integrable_gaussianPDF_fixed hm hσ P A y
  by_contra hle
  push Not at hle
  have hzero : mixtureMeasDensity P σ A y = 0 :=
    le_antisymm hle (mixtureMeasDensity_nonneg P σ A y)
  have hae : (fun x =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      hint).mp hzero
  obtain ⟨x, hx⟩ := hae.exists
  exact (multivariateGaussianPDFReal_scalar_pos hm hσ (Matrix.toEuclideanLin A x) y).ne' hx

lemma stronglyMeasurable_mixtureMeasDensity_uncurry {m n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] (σ : ℝ) :
    StronglyMeasurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      mixtureMeasDensity P σ p.1 p.2) :=
  (continuous_multivariateGaussianPDFReal_scalar m n σ).stronglyMeasurable.integral_prod_right'
    (ν := P)

private lemma isProbabilityMeasure_bind_gaussianMeasKernel {m n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (P.bind (gaussianMeasKernel A σ)) :=
  MeasureTheory.isProbabilityMeasure_bind (gaussianMeasKernel A σ).aemeasurable
    (ae_of_all _ fun _ => inferInstance)

lemma bind_gaussianMeasKernel_eq_withDensity {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    P.bind (gaussianMeasKernel A σ) =
      volume.withDensity (fun y => ENNReal.ofReal (mixtureMeasDensity P σ A y)) := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  ext s hs
  rw [Measure.bind_apply hs (gaussianMeasKernel A σ).aemeasurable, withDensity_apply _ hs]
  have hkern : ∀ x, gaussianMeasKernel A σ x s =
      ∫⁻ y, s.indicator (fun y => ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y))
        y ∂volume := by
    intro x
    rw [gaussianMeasKernel_eq_withDensity hm hσ A x, withDensity_apply _ hs,
      ← lintegral_indicator hs, TauCeti.Probability.multivariateGaussianPDF_def]
  simp_rw [hkern]
  have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      s.indicator (fun y => ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A p.1) S y))
        p.2) := by
    have hdiff : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        p.2 - Matrix.toEuclideanLin A p.1) :=
      continuous_snd.sub
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp continuous_fst)
    have hquad : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ⟪p.2 - Matrix.toEuclideanLin A p.1,
          S⁻¹.toEuclideanLin (p.2 - Matrix.toEuclideanLin A p.1)⟫) :=
      hdiff.inner ((Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap.continuous.comp hdiff)
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A p.1) S p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
          TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A p.1) S p.2) =
          fun p => ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪p.2 - Matrix.toEuclideanLin A p.1,
              S⁻¹.toEuclideanLin (p.2 - Matrix.toEuclideanLin A p.1)⟫ / 2) := by
        ext p
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      rw [heq]
      exact continuous_const.mul (Real.continuous_exp.comp ((hquad.neg).div_const 2))
    have hind : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        s.indicator (fun y => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A p.1) S y))
          p.2) =
        (Set.univ ×ˢ s).indicator (fun p => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A p.1) S p.2)) := by
      ext ⟨x, y⟩
      by_cases hy : y ∈ s <;> simp [hy]
    rw [hind]
    exact hcont.measurable.ennreal_ofReal.indicator (MeasurableSet.univ.prod hs)
  rw [lintegral_lintegral_swap hmeas_ind.aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDF_fixed hm hσ P A y)
      (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)).symm
  · simp [hy]

lemma integrable_mixtureMeasDensity {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (mixtureMeasDensity P σ A) volume := by
  have hm_dens : Measurable (mixtureMeasDensity P σ A) :=
    ((stronglyMeasurable_mixtureMeasDensity_uncurry P σ).comp_measurable
      (measurable_const.prodMk measurable_id)).measurable
  have hfin : ∫⁻ y, ENNReal.ofReal (mixtureMeasDensity P σ A y) ∂volume < ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← bind_gaussianMeasKernel_eq_withDensity hm hσ P A]
    have := isProbabilityMeasure_bind_gaussianMeasKernel P A σ
    simp
  refine ⟨hm_dens.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun y => ‖mixtureMeasDensity P σ A y‖ₑ) =
      fun y => ENNReal.ofReal (mixtureMeasDensity P σ A y) := by
    ext y
    rw [← ofReal_norm, Real.norm_of_nonneg (mixtureMeasDensity_nonneg P σ A y)]
  rwa [heq]

lemma integral_mixtureMeasDensity_eq_one {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ y, mixtureMeasDensity P σ A y ∂volume = 1 := by
  have hone : (P.bind (gaussianMeasKernel A σ)).real Set.univ = 1 := by
    have := isProbabilityMeasure_bind_gaussianMeasKernel P A σ
    exact probReal_univ
  rw [bind_gaussianMeasKernel_eq_withDensity hm hσ P A,
    withDensity_ofReal_real_apply (mixtureMeasDensity_nonneg P σ A)
      (integrable_mixtureMeasDensity hm hσ P A) MeasurableSet.univ,
    setIntegral_univ] at hone
  exact hone

private lemma integrable_tvDistHalf_bind {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      tvDistHalf (P₀.bind (gaussianMeasKernel A σ)) (P₁.bind (gaussianMeasKernel A σ)))
      (gaussianMatrixMeasure m n) := by
  have heq : (fun A : Matrix (Fin m) (Fin n) ℝ =>
      tvDistHalf (P₀.bind (gaussianMeasKernel A σ)) (P₁.bind (gaussianMeasKernel A σ))) =
      fun A => (1 / 2 : ℝ) * ∫ y, |mixtureMeasDensity P₀ σ A y - mixtureMeasDensity P₁ σ A y|
        ∂volume := by
    ext A
    rw [tvDistHalf_def, bind_gaussianMeasKernel_eq_withDensity hm hσ P₀ A,
      bind_gaussianMeasKernel_eq_withDensity hm hσ P₁ A]
    have hm₀ : Measurable (mixtureMeasDensity P₀ σ A) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P₀ σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable
    have hm₁ : Measurable (mixtureMeasDensity P₁ σ A) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P₁ σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable
    rw [tvDist_withDensity_ofReal_eq_integral_abs hm₀ hm₁
      (mixtureMeasDensity_nonneg P₀ σ A) (mixtureMeasDensity_nonneg P₁ σ A)
      (integrable_mixtureMeasDensity hm hσ P₀ A) (integrable_mixtureMeasDensity hm hσ P₁ A)]
  have hsm : StronglyMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      (1 / 2 : ℝ) * ∫ y, |mixtureMeasDensity P₀ σ A y - mixtureMeasDensity P₁ σ A y|
        ∂volume) := by
    refine StronglyMeasurable.const_mul ?_ _
    exact (continuous_abs.comp_stronglyMeasurable
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P₀ σ).sub
        (stronglyMeasurable_mixtureMeasDensity_uncurry P₁ σ))).integral_prod_right'
  rw [heq]
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun A => ?_)
  have hA := congrFun heq A
  rw [← hA, Real.norm_of_nonneg (tvDistHalf_nonneg _ _)]
  have := isProbabilityMeasure_bind_gaussianMeasKernel P₀ A σ
  have := isProbabilityMeasure_bind_gaussianMeasKernel P₁ A σ
  exact tvDistHalf_le_one _ _

/-! ### Lemma B.3: Gaussian Measurement Total Variation Separation -/

private lemma gaussianMatrix_mulVec_add_noise_law {m n : ℕ} (hm : 1 ≤ m) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).map
      (fun p => Matrix.toEuclideanLin p.1 v + p.2) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (fun g => Real.sqrt ((‖v‖ ^ 2 + σ ^ 2) / (m : ℝ)) • g) := by
  have hlin : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => Matrix.toEuclideanLin A v) :=
    measurable_toEuclideanLin_apply v
  have hconv : ((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).map
      (fun p => Matrix.toEuclideanLin p.1 v + p.2) =
      ((gaussianMatrixMeasure m n).map (fun A => Matrix.toEuclideanLin A v)) ∗
        (gaussianNoiseMeasure m σ) := by
    rw [Measure.conv, ← Measure.map_id (μ := gaussianNoiseMeasure m σ),
      Measure.map_prod_map _ _ hlin measurable_id,
      Measure.map_map
        (by fun_prop : Measurable fun x :
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => x.1 + x.2)
        (hlin.prodMap measurable_id)]
    simp only [Measure.map_id]
    rfl
  rw [hconv, gaussianMatrixMeasure_mulVec_law hm v, gaussianNoiseMeasure_def,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (scalar_cov_posSemidef (by positivity)) (scalar_cov_posSemidef (by positivity)),
    zero_add, ← add_smul, ← add_div]
  have hs : Real.sqrt ((‖v‖ ^ 2 + σ ^ 2) / (m : ℝ)) ^ 2 = (‖v‖ ^ 2 + σ ^ 2) / (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one 0
    (Real.sqrt ((‖v‖ ^ 2 + σ ^ 2) / (m : ℝ)))
  simp only [smul_zero, zero_add, hs, multivariateGaussian_zero_one] at hmap
  exact hmap.symm

private lemma tv_sep_upper_tail_rate {c : ℝ} (hc : 4 * Real.exp 2 ≤ c) :
    let u := Real.log (c / (4 * Real.exp 2))
    let t := 2 * u + 2
    t * Real.exp (1 - t) ≤ 4 * Real.exp 2 / c := by
  intro u t
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hexp_u : Real.exp u = c / (4 * Real.exp 2) := Real.exp_log (by positivity)
  have h_add : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsplit : t * Real.exp (1 - t) =
      (2 / Real.exp 1) * ((u + 1) * Real.exp (-u)) * Real.exp (-u) := by
    have harg : 1 - t = -1 + (-u) + (-u) := by simp only [t]; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg]
    simp only [t]
    ring
  have h1 : 2 / Real.exp 1 ≤ 1 := (div_le_one he_pos).mpr h2e
  have h2 : (u + 1) * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    exact h_add
  have h3 : Real.exp (-u) = 4 * Real.exp 2 / c := by
    rw [Real.exp_neg, hexp_u, inv_div]
  have hprod : (2 / Real.exp 1) * ((u + 1) * Real.exp (-u)) ≤ 1 := by
    nlinarith [div_nonneg zero_le_two he_pos.le,
      mul_nonneg (by linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr hc)] :
        0 ≤ u + 1) (Real.exp_pos (-u)).le]
  calc
    t * Real.exp (1 - t)
        = (2 / Real.exp 1) * ((u + 1) * Real.exp (-u)) * Real.exp (-u) := hsplit
    _ ≤ 1 * Real.exp (-u) := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
    _ = 4 * Real.exp 2 / c := by rw [one_mul, h3]

private lemma tv_sep_lower_tail_rate {c : ℝ} (hc : 4 * Real.exp 2 ≤ c) :
    let u := Real.log (c / (4 * Real.exp 2))
    let t := 2 * u + 2
    1 ≤ c ^ 2 / t ∧ Real.exp (1 - 1 / (c ^ 2 / t)) / (c ^ 2 / t) ≤ 4 * Real.exp 2 / c := by
  intro u t
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hexp2_gt1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have hc_gt4 : 4 < c := by linarith
  have hexp_u : Real.exp u = c / (4 * Real.exp 2) := Real.exp_log (by positivity)
  have ht_pos : 0 < t := by
    have hu_nn : 0 ≤ u := Real.log_nonneg ((one_le_div (by positivity)).mpr hc)
    simp only [t]
    linarith
  have ht_le : t ≤ c / (2 * Real.exp 2) := by
    have h_add : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    rw [hexp_u] at h_add
    have hmul : 2 * (c / (4 * Real.exp 2)) = c / (2 * Real.exp 2) := by ring
    simp only [t]
    linarith
  have ht_le_c2 : t ≤ c ^ 2 := by
    have h1 : c / (2 * Real.exp 2) ≤ c := div_le_self hc_pos.le (by linarith)
    have h2 : c ≤ c ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    linarith
  refine ⟨(one_le_div ht_pos).mpr ht_le_c2, ?_⟩
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h_sub : Real.exp (1 - 1 / (c ^ 2 / t)) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ 1 / (c ^ 2 / t) := by positivity
    linarith
  have h_rate : Real.exp 1 * t / c ^ 2 ≤ 4 * Real.exp 2 / c := by
    have h1 : Real.exp 1 * t ≤ Real.exp 1 * (c / (2 * Real.exp 2)) :=
      mul_le_mul_of_nonneg_left ht_le he_pos.le
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h2 : Real.exp 1 * (c / (2 * Real.exp 2)) / c ^ 2 = 1 / (2 * Real.exp 1 * c) := by
      rw [hexp2]
      field_simp [he_pos.ne', hc_pos.ne']
    have h3 : 1 / (2 * Real.exp 1 * c) ≤ 4 * Real.exp 2 / c := by
      rw [div_le_div_iff₀ (by positivity) hc_pos]
      have h4 : 1 ≤ 8 * Real.exp 1 * Real.exp 2 := by
        nlinarith [Real.one_le_exp zero_le_one, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    calc
      Real.exp 1 * t / c ^ 2 ≤ Real.exp 1 * (c / (2 * Real.exp 2)) / c ^ 2 :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / (2 * Real.exp 1 * c) := h2
      _ ≤ 4 * Real.exp 2 / c := h3
  calc
    Real.exp (1 - 1 / (c ^ 2 / t)) / (c ^ 2 / t)
        = Real.exp (1 - 1 / (c ^ 2 / t)) * t / c ^ 2 := by
          field_simp [hc_pos.ne', ht_pos.ne']
    _ ≤ Real.exp 1 * t / c ^ 2 := by gcongr
    _ ≤ 4 * Real.exp 2 / c := h_rate

private lemma rpow_rate_eq_exp_neg_log (m : ℕ) {c : ℝ} (hc : 4 * Real.exp 2 ≤ c) :
    (4 * Real.exp 2 / c) ^ ((m : ℝ) / 2) =
      Real.exp (-((m : ℝ) / 2) * Real.log (c / (4 * Real.exp 2))) := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hratio_pos : 0 < 4 * Real.exp 2 / c := by positivity
  rw [Real.rpow_def_of_pos hratio_pos]
  congr 1
  have hinv : 4 * Real.exp 2 / c = (c / (4 * Real.exp 2))⁻¹ := (inv_div c (4 * Real.exp 2)).symm
  rw [hinv, Real.log_inv]
  ring

private lemma measurable_gaussianMeasKernel_prodMk_left {m n : ℕ} (σ : ℝ)
    {E : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m))}
    (hE : MeasurableSet E) :
    Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      (gaussianMeasKernel q.1 σ q.2).real (Prod.mk q.1 ⁻¹' E)) := by
  have hfun : (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      (gaussianMeasKernel q.1 σ q.2).real (Prod.mk q.1 ⁻¹' E)) =
      fun q => (ProbabilityTheory.multivariateGaussian (Matrix.toEuclideanLin q.1 q.2)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) (Prod.mk q.1 ⁻¹' E)).toReal := by
    ext q
    rw [Measure.real, gaussianMeasKernel_apply]
  rw [hfun]
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  exact (TauCeti.Probability.measurable_multivariateGaussian_prodMk_left_apply
    (hm := measurable_toEuclideanLin_uncurry m n) (hS := measurable_const (a := S))
    (hg := measurable_fst) (hA := hE)).ennreal_toReal

private lemma integrable_bind_real_prodMk {m n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] (σ : ℝ)
    {E : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m))}
    (hE : MeasurableSet E) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      (P.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E))
      (gaussianMatrixMeasure m n) := by
  have hmeas_fn := measurable_gaussianMeasKernel_prodMk_left (m := m) (n := n) σ hE
  have hbind_eq : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      (P.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E) =
        ∫ x, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E) ∂P := by
    intro A
    have hsub : MeasurableSet (Prod.mk A ⁻¹' E) := measurable_prodMk_left hE
    rw [Measure.real, Measure.bind_apply hsub (gaussianMeasKernel A σ).aemeasurable]
    have hm_inner : Measurable (fun x => (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)) :=
      hmeas_fn.comp (measurable_const.prodMk measurable_id)
    have hint_inner :
        Integrable (fun x => (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)) P :=
      Integrable.of_bound hm_inner.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hl : ∫⁻ x, (gaussianMeasKernel A σ x) (Prod.mk A ⁻¹' E) ∂P =
        ENNReal.ofReal (∫ x, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_inner (ae_of_all _ fun _ => measureReal_nonneg)]
      refine lintegral_congr fun x => ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
  have hm_A : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      (P.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E)) := by
    simp_rw [hbind_eq]
    exact hmeas_fn.stronglyMeasurable.integral_prod_right'.measurable
  exact Integrable.of_bound hm_A.aestronglyMeasurable 1 (ae_of_all _ fun A => by
    have := isProbabilityMeasure_bind_gaussianMeasKernel P A σ
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)

private lemma bind_badSet_integral_eq_prod {m n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    {σ : ℝ} {E : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m))}
    (hE : MeasurableSet E) :
    ∫ A, (P.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E)
        ∂(gaussianMatrixMeasure m n) =
      ∫ x, ∫ A, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)
        ∂(gaussianMatrixMeasure m n) ∂P := by
  have hmeas_fn := measurable_gaussianMeasKernel_prodMk_left (m := m) (n := n) σ hE
  have hint_prod : Integrable (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      (gaussianMeasKernel q.1 σ q.2).real (Prod.mk q.1 ⁻¹' E))
      ((gaussianMatrixMeasure m n).prod P) := by
    refine Integrable.of_bound hmeas_fn.aestronglyMeasurable 1 (ae_of_all _ fun _ => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hbind_eq : ∀ A, (P.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E) =
      ∫ x, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E) ∂P := by
    intro A
    have hsub : MeasurableSet (Prod.mk A ⁻¹' E) := measurable_prodMk_left hE
    rw [Measure.real, Measure.bind_apply hsub (gaussianMeasKernel A σ).aemeasurable]
    have hm_inner : Measurable (fun x => (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)) :=
      hmeas_fn.comp (measurable_const.prodMk measurable_id)
    have hint_inner :
        Integrable (fun x => (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)) P :=
      Integrable.of_bound hm_inner.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hl : ∫⁻ x, (gaussianMeasKernel A σ x) (Prod.mk A ⁻¹' E) ∂P =
        ENNReal.ofReal (∫ x, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_inner (ae_of_all _ fun _ => measureReal_nonneg)]
      refine lintegral_congr fun x => ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
  simp_rw [hbind_eq]
  rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]

private lemma gaussianMeasKernel_eq_map_noise {m n : ℕ} {σ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianMeasKernel A σ x =
      (gaussianNoiseMeasure m σ).map (fun w => w + Matrix.toEuclideanLin A x) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) (scalar_cov_posSemidef (by positivity : 0 ≤ σ ^ 2 / m))
    (1 : Matrix (Fin m) (Fin m) ℝ) (Matrix.toEuclideanLin A x)
  have h1 : ∀ z : EuclideanSpace ℝ (Fin m),
      Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) z = z := fun z => by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simp only [h1, one_mul, Matrix.transpose_one, mul_one, zero_add] at hmap
  rw [gaussianMeasKernel_apply, gaussianNoiseMeasure_def]
  exact hmap.symm

private lemma integral_noise_real_eq_map_law {m n : ℕ} (hm : 1 ≤ m) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : MeasurableSet S) :
    ∫ A, (gaussianNoiseMeasure m σ).real {w | Matrix.toEuclideanLin A v + w ∈ S}
        ∂(gaussianMatrixMeasure m n) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real
        ((fun g : EuclideanSpace ℝ (Fin m) =>
          Real.sqrt ((‖v‖ ^ 2 + σ ^ 2) / (m : ℝ)) • g) ⁻¹' S) := by
  let W := gaussianNoiseMeasure m σ
  let f : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p => Matrix.toEuclideanLin p.1 v + p.2
  have hf_meas : Measurable f :=
    ((continuous_toEuclideanLin_uncurry m n).comp
      (continuous_fst.prodMk continuous_const)).add continuous_snd |>.measurable
  let E : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) := f ⁻¹' S
  have hE : MeasurableSet E := hf_meas hS
  have hfin : ((gaussianMatrixMeasure m n).prod W) E ≠ ∞ := measure_ne_top _ _
  have hint : Integrable (fun A => W.real (Prod.mk A ⁻¹' E)) (gaussianMatrixMeasure m n) :=
    Measure.integrable_measure_prodMk_left hE hfin
  have hl : ∫⁻ A, W (Prod.mk A ⁻¹' E) ∂(gaussianMatrixMeasure m n) =
      ENNReal.ofReal (∫ A, W.real (Prod.mk A ⁻¹' E) ∂(gaussianMatrixMeasure m n)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => measureReal_nonneg)]
    refine lintegral_congr fun A => ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hprod : ∫ A, W.real {w | Matrix.toEuclideanLin A v + w ∈ S}
        ∂(gaussianMatrixMeasure m n) =
      ((gaussianMatrixMeasure m n).prod W).real E := by
    change ∫ A, W.real (Prod.mk A ⁻¹' E) ∂(gaussianMatrixMeasure m n) = _
    rw [Measure.real, Measure.prod_apply hE, hl,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
  rw [hprod, Measure.real, ← Measure.map_apply hf_meas hS,
    gaussianMatrix_mulVec_add_noise_law hm σ v,
    Measure.map_apply (measurable_const_smul _) hS, ← Measure.real]

private lemma fixed_x_upper_tail_le {m n : ℕ} (hm : 1 ≤ m) {σ η r : ℝ}
    (hη : 0 ≤ η) (hσ : 0 < σ) (hr : 0 ≤ r)
    (xTilde x : EuclideanSpace ℝ (Fin n)) (hx : ‖x - xTilde‖ ≤ η)
    {t : ℝ} (ht : 1 ≤ t) (htr : t * (η + σ) ^ 2 ≤ r ^ 2) :
    ∫ A, (gaussianMeasKernel A σ x).real {y | r < ‖y - Matrix.toEuclideanLin A xTilde‖}
        ∂(gaussianMatrixMeasure m n) ≤
      (t * Real.exp (1 - t)) ^ ((m : ℝ) / 2) := by
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | r < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hinner : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      (gaussianMeasKernel A σ x).real {y | r < ‖y - Matrix.toEuclideanLin A xTilde‖} =
      (gaussianNoiseMeasure m σ).real
        {w | Matrix.toEuclideanLin A (x - xTilde) + w ∈
          {z : EuclideanSpace ℝ (Fin m) | r < ‖z‖}} := by
    intro A
    have hsA : MeasurableSet {y : EuclideanSpace ℝ (Fin m) |
        r < ‖y - Matrix.toEuclideanLin A xTilde‖} :=
      (isOpen_lt continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
    rw [gaussianMeasKernel_eq_map_noise A x, Measure.real, Measure.map_apply (by fun_prop) hsA,
      ← Measure.real]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_sub]
    rw [show w + Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A xTilde =
      Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A xTilde + w by abel]
  simp_rw [hinner, integral_noise_real_eq_map_law hm σ (x - xTilde) hs]
  have hsub : (fun g : EuclideanSpace ℝ (Fin m) =>
      Real.sqrt ((‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ)) • g) ⁻¹' {z | r < ‖z‖} ⊆
      {g | t * (m : ℝ) ≤ ‖g‖ ^ 2} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg _)] at hg ⊢
    have hsq : r ^ 2 < (Real.sqrt ((‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ)) * ‖g‖) ^ 2 :=
      sq_lt_sq' (by linarith) hg
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hvar_le : (‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ) ≤ (η + σ) ^ 2 / (m : ℝ) := by
      have h1 : ‖x - xTilde‖ ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - xTilde)]) hx
      have h2 : η ^ 2 + σ ^ 2 ≤ (η + σ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h_et_pos : 0 < (η + σ) ^ 2 := by positivity
    have hmul : t * (η + σ) ^ 2 < ((η + σ) ^ 2 / (m : ℝ)) * ‖g‖ ^ 2 :=
      lt_of_le_of_lt htr (lt_of_lt_of_le hsq (mul_le_mul_of_nonneg_right hvar_le (sq_nonneg _)))
    have hmul' : t * (m : ℝ) * (η + σ) ^ 2 < ‖g‖ ^ 2 * (η + σ) ^ 2 := by
      have hrew : ((η + σ) ^ 2 / (m : ℝ)) * ‖g‖ ^ 2 * (m : ℝ) = ‖g‖ ^ 2 * (η + σ) ^ 2 := by
        field_simp [hm_pos.ne']
      linarith [mul_lt_mul_of_pos_right hmul hm_pos]
    exact (lt_of_mul_lt_mul_right hmul' h_et_pos.le).le
  exact (measureReal_mono hsub).trans (stdGaussian_norm_sq_upper_tail m ht)

private lemma fixed_x_lower_tail_le {m n : ℕ} (hm : 1 ≤ m) {σ η r c : ℝ}
    (hη : 0 ≤ η) (hσ : 0 < σ) (hc : 4 * Real.exp 2 ≤ c)
    (xTilde x : EuclideanSpace ℝ (Fin n)) (hx : c * (η + σ) ≤ ‖x - xTilde‖)
    {t : ℝ} (ht_pos : 0 < t) (h1c : 1 ≤ c ^ 2 / t) (hrt : r ^ 2 ≤ t * (η + σ) ^ 2) :
    ∫ A, (gaussianMeasKernel A σ x).real {y | ‖y - Matrix.toEuclideanLin A xTilde‖ ≤ r}
        ∂(gaussianMatrixMeasure m n) ≤
      (Real.exp (1 - 1 / (c ^ 2 / t)) / (c ^ 2 / t)) ^ ((m : ℝ) / 2) := by
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ≤ r} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hinner : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      (gaussianMeasKernel A σ x).real {y | ‖y - Matrix.toEuclideanLin A xTilde‖ ≤ r} =
      (gaussianNoiseMeasure m σ).real
        {w | Matrix.toEuclideanLin A (x - xTilde) + w ∈
          {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ≤ r}} := by
    intro A
    have hsA : MeasurableSet {y : EuclideanSpace ℝ (Fin m) |
        ‖y - Matrix.toEuclideanLin A xTilde‖ ≤ r} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    rw [gaussianMeasKernel_eq_map_noise A x, Measure.real, Measure.map_apply (by fun_prop) hsA,
      ← Measure.real]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_sub]
    rw [show w + Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A xTilde =
      Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A xTilde + w by abel]
  simp_rw [hinner, integral_noise_real_eq_map_law hm σ (x - xTilde) hs]
  have hsub : (fun g : EuclideanSpace ℝ (Fin m) =>
      Real.sqrt ((‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ)) • g) ⁻¹' {z | ‖z‖ ≤ r} ⊆
      {g | ‖g‖ ^ 2 ≤ (m : ℝ) / (c ^ 2 / t)} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg _)] at hg ⊢
    have hr_nn : 0 ≤ Real.sqrt ((‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ)) * ‖g‖ := by positivity
    have hsq : (Real.sqrt ((‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ)) * ‖g‖) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ hr_nn hg 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hc_nn : 0 ≤ c * (η + σ) :=
      mul_nonneg (le_trans (by positivity) hc) (add_nonneg hη hσ.le)
    have hnorm_sq : (c * (η + σ)) ^ 2 ≤ ‖x - xTilde‖ ^ 2 + σ ^ 2 := by
      have h1 : (c * (η + σ)) ^ 2 ≤ ‖x - xTilde‖ ^ 2 := pow_le_pow_left₀ hc_nn hx 2
      linarith [sq_nonneg σ]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hvar_ge : c ^ 2 * (η + σ) ^ 2 / (m : ℝ) ≤ (‖x - xTilde‖ ^ 2 + σ ^ 2) / (m : ℝ) := by
      have h1 : c ^ 2 * (η + σ) ^ 2 = (c * (η + σ)) ^ 2 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right hnorm_sq hm_pos.le
    have h_et_pos : 0 < (η + σ) ^ 2 := by positivity
    have hmul : (c ^ 2 * (η + σ) ^ 2 / (m : ℝ)) * ‖g‖ ^ 2 ≤ t * (η + σ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hvar_ge (sq_nonneg _)) (le_trans hsq hrt)
    have hmul2 : c ^ 2 * ‖g‖ ^ 2 / (m : ℝ) ≤ t := by
      have : (c ^ 2 * ‖g‖ ^ 2 / (m : ℝ)) * (η + σ) ^ 2 ≤ t * (η + σ) ^ 2 := by
        calc
          (c ^ 2 * ‖g‖ ^ 2 / (m : ℝ)) * (η + σ) ^ 2
              = (c ^ 2 * (η + σ) ^ 2 / (m : ℝ)) * ‖g‖ ^ 2 := by ring
          _ ≤ t * (η + σ) ^ 2 := hmul
      exact le_of_mul_le_mul_right this h_et_pos
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by positivity) hc)
    rw [le_div_iff₀ (div_pos hc2_pos ht_pos), mul_div_assoc', div_le_iff₀ ht_pos]
    have h3 := mul_le_mul_of_nonneg_right hmul2 hm_pos.le
    rw [div_mul_cancel₀ _ hm_pos.ne'] at h3
    linarith [h3]
  exact (measureReal_mono hsub).trans (stdGaussian_norm_sq_lower_tail m h1c)

private lemma bind_badSet_integral_le_of_ae {m n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] (σ B : ℝ)
    {E : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m))} (hE : MeasurableSet E)
    (hle : ∀ᵐ x ∂P, ∫ A, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)
      ∂(gaussianMatrixMeasure m n) ≤ B) :
    ∫ A, (P.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E)
      ∂(gaussianMatrixMeasure m n) ≤ B := by
  rw [bind_badSet_integral_eq_prod P hE]
  have hmeas_fn := measurable_gaussianMeasKernel_prodMk_left (m := m) (n := n) σ hE
  have hm_x : Measurable (fun x => ∫ A,
      (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E) ∂(gaussianMatrixMeasure m n)) :=
    hmeas_fn.stronglyMeasurable.integral_prod_left'.measurable
  have hint_x : Integrable (fun x => ∫ A,
      (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E) ∂(gaussianMatrixMeasure m n)) P :=
    Integrable.of_bound hm_x.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => measureReal_nonneg)]
      have h1 : ∫ A, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)
          ∂(gaussianMatrixMeasure m n) ≤ ∫ _, (1 : ℝ) ∂(gaussianMatrixMeasure m n) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
          (integrable_const (1 : ℝ)) (ae_of_all _ fun A =>
            measureReal_le_one (μ := gaussianMeasKernel A σ x))
      simpa [probReal_univ] using h1)
  have hle_B : ∫ x, ∫ A, (gaussianMeasKernel A σ x).real (Prod.mk A ⁻¹' E)
      ∂(gaussianMatrixMeasure m n) ∂P ≤ ∫ _x, B ∂P :=
    integral_mono_ae hint_x (integrable_const B) hle
  simpa [probReal_univ] using hle_B

/-- Lemma B.3 (`\label{lemma: ajil2}`, Appendix B.1, `main.tex:952-972`):
for a fixed center `xTilde ∈ ℝ^n`, parameters `η ≥ 0`, `σ > 0`, `c ≥ 4 e^2`, if `P_xTilde` is
supported in `{x | ‖x - xTilde‖ ≤ η}` and `P_out` is supported in
`{x | c * (η + σ) ≤ ‖x - xTilde‖}`, then the expected total variation distance between the induced
Gaussian measurement distributions `H_xTilde(A)` and `H_out(A)` satisfies
`E_A[TV(H_xTilde(A), H_out(A))] ≥ 1 - 4 exp(-(m / 2) log(c / (4 e^2)))`. -/
theorem gaussian_measurement_tv_separation {m n : ℕ} (hm : 1 ≤ m)
    (xTilde : EuclideanSpace ℝ (Fin n)) {η σ c : ℝ}
    (hη : 0 ≤ η) (hσ : 0 < σ) (hc : 4 * Real.exp 2 ≤ c)
    (P_xTilde P_out : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_xTilde] [IsProbabilityMeasure P_out]
    (h_in : ∀ᵐ x ∂P_xTilde, ‖x - xTilde‖ ≤ η)
    (h_out : ∀ᵐ x ∂P_out, c * (η + σ) ≤ ‖x - xTilde‖) :
    1 - 4 * Real.exp (-((m : ℝ) / 2) * Real.log (c / (4 * Real.exp 2))) ≤
      ∫ A, tvDistHalf (P_xTilde.bind (gaussianMeasKernel A σ))
        (P_out.bind (gaussianMeasKernel A σ)) ∂(gaussianMatrixMeasure m n) := by
  let u : ℝ := Real.log (c / (4 * Real.exp 2))
  let t : ℝ := 2 * u + 2
  have hu_nn : 0 ≤ u := Real.log_nonneg ((one_le_div (by positivity)).mpr hc)
  have ht_ge1 : 1 ≤ t := by simp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  let r : ℝ := Real.sqrt t * (η + σ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 = t * (η + σ) ^ 2 := by
    simp only [r, mul_pow, Real.sq_sqrt ht_pos.le]
  let E_in : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | r < ‖p.2 - Matrix.toEuclideanLin p.1 xTilde‖}
  let E_out : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | ‖p.2 - Matrix.toEuclideanLin p.1 xTilde‖ ≤ r}
  have hE_out : MeasurableSet E_out := by
    have hcont : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        ‖p.2 - Matrix.toEuclideanLin p.1 xTilde‖) :=
      continuous_norm.comp (continuous_snd.sub
        ((continuous_toEuclideanLin_uncurry m n).comp (continuous_fst.prodMk continuous_const)))
    exact (isClosed_le hcont continuous_const).measurableSet
  have hE_in : MeasurableSet E_in := by
    have heq : E_in = E_outᶜ := by ext p; simp [E_in, E_out]
    rw [heq]
    exact hE_out.compl
  have hpoint : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      1 - tvDistHalf (P_xTilde.bind (gaussianMeasKernel A σ))
        (P_out.bind (gaussianMeasKernel A σ)) ≤
        (P_xTilde.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_in) +
        (P_out.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_out) := by
    intro A
    let s := Prod.mk A ⁻¹' E_out
    have hs : MeasurableSet s := measurable_prodMk_left hE_out
    have hs_compl : sᶜ = Prod.mk A ⁻¹' E_in := by ext y; simp [s, E_in, E_out]
    rw [bind_gaussianMeasKernel_eq_withDensity hm hσ P_xTilde A,
      bind_gaussianMeasKernel_eq_withDensity hm hσ P_out A, ← hs_compl]
    have hm₀ : Measurable (mixtureMeasDensity P_xTilde σ A) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P_xTilde σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable
    have hm₁ : Measurable (mixtureMeasDensity P_out σ A) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P_out σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable
    exact one_sub_tvDistHalf_le_of_withDensity hm₀ hm₁
      (mixtureMeasDensity_nonneg P_xTilde σ A) (mixtureMeasDensity_nonneg P_out σ A)
      (integrable_mixtureMeasDensity hm hσ P_xTilde A)
      (integrable_mixtureMeasDensity hm hσ P_out A)
      (integral_mixtureMeasDensity_eq_one hm hσ P_xTilde A)
      (integral_mixtureMeasDensity_eq_one hm hσ P_out A) hs
  have hint_tv := integrable_tvDistHalf_bind hm hσ P_xTilde P_out
  have hint_in := integrable_bind_real_prodMk P_xTilde σ hE_in
  have hint_out := integrable_bind_real_prodMk P_out σ hE_out
  let B : ℝ := Real.exp (-((m : ℝ) / 2) * Real.log (c / (4 * Real.exp 2)))
  have hrate_in : (t * Real.exp (1 - t)) ^ ((m : ℝ) / 2) ≤ B := by
    dsimp only [B]
    rw [← rpow_rate_eq_exp_neg_log m hc]
    exact Real.rpow_le_rpow (by positivity) (tv_sep_upper_tail_rate hc) (by positivity)
  have hlow := tv_sep_lower_tail_rate hc
  have hrate_out : (Real.exp (1 - 1 / (c ^ 2 / t)) / (c ^ 2 / t)) ^ ((m : ℝ) / 2) ≤ B := by
    dsimp only [B]
    rw [← rpow_rate_eq_exp_neg_log m hc]
    exact Real.rpow_le_rpow (by positivity) hlow.2 (by positivity)
  have hint_bound_in : ∫ A, (P_xTilde.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_in)
      ∂(gaussianMatrixMeasure m n) ≤ B := by
    refine bind_badSet_integral_le_of_ae P_xTilde σ B hE_in ?_
    filter_upwards [h_in] with x hx
    exact (fixed_x_upper_tail_le hm hη hσ hr_nn xTilde x hx ht_ge1 hr_sq.ge).trans hrate_in
  have hint_bound_out : ∫ A, (P_out.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_out)
      ∂(gaussianMatrixMeasure m n) ≤ B := by
    refine bind_badSet_integral_le_of_ae P_out σ B hE_out ?_
    filter_upwards [h_out] with x hx
    exact (fixed_x_lower_tail_le hm hη hσ hc xTilde x hx ht_pos hlow.1 hr_sq.le).trans hrate_out
  have hint_mono :
      ∫ A, (1 - tvDistHalf (P_xTilde.bind (gaussianMeasKernel A σ))
        (P_out.bind (gaussianMeasKernel A σ))) ∂(gaussianMatrixMeasure m n) ≤
      ∫ A, ((P_xTilde.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_in) +
        (P_out.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_out))
        ∂(gaussianMatrixMeasure m n) :=
    integral_mono ((integrable_const 1).sub hint_tv) (hint_in.add hint_out) hpoint
  have h1 : ∫ A, (1 - tvDistHalf (P_xTilde.bind (gaussianMeasKernel A σ))
      (P_out.bind (gaussianMeasKernel A σ))) ∂(gaussianMatrixMeasure m n) =
      1 - ∫ A, tvDistHalf (P_xTilde.bind (gaussianMeasKernel A σ))
        (P_out.bind (gaussianMeasKernel A σ)) ∂(gaussianMatrixMeasure m n) := by
    rw [integral_sub (integrable_const 1) hint_tv]
    simp [probReal_univ]
  have h2 : ∫ A, ((P_xTilde.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_in) +
      (P_out.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_out))
      ∂(gaussianMatrixMeasure m n) =
      ∫ A, (P_xTilde.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_in)
        ∂(gaussianMatrixMeasure m n) +
      ∫ A, (P_out.bind (gaussianMeasKernel A σ)).real (Prod.mk A ⁻¹' E_out)
        ∂(gaussianMatrixMeasure m n) :=
    integral_add hint_in hint_out
  rw [h1, h2] at hint_mono
  have hB_pos : 0 ≤ B := Real.exp_nonneg _
  linarith

end Papers.arxiv_2108_01368
