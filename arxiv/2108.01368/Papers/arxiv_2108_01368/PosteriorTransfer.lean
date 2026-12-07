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

public import Papers.arxiv_2108_01368.GaussianSeparation

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Optimal `W_∞` Coupling Attainment and Gaussian Posterior Stability

This module formalizes optimal `W_∞` coupling attainment on Polish spaces, the jointly measurable
Gaussian linear posterior kernel, and Lemma B.4 (`\label{lemma: ajil3}`, Appendix B.1,
`main.tex:974-989`) of Jalal et al. (`arXiv:2108.01368v2`):

* `exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le`: whenever `W_∞(R, P) ≤ ε` between
  probability measures on a Polish pseudometric space, there exists a coupling `Γ` of `R` and `P`
  satisfying `dist x z ≤ ε` `Γ`-almost surely.
* `gaussianPosteriorKernel` and `gaussianPosteriorKernelAt`: jointly measurable Markov kernel
  implementing the exact Bayes posterior `P(· | A, y)` under the Gaussian measurement channel
  `y = A x + w` (`w ~ N(0, (σ^2 / m) I_m)`), together with
  `gaussianPosteriorKernelAt_ae_eq_posterior` identifying it with `(gaussianMeasKernel A σ)†P`
  almost everywhere.
* `posteriorFailureProbAt`: conditional probability
  `Pr_{x^* ~ Q, x̂ ~ K(A, A x^* + w)}[‖x^* - x̂‖ ≥ r]` for fixed `(A, w)`.
* `wassersteinInf_posterior_transfer_kernel` and `wassersteinInf_posterior_transfer` (Lemma B.4):
  if `W_∞(R, P) ≤ ε`, then `Pr[‖x^* - x̂‖ ≥ d + ε] ≤ 2 * (4 * exp (-3))^(m / 2) +
  exp(4 ε (ε + 2 σ) m / (2 σ^2)) * Pr[‖z^* - ẑ‖ ≥ d]`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2108_01368

/-! ### `W_∞` Coupling Attainment on Polish Pseudometric Spaces -/

/-- Attainment of `W_∞` couplings on Polish pseudometric spaces: if `R, P` are probability
measures with `W_∞(R, P) ≤ ε` (`ε ≥ 0`), then there exists a probability coupling `Γ` of `R` and
`P` satisfying `dist z.1 z.2 ≤ ε` `Γ`-almost everywhere. -/
theorem exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le
    {E : Type*} [PseudoMetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {R P : Measure E} [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (hW : TauCeti.wassersteinEDist ⊤ R P ≤ ENNReal.ofReal ε) :
    ∃ Γ : Measure (E × E), IsProbabilityMeasure Γ ∧ TauCeti.IsCoupling Γ R P ∧
      ∀ᵐ z ∂Γ, dist z.1 z.2 ≤ ε := by
  let R_pm : ProbabilityMeasure E := ⟨R, inferInstance⟩
  let P_pm : ProbabilityMeasure E := ⟨P, inferInstance⟩
  let εn : ℕ → ℝ := fun n => ε + 1 / ((n : ℝ) + 1)
  have hεn_pos : ∀ n : ℕ, 0 ≤ εn n := fun n => by
    dsimp only [εn]
    positivity
  have hε_lt : ∀ n : ℕ, TauCeti.wassersteinEDist ⊤ R P < ENNReal.ofReal (εn n) := by
    intro n
    have hlt : ε < εn n := by
      dsimp only [εn]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hεn_pos n])).mpr hlt)
  have hseq : ∀ n : ℕ, ∃ γ : Measure (E × E),
      TauCeti.IsCoupling γ R P ∧ ∀ᵐ z ∂γ, dist z.1 z.2 ≤ εn n := by
    intro n
    obtain ⟨γ, hγc, hγnorm⟩ := TauCeti.wassersteinEDist_lt_iff.mp (hε_lt n)
    have hγess : eLpNormEssSup (fun z : E × E => edist z.1 z.2) γ < ENNReal.ofReal (εn n) :=
      lt_of_le_of_lt eLpNormEssSup_le_eLpNorm_top hγnorm
    have hae : ∀ᵐ z ∂γ, edist z.1 z.2 ≤ ENNReal.ofReal (εn n) := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun z : E × E => edist z.1 z.2) (μ := γ)]
        with z hz
      exact (hz.trans_eq (by simp)).trans hγess.le
    refine ⟨γ, hγc, ?_⟩
    filter_upwards [hae] with z hz
    rw [edist_dist] at hz
    exact (ENNReal.ofReal_le_ofReal_iff (hεn_pos n)).mp hz
  choose γ_meas hγ_coup hγ_ae using hseq
  let γ_seq : ℕ → ProbabilityMeasure (E × E) := fun n =>
    ⟨γ_meas n, (hγ_coup n).isProbabilityMeasure⟩
  let S : Set (ProbabilityMeasure (E × E)) :=
    {γ | TauCeti.IsCoupling γ.toMeasure R_pm.toMeasure P_pm.toMeasure}
  have hS : IsCompact S := TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace R_pm P_pm
  have hmem : ∃ᶠ n in atTop, γ_seq n ∈ S :=
    Filter.Frequently.of_forall fun n => hγ_coup n
  obtain ⟨γ, hγ_mem, hγ_clus⟩ := hS.exists_mapClusterPt_of_frequently hmem
  obtain ⟨U, hUle, hUtend⟩ := mapClusterPt_iff_ultrafilter.mp hγ_clus
  have : U.NeBot := Ultrafilter.neBot U
  have hF_meas : ∀ k : ℕ, (γ : Measure (E × E)) {z : E × E | dist z.1 z.2 ≤ εn k} = 1 := by
    intro k
    let F : Set (E × E) := {z : E × E | dist z.1 z.2 ≤ εn k}
    have hF_closed : IsClosed F := isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    have h_limsup : (U.limsup fun n => ((γ_seq n : Measure (E × E)) F)) ≤
        (γ : Measure (E × E)) F :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hUtend hF_closed
    have h_ev1 : ∀ᶠ n in U, ((γ_seq n : Measure (E × E)) F) = 1 := by
      have h_at : ∀ᶠ n in atTop, ((γ_seq n : Measure (E × E)) F) = 1 := by
        refine eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
        have h_sub : {z : E × E | dist z.1 z.2 ≤ εn n} ⊆ F := fun z hz => by
          change dist z.1 z.2 ≤ εn k
          have hε_mono : εn n ≤ εn k := by
            dsimp only [εn]
            have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
            linarith [div_le_div_of_nonneg_left zero_le_one hk_pos hkn]
          exact hz.trans hε_mono
        have haeF : ∀ᵐ z ∂(γ_meas n), z ∈ F := (hγ_ae n).mono fun z hz => h_sub hz
        have : IsProbabilityMeasure (γ_meas n) := (hγ_coup n).isProbabilityMeasure
        exact (measure_congr (Filter.eventuallyEqSet_univ.mpr haeF)).trans measure_univ
      exact h_at.filter_mono hUle
    have h_lim_eq1 : (U.limsup fun n => ((γ_seq n : Measure (E × E)) F)) = 1 := by
      rw [limsup_congr h_ev1, limsup_const]
    rw [h_lim_eq1] at h_limsup
    exact le_antisymm prob_le_one h_limsup
  have h_ae_eps : ∀ᵐ z ∂(γ : Measure (E × E)), dist z.1 z.2 ≤ ε := by
    have h_bad : (γ : Measure (E × E)) {z : E × E | ¬ dist z.1 z.2 ≤ ε} = 0 := by
      have h_eq : {z : E × E | ¬ dist z.1 z.2 ≤ ε} =
          ⋃ k : ℕ, {z : E × E | dist z.1 z.2 ≤ εn k}ᶜ := by
        ext z
        simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_compl_iff]
        constructor
        · intro hz
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
          refine ⟨k, ?_⟩
          dsimp only [εn]
          linarith
        · rintro ⟨k, hk⟩
          have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          dsimp only [εn] at hk
          linarith
      rw [h_eq, measure_iUnion_null_iff]
      intro k
      have hFc : (γ : Measure (E × E)) {z : E × E | dist z.1 z.2 ≤ εn k}ᶜ = 0 := by
        have hFm : MeasurableSet {z : E × E | dist z.1 z.2 ≤ εn k} :=
          (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
        have hadd := measure_add_measure_compl hFm (μ := (γ : Measure (E × E)))
        rw [hF_meas k, measure_univ] at hadd
        rw [add_comm] at hadd
        exact (ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hadd).trans (tsub_self 1)
      exact hFc
    exact ae_iff.mpr h_bad
  exact ⟨γ.toMeasure, inferInstance, hγ_mem, h_ae_eps⟩

/-! ### Jointly Measurable Gaussian Posterior Kernel -/

/-- Jointly measurable Gaussian Bayes posterior kernel `(A, y) ↦ P(· | A, y)` for a prior `P` on
`ℝ^n` under the Gaussian linear observation model `y = A x + w`, `w ~ N(0, (σ^2 / m) I_m)`. -/
def gaussianPosteriorKernel {m n : ℕ} (_hm : 1 ≤ m) {σ : ℝ} (_hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) where
  toFun p :=
    P.withDensity fun x => ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin p.1 x)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) p.2 /
        mixtureMeasDensity P σ p.1 p.2)
  measurable' := by
    let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
    have hnum_meas : Measurable (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin q.1.1 q.2)
          S q.1.2) :=
      (continuous_multivariateGaussianPDFReal_scalar m n σ).measurable
    have hden_meas : Measurable (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) => mixtureMeasDensity P σ q.1.1 q.1.2) :=
      (stronglyMeasurable_mixtureMeasDensity_uncurry P σ).measurable.comp measurable_fst
    have hdens_meas : Measurable (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin q.1.1 q.2)
            S q.1.2 / mixtureMeasDensity P σ q.1.1 q.1.2)) :=
      (hnum_meas.div hden_meas).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hset : (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        (P.withDensity fun x => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin p.1 x)
            S p.2 / mixtureMeasDensity P σ p.1 p.2)) s) =
        fun p => ∫⁻ x, (Set.univ ×ˢ s).indicator
          (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
              EuclideanSpace ℝ (Fin n) =>
            ENNReal.ofReal
              (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin q.1.1 q.2)
                S q.1.2 / mixtureMeasDensity P σ q.1.1 q.1.2))
          (p, x) ∂P := by
      ext p
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hset]
    exact (hdens_meas.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right'

theorem gaussianPosteriorKernel_apply {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    gaussianPosteriorKernel hm hσ P (A, y) =
      P.withDensity fun x => ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
          ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y /
          mixtureMeasDensity P σ A y) := by
  unfold gaussianPosteriorKernel
  rfl

instance isMarkovKernel_gaussianPosteriorKernel {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    IsMarkovKernel (gaussianPosteriorKernel hm hσ P) := by
  refine ⟨fun p => ⟨?_⟩⟩
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hden_pos : 0 < mixtureMeasDensity P σ p.1 p.2 := mixtureMeasDensity_pos hm hσ P p.1 p.2
  change (gaussianPosteriorKernel hm hσ P (p.1, p.2)) Set.univ = 1
  rw [gaussianPosteriorKernel_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun x =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin p.1 x) S p.2) P := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin p.1 x) S p.2) :=
      (continuous_multivariateGaussianPDFReal_scalar m n σ).comp
        (continuous_const.prodMk continuous_id)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    exact multivariateGaussianPDFReal_scalar_le hm hσ _ _
  have hint_div : Integrable (fun x =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin p.1 x) S p.2 /
        mixtureMeasDensity P σ p.1 p.2) P :=
    hint.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun x => div_nonneg
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) hden_pos.le),
    integral_div, ← mixtureMeasDensity_apply, div_self hden_pos.ne', ENNReal.ofReal_one]

/-- Posterior Markov kernel `y ↦ P(· | A, y)` for a fixed measurement matrix `A`. -/
def gaussianPosteriorKernelAt {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) :=
  (gaussianPosteriorKernel hm hσ P).comap (Prod.mk A) measurable_prodMk_left

theorem gaussianPosteriorKernelAt_apply {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    gaussianPosteriorKernelAt hm hσ P A y = gaussianPosteriorKernel hm hσ P (A, y) := by
  unfold gaussianPosteriorKernelAt
  rw [Kernel.comap_apply]

instance isMarkovKernel_gaussianPosteriorKernelAt {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsMarkovKernel (gaussianPosteriorKernelAt hm hσ P A) := by
  unfold gaussianPosteriorKernelAt
  infer_instance

/-- For every fixed measurement matrix `A` and prior `P`, `gaussianPosteriorKernelAt hm hσ P A`
equals the canonical Mathlib posterior `(gaussianMeasKernel A σ)†P`
`(gaussianMeasKernel A σ ∘ₘ P)`-a.e. -/
theorem gaussianPosteriorKernelAt_ae_eq_posterior {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    gaussianPosteriorKernelAt hm hσ P A =ᵐ[gaussianMeasKernel A σ ∘ₘ P]
      (gaussianMeasKernel A σ)†P := by
  refine ae_eq_posterior_of_compProd_eq ?_
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (measurable_swap hs)]
  have hcomp_eq : gaussianMeasKernel A σ ∘ₘ P = P.bind (gaussianMeasKernel A σ) := rfl
  rw [hcomp_eq, bind_gaussianMeasKernel_eq_withDensity hm hσ P A]
  have h_dens_meas : Measurable (fun y => ENNReal.ofReal (mixtureMeasDensity P σ A y)) :=
    ((stronglyMeasurable_mixtureMeasDensity_uncurry P σ).comp_measurable
      (measurable_const.prodMk measurable_id)).measurable.ennreal_ofReal
  have h_inner_meas : Measurable (fun y =>
      (gaussianPosteriorKernelAt hm hσ P A y) (Prod.mk y ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [lintegral_withDensity_eq_lintegral_mul volume h_dens_meas h_inner_meas]
  have h_lhs_simp : ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (mixtureMeasDensity P σ A y) *
        (gaussianPosteriorKernelAt hm hσ P A y) (Prod.mk y ⁻¹' s) =
      ∫⁻ x, (Prod.swap ⁻¹' s).indicator (fun p : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
          (Matrix.toEuclideanLin A p.1) S p.2)) (x, y) ∂P := by
    intro y
    have hden_pos : 0 < mixtureMeasDensity P σ A y := mixtureMeasDensity_pos hm hσ P A y
    have hcont_x : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        TauCeti.Probability.multivariateGaussianPDFReal
          (Matrix.toEuclideanLin A x) S y) :=
      (continuous_multivariateGaussianPDFReal_scalar m n σ).comp
        ((continuous_const.prodMk continuous_const).prodMk continuous_id)
    have hm_ind : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
        (Prod.mk y ⁻¹' s).indicator (fun x => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A x) S y /
            mixtureMeasDensity P σ A y)) x) :=
      (hcont_x.measurable.div_const (mixtureMeasDensity P σ A y)).ennreal_ofReal.indicator
        (measurable_prodMk_left hs)
    rw [gaussianPosteriorKernelAt_apply, gaussianPosteriorKernel_apply,
      withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs),
      ← lintegral_const_mul _ hm_ind]
    refine lintegral_congr fun x => ?_
    by_cases hxy : (y, x) ∈ s
    · have hxy' : x ∈ Prod.mk y ⁻¹' s := hxy
      have hxy'' : (x, y) ∈ Prod.swap ⁻¹' s := hxy
      simp only [Set.indicator_of_mem hxy', Set.indicator_of_mem hxy'']
      rw [← ENNReal.ofReal_mul hden_pos.le, mul_div_cancel₀ _ hden_pos.ne']
    · have hxy' : x ∉ Prod.mk y ⁻¹' s := hxy
      have hxy'' : (x, y) ∉ Prod.swap ⁻¹' s := hxy
      simp only [Set.indicator_of_notMem hxy', Set.indicator_of_notMem hxy'', mul_zero]
  simp only [Pi.mul_apply]
  rw [lintegral_congr h_lhs_simp]
  have h_ind_meas : Measurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      (Prod.swap ⁻¹' s).indicator (fun q : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
          (Matrix.toEuclideanLin A q.1) S q.2)) (p.2, p.1)) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A q.1) S q.2) :=
      (continuous_multivariateGaussianPDFReal_scalar m n σ).comp
        ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    exact (hcont.measurable.ennreal_ofReal.indicator (measurable_swap hs)).comp measurable_swap
  rw [lintegral_lintegral_swap h_ind_meas.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [gaussianMeasKernel_eq_withDensity hm hσ A x,
    withDensity_apply _ (measurable_prodMk_left (measurable_swap hs)),
    ← lintegral_indicator (measurable_prodMk_left (measurable_swap hs))]
  refine lintegral_congr fun y => ?_
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  by_cases hxy : (y, x) ∈ s
  · have hx1 : y ∈ Prod.mk x ⁻¹' (Prod.swap ⁻¹' s) := hxy
    have hx2 : (x, y) ∈ Prod.swap ⁻¹' s := hxy
    simp [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, S]
  · have hx1 : y ∉ Prod.mk x ⁻¹' (Prod.swap ⁻¹' s) := hxy
    have hx2 : (x, y) ∉ Prod.swap ⁻¹' s := hxy
    simp [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]

/-- Because `gaussianMeasKernel A σ ∘ₘ P` has strictly positive Lebesgue density everywhere on
`ℝ^m`, the explicit posterior kernel `gaussianPosteriorKernelAt hm hσ P A` agrees with
`(gaussianMeasKernel A σ)†P` `gaussianMeasKernel A σ ∘ₘ Q`-almost everywhere for *every* prior
`Q`. -/
theorem gaussianPosteriorKernelAt_ae_eq_posterior_of_prior {m n : ℕ} (hm : 1 ≤ m)
    {σ : ℝ} (hσ : 0 < σ)
    (P Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    gaussianPosteriorKernelAt hm hσ P A =ᵐ[gaussianMeasKernel A σ ∘ₘ Q]
      (gaussianMeasKernel A σ)†P := by
  have hQ_ac : gaussianMeasKernel A σ ∘ₘ Q ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    rw [bind_gaussianMeasKernel_eq_withDensity hm hσ Q A]
    exact withDensity_absolutelyContinuous _ _
  have hvol_ac : (volume : Measure (EuclideanSpace ℝ (Fin m))) ≪ gaussianMeasKernel A σ ∘ₘ P := by
    rw [bind_gaussianMeasKernel_eq_withDensity hm hσ P A]
    refine Measure.AbsolutelyContinuous.mk fun t ht hzero => ?_
    have hm_dens : Measurable (fun y => ENNReal.ofReal (mixtureMeasDensity P σ A y)) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable.ennreal_ofReal
    rw [withDensity_apply _ ht, lintegral_eq_zero_iff hm_dens] at hzero
    change ∀ᵐ y ∂(volume.restrict t), ENNReal.ofReal (mixtureMeasDensity P σ A y) = 0 at hzero
    rw [ae_restrict_iff' ht] at hzero
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hzero)
    exact fun h => (ENNReal.ofReal_pos.mpr (mixtureMeasDensity_pos hm hσ P A y)).ne' (h hy)
  exact (gaussianPosteriorKernelAt_ae_eq_posterior hm hσ P A).filter_mono
    (hQ_ac.trans hvol_ac).ae_le

/-! ### Conditional Posterior Failure Probability and Lemma B.4 -/

/-- For a fixed measurement matrix `A` and additive noise `w`, the conditional failure probability
`Pr_{x^* ~ Q, x̂ ~ K(A, A x^* + w)} [‖x^* - x̂‖ ≥ r]`. -/
def posteriorFailureProbAt {m n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  ∫ x, (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖} ∂Q

theorem posteriorFailureProbAt_def {m n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    posteriorFailureProbAt Q K A w r =
      ∫ x, (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖} ∂Q := by
  unfold posteriorFailureProbAt
  rfl

lemma measurable_kernel_tail_eval {m n : ℕ}
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsSFiniteKernel K] (r : ℝ) :
    Measurable (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) => (K q.1).real {xHat | r ≤ ‖q.2 - xHat‖}) := by
  let K' : Kernel ((Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Kernel.prodMkRight (EuclideanSpace ℝ (Fin n)) K
  let S : Set (((Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
    {u | r ≤ ‖u.1.2 - u.2‖}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const
      (continuous_norm.comp
        ((continuous_snd.comp continuous_fst).sub continuous_snd))).measurableSet
  exact (Kernel.measurable_kernel_prodMk_left (κ := K') hS).ennreal_toReal

lemma measurable_posteriorFailureProbAt_uncurry {m n : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsSFiniteKernel K] (r : ℝ) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      posteriorFailureProbAt Q K p.1 p.2 r) := by
  have hm_joint : Measurable (fun u : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n) =>
      (K (u.1.1, Matrix.toEuclideanLin u.1.1 u.2 + u.1.2)).real {xHat | r ≤ ‖u.2 - xHat‖}) := by
    have hmap : Continuous (fun u : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) =>
        ((u.1.1, Matrix.toEuclideanLin u.1.1 u.2 + u.1.2), u.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact (measurable_kernel_tail_eval K r).comp hmap.measurable
  simpa only [posteriorFailureProbAt] using
    hm_joint.stronglyMeasurable.integral_prod_right'.measurable

lemma posteriorFailureProbAt_nonneg {m n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    0 ≤ posteriorFailureProbAt Q K A w r :=
  integral_nonneg fun _ => measureReal_nonneg

lemma posteriorFailureProbAt_le_one {m n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Q]
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K]
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    posteriorFailureProbAt Q K A w r ≤ 1 := by
  unfold posteriorFailureProbAt
  have h1 : ∫ x, (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖} ∂Q ≤
      ∫ _x, (1 : ℝ) ∂Q := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (integrable_const 1)
      (ae_of_all _ fun x => ?_)
    exact measureReal_le_one
  simpa [probReal_univ] using h1

lemma integrable_posteriorFailureProbAt {m n : ℕ} (σ : ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K] (r : ℝ) :
    Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      posteriorFailureProbAt Q K p.1 p.2 r)
      ((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) :=
  Integrable.of_bound (measurable_posteriorFailureProbAt_uncurry Q K r).aestronglyMeasurable 1
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (posteriorFailureProbAt_nonneg Q K p.1 p.2 r)]
      exact posteriorFailureProbAt_le_one Q K p.1 p.2 r)

private lemma scalar_cov_inv_eq {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      ((m : ℝ) / σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  have hmul : (σ ^ 2 / (m : ℝ)) * ((m : ℝ) / σ ^ 2) = 1 := by
    field_simp [hm_pos.ne', hσ.ne']
  rw [hmul, one_smul]

private lemma scalar_gaussianPDFReal_sub_le_exp_mul {m : ℕ} (hm : 1 ≤ m) {σ ε : ℝ}
    (hσ : 0 < σ)
    {u w' : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 2 * ε) (hw : ‖w' - u‖ ≤ 2 * σ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) (w' - u) ≤
      Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) w' := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hinv := scalar_cov_inv_eq hm hσ
  have hquad : ∀ z : EuclideanSpace ℝ (Fin m),
      ⟪z, S⁻¹.toEuclideanLin z⟫ = ((m : ℝ) / σ ^ 2) * ‖z‖ ^ 2 := by
    intro z
    have hlin : S⁻¹.toEuclideanLin z = ((m : ℝ) / σ ^ 2) • z := by
      simp [S, hinv, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpdf : ∀ z : EuclideanSpace ℝ (Fin m),
      TauCeti.Probability.multivariateGaussianPDFReal 0 S z =
        ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-((m : ℝ) / σ ^ 2) * ‖z‖ ^ 2 / 2) := by
    intro z
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hquad z]
    congr 2
    ring
  have h_pref_nn :
      0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (scalar_cov_posDef hm (by positivity)).det_pos.le _)
  have h_diff_sq : ‖w'‖ ^ 2 - ‖w' - u‖ ^ 2 ≤ 4 * ε * (ε + 2 * σ) := by
    have h_eq : w' = (w' - u) + u := by abel
    have h_expand : ‖w'‖ ^ 2 = ‖w' - u‖ ^ 2 + 2 * ⟪w' - u, u⟫ + ‖u‖ ^ 2 := by
      conv_lhs => rw [h_eq, @norm_add_sq_real]
    have h_cs : ⟪w' - u, u⟫ ≤ ‖w' - u‖ * ‖u‖ := real_inner_le_norm _ _
    have h_prod : ‖w' - u‖ * ‖u‖ ≤ (2 * σ) * (2 * ε) :=
      mul_le_mul hw hu (norm_nonneg _) (by positivity)
    have h_sq : ‖u‖ ^ 2 ≤ (2 * ε) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu 2
    linarith
  have h_exp_le :
      Real.exp (-((m : ℝ) / σ ^ 2) * ‖w' - u‖ ^ 2 / 2) ≤
        Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
          Real.exp (-((m : ℝ) / σ ^ 2) * ‖w'‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) / (2 * σ ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h_diff_sq hm_nn
    have h1 : -((m : ℝ) / σ ^ 2) * ‖w' - u‖ ^ 2 / 2 - -((m : ℝ) / σ ^ 2) * ‖w'‖ ^ 2 / 2 =
        ((m : ℝ) / (2 * σ ^ 2)) * (‖w'‖ ^ 2 - ‖w' - u‖ ^ 2) := by ring
    have h2 : ((m : ℝ) / (2 * σ ^ 2)) * (4 * ε * (ε + 2 * σ)) =
        4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2) := by ring
    linarith
  rw [hpdf (w' - u), hpdf w']
  calc
    ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-((m : ℝ) / σ ^ 2) * ‖w' - u‖ ^ 2 / 2)
        ≤ ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
              Real.exp (-((m : ℝ) / σ ^ 2) * ‖w'‖ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h_exp_le h_pref_nn
    _ = Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
          (((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-((m : ℝ) / σ ^ 2) * ‖w'‖ ^ 2 / 2)) := by ring

private lemma gaussianMatrix_mulVec_tail_le {m n : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ ε) :
    (gaussianMatrixMeasure m n).real {A | 2 * ε < ‖Matrix.toEuclideanLin A v‖} ≤
      (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_law : (gaussianMatrixMeasure m n).map (fun A => Matrix.toEuclideanLin A v) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (fun g => (‖v‖ / Real.sqrt m) • g) := by
    rw [gaussianMatrixMeasure_mulVec_law hm v]
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one 0 (‖v‖ / Real.sqrt m)
    have hsq : (‖v‖ / Real.sqrt m) ^ 2 = ‖v‖ ^ 2 / (m : ℝ) := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]
    simpa only [smul_zero, zero_add, hsq, multivariateGaussian_zero_one] using hmap.symm
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | 2 * ε < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeas_lin : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => Matrix.toEuclideanLin A v) :=
    measurable_toEuclideanLin_apply v
  rw [show {A : Matrix (Fin m) (Fin n) ℝ | 2 * ε < ‖Matrix.toEuclideanLin A v‖} =
      (fun A => Matrix.toEuclideanLin A v) ⁻¹' {z | 2 * ε < ‖z‖} from rfl,
    Measure.real, ← Measure.map_apply hmeas_lin hs, h_law,
    Measure.map_apply (measurable_const_smul _) hs, ← Measure.real]
  by_cases hv0 : ‖v‖ = 0
  · have h_empty : (fun g : EuclideanSpace ℝ (Fin m) => (‖v‖ / Real.sqrt m) • g) ⁻¹'
        {z | 2 * ε < ‖z‖} = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        hv0, zero_div, zero_smul, norm_zero]
      linarith
    rw [h_empty, measureReal_empty]
    positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
    have hsub : (fun g : EuclideanSpace ℝ (Fin m) => (‖v‖ / Real.sqrt m) • g) ⁻¹'
        {z | 2 * ε < ‖z‖} ⊆ {g : EuclideanSpace ℝ (Fin m) | 4 * (m : ℝ) ≤ ‖g‖ ^ 2} := by
      intro g hg
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul,
        Real.norm_of_nonneg (div_nonneg hv_pos.le (Real.sqrt_nonneg _))] at hg ⊢
      have hsq : (2 * ε) ^ 2 < ((‖v‖ / Real.sqrt m) * ‖g‖) ^ 2 := sq_lt_sq' (by linarith) hg
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hm_pos.le] at hsq
      have hmul : (2 * ε) ^ 2 * (m : ℝ) < ‖v‖ ^ 2 * ‖g‖ ^ 2 := by
        have := mul_lt_mul_of_pos_right hsq hm_pos
        have hrew : (‖v‖ ^ 2 / (m : ℝ) * ‖g‖ ^ 2) * (m : ℝ) = ‖v‖ ^ 2 * ‖g‖ ^ 2 := by
          field_simp [hm_pos.ne']
        linarith
      have hv_sq : ‖v‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hv_pos.le hv 2
      have hle : 4 * (m : ℝ) * ‖v‖ ^ 2 ≤ 4 * (m : ℝ) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq (by positivity)
      have hlt : 4 * (m : ℝ) * ‖v‖ ^ 2 < ‖g‖ ^ 2 * ‖v‖ ^ 2 := by linarith
      exact (lt_of_mul_lt_mul_right hlt (sq_nonneg ‖v‖)).le
    have htail := stdGaussian_norm_sq_upper_tail m (t := 4) (by norm_num)
    norm_num at htail
    exact (measureReal_mono hsub).trans htail

private lemma gaussianNoise_tail_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianNoiseMeasure m σ).real {w | 2 * σ < ‖w‖} ≤ (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_law : gaussianNoiseMeasure m σ =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun g => (σ / Real.sqrt m) • g) := by
    rw [gaussianNoiseMeasure_def]
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one 0 (σ / Real.sqrt m)
    have hsq : (σ / Real.sqrt m) ^ 2 = σ ^ 2 / (m : ℝ) := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]
    simpa only [smul_zero, zero_add, hsq, multivariateGaussian_zero_one] using hmap.symm
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | 2 * σ < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [h_law, Measure.real, Measure.map_apply (measurable_const_smul _) hs, ← Measure.real]
  have hsub : (fun g : EuclideanSpace ℝ (Fin m) => (σ / Real.sqrt m) • g) ⁻¹' {z | 2 * σ < ‖z‖} ⊆
      {g : EuclideanSpace ℝ (Fin m) | 4 * (m : ℝ) ≤ ‖g‖ ^ 2} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul,
      Real.norm_of_nonneg (div_nonneg hσ.le (Real.sqrt_nonneg _))] at hg ⊢
    have hsq : (2 * σ) ^ 2 < ((σ / Real.sqrt m) * ‖g‖) ^ 2 := sq_lt_sq' (by linarith) hg
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hm_pos.le] at hsq
    have hmul : 4 * (m : ℝ) * σ ^ 2 < ‖g‖ ^ 2 * σ ^ 2 := by
      have := mul_lt_mul_of_pos_right hsq hm_pos
      have hrew : (σ ^ 2 / (m : ℝ) * ‖g‖ ^ 2) * (m : ℝ) = ‖g‖ ^ 2 * σ ^ 2 := by
        field_simp [hm_pos.ne']
      linarith
    exact (lt_of_mul_lt_mul_right hmul (sq_nonneg σ)).le
  have htail := stdGaussian_norm_sq_upper_tail m (t := 4) (by norm_num)
  norm_num at htail
  exact (measureReal_mono hsub).trans htail

private lemma pointwise_transfer_of_dist_le {m n : ℕ} (hm : 1 ≤ m) {ε σ d : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ)
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K]
    {x z : EuclideanSpace ℝ (Fin n)} (hxz : ‖x - z‖ ≤ ε) :
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | d + ε ≤ ‖x - xHat‖}
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) ≤
      2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) +
        Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
          ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
            (K (p.1, Matrix.toEuclideanLin p.1 z + p.2)).real {zHat | d ≤ ‖z - zHat‖}
            ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) := by
  let μA := gaussianMatrixMeasure m n
  let μW := gaussianNoiseMeasure m σ
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  let v : EuclideanSpace ℝ (Fin n) := x - z
  let φ : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun A y =>
    (K (A, y)).real {zHat | d ≤ ‖z - zHat‖}
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have hcont : Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) =>
        (q, z)) := continuous_id.prodMk continuous_const
    exact (measurable_kernel_tail_eval K d).comp hcont.measurable
  have hφ_nn : ∀ A y, 0 ≤ φ A y := fun _ _ => measureReal_nonneg
  have hφ_le1 : ∀ A y, φ A y ≤ 1 := fun _ _ => measureReal_le_one
  have h_tri : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)),
      (K (A, y)).real {xHat | d + ε ≤ ‖x - xHat‖} ≤ φ A y := by
    intro A y
    refine measureReal_mono fun xHat hxHat => ?_
    change d + ε ≤ ‖x - xHat‖ at hxHat
    change d ≤ ‖z - xHat‖
    have htr : ‖x - xHat‖ ≤ ‖x - z‖ + ‖z - xHat‖ := norm_sub_le_norm_sub_add_norm_sub x z xHat
    linarith
  let G : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | ‖Matrix.toEuclideanLin p.1 v‖ ≤ 2 * ε ∧ ‖p.2‖ ≤ 2 * σ}
  have hG_meas : MeasurableSet G := by
    have h1 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        ‖Matrix.toEuclideanLin p.1 v‖) :=
      continuous_norm.comp
        ((continuous_toEuclideanLin_uncurry m n).comp (continuous_fst.prodMk continuous_const))
    have h2 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        ‖p.2‖) := continuous_norm.comp continuous_snd
    exact (isClosed_le h1 continuous_const).measurableSet.inter
      (isClosed_le h2 continuous_const).measurableSet
  have h_lhs_meas : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | d + ε ≤ ‖x - xHat‖}) := by
    have hm_map : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        ((p.1, Matrix.toEuclideanLin p.1 x + p.2), x)) :=
      (continuous_fst.prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          (continuous_fst.prodMk continuous_const)).add continuous_snd)).prodMk continuous_const
    exact (measurable_kernel_tail_eval K (d + ε)).comp hm_map.measurable
  have h_lhs_int : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | d + ε ≤ ‖x - xHat‖})
      (μA.prod μW) :=
    Integrable.of_bound h_lhs_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_φx_meas : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) := by
    have hm_map : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        (p.1, Matrix.toEuclideanLin p.1 x + p.2)) :=
      continuous_fst.prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          (continuous_fst.prodMk continuous_const)).add continuous_snd)
    exact hφ_meas.comp hm_map.measurable
  have h_φz_meas : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      φ p.1 (Matrix.toEuclideanLin p.1 z + p.2)) := by
    have hm_map : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        (p.1, Matrix.toEuclideanLin p.1 z + p.2)) :=
      continuous_fst.prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          (continuous_fst.prodMk continuous_const)).add continuous_snd)
    exact hφ_meas.comp hm_map.measurable
  have h_φx_int : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (μA.prod μW) :=
    Integrable.of_bound h_φx_meas.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hφ_nn _ _)]; exact hφ_le1 _ _)
  have h_φz_int : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
      φ p.1 (Matrix.toEuclideanLin p.1 z + p.2)) (μA.prod μW) :=
    Integrable.of_bound h_φz_meas.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hφ_nn _ _)]; exact hφ_le1 _ _)
  have h_bad_int : Integrable (Gᶜ.indicator (fun _ => (1 : ℝ))) (μA.prod μW) :=
    (integrable_const (1 : ℝ)).indicator hG_meas.compl
  have h_good_int : Integrable (G.indicator fun p =>
      φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (μA.prod μW) :=
    h_φx_int.indicator hG_meas
  have h_step1 : ∫ p, (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real
        {xHat | d + ε ≤ ‖x - xHat‖} ∂(μA.prod μW) ≤
      ∫ p, Gᶜ.indicator (fun _ => (1 : ℝ)) p ∂(μA.prod μW) +
        ∫ p, G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) p ∂(μA.prod μW) := by
    rw [← integral_add h_bad_int h_good_int]
    refine integral_mono h_lhs_int (h_bad_int.add h_good_int) fun p => ?_
    refine (h_tri p.1 (Matrix.toEuclideanLin p.1 x + p.2)).trans ?_
    by_cases hp : p ∈ G
    · simp [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
    · have hpc : p ∈ Gᶜ := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hpc, add_zero]
      exact hφ_le1 _ _
  have h_bad_bound : ∫ p, Gᶜ.indicator (fun _ => (1 : ℝ)) p ∂(μA.prod μW) ≤
      2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) := by
    rw [integral_indicator hG_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
    let B₁ : Set (Matrix (Fin m) (Fin n) ℝ) := {A | 2 * ε < ‖Matrix.toEuclideanLin A v‖}
    let B₂ : Set (EuclideanSpace ℝ (Fin m)) := {w | 2 * σ < ‖w‖}
    have hB₁ : MeasurableSet B₁ := by
      have hc : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ => ‖Matrix.toEuclideanLin A v‖) :=
        continuous_norm.comp
          ((continuous_toEuclideanLin_uncurry m n).comp (continuous_id.prodMk continuous_const))
      exact (isOpen_lt continuous_const hc).measurableSet
    have hB₂ : MeasurableSet B₂ := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hsub : Gᶜ ⊆ (B₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ B₂) := by
      rintro ⟨A, w⟩ hAw
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_and_or, not_le] at hAw
      rcases hAw with h1 | h2
      · exact Or.inl ⟨h1, trivial⟩
      · exact Or.inr ⟨trivial, h2⟩
    calc
      (μA.prod μW).real Gᶜ
          ≤ (μA.prod μW).real ((B₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ B₂)) := measureReal_mono hsub
      _ ≤ (μA.prod μW).real (B₁ ×ˢ Set.univ) + (μA.prod μW).real (Set.univ ×ˢ B₂) :=
        measureReal_union_le _ _
      _ = μA.real B₁ + μW.real B₂ := by
        simp [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul]
      _ ≤ (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) + (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) :=
        add_le_add (gaussianMatrix_mulVec_tail_le hm hε hxz) (gaussianNoise_tail_le hm hσ)
      _ = 2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) := by ring
  let C : ℝ := Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2))
  have hC_nn : 0 ≤ C := Real.exp_nonneg _
  have h_good_bound : ∫ p, G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) p
        ∂(μA.prod μW) ≤
      C * ∫ p, φ p.1 (Matrix.toEuclideanLin p.1 z + p.2) ∂(μA.prod μW) := by
    rw [integral_prod _ h_good_int, integral_prod _ h_φz_int, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun A => integral_nonneg fun w => ?_)
      ((h_φz_int.integral_prod_left).const_mul C) (ae_of_all _ fun A => ?_)
    · exact Set.indicator_nonneg (fun p _ => hφ_nn p.1 (Matrix.toEuclideanLin p.1 x + p.2)) _
    · dsimp only
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hW_dens : μW = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S) := by
        dsimp only [μW, S]
        rw [gaussianNoiseMeasure_def]
        exact TauCeti.Probability.multivariateGaussian_eq_withDensity
          (scalar_cov_posDef hm (by positivity)) 0
      let u := Matrix.toEuclideanLin A v
      have hx_eq : Matrix.toEuclideanLin A x = Matrix.toEuclideanLin A z + u := by
        dsimp only [u, v]
        rw [map_sub, add_sub_cancel]
      have h_lhs_w : (∫ w, G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2))
            (A, w) ∂μW) =
          ∫ w, (G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (A, w)) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S w ∂volume := by
        rw [hW_dens, integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
          (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
      have h_rhs_w : (∫ w, φ A (Matrix.toEuclideanLin A z + w) ∂μW) =
          ∫ w, φ A (Matrix.toEuclideanLin A z + w) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S w ∂volume := by
        rw [hW_dens, integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
          (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
      rw [h_lhs_w, h_rhs_w, ← integral_const_mul]
      rw [← MeasureTheory.integral_sub_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (fun w => (G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (A, w)) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S w) u]
      have hint_L : Integrable (fun w' =>
          (G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (A, w' - u)) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S (w' - u)) volume := by
        have h_meas_slice : Measurable (fun w =>
            G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (A, w)) :=
          (h_φx_meas.indicator hG_meas).comp (measurable_const.prodMk measurable_id)
        have hint_μW : Integrable (fun w =>
            G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (A, w)) μW :=
          Integrable.of_bound h_meas_slice.aestronglyMeasurable 1 (ae_of_all _ fun w => by
            by_cases hw : (A, w) ∈ G
            · simp only [Set.indicator_of_mem hw, Real.norm_of_nonneg (hφ_nn _ _)]
              exact hφ_le1 _ _
            · simp [Set.indicator_of_notMem hw])
        rw [hW_dens, integrable_withDensity_iff_integrable_smul₀'
          (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S).aemeasurable
          (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
          at hint_μW
        have hint_vol : Integrable (fun w =>
            G.indicator (fun p => φ p.1 (Matrix.toEuclideanLin p.1 x + p.2)) (A, w) *
              TauCeti.Probability.multivariateGaussianPDFReal 0 S w) volume := by
          refine hint_μW.congr (ae_of_all _ fun w => ?_)
          dsimp only
          rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
        exact (measurePreserving_sub_right
          (volume : Measure (EuclideanSpace ℝ (Fin m))) u).integrable_comp_emb
          (MeasurableEquiv.subRight u).measurableEmbedding |>.mpr hint_vol
      have hint_R : Integrable (fun w' =>
          C * (φ A (Matrix.toEuclideanLin A z + w') *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S w')) volume := by
        have hint_μW : Integrable (fun w => φ A (Matrix.toEuclideanLin A z + w)) μW :=
          Integrable.of_bound
            (h_φz_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
            (ae_of_all _ fun w => by
              rw [Real.norm_of_nonneg (hφ_nn _ _)]; exact hφ_le1 _ _)
        rw [hW_dens, integrable_withDensity_iff_integrable_smul₀'
            (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S).aemeasurable
            (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
          at hint_μW
        have hint_vol : Integrable (fun w => φ A (Matrix.toEuclideanLin A z + w) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S w) volume := by
          refine hint_μW.congr (ae_of_all _ fun w => ?_)
          dsimp only
          rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
        exact hint_vol.const_mul C
      refine integral_mono hint_L hint_R fun w' => ?_
      by_cases hw' : (A, w' - u) ∈ G
      · have hw_G : ‖u‖ ≤ 2 * ε ∧ ‖w' - u‖ ≤ 2 * σ := hw'
        have hadd : Matrix.toEuclideanLin A x + (w' - u) = Matrix.toEuclideanLin A z + w' := by
          rw [hx_eq]
          abel
        simp only [Set.indicator_of_mem hw', hadd]
        have hpdf_le := scalar_gaussianPDFReal_sub_le_exp_mul hm hσ hw_G.1 hw_G.2
        have hmul := mul_le_mul_of_nonneg_left hpdf_le (hφ_nn A (Matrix.toEuclideanLin A z + w'))
        dsimp only [C, S] at *
        linarith
      · simp only [Set.indicator_of_notMem hw', zero_mul]
        exact mul_nonneg hC_nn (mul_nonneg (hφ_nn _ _)
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))
  simpa only [μA, μW, C, φ] using h_step1.trans (add_le_add h_bad_bound h_good_bound)

/-- General kernel form of Lemma B.4 (`\label{lemma: ajil3}`, Appendix B.1, `main.tex:974-989`):
for any distributions `R, P` on `ℝ^n` with `W_∞(R, P) ≤ ε` (`ε ≥ 0`), any `m ≥ 1`, `σ > 0`, `d : ℝ`,
and any jointly measurable Markov kernel
`K : Kernel (Matrix (Fin m) (Fin n) ℝ × ℝ^m) ℝ^n`,
`E_{A, w}[Pr_{x^* ~ R, x̂ ~ K(A, A x^* + w)}[‖x^* - x̂‖ ≥ d + ε]]`
`≤ 2 * (4 * exp (-3))^(m / 2) +`
`exp(4 ε (ε + 2 σ) m / (2 σ^2)) * E_{A, w}[Pr_{z^* ~ P, ẑ ~ K(A, A z^* + w)}[‖z^* - ẑ‖ ≥ d]]`. -/
theorem wassersteinInf_posterior_transfer_kernel {m n : ℕ} (hm : 1 ≤ m)
    {ε σ d : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (R P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (hW : TauCeti.wassersteinEDist ⊤ R P ≤ ENNReal.ofReal ε)
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K] :
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt R K p.1 p.2 (d + ε)
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) ≤
      2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) +
        Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
          ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
            posteriorFailureProbAt P K p.1 p.2 d
            ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) := by
  obtain ⟨Γ, hΓ_prob, hΓ_coup, hΓ_ae⟩ :=
    exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le hε hW
  let μAW := (gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)
  let B := 2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2)
  let C := Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2))
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
      (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | d + ε ≤ ‖x - xHat‖} ∂μAW
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
      (K (p.1, Matrix.toEuclideanLin p.1 z + p.2)).real {zHat | d ≤ ‖z - zHat‖} ∂μAW
  have h_joint_meas : ∀ (r : ℝ), Measurable (fun q : (Matrix (Fin m) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) =>
      (K (q.1.1, Matrix.toEuclideanLin q.1.1 q.2 + q.1.2)).real {xHat | r ≤ ‖q.2 - xHat‖}) := by
    intro r
    have hmap : Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) =>
        ((q.1.1, Matrix.toEuclideanLin q.1.1 q.2 + q.1.2), q.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact (measurable_kernel_tail_eval K r).comp hmap.measurable
  have h_joint_int : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] (r : ℝ),
      Integrable (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin n) =>
        (K (q.1.1, Matrix.toEuclideanLin q.1.1 q.2 + q.1.2)).real {xHat | r ≤ ‖q.2 - xHat‖})
        (μAW.prod Q) := by
    intro Q _ r
    refine Integrable.of_bound (h_joint_meas r).aestronglyMeasurable 1 (ae_of_all _ fun _ => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hf_int_R : Integrable f R := by
    simpa only [f] using (h_joint_int R (d + ε)).integral_prod_right
  have hg_int_P : Integrable g P := by
    simpa only [g] using (h_joint_int P d).integral_prod_right
  have h_swap_R : ∫ p, posteriorFailureProbAt R K p.1 p.2 (d + ε) ∂μAW = ∫ x, f x ∂R := by
    simpa only [posteriorFailureProbAt, f] using
      (integral_prod _ (h_joint_int R (d + ε))).symm.trans
        (integral_prod_symm _ (h_joint_int R (d + ε)))
  have h_swap_P : ∫ p, posteriorFailureProbAt P K p.1 p.2 d ∂μAW = ∫ z, g z ∂P := by
    simpa only [posteriorFailureProbAt, g] using
      (integral_prod _ (h_joint_int P d)).symm.trans
        (integral_prod_symm _ (h_joint_int P d))
  have hf_int_Γ : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f q.1) Γ := by
    rw [← hΓ_coup.fst_eq, Measure.fst] at hf_int_R
    exact hf_int_R.comp_measurable measurable_fst
  have hg_int_Γ : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      B + C * g q.2) Γ := by
    rw [← hΓ_coup.snd_eq, Measure.snd] at hg_int_P
    exact (integrable_const B).add ((hg_int_P.comp_measurable measurable_snd).const_mul C)
  have h_ae_ineq : ∀ᵐ q ∂Γ, f q.1 ≤ B + C * g q.2 := by
    filter_upwards [hΓ_ae] with q hq
    exact pointwise_transfer_of_dist_le hm hε hσ K (by simpa [dist_eq_norm] using hq)
  have h_mono := integral_mono_ae hf_int_Γ hg_int_Γ h_ae_ineq
  have h_eq1 : (∫ q, f q.1 ∂Γ) = ∫ x, f x ∂R := by
    rw [← hΓ_coup.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable
      (h_joint_meas (d + ε)).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable]
  have h_eq2 : (∫ q, (B + C * g q.2) ∂Γ) = B + C * ∫ z, g z ∂P := by
    have hg_meas : Measurable g :=
      (h_joint_meas d).stronglyMeasurable.integral_prod_left'.measurable
    have hg_int_Γ2 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        g q.2) Γ := by
      rw [← hΓ_coup.snd_eq, Measure.snd] at hg_int_P
      exact hg_int_P.comp_measurable measurable_snd
    rw [integral_add (integrable_const B) (hg_int_Γ2.const_mul C), integral_const,
      integral_const_mul, probReal_univ, one_smul]
    congr 2
    rw [← hΓ_coup.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable
      hg_meas.aestronglyMeasurable]
  rw [h_swap_R, h_swap_P, ← h_eq1, ← h_eq2]
  exact h_mono

/-- Lemma B.4 (`\label{lemma: ajil3}`, Appendix B.1, `main.tex:974-989`), specialized to the
Gaussian Bayes posterior `gaussianPosteriorKernel hm hσ P`. -/
theorem wassersteinInf_posterior_transfer {m n : ℕ} (hm : 1 ≤ m)
    {ε σ d : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (R P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (hW : TauCeti.wassersteinEDist ⊤ R P ≤ ENNReal.ofReal ε) :
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt R (gaussianPosteriorKernel hm hσ P) p.1 p.2 (d + ε)
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) ≤
      2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) +
        Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
          ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
            posteriorFailureProbAt P (gaussianPosteriorKernel hm hσ P) p.1 p.2 d
            ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) :=
  wassersteinInf_posterior_transfer_kernel hm hε hσ R P hW (gaussianPosteriorKernel hm hσ P)

private lemma measurable_tail_eval_slice {m n : ℕ}
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsSFiniteKernel K] (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (K (A, Matrix.toEuclideanLin A p.1 + p.2)).real {xHat | r ≤ ‖p.1 - xHat‖}) := by
  have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      ((A, Matrix.toEuclideanLin A p.1 + p.2), p.1)) :=
    (continuous_const.prodMk
      ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp continuous_fst |>.add
        continuous_snd)).prodMk continuous_fst
  exact (measurable_kernel_tail_eval K r).comp hmap.measurable

private lemma measurable_tail_eval_y {m n : ℕ}
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsSFiniteKernel K] (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin m) =>
      (K (A, y)).real {xHat | r ≤ ‖x - xHat‖}) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) => ((A, y), x)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  exact (measurable_kernel_tail_eval K r).comp hcont.measurable

/-- Equivalence between noise-space integration against `gaussianPosteriorKernel hm hσ P` and
measurement-space integration against Mathlib's abstract posterior `(gaussianMeasKernel A σ)†P` for
every fixed measurement matrix `A` and arbitrary prior `Q`. -/
theorem integral_noise_posteriorFailureProbAt_eq_posterior {m n : ℕ} (hm : 1 ≤ m)
    {σ : ℝ} (hσ : 0 < σ)
    (P Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ) :
    ∫ w, posteriorFailureProbAt Q (gaussianPosteriorKernel hm hσ P) A w r
        ∂(gaussianNoiseMeasure m σ) =
      ∫ x, ∫ y, (((gaussianMeasKernel A σ)†P) y).real {xHat | r ≤ ‖x - xHat‖}
        ∂(gaussianMeasKernel A σ x) ∂Q := by
  have h_joint_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (gaussianPosteriorKernel hm hσ P (A, Matrix.toEuclideanLin A p.1 + p.2)).real
        {xHat | r ≤ ‖p.1 - xHat‖}) :=
    measurable_tail_eval_slice (gaussianPosteriorKernel hm hσ P) A r
  have h_joint_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (gaussianPosteriorKernel hm hσ P (A, Matrix.toEuclideanLin A p.1 + p.2)).real
        {xHat | r ≤ ‖p.1 - xHat‖})
      (Q.prod (gaussianNoiseMeasure m σ)) :=
    Integrable.of_bound h_joint_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [show ∫ w, posteriorFailureProbAt Q (gaussianPosteriorKernel hm hσ P) A w r
        ∂(gaussianNoiseMeasure m σ) =
      ∫ w, ∫ x, (gaussianPosteriorKernel hm hσ P (A, Matrix.toEuclideanLin A x + w)).real
        {xHat | r ≤ ‖x - xHat‖} ∂Q ∂(gaussianNoiseMeasure m σ) from rfl]
  rw [← integral_prod_symm _ h_joint_int, integral_prod _ h_joint_int]
  refine integral_congr_ae ?_
  have h_ae_comp := gaussianPosteriorKernelAt_ae_eq_posterior_of_prior hm hσ P Q A
  have h_snd : ∀ᵐ q ∂(Q ⊗ₘ gaussianMeasKernel A σ),
      gaussianPosteriorKernelAt hm hσ P A q.2 = ((gaussianMeasKernel A σ)†P) q.2 := by
    have hae_map : ∀ᵐ y ∂((Q ⊗ₘ gaussianMeasKernel A σ).map Prod.snd),
        gaussianPosteriorKernelAt hm hσ P A y = ((gaussianMeasKernel A σ)†P) y := by
      change ∀ᵐ y ∂(Q ⊗ₘ gaussianMeasKernel A σ).snd,
        gaussianPosteriorKernelAt hm hσ P A y = ((gaussianMeasKernel A σ)†P) y
      rw [Measure.snd_compProd]
      exact h_ae_comp
    exact ae_of_ae_map measurable_snd.aemeasurable hae_map
  have h_ae_x : ∀ᵐ x ∂Q, ∀ᵐ y ∂(gaussianMeasKernel A σ x),
      gaussianPosteriorKernelAt hm hσ P A y = ((gaussianMeasKernel A σ)†P) y :=
    Measure.ae_ae_of_ae_compProd h_snd
  filter_upwards [h_ae_x] with x hx
  have hmap_law : gaussianMeasKernel A σ x =
      (gaussianNoiseMeasure m σ).map (fun w => w + Matrix.toEuclideanLin A x) := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m))
      (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ σ ^ 2 / m))
      (1 : Matrix (Fin m) (Fin m) ℝ) (Matrix.toEuclideanLin A x)
    have h1 : ∀ z : EuclideanSpace ℝ (Fin m),
        Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) z = z := fun z => by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simp only [h1, one_mul, Matrix.transpose_one, mul_one, zero_add] at hmap
    rw [gaussianMeasKernel_apply, gaussianNoiseMeasure_def]
    exact hmap.symm
  have hmeas_y : Measurable (fun y : EuclideanSpace ℝ (Fin m) =>
      (gaussianPosteriorKernel hm hσ P (A, y)).real {xHat | r ≤ ‖x - xHat‖}) :=
    measurable_tail_eval_y (gaussianPosteriorKernel hm hσ P) A x r
  simp_rw [add_comm (Matrix.toEuclideanLin A x)]
  rw [← integral_map (by fun_prop) hmeas_y.aestronglyMeasurable, ← hmap_law]
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  change (gaussianPosteriorKernelAt hm hσ P A y).real {xHat | r ≤ ‖x - xHat‖} = _
  rw [hy]

end Papers.arxiv_2108_01368
