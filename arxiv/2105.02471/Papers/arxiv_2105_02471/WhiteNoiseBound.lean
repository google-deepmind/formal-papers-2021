module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhroshekhar Ghosh, Meixia Lin, Dongfang
   Sun, "Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets",
   arXiv:2105.02471 (v2), https://arxiv.org/abs/2105.02471, DOI:
   https://doi.org/10.1109/TSP.2022.3153596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties under
   Section 4(b) of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GenericChaining.Supremum
public import PaperLib.Probability.LogSobolev.Gaussian
public import Papers.arxiv_2105_02471.WhiteNoiseChaining

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# High-Probability Supremum Bound for the White Noise Gabor Spectrogram (Theorem 1)

This module formalizes Theorem 1 (``, Section 3.2 and
Section 7.3) of Ghosh, Lin, and Sun (`arXiv:2105.02471v2`) under standard Lean axioms:

1. **Sub-Gaussian MGF Limit and Increment Bounds (`hasSubgaussianMGF_gaborRealComp_sub`)**:
   proves via Gaussian Lipschitz concentration on finite Hermite truncations and Fatou's lemma
   that the four real components `±ℱ_R[ξ](z), ±ℱ_I[ξ](z)` of the white noise Gabor field have
   sub-Gaussian increments with variance proxy `d(z, w)²`.
2. **Expected Supremum via Generic Chaining (`whiteNoiseBoundConst`,
   `integrable_and_integral_sSup_gaborRealComp_le`)**:
   combines `ProbabilityTheory.integral_sSup_le_six_mul_gamma2_of_separable_centered` with
   `gamma2_gaborBox_le` to establish `𝔼[sup_{z ∈ 𝔹_L} V(z)] ≤ 14 K √(log L)` for `L ≥ π`.
3. **Borell–TIS Concentration and Main Tail Bound (`boundedness_whiteNoise`)**:
   lifts finite-grid / finite-Hermite Gaussian Lipschitz concentration (`σ²(z) = π`) to
   `sup_{z ∈ 𝔹_L} V(z)` and proves
   `ℙ[sup_{z ∈ 𝔹_L} |ℱ[ξ](z)| ≤ √2 (14 K + τ) √(log L)] ≥ 1 - 4 exp(-(τ² / (2π)) log L)`
   for all `L ≥ π` and `τ > 0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. Sub-Gaussian MGF Stability and Finite-Dimensional Gaussian Lipschitz Concentration -/

private lemma hasSubgaussianMGF_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ≥0}
    {X_n : ℕ → Ω → ℝ} {X : Ω → ℝ} (hX_meas : Measurable X)
    (hsub : ∀ n : ℕ, HasSubgaussianMGF (X_n n) v μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X_n n ω) atTop (𝓝 (X ω))) :
    HasSubgaussianMGF X v μ := by
  have hlint : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((v : ℝ) * t ^ 2 / 2)) := by
    intro t
    have hae_liminf : (fun ω ↦ ENNReal.ofReal (Real.exp (t * X ω))) =ᵐ[μ]
        fun ω ↦ liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (t * X_n n ω))) atTop := by
      filter_upwards [hlim] with ω hω
      have hcont : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (t * X_n n ω))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (t * X ω)))) :=
        (ENNReal.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp
          hω
      exact hcont.liminf_eq.symm
    rw [lintegral_congr_ae hae_liminf]
    have hmeas_seq : ∀ n : ℕ,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (t * X_n n ω))) μ := fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hsub n).integrable_exp_mul t).aemeasurable
    refine (lintegral_liminf_le' hmeas_seq).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    have hint_n := (hsub n).integrable_exp_mul t
    have hmgf_n := (hsub n).mgf_le t
    dsimp only [mgf] at hmgf_n
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmgf_n
  have hint_X : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun t ↦ by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul hX_meas)).aestronglyMeasurable, ?_⟩
    have hnorm_eq : (fun ω ↦ (‖Real.exp (t * X ω)‖ₑ : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal (Real.exp (t * X ω)) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [HasFiniteIntegral, hnorm_eq]
    exact lt_of_le_of_lt (hlint t) ENNReal.ofReal_lt_top
  refine ⟨hint_X, fun t ↦ ?_⟩
  have hl := hlint t
  dsimp only [mgf]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_X t)
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hl

private lemma lipschitzWith_linear_euclideanSpace {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {v : ℝ} (_hv0 : 0 ≤ v) (hv : ∑ i : ι, a i ^ 2 ≤ v) :
    LipschitzWith (Real.sqrt v).toNNReal
      (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, a i * x.ofLp i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  have hdiff : ∑ i : ι, a i * x.ofLp i - ∑ i : ι, a i * y.ofLp i =
      @inner ℝ (EuclideanSpace ℝ ι) _ u (x - y) := by
    rw [PiLp.inner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖@inner ℝ (EuclideanSpace ℝ ι) _ u (x - y)‖
      ≤ ‖u‖ * ‖x - y‖ := norm_inner_le_norm u (x - y)
    _ ≤ Real.sqrt v * dist x y := by
        rw [dist_eq_norm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine Real.le_sqrt_of_sq_le ?_
        rw [EuclideanSpace.norm_sq_eq]
        simpa [u, Real.norm_eq_abs, sq_abs] using hv

private lemma lipschitzWith_finset_sup' {α : Type*} [PseudoMetricSpace α] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) {K : ℝ≥0} {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, LipschitzWith K (g i)) :
    LipschitzWith K (fun x : α ↦ s.sup' hs (fun i ↦ g i x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, abs_le]
  have hone : ∀ a b : α, s.sup' hs (fun i ↦ g i a) - s.sup' hs (fun i ↦ g i b) ≤
      (K : ℝ) * dist a b := fun a b ↦ by
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i hi
    have hstep : g i a ≤ g i b + (K : ℝ) * dist a b := by
      have hd := (hg i hi).dist_le_mul a b
      rw [Real.dist_eq, abs_le] at hd
      linarith
    have hsup := Finset.le_sup' (fun j ↦ g j b) hi
    linarith
  refine ⟨?_, hone x y⟩
  have hrev := hone y x
  rw [dist_comm] at hrev
  linarith

private lemma hasSubgaussianMGF_linear_infinitePi (a : ℕ → ℝ) (M : ℕ)
    {v : ℝ} (hv0 : 0 ≤ v) (hv : ∑ k ∈ Finset.range M, a k ^ 2 ≤ v) :
    HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range M, a k * ω k) v.toNNReal
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) := by
  let I : Finset ℕ := Finset.range M
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let PI : Measure (I → ℝ) := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let f : (I → ℝ) → ℝ := fun y ↦ ∑ i : I, a i.1 * y i
  have hsum_I : ∑ i : I, a i.1 ^ 2 ≤ v := by
    rw [Finset.sum_coe_sort I (fun k ↦ a k ^ 2)]
    exact hv
  have hlip : LipschitzWith (Real.sqrt v).toNNReal
      (fun x : EuclideanSpace ℝ I ↦ f x.ofLp) :=
    lipschitzWith_linear_euclideanSpace (fun i : I ↦ a i.1) hv0 hsum_I
  have hmean : ∫ y, f y ∂PI = 0 := by
    dsimp only [f, PI]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      have hmp := measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i
      have hev : ∫ y : I → ℝ, y i ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) =
          ∫ x : ℝ, x ∂(gaussianReal 0 1) := by
        have hmap := integral_map (measurable_pi_apply i).aemeasurable
          measurable_id.aestronglyMeasurable
          (μ := Measure.pi fun _ : I ↦ gaussianReal 0 1)
        rw [hmp.map_eq] at hmap
        exact hmap.symm
      rw [hev, integral_id_gaussianReal, mul_zero]
    · intro i _
      have hmp := measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i
      exact (((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving
        hmp).integrable one_le_two).const_mul _
  have hmgf_pi := hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hlip
  rw [hmean] at hmgf_pi
  simp only [sub_zero] at hmgf_pi
  have hnn_eq : (Real.sqrt v).toNNReal ^ 2 = v.toNNReal := by
    ext
    simp [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal _ hv0, Real.sq_sqrt hv0]
  rw [hnn_eq] at hmgf_pi
  have hmap : P₀.map I.restrict = PI := Measure.infinitePi_map_restrict _
  have hcomp : (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range M, a k * ω k) = f ∘ I.restrict := by
    ext ω
    dsimp only [Function.comp_apply, f, Finset.restrict, I]
    exact (Finset.sum_coe_sort (Finset.range M) (fun k ↦ a k * ω k)).symm
  have hf_cont : Continuous f :=
    hlip.continuous.comp (EuclideanSpace.equiv I ℝ).symm.continuous
  rw [hcomp]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmeas_f :
        AEStronglyMeasurable (fun y : I → ℝ ↦ Real.exp (t * f y)) (P₀.map I.restrict) := by
      rw [hmap]
      exact (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
    change HasSubgaussianMGF (fun y : I → ℝ ↦ f y) v.toNNReal PI at hmgf_pi
    rw [← hmap] at hmgf_pi
    exact (integrable_map_measure hmeas_f (Finset.measurable_restrict I).aemeasurable).mp
      (hmgf_pi.integrable_exp_mul t)
  · dsimp only [mgf]
    have hmeas_f :
        AEStronglyMeasurable (fun y : I → ℝ ↦ Real.exp (t * f y)) (P₀.map I.restrict) := by
      rw [hmap]
      exact (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
    have hint_map : ∫ ω, Real.exp (t * f (I.restrict ω)) ∂P₀ = ∫ y, Real.exp (t * f y) ∂PI := by
      rw [← hmap, integral_map (Finset.measurable_restrict I).aemeasurable hmeas_f]
    change ∫ ω, Real.exp (t * f (I.restrict ω)) ∂P₀ ≤ Real.exp ((v.toNNReal : ℝ) * t ^ 2 / 2)
    rw [hint_map]
    exact hmgf_pi.mgf_le t

/-! ### 2. The Four Signed Real/Imaginary Components of the White Noise Gabor Field -/

private def gaborRealComp (j : Fin 4) (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) : ℝ :=
  match j with
  | 0 => (whiteNoiseGabor ξ z).re
  | 1 => -(whiteNoiseGabor ξ z).re
  | 2 => (whiteNoiseGabor ξ z).im
  | 3 => -(whiteNoiseGabor ξ z).im

private def gaborTaylorComp (j : Fin 4) (z : ℂ) (k : ℕ) : ℝ :=
  match j with
  | 0 => (whiteNoiseTaylorCoeff z k).re
  | 1 => -(whiteNoiseTaylorCoeff z k).re
  | 2 => (whiteNoiseTaylorCoeff z k).im
  | 3 => -(whiteNoiseTaylorCoeff z k).im

private def gaborPartialComp (j : Fin 4) (M : ℕ) (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) : ℝ :=
  match j with
  | 0 => (whiteNoiseGaborPartial M ξ z).re
  | 1 => -(whiteNoiseGaborPartial M ξ z).re
  | 2 => (whiteNoiseGaborPartial M ξ z).im
  | 3 => -(whiteNoiseGaborPartial M ξ z).im

private lemma memLp_two_eval_paperHermite (k : ℕ) :
    MemLp (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ (paperHermiteSchwartz k)) 2 whiteNoiseMeasure := by
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ n ↦ (ξ (paperHermiteSchwartz n)).re
  have hlaw := hasLaw_eval_paperHermite_whiteNoiseMeasure
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k
  have hmem_pi : MemLp (fun ω : ℕ → ℝ ↦ ((ω k : ℝ) : ℂ)) 2
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) :=
    ((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving hmp).ofReal
  have hmem_map : MemLp (fun ω : ℕ → ℝ ↦ ((ω k : ℝ) : ℂ)) 2
      (whiteNoiseMeasure.map evalRe) := by
    rw [hlaw.map_eq]
    exact hmem_pi
  have hmeas_k : AEStronglyMeasurable (fun ω : ℕ → ℝ ↦ ((ω k : ℝ) : ℂ))
      (whiteNoiseMeasure.map evalRe) :=
    (Complex.continuous_ofReal.comp (continuous_apply k)).aestronglyMeasurable
  have hcomp : MemLp (fun ξ : 𝓢'(ℝ, ℂ) ↦ (((ξ (paperHermiteSchwartz k)).re : ℝ) : ℂ)) 2
      whiteNoiseMeasure :=
    (memLp_map_measure_iff hmeas_k hlaw.aemeasurable).mp hmem_map
  refine hcomp.ae_eq ?_
  filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
  exact (isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)).symm

private lemma continuous_gaborRealComp (j : Fin 4) (ξ : 𝓢'(ℝ, ℂ)) :
    Continuous (gaborRealComp j ξ) := by
  fin_cases j <;> dsimp [gaborRealComp]
  · exact Complex.continuous_re.comp (continuous_whiteNoiseGabor ξ)
  · exact Complex.continuous_re.neg.comp (continuous_whiteNoiseGabor ξ)
  · exact Complex.continuous_im.comp (continuous_whiteNoiseGabor ξ)
  · exact Complex.continuous_im.neg.comp (continuous_whiteNoiseGabor ξ)

private lemma measurable_gaborRealComp (j : Fin 4) (z : ℂ) :
    Measurable (fun ξ : 𝓢'(ℝ, ℂ) ↦ gaborRealComp j ξ z) := by
  fin_cases j <;> dsimp [gaborRealComp]
  · exact Complex.measurable_re.comp (measurable_whiteNoiseGabor z)
  · exact (Complex.measurable_re.comp (measurable_whiteNoiseGabor z)).neg
  · exact Complex.measurable_im.comp (measurable_whiteNoiseGabor z)
  · exact (Complex.measurable_im.comp (measurable_whiteNoiseGabor z)).neg

private lemma integrable_gaborRealComp (j : Fin 4) (z : ℂ) :
    Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ gaborRealComp j ξ z) whiteNoiseMeasure := by
  have hint := integrable_whiteNoiseGabor z
  fin_cases j <;> dsimp [gaborRealComp]
  · exact hint.re
  · exact hint.re.neg
  · exact hint.im
  · exact hint.im.neg

private lemma integrable_gaborPartialComp (j : Fin 4) (M : ℕ) (z : ℂ) :
    Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M ξ z) whiteNoiseMeasure := by
  have hint_partial : Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial M ξ z)
      whiteNoiseMeasure := by
    simp_rw [whiteNoiseGaborPartial_def, whiteNoiseEntireTerm_def]
    refine Integrable.const_mul ?_ _
    induction M with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((memLp_two_eval_paperHermite n).integrable one_le_two).mul_const _)
  fin_cases j <;> dsimp [gaborPartialComp]
  · exact hint_partial.re
  · exact hint_partial.re.neg
  · exact hint_partial.im
  · exact hint_partial.im.neg

private lemma integral_gaborRealComp (j : Fin 4) (z : ℂ) :
    ∫ ξ : 𝓢'(ℝ, ℂ), gaborRealComp j ξ z ∂whiteNoiseMeasure = 0 := by
  have h0 := integral_whiteNoiseGabor z
  fin_cases j <;> dsimp [gaborRealComp]
  · change ∫ ξ : 𝓢'(ℝ, ℂ), Complex.reCLM (whiteNoiseGabor ξ z) ∂whiteNoiseMeasure = 0
    rw [Complex.reCLM.integral_comp_comm (integrable_whiteNoiseGabor z), h0, map_zero]
  · rw [integral_neg]
    change -(∫ ξ : 𝓢'(ℝ, ℂ), Complex.reCLM (whiteNoiseGabor ξ z) ∂whiteNoiseMeasure) = 0
    rw [Complex.reCLM.integral_comp_comm (integrable_whiteNoiseGabor z), h0, map_zero, neg_zero]
  · change ∫ ξ : 𝓢'(ℝ, ℂ), Complex.imCLM (whiteNoiseGabor ξ z) ∂whiteNoiseMeasure = 0
    rw [Complex.imCLM.integral_comp_comm (integrable_whiteNoiseGabor z), h0, map_zero]
  · rw [integral_neg]
    change -(∫ ξ : 𝓢'(ℝ, ℂ), Complex.imCLM (whiteNoiseGabor ξ z) ∂whiteNoiseMeasure) = 0
    rw [Complex.imCLM.integral_comp_comm (integrable_whiteNoiseGabor z), h0, map_zero, neg_zero]

private lemma gaborPartialComp_eq (j : Fin 4) {ξ : 𝓢'(ℝ, ℂ)} (hξ : IsRealTempered ξ)
    (M : ℕ) (z : ℂ) :
    gaborPartialComp j M ξ z =
      ∑ k ∈ Finset.range M, gaborTaylorComp j z k * (ξ (paperHermiteSchwartz k)).re := by
  dsimp only [gaborPartialComp]
  rw [whiteNoiseGaborPartial_eq_sum_whiteNoiseTaylorCoeff hξ M z]
  fin_cases j <;>
    simp [gaborTaylorComp, Complex.re_sum, Complex.im_sum, Finset.sum_neg_distrib, mul_comm]

private lemma norm_gaborPartialComp_sub_le (j : Fin 4) (M : ℕ) (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) :
    ‖gaborPartialComp j M ξ z - gaborRealComp j ξ z‖ ≤
      ‖whiteNoiseGaborPartial M ξ z - whiteNoiseGabor ξ z‖ := by
  rw [Real.norm_eq_abs]
  fin_cases j <;> dsimp [gaborPartialComp, gaborRealComp]
  · rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · rw [show -(whiteNoiseGaborPartial M ξ z).re - -(whiteNoiseGabor ξ z).re =
      -((whiteNoiseGaborPartial M ξ z - whiteNoiseGabor ξ z).re) by simp; ring, abs_neg]
    exact Complex.abs_re_le_norm _
  · rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  · rw [show -(whiteNoiseGaborPartial M ξ z).im - -(whiteNoiseGabor ξ z).im =
      -((whiteNoiseGaborPartial M ξ z - whiteNoiseGabor ξ z).im) by simp; ring, abs_neg]
    exact Complex.abs_im_le_norm _

private lemma tendsto_gaborRealComp_partial (j : Fin 4) {ξ : 𝓢'(ℝ, ℂ)} (hξ : IsRealTempered ξ)
    (z : ℂ) :
    Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range M, gaborTaylorComp j z k * (ξ (paperHermiteSchwartz k)).re)
      atTop (𝓝 (gaborRealComp j ξ z)) := by
  have hsum : Tendsto (fun M : ℕ ↦ whiteNoiseGaborPartial M ξ z) atTop
      (𝓝 (whiteNoiseGabor ξ z)) := by
    have h0 := (hasSum_whiteNoiseGabor_of_isRealTempered hξ z).tendsto_sum_nat
    convert h0 using 2 with M
    exact whiteNoiseGaborPartial_eq_sum_whiteNoiseTaylorCoeff hξ M z
  have hfun : (fun M : ℕ ↦ ∑ k ∈ Finset.range M,
      gaborTaylorComp j z k * (ξ (paperHermiteSchwartz k)).re) =
      fun M : ℕ ↦ gaborPartialComp j M ξ z := by
    ext M
    rw [gaborPartialComp_eq j hξ M z]
  rw [hfun]
  fin_cases j <;> dsimp [gaborPartialComp, gaborRealComp]
  · exact Complex.continuous_re.continuousAt.tendsto.comp hsum
  · exact Complex.continuous_re.neg.continuousAt.tendsto.comp hsum
  · exact Complex.continuous_im.continuousAt.tendsto.comp hsum
  · exact Complex.continuous_im.neg.continuousAt.tendsto.comp hsum

private lemma gaborTaylorComp_sq_le (j : Fin 4) (z : ℂ) (k : ℕ) :
    gaborTaylorComp j z k ^ 2 ≤ ‖whiteNoiseTaylorCoeff z k‖ ^ 2 := by
  fin_cases j <;> dsimp [gaborTaylorComp]
  · rw [sq_le_sq, abs_norm]; exact Complex.abs_re_le_norm _
  · rw [sq_le_sq, abs_norm, abs_neg]; exact Complex.abs_re_le_norm _
  · rw [sq_le_sq, abs_norm]; exact Complex.abs_im_le_norm _
  · rw [sq_le_sq, abs_norm, abs_neg]; exact Complex.abs_im_le_norm _

private lemma gaborTaylorComp_sub_sq_le (j : Fin 4) (z w : ℂ) (k : ℕ) :
    (gaborTaylorComp j z k - gaborTaylorComp j w k) ^ 2 ≤
      ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2 := by
  fin_cases j <;> dsimp [gaborTaylorComp]
  · rw [← Complex.sub_re, sq_le_sq, abs_norm]
    exact Complex.abs_re_le_norm _
  · rw [show -((whiteNoiseTaylorCoeff z k).re) - -((whiteNoiseTaylorCoeff w k).re) =
      -((whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k).re) by simp; ring,
      sq_le_sq, abs_norm, abs_neg]
    exact Complex.abs_re_le_norm _
  · rw [← Complex.sub_im, sq_le_sq, abs_norm]
    exact Complex.abs_im_le_norm _
  · rw [show -((whiteNoiseTaylorCoeff z k).im) - -((whiteNoiseTaylorCoeff w k).im) =
      -((whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k).im) by simp; ring,
      sq_le_sq, abs_norm, abs_neg]
    exact Complex.abs_im_le_norm _

private lemma hasSubgaussianMGF_gaborRealComp_sub (j : Fin 4) (z w : ℂ) :
    HasSubgaussianMGF (fun ξ : 𝓢'(ℝ, ℂ) ↦ gaborRealComp j ξ z - gaborRealComp j ξ w)
      ((whiteNoiseCanonicalDist z w).toNNReal ^ 2) whiteNoiseMeasure := by
  let a : ℕ → ℝ := fun k ↦ gaborTaylorComp j z k - gaborTaylorComp j w k
  let coord : 𝓢'(ℝ, ℂ) → ℕ → ℝ := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  have hv_toNN : (whiteNoiseCanonicalDist z w ^ 2).toNNReal =
      (whiteNoiseCanonicalDist z w).toNNReal ^ 2 := by
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ (whiteNoiseCanonicalDist_nonneg z w)]
  rw [← hv_toNN]
  refine hasSubgaussianMGF_of_tendsto_ae
    (X_n := fun M ξ ↦ ∑ k ∈ Finset.range M, a k * coord ξ k)
    ((measurable_gaborRealComp j z).sub (measurable_gaborRealComp j w))
    (fun M ↦ ?_) ?_
  · have hsum_le : ∑ k ∈ Finset.range M, a k ^ 2 ≤ whiteNoiseCanonicalDist z w ^ 2 := by
      have hsumm_norm : Summable
          (fun k : ℕ ↦ ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2) :=
        (((summable_norm_sq_whiteNoiseTaylorCoeff z).add
          (summable_norm_sq_whiteNoiseTaylorCoeff w)).mul_left 2).of_nonneg_of_le
          (fun _ ↦ sq_nonneg _) fun k ↦ by
            have h1 := norm_sub_le (whiteNoiseTaylorCoeff z k) (whiteNoiseTaylorCoeff w k)
            have h2 : ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2 ≤
                (‖whiteNoiseTaylorCoeff z k‖ + ‖whiteNoiseTaylorCoeff w k‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖whiteNoiseTaylorCoeff z k‖ - ‖whiteNoiseTaylorCoeff w k‖)]
      calc ∑ k ∈ Finset.range M, a k ^ 2
          ≤ ∑ k ∈ Finset.range M,
              ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ gaborTaylorComp_sub_sq_le j z w k
        _ ≤ ∑' k : ℕ, ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2 :=
            hsumm_norm.sum_le_tsum (Finset.range M) (fun _ _ ↦ sq_nonneg _)
        _ = whiteNoiseCanonicalDist z w ^ 2 := tsum_norm_sub_sq_whiteNoiseTaylorCoeff z w
    have hpi := hasSubgaussianMGF_linear_infinitePi a M (sq_nonneg _) hsum_le
    have hlaw := hasLaw_eval_paperHermite_whiteNoiseMeasure
    have hcont_sum : Continuous (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range M, a k * ω k) := by
      fun_prop
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hmeas_t : AEStronglyMeasurable
          (fun ω : ℕ → ℝ ↦ Real.exp (t * ∑ k ∈ Finset.range M, a k * ω k))
          (Measure.map coord whiteNoiseMeasure) := by
        rw [hlaw.map_eq]
        exact (Real.continuous_exp.comp (continuous_const.mul hcont_sum)).aestronglyMeasurable
      rw [← hlaw.map_eq] at hpi
      exact (integrable_map_measure hmeas_t hlaw.aemeasurable).mp (hpi.integrable_exp_mul t)
    · dsimp only [mgf]
      have hmeas_t : AEStronglyMeasurable
          (fun ω : ℕ → ℝ ↦ Real.exp (t * ∑ k ∈ Finset.range M, a k * ω k))
          (Measure.map coord whiteNoiseMeasure) := by
        rw [hlaw.map_eq]
        exact (Real.continuous_exp.comp (continuous_const.mul hcont_sum)).aestronglyMeasurable
      have hint_eq : ∫ ξ, Real.exp (t * ∑ k ∈ Finset.range M, a k * coord ξ k) ∂whiteNoiseMeasure =
          ∫ ω, Real.exp (t * ∑ k ∈ Finset.range M, a k * ω k)
            ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) := by
        rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hmeas_t]
      change ∫ ξ, Real.exp (t * ∑ k ∈ Finset.range M, a k * coord ξ k) ∂whiteNoiseMeasure ≤
        Real.exp (((whiteNoiseCanonicalDist z w ^ 2).toNNReal : ℝ) * t ^ 2 / 2)
      rw [hint_eq]
      exact hpi.mgf_le t
  · filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
    have h1 := tendsto_gaborRealComp_partial j hξ z
    have h2 := tendsto_gaborRealComp_partial j hξ w
    convert h1.sub h2 using 2 with M
    dsimp only [a, coord]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### 3. Generic Chaining Expectation Bound and Borell–TIS Concentration -/

/-- Universal positive constant `K` defined by
`14 * whiteNoiseBoundConst = 6 * gaborGamma2Const`. -/
def whiteNoiseBoundConst : ℝ :=
  (6 * gaborGamma2Const) / 14

/-- Unfolding lemma for `whiteNoiseBoundConst`. -/
theorem whiteNoiseBoundConst_def :
    whiteNoiseBoundConst = (6 * gaborGamma2Const) / 14 :=
  rfl

/-- `0 < whiteNoiseBoundConst`. -/
theorem whiteNoiseBoundConst_pos : 0 < whiteNoiseBoundConst := by
  dsimp only [whiteNoiseBoundConst]
  have h := gaborGamma2Const_pos
  positivity

private lemma integrable_and_integral_sSup_gaborRealComp_le {L : ℝ} (hL : Real.pi ≤ L)
    (j : Fin 4) :
    Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L))
      whiteNoiseMeasure ∧
    ∫ ξ : 𝓢'(ℝ, ℂ), sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L)
      ∂whiteNoiseMeasure ≤ 14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) := by
  have hL_nn : 0 ≤ L := Real.pi_pos.le.trans hL
  have htail : HasSubgaussianTailOn whiteNoiseMeasure (fun z ξ ↦ gaborRealComp j ξ z)
      (gaborBox L) whiteNoiseCanonicalDist 2 :=
    hasSubgaussianTailOn_of_hasSubgaussianMGF (fun z _ w _ ↦ whiteNoiseCanonicalDist_nonneg z w)
      (fun z _ w _ ↦ hasSubgaussianMGF_gaborRealComp_sub j z w)
  obtain ⟨hfin, hgamma⟩ := gamma2_gaborBox_le hL
  obtain ⟨_, hint, hle⟩ :=
    ProbabilityTheory.integral_sSup_le_six_mul_gamma2_of_separable_centered
      (zero_mem_gaborBox hL_nn)
      (fun z _ ↦ (measurable_gaborRealComp j z).aemeasurable)
      (integrable_gaborRealComp j 0)
      (integral_gaborRealComp j 0)
      (.of_forall fun ξ ↦ (continuous_gaborRealComp j ξ).continuousOn)
      htail hfin
  refine ⟨hint, hle.trans ?_⟩
  calc 6 * ProbabilityTheory.gamma2 (gaborBox L) whiteNoiseCanonicalDist
      ≤ 6 * (gaborGamma2Const * Real.sqrt (Real.log L)) :=
        mul_le_mul_of_nonneg_left hgamma (by norm_num)
    _ = 14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) := by
        dsimp only [whiteNoiseBoundConst]
        ring

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x : α ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x : α ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x : α ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.sup'_cons hs (fun i ↦ f i x)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_finset_sup'_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α ↦ s.sup' hs (fun i ↦ f i x)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x : α ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x : α ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.sup'_cons hs (fun i ↦ f i x)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun n : ℕ ↦ ∑ i ∈ insert a s, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n := by
      ext n
      exact Finset.sum_insert ha
    rw [hfun, show (0 : ℝ) = 0 + 0 by ring]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_integral_abs_gaborPartialComp_sub (j : Fin 4) (z : ℂ) :
    Tendsto
      (fun M : ℕ ↦
        ∫ η : 𝓢'(ℝ, ℂ), ‖gaborPartialComp j M η z - gaborRealComp j η z‖ ∂whiteNoiseMeasure)
      atTop (𝓝 0) := by
  have hl2 := tendsto_whiteNoiseGaborPartial_L2 z
  have hl2_real : Tendsto
      (fun M : ℕ ↦
        (eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial M η z - whiteNoiseGabor η z) 2
          whiteNoiseMeasure).toReal)
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hl2
  refine squeeze_zero (fun M ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hl2_real
  have hmeas_diff : Measurable
      (fun η : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M η z - gaborRealComp j η z) := by
    have hp : Measurable (fun η : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M η z) := by
      fin_cases j <;> dsimp [gaborPartialComp]
      · exact Complex.measurable_re.comp (measurable_whiteNoiseGaborPartial M z)
      · exact (Complex.measurable_re.comp (measurable_whiteNoiseGaborPartial M z)).neg
      · exact Complex.measurable_im.comp (measurable_whiteNoiseGaborPartial M z)
      · exact (Complex.measurable_im.comp (measurable_whiteNoiseGaborPartial M z)).neg
    exact hp.sub (measurable_gaborRealComp j z)
  have he1 : eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M η z - gaborRealComp j η z) 1
      whiteNoiseMeasure ≤
      eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial M η z - whiteNoiseGabor η z) 2
        whiteNoiseMeasure := by
    calc eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M η z - gaborRealComp j η z) 1
          whiteNoiseMeasure
        ≤ eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M η z - gaborRealComp j η z) 2
            whiteNoiseMeasure :=
          eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      _ ≤ eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial M η z - whiteNoiseGabor η z) 2
            whiteNoiseMeasure :=
          eLpNorm_mono_ae hmeas_diff.aestronglyMeasurable
            (Filter.Eventually.of_forall fun η ↦ norm_gaborPartialComp_sub_le j M η z)
  have hfin2 : eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial M η z - whiteNoiseGabor η z) 2
      whiteNoiseMeasure ≠ ⊤ := by
    have hmem_partial : ∀ N : ℕ, MemLp (fun η : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial N η z) 2
        whiteNoiseMeasure := by
      intro N
      simp_rw [whiteNoiseGaborPartial_def, whiteNoiseEntireTerm_def]
      refine MemLp.const_mul ?_ _
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact MemLp.zero
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((memLp_two_eval_paperHermite n).mul_const _)
    exact ((hmem_partial M).sub (memLp_two_whiteNoiseGabor z)).eLpNorm_ne_top
  have hint_eq :
      ∫ η : 𝓢'(ℝ, ℂ), ‖gaborPartialComp j M η z - gaborRealComp j η z‖ ∂whiteNoiseMeasure =
        (eLpNorm (fun η : 𝓢'(ℝ, ℂ) ↦ gaborPartialComp j M η z - gaborRealComp j η z) 1
          whiteNoiseMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hmeas_diff.norm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun η ↦ ?_
    rw [ofReal_norm]
  rw [hint_eq]
  exact ENNReal.toReal_mono hfin2 he1

private lemma hasSubgaussianMGF_finset_sup_gaborRealComp
    (j : Fin 4) (D : ℕ → ℂ) (N : ℕ) :
    HasSubgaussianMGF
      (fun ξ : 𝓢'(ℝ, ℂ) ↦
        (Finset.range (N + 1)).sup' (by simp) (fun n ↦ gaborRealComp j ξ (D n)) -
          ∫ η : 𝓢'(ℝ, ℂ),
            (Finset.range (N + 1)).sup' (by simp) (fun n ↦ gaborRealComp j η (D n))
            ∂whiteNoiseMeasure)
      Real.pi.toNNReal whiteNoiseMeasure := by
  let S : Finset ℕ := Finset.range (N + 1)
  have hS : S.Nonempty := by simp [S]
  let coord : 𝓢'(ℝ, ℂ) → ℕ → ℝ := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let Φ_M : ℕ → (ℕ → ℝ) → ℝ := fun M ω ↦
    S.sup' hS (fun n ↦ ∑ k ∈ Finset.range M, gaborTaylorComp j (D n) k * ω k)
  let Φ : 𝓢'(ℝ, ℂ) → ℝ := fun ξ ↦ S.sup' hS (fun n ↦ gaborRealComp j ξ (D n))
  have hΦ_meas : Measurable Φ :=
    measurable_finset_sup' S hS fun n _ ↦ measurable_gaborRealComp j (D n)
  have hΦ_int : Integrable Φ whiteNoiseMeasure :=
    integrable_finset_sup'_aux S hS fun n _ ↦ integrable_gaborRealComp j (D n)
  have hΦM_mgf : ∀ M : ℕ, HasSubgaussianMGF
      (fun ω : ℕ → ℝ ↦ Φ_M M ω - ∫ ω', Φ_M M ω' ∂P₀) Real.pi.toNNReal P₀ := by
    intro M
    let I : Finset ℕ := Finset.range M
    let PI : Measure (I → ℝ) := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let G : (I → ℝ) → ℝ := fun y ↦
      S.sup' hS (fun n ↦ ∑ i : I, gaborTaylorComp j (D n) i.1 * y i)
    have hlip : LipschitzWith (Real.sqrt Real.pi).toNNReal
        (fun x : EuclideanSpace ℝ I ↦ G x.ofLp) := by
      refine lipschitzWith_finset_sup' S hS fun n _ ↦ ?_
      refine lipschitzWith_linear_euclideanSpace (fun i : I ↦ gaborTaylorComp j (D n) i.1)
        Real.pi_pos.le ?_
      calc ∑ i : I, gaborTaylorComp j (D n) i.1 ^ 2
          = ∑ k ∈ Finset.range M, gaborTaylorComp j (D n) k ^ 2 :=
            Finset.sum_coe_sort (Finset.range M) (fun k ↦ gaborTaylorComp j (D n) k ^ 2)
        _ ≤ ∑ k ∈ Finset.range M, ‖whiteNoiseTaylorCoeff (D n) k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ gaborTaylorComp_sq_le j (D n) k
        _ ≤ ∑' k : ℕ, ‖whiteNoiseTaylorCoeff (D n) k‖ ^ 2 :=
            (summable_norm_sq_whiteNoiseTaylorCoeff (D n)).sum_le_tsum (Finset.range M)
              (fun _ _ ↦ sq_nonneg _)
        _ = Real.pi := tsum_norm_sq_whiteNoiseTaylorCoeff (D n)
    have hG_mgf := hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hlip
    have hnn_eq : (Real.sqrt Real.pi).toNNReal ^ 2 = Real.pi.toNNReal := by
      ext
      simp [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal _ Real.pi_pos.le,
        Real.sq_sqrt Real.pi_pos.le]
    rw [hnn_eq] at hG_mgf
    have hmap : P₀.map I.restrict = PI := Measure.infinitePi_map_restrict _
    have hcomp : Φ_M M = G ∘ I.restrict := by
      ext ω
      dsimp only [Function.comp_apply, Φ_M, G, Finset.restrict, I]
      congr 1
      ext n
      exact (Finset.sum_coe_sort (Finset.range M) (fun k ↦ gaborTaylorComp j (D n) k * ω k)).symm
    have hG_cont : Continuous G :=
      hlip.continuous.comp (EuclideanSpace.equiv I ℝ).symm.continuous
    have hG_meas : AEStronglyMeasurable G (P₀.map I.restrict) := by
      rw [hmap]
      exact hG_cont.aestronglyMeasurable
    let mG : ℝ := ∫ y', G y' ∂PI
    have hmean_eq : ∫ ω', G (I.restrict ω') ∂P₀ = mG := by
      dsimp only [mG]
      rw [← hmap, integral_map (Finset.measurable_restrict I).aemeasurable hG_meas]
    rw [hcomp]
    change HasSubgaussianMGF
      (fun ω : ℕ → ℝ ↦ G (I.restrict ω) - ∫ ω', G (I.restrict ω') ∂P₀) Real.pi.toNNReal P₀
    rw [hmean_eq]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hmeas_t : AEStronglyMeasurable
          (fun y : I → ℝ ↦ Real.exp (t * (G y - mG))) (P₀.map I.restrict) := by
        rw [hmap]
        exact (Real.continuous_exp.comp (continuous_const.mul
          (hG_cont.sub continuous_const))).aestronglyMeasurable
      change HasSubgaussianMGF (fun y : I → ℝ ↦ G y - mG) Real.pi.toNNReal PI at hG_mgf
      rw [← hmap] at hG_mgf
      exact (integrable_map_measure hmeas_t (Finset.measurable_restrict I).aemeasurable).mp
        (hG_mgf.integrable_exp_mul t)
    · dsimp only [mgf]
      have hmeas_t : AEStronglyMeasurable
          (fun y : I → ℝ ↦ Real.exp (t * (G y - mG))) (P₀.map I.restrict) := by
        rw [hmap]
        exact (Real.continuous_exp.comp (continuous_const.mul
          (hG_cont.sub continuous_const))).aestronglyMeasurable
      have hint_eq : ∫ ω, Real.exp (t * (G (I.restrict ω) - mG)) ∂P₀ =
          ∫ y, Real.exp (t * (G y - mG)) ∂PI := by
        rw [← hmap]
        exact (integral_map (μ := P₀) (φ := I.restrict)
          (f := fun y : I → ℝ ↦ Real.exp (t * (G y - mG)))
          (Finset.measurable_restrict I).aemeasurable hmeas_t).symm
      change ∫ ω, Real.exp (t * (G (I.restrict ω) - mG)) ∂P₀ ≤
        Real.exp ((Real.pi.toNNReal : ℝ) * t ^ 2 / 2)
      rw [hint_eq]
      exact hG_mgf.mgf_le t
  have hlaw := hasLaw_eval_paperHermite_whiteNoiseMeasure
  have hΦM_meas : ∀ M : ℕ, Measurable (Φ_M M) := fun M ↦
    measurable_finset_sup' S hS fun n _ ↦
      Finset.measurable_sum (Finset.range M) fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)
  have hΦM_wn_int : ∀ M : ℕ, Integrable (fun η ↦ Φ_M M (coord η)) whiteNoiseMeasure := fun M ↦ by
    have hΦM_int : Integrable (Φ_M M) P₀ := by
      refine integrable_finset_sup'_aux S hS fun n _ ↦ ?_
      induction M with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        refine ih.add ?_
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k
        exact (((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving
          hmp).integrable one_le_two).const_mul _
    have hmap_int : Integrable (Φ_M M) (Measure.map coord whiteNoiseMeasure) := by
      rwa [hlaw.map_eq]
    exact (integrable_map_measure (hΦM_meas M).aestronglyMeasurable hlaw.aemeasurable).mp hmap_int
  have hmean_tendsto : Tendsto (fun M : ℕ ↦ ∫ ω', Φ_M M ω' ∂P₀) atTop
      (𝓝 (∫ η, Φ η ∂whiteNoiseMeasure)) := by
    have heq_wn :
        ∀ M : ℕ, ∫ ω', Φ_M M ω' ∂P₀ = ∫ η, Φ_M M (coord η) ∂whiteNoiseMeasure := fun M ↦ by
      dsimp only [P₀, coord]
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (hΦM_meas M).aestronglyMeasurable]
    simp_rw [heq_wn]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_zero : Tendsto
        (fun M : ℕ ↦ ∑ n ∈ S,
          ∫ η, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ∂whiteNoiseMeasure)
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero S fun n _ ↦ tendsto_integral_abs_gaborPartialComp_sub j (D n)
    refine squeeze_zero (fun M ↦ norm_nonneg _) (fun M ↦ ?_) hsum_zero
    rw [← integral_sub (hΦM_wn_int M) hΦ_int]
    have hint_sum : Integrable
        (fun η ↦ ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖)
        whiteNoiseMeasure := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((integrable_gaborPartialComp j M (D a)).sub
          (integrable_gaborRealComp j (D a))).norm.add ih
    calc ‖∫ η, (Φ_M M (coord η) - Φ η) ∂whiteNoiseMeasure‖
        ≤ ∫ η, ‖Φ_M M (coord η) - Φ η‖ ∂whiteNoiseMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ η, ∑ n ∈ S,
            ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ∂whiteNoiseMeasure := by
          refine integral_mono_ae ((hΦM_wn_int M).sub hΦ_int).norm hint_sum ?_
          filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with η hη
          have hsup_diff : |Φ_M M (coord η) - Φ η| ≤
              ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ := by
            rw [abs_le]
            have h1 : Φ_M M (coord η) - Φ η ≤
                ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ := by
              rw [sub_le_iff_le_add, Finset.sup'_le_iff]
              intro n hn
              have hpn := gaborPartialComp_eq j hη M (D n)
              have hab := abs_sub_le_iff.mp
                (le_rfl : |gaborPartialComp j M η (D n) - gaborRealComp j η (D n)| ≤ _)
              have hle_sum : ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ≤
                  ∑ m ∈ S, ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖ :=
                Finset.single_le_sum
                  (f := fun m ↦ ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖)
                  (fun _ _ ↦ norm_nonneg _) hn
              have hle_sup := Finset.le_sup' (fun m ↦ gaborRealComp j η (D m)) hn
              rw [Real.norm_eq_abs] at hle_sum
              linarith [hab.1]
            have h2 : Φ η - Φ_M M (coord η) ≤
                ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ := by
              rw [sub_le_iff_le_add, Finset.sup'_le_iff]
              intro n hn
              have hpn := gaborPartialComp_eq j hη M (D n)
              have hab := abs_sub_le_iff.mp
                (le_rfl : |gaborPartialComp j M η (D n) - gaborRealComp j η (D n)| ≤ _)
              have hle_sum : ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ≤
                  ∑ m ∈ S, ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖ :=
                Finset.single_le_sum
                  (f := fun m ↦ ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖)
                  (fun _ _ ↦ norm_nonneg _) hn
              have hle_sup := Finset.le_sup'
                (fun m ↦ ∑ k ∈ Finset.range M, gaborTaylorComp j (D m) k * coord η k) hn
              rw [Real.norm_eq_abs] at hle_sum
              dsimp only [coord] at hpn ⊢
              linarith [hab.2]
            exact ⟨by linarith, h1⟩
          simpa only [Real.norm_eq_abs] using hsup_diff
      _ = ∑ n ∈ S,
            ∫ η, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ∂whiteNoiseMeasure := by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hint_a : Integrable
                (fun η ↦ ‖gaborPartialComp j M η (D a) - gaborRealComp j η (D a)‖)
                whiteNoiseMeasure :=
              ((integrable_gaborPartialComp j M (D a)).sub (integrable_gaborRealComp j (D a))).norm
            have hint_s : Integrable
                (fun η ↦ ∑ n ∈ s, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖)
                whiteNoiseMeasure := by
              clear ih hint_a ha
              induction s using Finset.induction_on with
              | empty => simp
              | @insert b t hb ih2 =>
                simp_rw [Finset.sum_insert hb]
                exact ((integrable_gaborPartialComp j M (D b)).sub
                  (integrable_gaborRealComp j (D b))).norm.add ih2
            rw [integral_add hint_a hint_s, ih]
  refine hasSubgaussianMGF_of_tendsto_ae
    (X_n := fun M ξ ↦ Φ_M M (coord ξ) - ∫ ω', Φ_M M ω' ∂P₀)
    (hΦ_meas.sub measurable_const) (fun M ↦ ?_) ?_
  · have hpi := hΦM_mgf M
    set cM : ℝ := ∫ ω', Φ_M M ω' ∂P₀
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hmeas_t : AEStronglyMeasurable
          (fun ω : ℕ → ℝ ↦ Real.exp (t * (Φ_M M ω - cM))) P₀ :=
        (Real.measurable_exp.comp (measurable_const.mul
          ((hΦM_meas M).sub measurable_const))).aestronglyMeasurable
      dsimp only [P₀] at hpi hmeas_t
      rw [← hlaw.map_eq] at hpi hmeas_t
      exact (integrable_map_measure hmeas_t hlaw.aemeasurable).mp (hpi.integrable_exp_mul t)
    · rw [mgf]
      have hmeas_t : AEStronglyMeasurable
          (fun ω : ℕ → ℝ ↦ Real.exp (t * (Φ_M M ω - cM))) P₀ :=
        (Real.measurable_exp.comp (measurable_const.mul
          ((hΦM_meas M).sub measurable_const))).aestronglyMeasurable
      have hint_eq :
          ∫ ξ, Real.exp (t * (Φ_M M (coord ξ) - cM)) ∂whiteNoiseMeasure =
          ∫ ω, Real.exp (t * (Φ_M M ω - cM)) ∂P₀ := by
        dsimp only [P₀] at hmeas_t ⊢
        rw [← hlaw.map_eq] at hmeas_t ⊢
        exact (integral_map hlaw.aemeasurable hmeas_t
          (f := fun ω : ℕ → ℝ ↦ Real.exp (t * (Φ_M M ω - cM)))).symm
      rw [hint_eq]
      exact hpi.mgf_le t
  · filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with η hη
    have hpt : Tendsto (fun M : ℕ ↦ Φ_M M (coord η)) atTop (𝓝 (Φ η)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsum_pt : Tendsto
          (fun M : ℕ ↦ ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖)
          atTop (𝓝 0) :=
        tendsto_finset_sum_zero S fun n _ ↦ by
          rw [← tendsto_iff_norm_sub_tendsto_zero]
          have ht := tendsto_gaborRealComp_partial j hη (D n)
          simpa [gaborPartialComp_eq j hη _ (D n), coord] using ht
      refine squeeze_zero (fun M ↦ norm_nonneg _) (fun M ↦ ?_) hsum_pt
      have hsup_diff : |Φ_M M (coord η) - Φ η| ≤
          ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ := by
        rw [abs_le]
        have h1 : Φ_M M (coord η) - Φ η ≤
            ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ := by
          rw [sub_le_iff_le_add, Finset.sup'_le_iff]
          intro n hn
          have hpn := gaborPartialComp_eq j hη M (D n)
          have hab := abs_sub_le_iff.mp
            (le_rfl : |gaborPartialComp j M η (D n) - gaborRealComp j η (D n)| ≤ _)
          have hle_sum : ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ≤
              ∑ m ∈ S, ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖ :=
            Finset.single_le_sum
              (f := fun m ↦ ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖)
              (fun _ _ ↦ norm_nonneg _) hn
          have hle_sup := Finset.le_sup' (fun m ↦ gaborRealComp j η (D m)) hn
          rw [Real.norm_eq_abs] at hle_sum
          dsimp only [coord]
          linarith [hab.1]
        have h2 : Φ η - Φ_M M (coord η) ≤
            ∑ n ∈ S, ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ := by
          rw [sub_le_iff_le_add, Finset.sup'_le_iff]
          intro n hn
          have hpn := gaborPartialComp_eq j hη M (D n)
          have hab := abs_sub_le_iff.mp
            (le_rfl : |gaborPartialComp j M η (D n) - gaborRealComp j η (D n)| ≤ _)
          have hle_sum : ‖gaborPartialComp j M η (D n) - gaborRealComp j η (D n)‖ ≤
              ∑ m ∈ S, ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖ :=
            Finset.single_le_sum
              (f := fun m ↦ ‖gaborPartialComp j M η (D m) - gaborRealComp j η (D m)‖)
              (fun _ _ ↦ norm_nonneg _) hn
          have hle_sup := Finset.le_sup'
            (fun m ↦ ∑ k ∈ Finset.range M, gaborTaylorComp j (D m) k * coord η k) hn
          rw [Real.norm_eq_abs] at hle_sum
          dsimp only [coord] at hpn ⊢
          linarith [hab.2]
        exact ⟨by linarith, h1⟩
      simpa only [Real.norm_eq_abs] using hsup_diff
    exact hpt.sub hmean_tendsto

private lemma hasSubgaussianMGF_sSup_gaborRealComp_sub_integral {L : ℝ} (hL : Real.pi ≤ L)
    (j : Fin 4) :
    HasSubgaussianMGF
      (fun ξ : 𝓢'(ℝ, ℂ) ↦
        sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L) -
          ∫ η : 𝓢'(ℝ, ℂ), sSup ((fun z : ℂ ↦ gaborRealComp j η z) '' gaborBox L)
            ∂whiteNoiseMeasure)
      Real.pi.toNNReal whiteNoiseMeasure := by
  have hL_nn : 0 ≤ L := Real.pi_pos.le.trans hL
  have : Nonempty (gaborBox L) := (gaborBox_nonempty hL_nn).to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (gaborBox L)
  let D : ℕ → ℂ := fun n ↦ (u n).1
  have hD_mem : ∀ n : ℕ, D n ∈ gaborBox L := fun n ↦ (u n).2
  let M_sup : 𝓢'(ℝ, ℂ) → ℝ := fun ξ ↦ sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L)
  let Φ_N : ℕ → 𝓢'(ℝ, ℂ) → ℝ := fun N ξ ↦
    (Finset.range (N + 1)).sup' (by simp) (fun n ↦ gaborRealComp j ξ (D n))
  have hbdd : ∀ ξ : 𝓢'(ℝ, ℂ), BddAbove ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L) :=
    fun ξ ↦ ((isCompact_gaborBox L).image (continuous_gaborRealComp j ξ)).bddAbove
  have hΦ_le_M : ∀ (N : ℕ) (ξ : 𝓢'(ℝ, ℂ)), Φ_N N ξ ≤ M_sup ξ := fun N ξ ↦ by
    rw [Finset.sup'_le_iff]
    intro n _
    exact le_csSup (hbdd ξ) ⟨D n, hD_mem n, rfl⟩
  have hD0_le_Φ : ∀ (N : ℕ) (ξ : 𝓢'(ℝ, ℂ)), gaborRealComp j ξ (D 0) ≤ Φ_N N ξ := fun N ξ ↦
    Finset.le_sup' (fun n ↦ gaborRealComp j ξ (D n)) (by simp)
  have hpt_lim : ∀ ξ : 𝓢'(ℝ, ℂ), Tendsto (fun N : ℕ ↦ Φ_N N ξ) atTop (𝓝 (M_sup ξ)) := by
    intro ξ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_gaborBox L).exists_isMaxOn (gaborBox_nonempty hL_nn)
      (continuous_gaborRealComp j ξ).continuousOn
    have hM_le_z₀ : M_sup ξ ≤ gaborRealComp j ξ z₀ :=
      csSup_le ((gaborBox_nonempty hL_nn).image _) (by
        rintro _ ⟨z, hz, rfl⟩
        exact hmax hz)
    have hcont_sub : Continuous (fun x : gaborBox L ↦ gaborRealComp j ξ x.1) :=
      (continuous_gaborRealComp j ξ).comp continuous_subtype_val
    have hopen : IsOpen {x : gaborBox L | gaborRealComp j ξ z₀ - ε < gaborRealComp j ξ x.1} :=
      isOpen_lt continuous_const hcont_sub
    have hne_set : {x : gaborBox L | gaborRealComp j ξ z₀ - ε < gaborRealComp j ξ x.1}.Nonempty :=
      ⟨⟨z₀, hz₀⟩, by simp [hε]⟩
    obtain ⟨n₀, hn₀⟩ := hu.exists_mem_open hopen hne_set
    refine ⟨n₀, fun N hN ↦ ?_⟩
    have hmem_N : n₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hN)
    have hle1 : gaborRealComp j ξ (D n₀) ≤ Φ_N N ξ :=
      Finset.le_sup' (fun n ↦ gaborRealComp j ξ (D n)) hmem_N
    have hle2 : Φ_N N ξ ≤ M_sup ξ := hΦ_le_M N ξ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [show gaborRealComp j ξ z₀ - ε < gaborRealComp j ξ (D n₀) from hn₀]
  have hΦ_meas : ∀ N : ℕ, Measurable (Φ_N N) := fun N ↦
    measurable_finset_sup' (Finset.range (N + 1)) (by simp) fun n _ ↦
      measurable_gaborRealComp j (D n)
  have hM_meas : Measurable M_sup :=
    measurable_of_tendsto_metrizable hΦ_meas (tendsto_pi_nhds.mpr hpt_lim)
  have hM_int : Integrable M_sup whiteNoiseMeasure :=
    (integrable_and_integral_sSup_gaborRealComp_le hL j).1
  have hmean_lim : Tendsto (fun N : ℕ ↦ ∫ η, Φ_N N η ∂whiteNoiseMeasure) atTop
      (𝓝 (∫ η, M_sup η ∂whiteNoiseMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun η ↦ ‖gaborRealComp j η (D 0)‖ + ‖M_sup η‖)
      (fun N ↦ (hΦ_meas N).aestronglyMeasurable)
      ((integrable_gaborRealComp j (D 0)).norm.add hM_int.norm)
      (fun N ↦ Filter.Eventually.of_forall fun η ↦ ?_)
      (Filter.Eventually.of_forall hpt_lim)
    rw [Real.norm_eq_abs, abs_le]
    have hlo : -(‖gaborRealComp j η (D 0)‖ + ‖M_sup η‖) ≤ gaborRealComp j η (D 0) := by
      have h1 := neg_abs_le (gaborRealComp j η (D 0))
      have h2 := abs_nonneg (M_sup η)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    have hhi : M_sup η ≤ ‖gaborRealComp j η (D 0)‖ + ‖M_sup η‖ := by
      have h1 := abs_nonneg (gaborRealComp j η (D 0))
      have h2 := le_abs_self (M_sup η)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    exact ⟨hlo.trans (hD0_le_Φ N η), (hΦ_le_M N η).trans hhi⟩
  refine hasSubgaussianMGF_of_tendsto_ae (hM_meas.sub measurable_const)
    (fun N ↦ hasSubgaussianMGF_finset_sup_gaborRealComp j D N) ?_
  exact Filter.Eventually.of_forall fun ξ ↦ (hpt_lim ξ).sub hmean_lim

private lemma measureReal_sSup_gaborRealComp_gt_le {L τ : ℝ} (hL : Real.pi ≤ L) (hτ : 0 < τ)
    (j : Fin 4) :
    whiteNoiseMeasure.real
        {ξ : 𝓢'(ℝ, ℂ) | (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L) <
          sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L)} ≤
      Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) := by
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hε_pos : 0 < τ * Real.sqrt (Real.log L) := by positivity
  have hmgf := hasSubgaussianMGF_sSup_gaborRealComp_sub_integral hL j
  have htail := hmgf.measure_ge_le hε_pos.le
  rw [Real.coe_toNNReal _ Real.pi_pos.le] at htail
  have hmean := (integrable_and_integral_sSup_gaborRealComp_le hL j).2
  have hsub_set :
      {ξ : 𝓢'(ℝ, ℂ) | (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L) <
        sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L)} ⊆
      {ξ : 𝓢'(ℝ, ℂ) | τ * Real.sqrt (Real.log L) ≤
        sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L) -
          ∫ η : 𝓢'(ℝ, ℂ), sSup ((fun z : ℂ ↦ gaborRealComp j η z) '' gaborBox L)
            ∂whiteNoiseMeasure} := by
    intro ξ hξ
    simp only [mem_ofPred_eq] at hξ ⊢
    linarith [show (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L) =
      14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) + τ * Real.sqrt (Real.log L) by ring]
  have hexp_eq : Real.exp (-(τ * Real.sqrt (Real.log L)) ^ 2 / (2 * Real.pi)) =
      Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) := by
    congr 1
    rw [mul_pow, Real.sq_sqrt hlog_pos.le]
    ring
  exact (measureReal_mono hsub_set).trans (htail.trans_eq hexp_eq)

/-! ### 4. Main High-Probability Boundedness Bound -/

/-- Upper tail bound on `whiteNoiseGaborSup L ξ` under `whiteNoiseMeasure` for `L ≥ π` and
`τ > 0`. -/
theorem measureReal_whiteNoiseGaborSup_gt_le {L τ : ℝ} (hL : Real.pi ≤ L) (hτ : 0 < τ) :
    whiteNoiseMeasure.real
        {ξ : 𝓢'(ℝ, ℂ) |
          Real.sqrt 2 * (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L) <
            whiteNoiseGaborSup L ξ} ≤
      4 * Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) := by
  have hL_nn : 0 ≤ L := Real.pi_pos.le.trans hL
  let T : ℝ := (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L)
  let E : Fin 4 → Set 𝓢'(ℝ, ℂ) := fun j ↦
    {ξ : 𝓢'(ℝ, ℂ) | T < sSup ((fun z : ℂ ↦ gaborRealComp j ξ z) '' gaborBox L)}
  have hunion_sub :
      {ξ : 𝓢'(ℝ, ℂ) | Real.sqrt 2 * T < whiteNoiseGaborSup L ξ} ⊆
        E 0 ∪ (E 1 ∪ (E 2 ∪ E 3)) := by
    intro ξ hξ
    simp only [mem_ofPred_eq, mem_union, E] at hξ ⊢
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1, h2, h3⟩
    have h0' : whiteNoiseGaborReSup L ξ ≤ T := by
      simpa [whiteNoiseGaborReSup_def, gaborRealComp] using h0
    have h1' : whiteNoiseGaborReSup L (-ξ) ≤ T := by
      have hneg_eq : ((fun z : ℂ ↦ (whiteNoiseGabor (-ξ) z).re) '' gaborBox L) =
          ((fun z : ℂ ↦ gaborRealComp 1 ξ z) '' gaborBox L) := by
        ext r; simp [gaborRealComp, whiteNoiseGabor_neg]
      rw [whiteNoiseGaborReSup_def, hneg_eq]
      exact h1
    have h2' : whiteNoiseGaborImSup L ξ ≤ T := by
      simpa [whiteNoiseGaborImSup_def, gaborRealComp] using h2
    have h3' : whiteNoiseGaborImSup L (-ξ) ≤ T := by
      have hneg_eq : ((fun z : ℂ ↦ (whiteNoiseGabor (-ξ) z).im) '' gaborBox L) =
          ((fun z : ℂ ↦ gaborRealComp 3 ξ z) '' gaborBox L) := by
        ext r; simp [gaborRealComp, whiteNoiseGabor_neg]
      rw [whiteNoiseGaborImSup_def, hneg_eq]
      exact h3
    have hmax_le :
        max (max (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)))
            (max (whiteNoiseGaborImSup L ξ) (whiteNoiseGaborImSup L (-ξ))) ≤ T :=
      max_le (max_le h0' h1') (max_le h2' h3')
    have hsup_le := (whiteNoiseGaborSup_le_sqrt_two_mul_max hL_nn ξ).trans
      (mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg _))
    linarith
  have hb0 := measureReal_sSup_gaborRealComp_gt_le hL hτ 0
  have hb1 := measureReal_sSup_gaborRealComp_gt_le hL hτ 1
  have hb2 := measureReal_sSup_gaborRealComp_gt_le hL hτ 2
  have hb3 := measureReal_sSup_gaborRealComp_gt_le hL hτ 3
  have hu1 := measureReal_union_le (μ := whiteNoiseMeasure) (E 0) (E 1 ∪ (E 2 ∪ E 3))
  have hu2 := measureReal_union_le (μ := whiteNoiseMeasure) (E 1) (E 2 ∪ E 3)
  have hu3 := measureReal_union_le (μ := whiteNoiseMeasure) (E 2) (E 3)
  have hmono := measureReal_mono (μ := whiteNoiseMeasure) hunion_sub
  dsimp only [E, T] at hb0 hb1 hb2 hb3 hmono hu1 hu2 hu3 ⊢
  have hgoal :
      whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | Real.sqrt 2 * T < whiteNoiseGaborSup L ξ} ≤
        4 * Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) := by
    linarith
  simpa only [T, mul_assoc] using hgoal

/-- High-probability supremum bound on `whiteNoiseGaborSup L ξ`: for every `L ≥ π` and `τ > 0`,
with `whiteNoiseMeasure`-probability at least `1 - 4 exp(-(τ² / (2π)) log L)`,
`sup_{z ∈ 𝔹_L} ‖ℱ[ξ](z)‖ ≤ √2 (14 K + τ) √(log L)`, where `K = whiteNoiseBoundConst > 0`. -/
theorem boundedness_whiteNoise {L τ : ℝ} (hL : Real.pi ≤ L) (hτ : 0 < τ) :
    1 - 4 * Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) ≤
      whiteNoiseMeasure.real
        {ξ : 𝓢'(ℝ, ℂ) |
          whiteNoiseGaborSup L ξ ≤
            Real.sqrt 2 * (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L)} := by
  let B : ℝ := Real.sqrt 2 * (14 * whiteNoiseBoundConst + τ) * Real.sqrt (Real.log L)
  have hbad_le : whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ} ≤
      4 * Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) :=
    measureReal_whiteNoiseGaborSup_gt_le hL hτ
  have hcompl :
      {ξ : 𝓢'(ℝ, ℂ) | whiteNoiseGaborSup L ξ ≤ B} =
        {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ}ᶜ := by
    ext ξ
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  change 1 - 4 * Real.exp (-τ ^ 2 / (2 * Real.pi) * Real.log L) ≤
    whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | whiteNoiseGaborSup L ξ ≤ B}
  rw [hcompl]
  have huniv :
      whiteNoiseMeasure.real univ ≤
        whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ}ᶜ +
          whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ} := by
    rw [← union_compl_self {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ}, union_comm]
    exact measureReal_union_le _ _
  rw [probReal_univ] at huniv
  linarith

end Papers.arxiv_2105_02471
