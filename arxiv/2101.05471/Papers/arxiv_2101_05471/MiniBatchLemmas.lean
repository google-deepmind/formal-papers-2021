module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.StochasticLemmas
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Tactic

/-!
# Mini-Batch Gradient Lemmas for Practical Adam (`arXiv:2101.05471v2`)

This module establishes the mini-batch stochastic gradient foundations for Chen, Shen, Zou, and
Liu (`arXiv:2101.05471v2`) under standard Lean axioms:

1. `MiniBatchAssumptions.of_condIndepFun`: constructs `MiniBatchAssumptions` (including the
   conditional uncorrelatedness field `sample_cond_orthog`) from pairwise conditional independence
   `ProbabilityTheory.CondIndepFun` given `ℱ (t - 1)`.
2. `MiniBatchAssumptions.toAdamAssumptions`: bridges mini-batch assumptions (A1)–(A5) to the
   single-stream `AdamAssumptions` on the averaged gradient `miniBatchGrad gSamples`.
3. `condExp_norm_miniBatchGrad_sub_grad_sq_le` and `expected_norm_miniBatchGrad_sub_grad_sq_le`:
   conditional and unconditional variance reduction (`σ^2 / s`, Lemma `reduce_variance`).
4. `expected_sum_normalizedGrad_sq_le_miniBatch_repaired`: repaired bound on the expected sum of
   squared normalized mini-batch gradients under constant `θ_t = 1 - θVal / T ≥ 1/4` (repaired
   Lemma `sumgv`).
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace ProbabilityTheory

noncomputable section

public section

variable {d : ℕ} {Ω : Type*}

section MeasSpaceParam

variable {m₀ : MeasurableSpace Ω}

/-! ### Private Helpers for Integrability, Conditional Expectation, and Elementary Inequalities -/

private theorem stronglyMeasurable_coord_mb {m : MeasurableSpace Ω}
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u) (k : Fin d) :
    StronglyMeasurable[m] (fun ω => u ω k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hu

private theorem integrable_of_sq_integrable_mb {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : AEStronglyMeasurable u μ)
    (hu_sq : Integrable (fun ω => ‖u ω‖ ^ 2) μ) :
    Integrable u μ :=
  ((integrable_const (1 : ℝ)).add hu_sq).mono' hu_meas
    (Filter.Eventually.of_forall fun ω => by
      rw [Pi.add_apply]; nlinarith [sq_nonneg (‖u ω‖ - 1)])

private theorem integrable_inner_of_sq_mb {μ : Measure[m₀] Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_sq : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (hv_sq : Integrable (fun ω => ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω => inner ℝ (u ω) (v ω)) μ := by
  refine ((hu_sq.add hv_sq).const_mul (1 / 2 : ℝ)).mono'
    (continuous_inner.comp_aestronglyMeasurable₂ hu_meas hv_meas)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h1 := abs_real_inner_le_norm (u ω) (v ω)
  have h2 : ‖u ω‖ * ‖v ω‖ ≤ (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  linarith

private theorem ae_norm_le_G_of_condExp_eq {m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {g grad : Ω → EuclideanSpace ℝ (Fin d)}
    {G : ℝ} (hG : 0 ≤ G) (hg_int : Integrable g μ)
    (hg_sq : Integrable (fun ω => ‖g ω‖ ^ 2) μ) (_hgrad_meas : StronglyMeasurable[m] grad)
    (hunb : μ[g | m] =ᵐ[μ] grad)
    (hsec : μ[fun ω => ‖g ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => G ^ 2) :
    ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ G := by
  rcases eq_or_lt_of_le hG with rfl | hG_pos
  · have hce_nn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω => ‖g ω‖ ^ 2 | m] :=
      condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    have hce_zero : μ[fun ω => ‖g ω‖ ^ 2 | m] =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hce_nn, hsec] with ω h1 h2
      dsimp only [Pi.zero_apply] at h1
      have h2' : μ[fun ω => ‖g ω‖ ^ 2 | m] ω ≤ (0 : ℝ) ^ 2 := h2
      nlinarith
    have hint_zero : ∫ ω, ‖g ω‖ ^ 2 ∂μ = 0 := by
      rw [← integral_condExp hm, integral_congr_ae hce_zero, integral_zero]
    have hg_sq_zero : (fun ω => ‖g ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
        hg_sq).mp hint_zero
    have hg_zero : g =ᵐ[μ] 0 := by
      filter_upwards [hg_sq_zero] with ω hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hce_g_zero : μ[g | m] =ᵐ[μ] 0 :=
      (condExp_congr_ae hg_zero).trans (by simp [condExp_zero])
    filter_upwards [hunb, hce_g_zero] with ω h1 h2
    rw [← h1, h2]; simp
  · have hbound : ∀ ω, ‖g ω‖ ≤ (2 * G)⁻¹ * (‖g ω‖ ^ 2 + G ^ 2) := fun ω => by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖g ω‖ - G)]
    have hint_rhs : Integrable (fun ω => (2 * G)⁻¹ * (‖g ω‖ ^ 2 + G ^ 2)) μ :=
      (hg_sq.add (integrable_const _)).const_mul _
    have hmono : μ[fun ω => ‖g ω‖ | m] ≤ᵐ[μ]
        μ[fun ω => (2 * G)⁻¹ * (‖g ω‖ ^ 2 + G ^ 2) | m] :=
      condExp_mono hg_int.norm hint_rhs (Filter.Eventually.of_forall hbound)
    have hsmul : μ[fun ω => (2 * G)⁻¹ * (‖g ω‖ ^ 2 + G ^ 2) | m] =ᵐ[μ]
        (2 * G)⁻¹ • μ[fun ω => ‖g ω‖ ^ 2 + G ^ 2 | m] :=
      condExp_smul (μ := μ) (2 * G)⁻¹ (fun ω => ‖g ω‖ ^ 2 + G ^ 2) m
    have hadd : μ[fun ω => ‖g ω‖ ^ 2 + G ^ 2 | m] =ᵐ[μ]
        μ[fun ω => ‖g ω‖ ^ 2 | m] + μ[fun _ => G ^ 2 | m] :=
      condExp_add hg_sq (integrable_const _) m
    have hconst : μ[fun _ : Ω => G ^ 2 | m] = fun _ => G ^ 2 := condExp_const hm (G ^ 2)
    have hnorm := norm_condExp_le (m := m) (μ := μ) g
    filter_upwards [hunb, hnorm, hmono, hsmul, hadd, hsec] with ω h1 h2 h3 h4 h5 h6
    have h4' : μ[fun ω => (2 * G)⁻¹ * (‖g ω‖ ^ 2 + G ^ 2) | m] ω =
        (2 * G)⁻¹ * μ[fun ω => ‖g ω‖ ^ 2 + G ^ 2 | m] ω := h4
    have h5' : μ[fun ω => ‖g ω‖ ^ 2 + G ^ 2 | m] ω =
        μ[fun ω => ‖g ω‖ ^ 2 | m] ω + G ^ 2 := by
      simpa [hconst] using h5
    have h6' : μ[fun ω => ‖g ω‖ ^ 2 | m] ω ≤ G ^ 2 := h6
    have hle : ‖grad ω‖ ≤ (2 * G)⁻¹ * (G ^ 2 + G ^ 2) := by
      calc ‖grad ω‖ = ‖μ[g | m] ω‖ := by rw [h1]
        _ ≤ μ[fun ω => ‖g ω‖ | m] ω := h2
        _ ≤ μ[fun ω => (2 * G)⁻¹ * (‖g ω‖ ^ 2 + G ^ 2) | m] ω := h3
        _ = (2 * G)⁻¹ * (μ[fun ω => ‖g ω‖ ^ 2 | m] ω + G ^ 2) := by rw [h4', h5']
        _ ≤ (2 * G)⁻¹ * (G ^ 2 + G ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
    have heq : (2 * G)⁻¹ * (G ^ 2 + G ^ 2) = G := by
      have hGne : G ≠ 0 := ne_of_gt hG_pos
      field_simp
      ring
    linarith

private theorem norm_miniBatchGrad_sq_le_avg {s : ℕ} (hs : 0 < s)
    (gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖miniBatchGrad gSamples t ω‖ ^ 2 ≤ (s : ℝ)⁻¹ * ∑ i : Fin s, ‖gSamples t i ω‖ ^ 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  rw [miniBatchGrad_def]
  have hnorm : ‖(s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i ω‖ ≤
      (s : ℝ)⁻¹ * ∑ i : Fin s, ‖gSamples t i ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hs_pos.le)
  have hsq : ‖(s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i ω‖ ^ 2 ≤
      ((s : ℝ)⁻¹ * ∑ i : Fin s, ‖gSamples t i ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
    (fun _ => (1 : ℝ)) (fun i => ‖gSamples t i ω‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  calc ‖(s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i ω‖ ^ 2
      ≤ (s : ℝ)⁻¹ ^ 2 * (∑ i : Fin s, ‖gSamples t i ω‖) ^ 2 := by simpa [mul_pow] using hsq
    _ ≤ (s : ℝ)⁻¹ ^ 2 * ((s : ℝ) * ∑ i : Fin s, ‖gSamples t i ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (s : ℝ)⁻¹ * ∑ i : Fin s, ‖gSamples t i ω‖ ^ 2 := by
        field_simp

private theorem real_log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
  have hlog_split : Real.log (Real.sqrt x) = Real.log (Real.sqrt x / 2) + Real.log 2 := by
    rw [← Real.log_mul (ne_of_gt (div_pos hsx two_pos)) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
  have hle1 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hsx two_pos)
  have hle2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  linarith

private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_sq,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-! ### 1. Measurability, Boundedness, and Conditional Independence Constructor -/

/-- The averaged mini-batch gradient `miniBatchGrad gSamples t` is `ℱ t`-strongly measurable
whenever each sample `gSamples t i` is `ℱ t`-strongly measurable. -/
theorem stronglyMeasurable_miniBatchGrad {ℱ : Filtration ℕ m₀} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ t ≥ 1, ∀ i : Fin s, StronglyMeasurable[ℱ t] (gSamples t i))
    {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[ℱ t] (miniBatchGrad gSamples t) := by
  have heq : miniBatchGrad gSamples t = fun ω => (s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i ω := by
    funext ω; exact miniBatchGrad_def gSamples t ω
  rw [heq]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ => hmeas t ht i).const_smul
    (s : ℝ)⁻¹

/-- Under `MiniBatchAssumptions`, the deterministic gradient at the mini-batch Adam iterate
satisfies `‖∇f(x_t)‖ ≤ G` almost surely for all `t ≥ 1`. -/
theorem ae_norm_grad_le_G {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples)
    {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂μ, ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ≤ G := by
  let i₀ : Fin s := ⟨0, hM.s_pos⟩
  have hgrad_meas : StronglyMeasurable[ℱ (t - 1)]
      (fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)) :=
    hM.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_xSeq
        (fun n hn => stronglyMeasurable_miniBatchGrad hM.sample_meas hn) t)
  have hi₀_int : Integrable (gSamples t i₀) μ :=
    integrable_of_sq_integrable_mb ((hM.sample_meas t ht i₀).mono (ℱ.le t)).aestronglyMeasurable
      (hM.sample_sq_integrable t ht i₀)
  exact ae_norm_le_G_of_condExp_eq (ℱ.le (t - 1)) hM.G_nonneg hi₀_int
    (hM.sample_sq_integrable t ht i₀) hgrad_meas (hM.sample_unbiased t ht i₀)
    (hM.sample_second_moment_le t ht i₀)

/-- Under `MiniBatchAssumptions`, `‖∇f(x_t)‖^2` is `μ`-integrable for all `t ≥ 1`. -/
theorem norm_grad_xSeq_sq_integrable_of_miniBatch {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε : ℝ}
    {α β θ : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) μ := by
  have hgrad_meas : StronglyMeasurable[m₀]
      (fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)) :=
    (hM.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_xSeq
        (fun n hn => stronglyMeasurable_miniBatchGrad hM.sample_meas hn) t)).mono
      (ℱ.le (t - 1))
  refine (integrable_const (G ^ 2)).mono' (hgrad_meas.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_norm_grad_le_G hM ht] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

end MeasSpaceParam

private theorem condExp_inner_samples_eq [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ t ≥ 1, ∀ i : Fin s, StronglyMeasurable[ℱ t] (gSamples t i))
    (hsq : ∀ t ≥ 1, ∀ i : Fin s, Integrable (fun ω => ‖gSamples t i ω‖ ^ 2) μ)
    (hunb : ∀ t ≥ 1, ∀ i : Fin s,
      μ[gSamples t i | ℱ (t - 1)] =ᵐ[μ]
        fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))
    (hIndep : ∀ t ≥ 1, ∀ i j : Fin s, i ≠ j →
      ProbabilityTheory.CondIndepFun (ℱ (t - 1)) (ℱ.le (t - 1))
        (gSamples t i) (gSamples t j) μ)
    {t : ℕ} (ht : 1 ≤ t) {i j : Fin s} (hij : i ≠ j) :
    let grad := fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)
    μ[fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω) | ℱ (t - 1)] =ᵐ[μ]
      fun ω => inner ℝ (grad ω) (grad ω) := by
  intro grad
  have hm : ℱ (t - 1) ≤ m₀ := ℱ.le (t - 1)
  have hgi_meas : Measurable[m₀] (gSamples t i) :=
    ((hmeas t ht i).mono (ℱ.le t)).measurable
  have hgj_meas : Measurable[m₀] (gSamples t j) :=
    ((hmeas t ht j).mono (ℱ.le t)).measurable
  have hgi_int : Integrable (gSamples t i) μ :=
    integrable_of_sq_integrable_mb (hgi_meas.stronglyMeasurable.aestronglyMeasurable (μ := μ))
      (hsq t ht i)
  have hgj_int : Integrable (gSamples t j) μ :=
    integrable_of_sq_integrable_mb (hgj_meas.stronglyMeasurable.aestronglyMeasurable (μ := μ))
      (hsq t ht j)
  have hij_int : Integrable (fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) μ :=
    integrable_inner_of_sq_mb (hgi_meas.stronglyMeasurable.aestronglyMeasurable (μ := μ))
      (hgj_meas.stronglyMeasurable.aestronglyMeasurable (μ := μ)) (hsq t ht i) (hsq t ht j)
  have hce_ij := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hij_int
  have hce_i := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hgi_int
  have hce_j := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hgj_int
  have hk_int_i :
      ∀ᵐ ω ∂μ, Integrable (gSamples t i) (ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω) :=
    hgi_int.condExpKernel_ae
  have hk_int_j :
      ∀ᵐ ω ∂μ, Integrable (gSamples t j) (ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω) :=
    hgj_int.condExpKernel_ae
  have hmap_trim :
      (ProbabilityTheory.condExpKernel μ (ℱ (t - 1))).map
          (fun ω => (gSamples t i ω, gSamples t j ω))
        =ᵐ[μ.trim hm]
      ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1))).map (gSamples t i)).prod
        ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1))).map (gSamples t j)) :=
    (ProbabilityTheory.condIndepFun_iff_map_prod_eq_prod_map_map hgi_meas hgj_meas).mp
      (hIndep t ht i j hij)
  have hmap_ae := ae_eq_of_ae_eq_trim hmap_trim
  have hind_k : ∀ᵐ ω ∂μ,
      ProbabilityTheory.IndepFun (gSamples t i) (gSamples t j)
        (ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω) := by
    filter_upwards [hmap_ae] with ω hω
    have hprod_eq :
        (ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω).map
            (fun y => (gSamples t i y, gSamples t j y)) =
        ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω).map (gSamples t i)).prod
          ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω).map (gSamples t j)) := by
      have h1 :
          ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1))).map
              (fun y => (gSamples t i y, gSamples t j y))) ω =
            (ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω).map
              (fun y => (gSamples t i y, gSamples t j y)) :=
        ProbabilityTheory.Kernel.map_apply _ (hgi_meas.prodMk hgj_meas) ω
      have h2 :
          (((ProbabilityTheory.condExpKernel μ (ℱ (t - 1))).map (gSamples t i)).prod
              ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1))).map (gSamples t j))) ω =
            ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω).map (gSamples t i)).prod
              ((ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω).map (gSamples t j)) := by
        rw [ProbabilityTheory.Kernel.prod_apply,
          ProbabilityTheory.Kernel.map_apply _ hgi_meas ω,
          ProbabilityTheory.Kernel.map_apply _ hgj_meas ω]
      rw [← h1, ← h2, hω]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hgi_meas.aemeasurable hgj_meas.aemeasurable).mpr hprod_eq
  filter_upwards [hce_ij, hce_i, hce_j, hunb t ht i, hunb t ht j,
    hk_int_i, hk_int_j, hind_k] with ω hij_eq hi_eq hj_eq hui huj hki hkj hind
  have hbilin := hind.integral_bilin hki hkj (innerSL ℝ)
  have hi_val :
      ∫ y, gSamples t i y ∂ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω = grad ω := by
    rw [← hi_eq]; exact hui
  have hj_val :
      ∫ y, gSamples t j y ∂ProbabilityTheory.condExpKernel μ (ℱ (t - 1)) ω = grad ω := by
    rw [← hj_eq]; exact huj
  rw [hij_eq]
  simpa only [innerSL_apply_apply ℝ, hi_val, hj_val] using hbilin

private theorem condExp_inner_sample_grad_eq {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L G ε : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hs_pos : 0 < s) (hG : 0 ≤ G) (hlip : Optimization.IsLipschitzGrad L f)
    (hmeas : ∀ t ≥ 1, ∀ i : Fin s, StronglyMeasurable[ℱ t] (gSamples t i))
    (hsq : ∀ t ≥ 1, ∀ i : Fin s, Integrable (fun ω => ‖gSamples t i ω‖ ^ 2) μ)
    (hunb : ∀ t ≥ 1, ∀ i : Fin s,
      μ[gSamples t i | ℱ (t - 1)] =ᵐ[μ]
        fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))
    (hsec : ∀ t ≥ 1, ∀ i : Fin s,
      μ[fun ω => ‖gSamples t i ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ] fun _ => G ^ 2)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin s) :
    let grad := fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)
    μ[fun ω => inner ℝ (gSamples t i ω) (grad ω) | ℱ (t - 1)] =ᵐ[μ]
      fun ω => inner ℝ (grad ω) (grad ω) := by
  intro grad
  set m := ℱ (t - 1)
  have hm : m ≤ m₀ := ℱ.le (t - 1)
  have hgrad_meas : StronglyMeasurable[m] grad :=
    hlip.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_xSeq (fun n hn => stronglyMeasurable_miniBatchGrad hmeas hn) t)
  let i₀ : Fin s := ⟨0, hs_pos⟩
  have hi₀_int : Integrable (gSamples t i₀) μ :=
    integrable_of_sq_integrable_mb ((hmeas t ht i₀).mono (ℱ.le t)).aestronglyMeasurable
      (hsq t ht i₀)
  have hgrad_bd : ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ G :=
    ae_norm_le_G_of_condExp_eq hm hG hi₀_int (hsq t ht i₀) hgrad_meas (hunb t ht i₀)
      (hsec t ht i₀)
  have hgi_int : Integrable (gSamples t i) μ :=
    integrable_of_sq_integrable_mb ((hmeas t ht i).mono (ℱ.le t)).aestronglyMeasurable
      (hsq t ht i)
  have hterm_int : ∀ k : Fin d,
      Integrable (fun ω => grad ω k * gSamples t i ω k) μ := fun k => by
    have hk_grad : StronglyMeasurable[m₀] (fun ω => grad ω k) :=
      (stronglyMeasurable_coord_mb hgrad_meas k).mono hm
    have hk_g : StronglyMeasurable[m₀] (fun ω => gSamples t i ω k) :=
      (stronglyMeasurable_coord_mb (hmeas t ht i) k).mono (ℱ.le t)
    have hgk_int : Integrable (fun ω => gSamples t i ω k) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hgi_int
    refine (hgk_int.norm.const_mul G).mono' (hk_grad.mul hk_g).aestronglyMeasurable ?_
    filter_upwards [hgrad_bd] with ω hω
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (le_trans (PiLp.norm_apply_le (grad ω) k) hω) (abs_nonneg _)
  have hexpand : (fun ω => inner ℝ (gSamples t i ω) (grad ω)) =
      ∑ k : Fin d, fun ω => grad ω k * gSamples t i ω k := by
    funext ω
    rw [Finset.sum_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, conj_trivial]
  rw [hexpand]
  have hsum_ce : μ[∑ k : Fin d, fun ω => grad ω k * gSamples t i ω k | m] =ᵐ[μ]
      ∑ k : Fin d, μ[fun ω => grad ω k * gSamples t i ω k | m] :=
    condExp_finsetSum (fun k _ => hterm_int k) m
  have hcoord_ce : ∀ k : Fin d,
      μ[fun ω => grad ω k * gSamples t i ω k | m] =ᵐ[μ] fun ω => grad ω k * grad ω k := by
    intro k
    have hk_int : Integrable (fun ω => gSamples t i ω k) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hgi_int
    have hpull := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_coord_mb hgrad_meas k)
      (hterm_int k) hk_int
    have hproj := ContinuousLinearMap.comp_condExp_comm (m := m) hgi_int
      (EuclideanSpace.proj (𝕜 := ℝ) k)
    filter_upwards [hpull, hproj, hunb t ht i] with ω h1 h2 h3
    have h2' : μ[gSamples t i | m] ω k = μ[fun ω' => gSamples t i ω' k | m] ω := h2
    change μ[fun ω' => grad ω' k * gSamples t i ω' k | m] ω =
      grad ω k * μ[fun ω' => gSamples t i ω' k | m] ω at h1
    rw [h1, ← h2', h3]
  have hfin : (∑ k : Fin d, μ[fun ω => grad ω k * gSamples t i ω k | m]) =ᵐ[μ]
      fun ω => ∑ k : Fin d, grad ω k * grad ω k := by
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.univ : Finset (Fin d)),
        μ[fun ω' => grad ω' k * gSamples t i ω' k | m] ω = grad ω k * grad ω k :=
      (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun k _ => hcoord_ce k
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk => hω k hk
  refine hsum_ce.trans (hfin.trans (Filter.Eventually.of_forall fun ω => ?_))
  dsimp only
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, conj_trivial]

/-- Constructor for `MiniBatchAssumptions` replacing `sample_cond_orthog` with pairwise
conditional independence `ProbabilityTheory.CondIndepFun` given `ℱ (t - 1)`. -/
theorem MiniBatchAssumptions.of_condIndepFun
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {s : ℕ}
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε : ℝ}
    {α β θ : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hs_pos : 0 < s) (hε : 0 < ε) (hG : 0 ≤ G) (hσ : 0 ≤ σ)
    (hlow : ∀ x, fStar ≤ f x)
    (hlip : Optimization.IsLipschitzGrad L f)
    (hmeas : ∀ t ≥ 1, ∀ i : Fin s, StronglyMeasurable[ℱ t] (gSamples t i))
    (hsq : ∀ t ≥ 1, ∀ i : Fin s, Integrable (fun ω => ‖gSamples t i ω‖ ^ 2) μ)
    (hunb : ∀ t ≥ 1, ∀ i : Fin s,
      μ[gSamples t i | ℱ (t - 1)] =ᵐ[μ]
        fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))
    (hsec : ∀ t ≥ 1, ∀ i : Fin s,
      μ[fun ω => ‖gSamples t i ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ] fun _ => G ^ 2)
    (hvar : ∀ t ≥ 1, ∀ i : Fin s,
      μ[fun ω => ‖gSamples t i ω -
          gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
        fun _ => σ ^ 2)
    (hIndep : ∀ t ≥ 1, ∀ i j : Fin s, i ≠ j →
      ProbabilityTheory.CondIndepFun (ℱ (t - 1)) (ℱ.le (t - 1))
        (gSamples t i) (gSamples t j) μ) :
    MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples := by
  refine
    { s_pos := hs_pos
      eps_pos := hε
      G_nonneg := hG
      sigma_nonneg := hσ
      lower_bound := hlow
      lipschitz_grad := hlip
      sample_meas := hmeas
      sample_sq_integrable := hsq
      sample_unbiased := hunb
      sample_second_moment_le := hsec
      sample_var_le := hvar
      sample_cond_orthog := fun t ht i j hij => ?_ }
  have hm : ℱ (t - 1) ≤ m₀ := ℱ.le (t - 1)
  let grad := fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)
  have hgrad_meas : StronglyMeasurable[ℱ (t - 1)] grad :=
    hlip.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_xSeq (fun n hn => stronglyMeasurable_miniBatchGrad hmeas hn) t)
  let i₀ : Fin s := ⟨0, hs_pos⟩
  have hi₀_int : Integrable (gSamples t i₀) μ :=
    integrable_of_sq_integrable_mb ((hmeas t ht i₀).mono (ℱ.le t)).aestronglyMeasurable
      (hsq t ht i₀)
  have hgrad_bd : ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ G :=
    ae_norm_le_G_of_condExp_eq hm hG hi₀_int (hsq t ht i₀) hgrad_meas (hunb t ht i₀)
      (hsec t ht i₀)
  have hgrad_sq_int : Integrable (fun ω => ‖grad ω‖ ^ 2) μ := by
    refine (integrable_const (G ^ 2)).mono'
      ((hgrad_meas.mono hm).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hgrad_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hgi_meas : AEStronglyMeasurable (gSamples t i) μ :=
    ((hmeas t ht i).mono (ℱ.le t)).aestronglyMeasurable
  have hgj_meas : AEStronglyMeasurable (gSamples t j) μ :=
    ((hmeas t ht j).mono (ℱ.le t)).aestronglyMeasurable
  have hgrad_m₀ : AEStronglyMeasurable grad μ := (hgrad_meas.mono hm).aestronglyMeasurable
  have hint_ij := integrable_inner_of_sq_mb hgi_meas hgj_meas (hsq t ht i) (hsq t ht j)
  have hint_ig := integrable_inner_of_sq_mb hgi_meas hgrad_m₀ (hsq t ht i) hgrad_sq_int
  have hint_gj := integrable_inner_of_sq_mb hgrad_m₀ hgj_meas hgrad_sq_int (hsq t ht j)
  have hint_gg := integrable_inner_of_sq_mb hgrad_m₀ hgrad_m₀ hgrad_sq_int hgrad_sq_int
  have hce_ij := condExp_inner_samples_eq hmeas hsq hunb hIndep ht hij
  have hce_ig := condExp_inner_sample_grad_eq hs_pos hG hlip hmeas hsq hunb hsec ht i
  have hce_gj_comm : (fun ω => inner ℝ (grad ω) (gSamples t j ω)) =
      fun ω => inner ℝ (gSamples t j ω) (grad ω) := by
    funext ω; exact real_inner_comm _ _
  have hce_gj : μ[fun ω => inner ℝ (grad ω) (gSamples t j ω) | ℱ (t - 1)] =ᵐ[μ]
      fun ω => inner ℝ (grad ω) (grad ω) := by
    rw [hce_gj_comm]
    exact condExp_inner_sample_grad_eq hs_pos hG hlip hmeas hsq hunb hsec ht j
  have hce_gg : μ[fun ω => inner ℝ (grad ω) (grad ω) | ℱ (t - 1)] =ᵐ[μ]
      fun ω => inner ℝ (grad ω) (grad ω) :=
    Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hm
        (continuous_inner.comp_stronglyMeasurable (hgrad_meas.prodMk hgrad_meas)) hint_gg)
  have hexpand :
      (fun ω => inner ℝ (gSamples t i ω - grad ω) (gSamples t j ω - grad ω)) =
      (fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) -
        (fun ω => inner ℝ (gSamples t i ω) (grad ω)) -
        (fun ω => inner ℝ (grad ω) (gSamples t j ω)) +
        (fun ω => inner ℝ (grad ω) (grad ω)) := by
    funext ω
    simp only [Pi.sub_apply, Pi.add_apply, inner_sub_left, inner_sub_right]
    ring
  rw [hexpand]
  have h1 := condExp_add ((hint_ij.sub hint_ig).sub hint_gj) hint_gg (ℱ (t - 1))
  have h2 := condExp_sub (hint_ij.sub hint_ig) hint_gj (ℱ (t - 1))
  have h3 := condExp_sub hint_ij hint_ig (ℱ (t - 1))
  filter_upwards [h1, h2, h3, hce_ij, hce_ig, hce_gj, hce_gg] with ω e1 e2 e3 a1 a2 a3 a4
  have e1' :
      μ[(fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) -
          (fun ω => inner ℝ (gSamples t i ω) (grad ω)) -
          (fun ω => inner ℝ (grad ω) (gSamples t j ω)) +
          (fun ω => inner ℝ (grad ω) (grad ω)) | ℱ (t - 1)] ω =
        μ[(fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) -
          (fun ω => inner ℝ (gSamples t i ω) (grad ω)) -
          (fun ω => inner ℝ (grad ω) (gSamples t j ω)) | ℱ (t - 1)] ω +
          μ[fun ω => inner ℝ (grad ω) (grad ω) | ℱ (t - 1)] ω := e1
  have e2' :
      μ[(fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) -
          (fun ω => inner ℝ (gSamples t i ω) (grad ω)) -
          (fun ω => inner ℝ (grad ω) (gSamples t j ω)) | ℱ (t - 1)] ω =
        μ[(fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) -
          (fun ω => inner ℝ (gSamples t i ω) (grad ω)) | ℱ (t - 1)] ω -
          μ[fun ω => inner ℝ (grad ω) (gSamples t j ω) | ℱ (t - 1)] ω := e2
  have e3' :
      μ[(fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω)) -
          (fun ω => inner ℝ (gSamples t i ω) (grad ω)) | ℱ (t - 1)] ω =
        μ[fun ω => inner ℝ (gSamples t i ω) (gSamples t j ω) | ℱ (t - 1)] ω -
          μ[fun ω => inner ℝ (gSamples t i ω) (grad ω) | ℱ (t - 1)] ω := e3
  change μ[_ | ℱ (t - 1)] ω = 0
  rw [e1', e2', e3', a1, a2, a3, a4]
  ring

section MeasSpaceParam2

variable {m₀ : MeasurableSpace Ω}

/-! ### 2. Bridge to Single-Stream `AdamAssumptions` -/

/-- Under `MiniBatchAssumptions`, the averaged mini-batch gradient satisfies `AdamAssumptions`. -/
theorem MiniBatchAssumptions.toAdamAssumptions {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε : ℝ}
    {α β θ : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples) :
    AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ (miniBatchGrad gSamples) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hM.s_pos
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hg_sq : ∀ t ≥ 1, Integrable (fun ω => ‖miniBatchGrad gSamples t ω‖ ^ 2) μ := fun t ht => by
    refine ((integrable_finsetSum Finset.univ fun i _ =>
      hM.sample_sq_integrable t ht i).const_mul (s : ℝ)⁻¹).mono' ?_
      (Filter.Eventually.of_forall fun ω => ?_)
    · exact (((stronglyMeasurable_miniBatchGrad hM.sample_meas ht).mono
        (ℱ.le t)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_miniBatchGrad_sq_le_avg hM.s_pos gSamples t ω
  refine
    { eps_pos := hM.eps_pos
      G_nonneg := hM.G_nonneg
      lower_bound := hM.lower_bound
      lipschitz_grad := hM.lipschitz_grad
      g_meas := fun t ht => stronglyMeasurable_miniBatchGrad hM.sample_meas ht
      g_sq_integrable := hg_sq
      unbiased := fun t ht => ?_
      second_moment_le := fun t ht => ?_ }
  · have hgi_int : ∀ i : Fin s, Integrable (gSamples t i) μ := fun i =>
      integrable_of_sq_integrable_mb ((hM.sample_meas t ht i).mono (ℱ.le t)).aestronglyMeasurable
        (hM.sample_sq_integrable t ht i)
    have hsum_eq : miniBatchGrad gSamples t = (s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i := by
      funext ω; simp [miniBatchGrad_def]
    rw [hsum_eq]
    have hsmul := condExp_smul (μ := μ) (s : ℝ)⁻¹ (∑ i : Fin s, gSamples t i) (ℱ (t - 1))
    have hsum := condExp_finsetSum (s := Finset.univ) (fun i _ => hgi_int i) (ℱ (t - 1))
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin s)),
        μ[gSamples t i | ℱ (t - 1)] ω =
          gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω) :=
      (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ =>
        hM.sample_unbiased t ht i
    filter_upwards [hsmul, hsum, hall] with ω h1 h2 h3
    have h1' : μ[(s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i | ℱ (t - 1)] ω =
        (s : ℝ)⁻¹ • μ[∑ i : Fin s, gSamples t i | ℱ (t - 1)] ω := h1
    have h2' : μ[∑ i : Fin s, gSamples t i | ℱ (t - 1)] ω =
        ∑ i : Fin s, μ[gSamples t i | ℱ (t - 1)] ω := by
      simpa using h2
    rw [h1', h2']
    calc (s : ℝ)⁻¹ • ∑ i : Fin s, μ[gSamples t i | ℱ (t - 1)] ω
        = (s : ℝ)⁻¹ • ∑ _i : Fin s,
            gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω) := by
          congr 1; exact Finset.sum_congr rfl fun i hi => h3 i hi
      _ = (s : ℝ)⁻¹ • ((s : ℝ) •
            gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω) := by
          rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  · have hsmul_int : Integrable
        ((s : ℝ)⁻¹ • ∑ i : Fin s, fun ω => ‖gSamples t i ω‖ ^ 2) μ := by
      have heq : ((s : ℝ)⁻¹ • ∑ i : Fin s, fun ω => ‖gSamples t i ω‖ ^ 2) =
          fun ω => (s : ℝ)⁻¹ * ∑ i : Fin s, ‖gSamples t i ω‖ ^ 2 := by
        funext ω; simp
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun i _ =>
        hM.sample_sq_integrable t ht i).const_mul _
    have hmono : μ[fun ω => ‖miniBatchGrad gSamples t ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
        μ[(s : ℝ)⁻¹ • ∑ i : Fin s, fun ω => ‖gSamples t i ω‖ ^ 2 | ℱ (t - 1)] :=
      condExp_mono (hg_sq t ht) hsmul_int
        (Filter.Eventually.of_forall fun ω => by
          simpa using norm_miniBatchGrad_sq_le_avg hM.s_pos gSamples t ω)
    have hsmul := condExp_smul (μ := μ) (s : ℝ)⁻¹
      (∑ i : Fin s, fun ω => ‖gSamples t i ω‖ ^ 2) (ℱ (t - 1))
    have hsum :=
      condExp_finsetSum (s := Finset.univ) (fun i _ => hM.sample_sq_integrable t ht i) (ℱ (t - 1))
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin s)),
        μ[fun ω' => ‖gSamples t i ω'‖ ^ 2 | ℱ (t - 1)] ω ≤ G ^ 2 :=
      (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ =>
        hM.sample_second_moment_le t ht i
    filter_upwards [hmono, hsmul, hsum, hall] with ω h0 h1 h2 h3
    have h1' :
        μ[(s : ℝ)⁻¹ • ∑ i : Fin s, fun ω' => ‖gSamples t i ω'‖ ^ 2 | ℱ (t - 1)] ω =
          (s : ℝ)⁻¹ * μ[∑ i : Fin s, fun ω' => ‖gSamples t i ω'‖ ^ 2 | ℱ (t - 1)] ω := h1
    have h2' : μ[∑ i : Fin s, fun ω' => ‖gSamples t i ω'‖ ^ 2 | ℱ (t - 1)] ω =
        ∑ i : Fin s, μ[fun ω' => ‖gSamples t i ω'‖ ^ 2 | ℱ (t - 1)] ω := by
      simpa using h2
    calc μ[fun ω' => ‖miniBatchGrad gSamples t ω'‖ ^ 2 | ℱ (t - 1)] ω
        ≤ (s : ℝ)⁻¹ * ∑ i : Fin s, μ[fun ω' => ‖gSamples t i ω'‖ ^ 2 | ℱ (t - 1)] ω := by
          simpa [h1', h2'] using h0
      _ ≤ (s : ℝ)⁻¹ * ∑ _i : Fin s, G ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => h3 i hi)
            (inv_nonneg.mpr hs_pos.le)
      _ = G ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]

/-! ### 3. Lemma `reduce_variance` (`σ^2 / s` Variance Reduction) -/

/-- Conditional variance reduction for mini-batch gradients:
`E[‖ḡ_t - ∇f(x_t)‖^2 | ℱ_{t-1}] ≤ σ^2 / s` a.e. -/
theorem condExp_norm_miniBatchGrad_sub_grad_sq_le
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples)
    {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω => ‖miniBatchGrad gSamples t ω -
        gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
      fun _ => σ ^ 2 / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hM.s_pos
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  let grad := fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)
  let diff : Fin s → Ω → EuclideanSpace ℝ (Fin d) := fun i ω => gSamples t i ω - grad ω
  have hgrad_sq_int : Integrable (fun ω => ‖grad ω‖ ^ 2) μ :=
    norm_grad_xSeq_sq_integrable_of_miniBatch hM ht
  have hgrad_m₀ : StronglyMeasurable[m₀] grad :=
    (hM.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_xSeq
        (fun n hn => stronglyMeasurable_miniBatchGrad hM.sample_meas hn) t)).mono
      (ℱ.le (t - 1))
  have hdiff_meas : ∀ i : Fin s, AEStronglyMeasurable (diff i) μ := fun i =>
    ((hM.sample_meas t ht i).mono (ℱ.le t)).aestronglyMeasurable.sub
      hgrad_m₀.aestronglyMeasurable
  have hdiff_sq_int : ∀ i : Fin s, Integrable (fun ω => ‖diff i ω‖ ^ 2) μ := fun i => by
    refine (((hM.sample_sq_integrable t ht i).add hgrad_sq_int).const_mul 2).mono'
      ((hdiff_meas i).norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    have htri := norm_sub_le (gSamples t i ω) (grad ω)
    nlinarith [sq_nonneg (‖gSamples t i ω‖ - ‖grad ω‖),
      pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hinner_int : ∀ i j : Fin s,
      Integrable (fun ω => inner ℝ (diff i ω) (diff j ω)) μ := fun i j =>
    integrable_inner_of_sq_mb (hdiff_meas i) (hdiff_meas j) (hdiff_sq_int i) (hdiff_sq_int j)
  have havg_eq : ∀ ω, miniBatchGrad gSamples t ω - grad ω =
      (s : ℝ)⁻¹ • ∑ i : Fin s, diff i ω := fun ω => by
    rw [miniBatchGrad_def]
    simp only [diff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hs_ne,
      one_smul]
  have hexpand : (fun ω => ‖miniBatchGrad gSamples t ω - grad ω‖ ^ 2) =
      (s : ℝ)⁻¹ ^ 2 • ∑ i : Fin s, ∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω) := by
    funext ω
    rw [havg_eq ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, inner_sum]
  rw [hexpand]
  have hsum1 : Integrable
      (∑ i : Fin s, ∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω)) μ := by
    have heq : (∑ i : Fin s, ∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω)) =
        fun ω => ∑ i : Fin s, ∑ j : Fin s, inner ℝ (diff i ω) (diff j ω) := by
      funext ω; simp
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hinner_int i j
  have hsmul := condExp_smul (μ := μ) ((s : ℝ)⁻¹ ^ 2)
    (∑ i : Fin s, ∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω)) (ℱ (t - 1))
  have hce_sum1 :
      μ[∑ i : Fin s, ∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω) | ℱ (t - 1)] =ᵐ[μ]
        ∑ i : Fin s, μ[∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω) | ℱ (t - 1)] :=
    condExp_finsetSum (s := Finset.univ)
      (fun i _ => by
        have heq : (∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω)) =
            fun ω => ∑ j : Fin s, inner ℝ (diff i ω) (diff j ω) := by funext ω; simp
        rw [heq]
        exact integrable_finsetSum Finset.univ fun j _ => hinner_int i j)
      (ℱ (t - 1))
  have hce_sum2 : ∀ i : Fin s,
      μ[∑ j : Fin s, fun ω => inner ℝ (diff i ω) (diff j ω) | ℱ (t - 1)] =ᵐ[μ]
        ∑ j : Fin s, μ[fun ω => inner ℝ (diff i ω) (diff j ω) | ℱ (t - 1)] := fun i =>
    condExp_finsetSum (fun j _ => hinner_int i j) (ℱ (t - 1))
  have hce_diag : ∀ i : Fin s,
      μ[fun ω => inner ℝ (diff i ω) (diff i ω) | ℱ (t - 1)] ≤ᵐ[μ] fun _ => σ ^ 2 := fun i => by
    have heq : (fun ω => inner ℝ (diff i ω) (diff i ω)) = fun ω => ‖diff i ω‖ ^ 2 := by
      funext ω; exact real_inner_self_eq_norm_sq _
    rw [heq]
    exact hM.sample_var_le t ht i
  have hpair : ∀ i j : Fin s,
      μ[fun ω => inner ℝ (diff i ω) (diff j ω) | ℱ (t - 1)] ≤ᵐ[μ]
        fun _ => if i = j then σ ^ 2 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simpa using hce_diag i
    · simp only [hij, ↓reduceIte]
      exact (hM.sample_cond_orthog t ht i j hij).le
  have hce_all : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin s)),
      (μ[∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω =
        ∑ j : Fin s, μ[fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω) ∧
      (∀ j ∈ (Finset.univ : Finset (Fin s)),
        μ[fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω ≤
          if i = j then σ ^ 2 else 0) := by
    have h1 : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin s)),
        μ[∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω =
          ∑ j : Fin s, μ[fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω := by
      have h1a : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin s)),
          μ[∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω =
            (∑ j : Fin s, μ[fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)]) ω :=
        (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ => hce_sum2 i
      filter_upwards [h1a] with ω hω i hi
      simpa only [Finset.sum_apply] using hω i hi
    have h2 : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin s)),
        ∀ j ∈ (Finset.univ : Finset (Fin s)),
          μ[fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω ≤
            if i = j then σ ^ 2 else 0 :=
      (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ =>
        (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun j _ => hpair i j
    filter_upwards [h1, h2] with ω ha hb i hi
    exact ⟨ha i hi, hb i hi⟩
  filter_upwards [hsmul, hce_sum1, hce_all] with ω h0 h1 h2
  have h0' :
      μ[(s : ℝ)⁻¹ ^ 2 • ∑ i : Fin s, ∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') |
          ℱ (t - 1)] ω =
        (s : ℝ)⁻¹ ^ 2 *
          μ[∑ i : Fin s, ∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') |
            ℱ (t - 1)] ω := h0
  have h1' :
      μ[∑ i : Fin s, ∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω =
        ∑ i : Fin s, μ[∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') |
          ℱ (t - 1)] ω := by
    simpa only [Finset.sum_apply] using h1
  change μ[_ | ℱ (t - 1)] ω ≤ σ ^ 2 / (s : ℝ)
  rw [h0', h1']
  have hbound : ∑ i : Fin s,
        μ[∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') | ℱ (t - 1)] ω ≤
      ∑ i : Fin s, ∑ j : Fin s, (if i = j then σ ^ 2 else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [(h2 i hi).1]
    exact Finset.sum_le_sum fun j hj => (h2 i hi).2 j hj
  have heval : ∑ i : Fin s, ∑ j : Fin s, (if i = j then σ ^ 2 else 0) = (s : ℝ) * σ ^ 2 := by
    simp
  calc (s : ℝ)⁻¹ ^ 2 *
        ∑ i : Fin s, μ[∑ j : Fin s, fun ω' => inner ℝ (diff i ω') (diff j ω') |
          ℱ (t - 1)] ω
      ≤ (s : ℝ)⁻¹ ^ 2 * ((s : ℝ) * σ ^ 2) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = σ ^ 2 / (s : ℝ) := by field_simp

/-- Unconditional variance reduction for mini-batch gradients (Lemma `reduce_variance`):
`E[‖ḡ_t - ∇f(x_t)‖^2] ≤ σ^2 / s` for all `t ≥ 1`. -/
theorem expected_norm_miniBatchGrad_sub_grad_sq_le
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖miniBatchGrad gSamples t ω -
        gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2 ∂μ ≤
      σ ^ 2 / (s : ℝ) := by
  rw [← integral_condExp (ℱ.le (t - 1))]
  calc ∫ ω, μ[fun ω' => ‖miniBatchGrad gSamples t ω' -
          gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω')‖ ^ 2 | ℱ (t - 1)] ω ∂μ
      ≤ ∫ _ω, σ ^ 2 / (s : ℝ) ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const _)
          (condExp_norm_miniBatchGrad_sub_grad_sq_le hM ht)
    _ = σ ^ 2 / (s : ℝ) := by rw [integral_const, probReal_univ, one_smul]

/-! ### 4. Repaired Lemma `sumgv` (Normalized Gradient Sum Bound) -/

/-- Repaired Lemma `sumgv`: expected sum of squared normalized mini-batch gradients under
constant `θ_t = 1 - θVal / T ≥ 1/4`, accounting for `log W_T ≤ 4 θVal` and the `2d` prefactor
on the square-root gradient-sum term. -/
theorem expected_sum_normalizedGrad_sq_le_miniBatch_repaired
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε θVal : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s T : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hT : 1 ≤ T) (hθVal : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) t ω‖ ^ 2) ∂μ ≤
      4 * (d : ℝ) * θVal +
      2 * (d : ℝ) * (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) +
      2 * (d : ℝ) * Real.sqrt (Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
        ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
          ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) ∂μ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hM.s_pos
  have hθ_pos : ∀ t ≥ 1, 0 < θ t := fun _ _ => by rw [hθ_eq]; linarith
  have hθ_lt : ∀ t ≥ 1, θ t < 1 := fun _ _ => by
    rw [hθ_eq]
    have hdiv : 0 < θVal / (T : ℝ) := div_pos hθVal hT_pos
    linarith
  have hW_pos : 0 < cumWeight θ T := cumWeight_pos hθ_pos T
  have hW_ge1 : 1 ≤ cumWeight θ T := by
    rw [cumWeight_def]
    exact Finset.prod_induction (fun i => (θ i)⁻¹) (fun x => 1 ≤ x)
      (fun _ _ ha hb => by nlinarith) le_rfl fun i hi =>
        (one_le_inv₀ (hθ_pos i (Finset.mem_Icc.mp hi).1)).mpr
          (hθ_lt i (Finset.mem_Icc.mp hi).1).le
  have hW_eq : cumWeight θ T = ((1 - θVal / (T : ℝ))⁻¹) ^ T := by
    rw [cumWeight_def, hθ_eq, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hlogW_le : Real.log (cumWeight θ T) ≤ 4 * θVal := by
    have h1θ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
    have hlog1 : Real.log ((1 - θVal / (T : ℝ))⁻¹) ≤ 4 * θVal / (T : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr h1θ_pos)
      have heq : (1 - θVal / (T : ℝ))⁻¹ - 1 = (θVal / (T : ℝ)) / (1 - θVal / (T : ℝ)) := by
        have hne := ne_of_gt h1θ_pos
        have hTne := ne_of_gt hT_pos
        have hsub_ne : (T : ℝ) - θVal ≠ 0 := by
          have : θVal / (T : ℝ) < 1 := by linarith
          linarith [(div_lt_one hT_pos).mp this]
        field_simp
        ring
      have hdiv : (θVal / (T : ℝ)) / (1 - θVal / (T : ℝ)) ≤ 4 * θVal / (T : ℝ) := by
        calc (θVal / (T : ℝ)) / (1 - θVal / (T : ℝ))
            ≤ (θVal / (T : ℝ)) / (1 / 4 : ℝ) :=
              div_le_div_of_nonneg_left (div_pos hθVal hT_pos).le (by norm_num) hθ_ge
          _ = 4 * θVal / (T : ℝ) := by ring
      linarith
    rw [hW_eq, Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlog1 hT_pos.le
    have hTne := ne_of_gt hT_pos
    field_simp at hmul ⊢
    exact hmul
  have hw_le : ∀ k ∈ Finset.Icc 1 T, stepWeight θ k ≤ (θVal / (T : ℝ)) * cumWeight θ T := by
    intro k hk
    have hkT := (Finset.mem_Icc.mp hk).2
    have h1m : 1 - θ k = θVal / (T : ℝ) := by rw [hθ_eq]; ring
    have hWk : cumWeight θ k = ((1 - θVal / (T : ℝ))⁻¹) ^ k := by
      rw [cumWeight_def, hθ_eq, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hinv_ge1 : 1 ≤ (1 - θVal / (T : ℝ))⁻¹ :=
      (one_le_inv₀ (by linarith)).mpr (by linarith [div_pos hθVal hT_pos])
    rw [stepWeight_def, h1m, hWk, hW_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge1 hkT) (div_pos hθVal hT_pos).le
  set gBar := miniBatchGrad gSamples
  set grad : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω => gradient f (xSeq α β θ ε x₁ gBar t ω)
  set A₁ : Ω → ℝ := fun ω =>
    1 + 2 * (ε * (d : ℝ))⁻¹ * (cumWeight θ T)⁻¹ *
      ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2
  set B₁ : Ω → ℝ := fun ω =>
    2 * θVal / ((d : ℝ) * ε * (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T, ‖grad k ω‖ ^ 2
  have hA₁_ge1 : ∀ ω, 1 ≤ A₁ ω := fun ω => by
    dsimp only [A₁]
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2 :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (stepWeight_nonneg hθ_pos hθ_lt (Finset.mem_Icc.mp hk).1) (sq_nonneg _)
    have hc : 0 ≤ 2 * (ε * (d : ℝ))⁻¹ * (cumWeight θ T)⁻¹ := by
      have := hM.eps_pos; positivity
    nlinarith
  have hB₁_nn : ∀ ω, 0 ≤ B₁ ω := fun ω => by
    dsimp only [B₁]
    have := hM.eps_pos
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hgrad_sq_int :
      ∀ k ∈ Finset.Icc 1 T, Integrable (fun ω => ‖grad k ω‖ ^ 2) μ := fun k hk =>
    norm_grad_xSeq_sq_integrable_of_miniBatch hM (Finset.mem_Icc.mp hk).1
  have hgBar_sq_int :
      ∀ k ∈ Finset.Icc 1 T, Integrable (fun ω => ‖gBar k ω‖ ^ 2) μ := fun k hk =>
    hM.toAdamAssumptions.g_sq_integrable k (Finset.mem_Icc.mp hk).1
  have hdiff_sq_int : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun ω => ‖gBar k ω - grad k ω‖ ^ 2) μ := fun k hk => by
    have hm1 : AEStronglyMeasurable (gBar k) μ :=
      ((stronglyMeasurable_miniBatchGrad hM.sample_meas
        (Finset.mem_Icc.mp hk).1).mono (ℱ.le k)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (grad k) μ :=
      ((hM.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
        (stronglyMeasurable_xSeq
          (fun n hn => stronglyMeasurable_miniBatchGrad hM.sample_meas hn) k)).mono
        (ℱ.le (k - 1))).aestronglyMeasurable
    refine (((hgBar_sq_int k hk).add (hgrad_sq_int k hk)).const_mul 2).mono'
      ((hm1.sub hm2).norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    have htri := norm_sub_le (gBar k ω) (grad k ω)
    nlinarith [sq_nonneg (‖gBar k ω‖ - ‖grad k ω‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hA₁_int : Integrable A₁ μ :=
    (integrable_const (1 : ℝ)).add
      ((integrable_finsetSum (Finset.Icc 1 T) fun k hk =>
        (hdiff_sq_int k hk).const_mul (stepWeight θ k)).const_mul _)
  have hB₁_int : Integrable B₁ μ :=
    (integrable_finsetSum (Finset.Icc 1 T) fun k hk => hgrad_sq_int k hk).const_mul _
  set X : Ω → ℝ := fun ω => Real.sqrt (A₁ ω) + Real.sqrt (B₁ ω)
  have hX_ge1 : ∀ ω, 1 ≤ X ω := fun ω => by
    have h1 : 1 ≤ Real.sqrt (A₁ ω) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hA₁_ge1 ω)
    linarith [Real.sqrt_nonneg (B₁ ω)]
  have hsA_int : Integrable (fun ω => Real.sqrt (A₁ ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add hA₁_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hA₁_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (A₁ ω) - 1),
      Real.sq_sqrt (le_trans zero_le_one (hA₁_ge1 ω))]
  have hsB_int : Integrable (fun ω => Real.sqrt (B₁ ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add hB₁_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hB₁_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (B₁ ω) - 1), Real.sq_sqrt (hB₁_nn ω)]
  have hX_int : Integrable X μ := hsA_int.add hsB_int
  have hlogX_int : Integrable (fun ω => Real.log (X ω)) μ := by
    refine hX_int.mono'
      (Real.measurable_log.comp_aemeasurable hX_int.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hpos : 0 < X ω := lt_of_lt_of_le zero_lt_one (hX_ge1 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hX_ge1 ω))]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hng_int : Integrable (fun ω =>
      ∑ t ∈ Finset.Icc 1 T, ‖normalizedGradSeq θ ε gBar t ω‖ ^ 2) μ :=
    integrable_finsetSum (Finset.Icc 1 T) fun t ht => by
      have ht1 := (Finset.mem_Icc.mp ht).1
      refine Integrable.of_bound
        (((stronglyMeasurable_normalizedGradSeq (fun n hn =>
          stronglyMeasurable_miniBatchGrad hM.sample_meas hn) ht1).mono
          (ℱ.le t)).norm.pow 2).aestronglyMeasurable (d : ℝ)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        normalizedGradSeq_eq_normalizedGrad]
      exact norm_normalizedGrad_sq_le_dim hθ_pos hθ_lt hM.eps_pos (fun n => gBar n ω) ht1
  have hpoint : ∀ ω,
      ∑ t ∈ Finset.Icc 1 T, ‖normalizedGradSeq θ ε gBar t ω‖ ^ 2 ≤
        (d : ℝ) * Real.log (cumWeight θ T) + 2 * (d : ℝ) * Real.log (X ω) := fun ω => by
    have hlog_step := sum_norm_normalizedGrad_sq_le_log hd hθ_pos hθ_lt hM.eps_pos
      (fun n => gBar n ω) T
    simp_rw [← normalizedGradSeq_eq_normalizedGrad] at hlog_step
    have hinside :
        1 + (ε * (d : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω‖ ^ 2 ≤
          cumWeight θ T * (A₁ ω + B₁ ω) := by
      have hsplit : ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω‖ ^ 2 ≤
          2 * ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2 +
            2 * ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖grad k ω‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        have hwk : 0 ≤ stepWeight θ k :=
          stepWeight_nonneg hθ_pos hθ_lt (Finset.mem_Icc.mp hk).1
        have hnorm_le :
            ‖gBar k ω‖ ^ 2 ≤ 2 * ‖gBar k ω - grad k ω‖ ^ 2 + 2 * ‖grad k ω‖ ^ 2 := by
          have htri : ‖gBar k ω‖ ≤ ‖gBar k ω - grad k ω‖ + ‖grad k ω‖ := by
            simpa [sub_add_cancel] using norm_add_le (gBar k ω - grad k ω) (grad k ω)
          nlinarith [sq_nonneg (‖gBar k ω - grad k ω‖ - ‖grad k ω‖),
            pow_le_pow_left₀ (norm_nonneg _) htri 2]
        nlinarith
      have hgrad_wt : ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖grad k ω‖ ^ 2 ≤
          (θVal / (T : ℝ)) * cumWeight θ T * ∑ k ∈ Finset.Icc 1 T, ‖grad k ω‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hw_le k hk) (sq_nonneg _)
      have hWne : cumWeight θ T ≠ 0 := ne_of_gt hW_pos
      have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hεne : ε ≠ 0 := ne_of_gt hM.eps_pos
      have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
      have hExpand : cumWeight θ T * (A₁ ω + B₁ ω) =
          cumWeight θ T +
            2 * (ε * (d : ℝ))⁻¹ *
              ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2 +
            2 * (ε * (d : ℝ))⁻¹ *
              ((θVal / (T : ℝ)) * cumWeight θ T * ∑ k ∈ Finset.Icc 1 T, ‖grad k ω‖ ^ 2) := by
        dsimp only [A₁, B₁]
        field_simp
      rw [hExpand]
      have hmul_nn : 0 ≤ (ε * (d : ℝ))⁻¹ := inv_nonneg.mpr (mul_pos hM.eps_pos hd_pos).le
      have h1 := mul_le_mul_of_nonneg_left hsplit hmul_nn
      have h2 := mul_le_mul_of_nonneg_left hgrad_wt (mul_nonneg zero_le_two hmul_nn)
      linarith
    have hAB_pos : 0 < A₁ ω + B₁ ω := by linarith [hA₁_ge1 ω, hB₁_nn ω]
    have harg_pos : 0 < 1 + (ε * (d : ℝ))⁻¹ *
        ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω‖ ^ 2 := by
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω‖ ^ 2 :=
        Finset.sum_nonneg fun k hk =>
          mul_nonneg (stepWeight_nonneg hθ_pos hθ_lt (Finset.mem_Icc.mp hk).1) (sq_nonneg _)
      have := mul_nonneg (inv_nonneg.mpr (mul_pos hM.eps_pos hd_pos).le) hnn
      linarith
    have hAB_sq : A₁ ω + B₁ ω ≤ X ω ^ 2 := by
      dsimp only [X]
      rw [add_sq, Real.sq_sqrt (le_trans zero_le_one (hA₁_ge1 ω)), Real.sq_sqrt (hB₁_nn ω)]
      linarith [mul_nonneg (Real.sqrt_nonneg (A₁ ω)) (Real.sqrt_nonneg (B₁ ω))]
    have hX_pos : 0 < X ω := lt_of_lt_of_le zero_lt_one (hX_ge1 ω)
    have hlog_le : Real.log (1 + (ε * (d : ℝ))⁻¹ *
          ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω‖ ^ 2) ≤
        Real.log (cumWeight θ T) + 2 * Real.log (X ω) := by
      calc Real.log (1 + (ε * (d : ℝ))⁻¹ *
              ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω‖ ^ 2)
          ≤ Real.log (cumWeight θ T * (A₁ ω + B₁ ω)) :=
            Real.log_le_log harg_pos hinside
        _ = Real.log (cumWeight θ T) + Real.log (A₁ ω + B₁ ω) :=
            Real.log_mul (ne_of_gt hW_pos) (ne_of_gt hAB_pos)
        _ ≤ Real.log (cumWeight θ T) + Real.log (X ω ^ 2) :=
            add_le_add_right (Real.log_le_log hAB_pos hAB_sq) (Real.log (cumWeight θ T))
        _ = Real.log (cumWeight θ T) + 2 * Real.log (X ω) := by
            rw [Real.log_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hd_pos.le]
  have hint_main : ∫ ω, (∑ t ∈ Finset.Icc 1 T, ‖normalizedGradSeq θ ε gBar t ω‖ ^ 2) ∂μ ≤
      (d : ℝ) * Real.log (cumWeight θ T) + 2 * (d : ℝ) * Real.log (∫ ω, X ω ∂μ) := by
    have hmul_int : Integrable (fun ω => 2 * (d : ℝ) * Real.log (X ω)) μ := by
      simpa [mul_assoc] using hlogX_int.const_mul (2 * (d : ℝ))
    have hrhs_int : Integrable (fun ω =>
        (d : ℝ) * Real.log (cumWeight θ T) + 2 * (d : ℝ) * Real.log (X ω)) μ :=
      (integrable_const ((d : ℝ) * Real.log (cumWeight θ T))).add hmul_int
    have hmono := integral_mono hng_int hrhs_int hpoint
    have hadd_eq : ∫ ω, ((d : ℝ) * Real.log (cumWeight θ T) +
          2 * (d : ℝ) * Real.log (X ω)) ∂μ =
        (d : ℝ) * Real.log (cumWeight θ T) + 2 * (d : ℝ) * ∫ ω, Real.log (X ω) ∂μ := by
      rw [integral_add (integrable_const _) hmul_int, integral_const, probReal_univ, one_smul]
      simp_rw [mul_assoc, integral_const_mul]
    rw [hadd_eq] at hmono
    have hjensen := integral_log_le_log_integral hX_int hX_ge1
    nlinarith
  have hEA_le : ∫ ω, A₁ ω ∂μ ≤ 1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ)) := by
    dsimp only [A₁]
    have hsum_int : Integrable
        (fun ω => ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2) μ :=
      integrable_finsetSum (Finset.Icc 1 T) fun k hk =>
        (hdiff_sq_int k hk).const_mul (stepWeight θ k)
    rw [integral_add (integrable_const _) (hsum_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_finsetSum (Finset.Icc 1 T) fun k hk =>
        (hdiff_sq_int k hk).const_mul (stepWeight θ k)]
    have hterm_le : ∑ k ∈ Finset.Icc 1 T,
          ∫ ω, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2 ∂μ ≤
        cumWeight θ T * (σ ^ 2 / (s : ℝ)) := by
      have h1 : ∑ k ∈ Finset.Icc 1 T, ∫ ω, stepWeight θ k * ‖gBar k ω - grad k ω‖ ^ 2 ∂μ ≤
          ∑ k ∈ Finset.Icc 1 T, stepWeight θ k * (σ ^ 2 / (s : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (expected_norm_miniBatchGrad_sub_grad_sq_le hM (Finset.mem_Icc.mp hk).1)
          (stepWeight_nonneg hθ_pos hθ_lt (Finset.mem_Icc.mp hk).1)
      rw [← Finset.sum_mul, sum_stepWeight_eq hθ_pos T] at h1
      have hss : 0 ≤ σ ^ 2 / (s : ℝ) := div_nonneg (sq_nonneg _) hs_pos.le
      nlinarith
    have hc_nn : 0 ≤ 2 * (ε * (d : ℝ))⁻¹ * (cumWeight θ T)⁻¹ := by
      have := hM.eps_pos; positivity
    have hmul := mul_le_mul_of_nonneg_left hterm_le hc_nn
    have hWne := ne_of_gt hW_pos
    have hdne := ne_of_gt hd_pos
    have hεne := ne_of_gt hM.eps_pos
    have hsne := ne_of_gt hs_pos
    have hEq :
        2 * (ε * (d : ℝ))⁻¹ * (cumWeight θ T)⁻¹ * (cumWeight θ T * (σ ^ 2 / (s : ℝ))) =
          2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ)) := by
      field_simp
    linarith
  have hEX_le : ∫ ω, X ω ∂μ ≤
      Real.sqrt (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) +
      Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
        ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖grad t ω‖ ^ 2) ∂μ := by
    have hsplit : ∫ ω, X ω ∂μ = (∫ ω, Real.sqrt (A₁ ω) ∂μ) + (∫ ω, Real.sqrt (B₁ ω) ∂μ) :=
      integral_add hsA_int hsB_int
    have hA_jensen : ∫ ω, Real.sqrt (A₁ ω) ∂μ ≤
        Real.sqrt (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) :=
      le_trans (integral_sqrt_le_sqrt_integral hA₁_int fun ω => le_trans zero_le_one (hA₁_ge1 ω))
        (Real.sqrt_le_sqrt hEA_le)
    have hB_eq : (fun ω => Real.sqrt (B₁ ω)) =
        fun ω => Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖grad t ω‖ ^ 2) := by
      funext ω
      dsimp only [B₁]
      exact Real.sqrt_mul (by have := hM.eps_pos; positivity) _
    rw [hsplit, hB_eq, integral_const_mul]
    linarith
  set a := Real.sqrt (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ)))
  set b := Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
    ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖grad t ω‖ ^ 2) ∂μ
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => Real.sqrt_nonneg _)
  have hEX_pos : 0 < ∫ ω, X ω ∂μ := by
    have h1 : 1 ≤ ∫ ω, X ω ∂μ := by
      simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const (1 : ℝ)) hX_int hX_ge1
    linarith
  have hlog_EX : Real.log (∫ ω, X ω ∂μ) ≤
      (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) + Real.sqrt b := by
    have h1 : Real.log (∫ ω, X ω ∂μ) ≤ Real.log (a + b) :=
      Real.log_le_log hEX_pos hEX_le
    have hab_pos : 0 < a + b := by
      have ha1 : 1 ≤ a := by
        dsimp only [a]; rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have := hM.eps_pos
          linarith [show 0 ≤ 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ)) by positivity])
      linarith
    have h2 : Real.log (a + b) ≤ Real.sqrt a + Real.sqrt b :=
      le_trans (real_log_le_sqrt hab_pos) (sqrt_add_le_add_sqrt ha_nn hb_nn)
    have ha_rpow :
        Real.sqrt a = (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) := by
      dsimp only [a]
      have hu_nn : 0 ≤ 1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ)) := by
        have := hM.eps_pos; positivity
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_nn]
      norm_num
    linarith
  have hterm1 : (d : ℝ) * Real.log (cumWeight θ T) ≤ 4 * (d : ℝ) * θVal := by
    nlinarith [mul_le_mul_of_nonneg_left hlogW_le hd_pos.le]
  have hterm2 := mul_le_mul_of_nonneg_left hlog_EX (mul_nonneg zero_le_two hd_pos.le)
  linarith

end MeasSpaceParam2

end

end

end Papers.arxiv_2101_05471
