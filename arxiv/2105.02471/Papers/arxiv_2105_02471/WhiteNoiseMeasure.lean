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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2105_02471.WhiteNoiseGabor

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian White Noise Measure on Tempered Distributions

This module formalizes the white noise probability space `(𝓢'(ℝ, ℂ), 𝓑(𝓢'(ℝ, ℂ)), μ₁)` of
Section 2.2 (``) of Ghosh, Lin, and Sun (`arXiv:2105.02471v2`):

1. **Construction & Real-Valuedness (`whiteNoiseMeasure`, `ae_isRealTempered_whiteNoiseMeasure`,
   `hasLaw_eval_paperHermite_whiteNoiseMeasure`)**: constructs `μ₁` as the pushforward of
   `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` along Hermite series synthesis in
   `𝓢'(ℝ, ℂ)`, proves that `μ₁`-almost every tempered distribution is real-valued, and proves
   that the Hermite coordinates `ξ ↦ (ξ (paperHermiteSchwartz k)).re` are i.i.d. `𝒩(0, 1)`.
2. **Bochner–Minlos Theorem (`charFun_whiteNoiseMeasure_real`,
   `eq_whiteNoiseMeasure_of_charFun_real`)**: establishes the characteristic functional identity
   `∫ exp (i ⟨ξ, φ⟩) dμ₁(ξ) = exp (-‖φ‖_{L²}² / 2)` for real Schwartz functions `φ ∈ 𝓢(ℝ, ℝ)`
   and proves uniqueness of `μ₁` among probability measures supported on real-valued tempered
   distributions (`\cite[Theorem 2.1.1]{holden2010stochastic}`).
3. **Orthonormal Projections (`hasLaw_eval_whiteNoiseMeasure_of_orthonormal`)**: proves that any
   finite family of `L²`-orthonormal real Schwartz functions evaluates under `μ₁` to an i.i.d.
   standard normal random vector (`\cite[Lemma 2.1.2]{holden2010stochastic}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. Hermite Series Synthesis and White Noise Measure -/
private def HasLinearGrowth (ω : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, |ω k| ≤ (C : ℝ) * ((k : ℝ) + 1)

private lemma measurableSet_hasLinearGrowth :
    MeasurableSet {ω : ℕ → ℝ | HasLinearGrowth ω} := by
  have heq : {ω : ℕ → ℝ | HasLinearGrowth ω} =
      ⋃ C : ℕ, ⋂ k : ℕ, {ω : ℕ → ℝ | |ω k| ≤ (C : ℝ) * ((k : ℝ) + 1)} := by
    ext ω
    simp [HasLinearGrowth]
  rw [heq]
  refine MeasurableSet.iUnion fun C ↦ MeasurableSet.iInter fun k ↦ ?_
  exact measurableSet_le (measurable_norm.comp (measurable_pi_apply k)) measurable_const

private lemma ae_hasLinearGrowth_infinitePi :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)), HasLinearGrowth ω := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal ((ω k) ^ 2 / ((k : ℝ) + 1) ^ 2)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply k).pow_const 2).div measurable_const)
  have hterm : ∀ k : ℕ, ∫⁻ ω, f k ω ∂P₀ = ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P₀ (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k
    have hint_k : Integrable (fun x : ℝ ↦ x ^ 2 / ((k : ℝ) + 1) ^ 2) (gaussianReal 0 1) := by
      have hid : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
      have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          hid.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      exact hsq.div_const (((k : ℝ) + 1) ^ 2)
    have hcomp : ∫⁻ ω, f k ω ∂P₀ =
        ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / ((k : ℝ) + 1) ^ 2) ∂(gaussianReal 0 1) := by
      have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / ((k : ℝ) + 1) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).div measurable_const)
      rw [← hmp.map_eq, lintegral_map hm (measurable_pi_apply k)]
    rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun x ↦ by positivity)]
    congr 1
    rw [integral_div]
    have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_sub (IsGaussian.memLp_two_id)] at hv
      simpa using hv
    rw [hvar]
  have hsum_one : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      simpa only [one_div] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hlint_lt : ∫⁻ ω, (∑' k : ℕ, f k ω) ∂P₀ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_one]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hf_meas) hlint_lt.ne] with ω hω
  obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, f k ω).toReal
  refine ⟨M + 1, fun k ↦ ?_⟩
  have hle_tsum : f k ω ≤ ∑' n : ℕ, f n ω := le_tsum (fun n ↦ f n ω) k
  have hreal : (ω k) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ (M : ℝ) := by
    have h1 := ENNReal.toReal_mono hω.ne hle_tsum
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans hM
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsq : (ω k) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    have h2 : (ω k) ^ 2 ≤ (M : ℝ) * ((k : ℝ) + 1) ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hk_pos)).mp hreal
    have hM2 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _))
  have habs_sq : |ω k| ^ 2 ≤ (((M + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hsq
  exact (abs_le_of_sq_le_sq' habs_sq (by positivity)).2

private def hermiteDilateInvCLM : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  ((2 * Real.pi) ^ (-(1 / 4 : ℝ))) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      ({ toFun := fun x ↦ x / Real.sqrt (2 * Real.pi)
         invFun := fun x ↦ Real.sqrt (2 * Real.pi) * x
         left_inv := fun x ↦ by
           dsimp
           exact mul_div_cancel₀ x (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
         right_inv := fun x ↦ by
           dsimp
           exact mul_div_cancel_left₀ x (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
         map_add' := fun x y ↦ add_div x y _
         map_smul' := fun r x ↦ by dsimp; ring } : ℝ ≃ₗ[ℝ] ℝ).toContinuousLinearEquiv

private lemma integral_hermiteOscillatorCLM_self_adjoint_real (f g : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, TauCeti.hermiteOscillatorCLM f x * g x =
      ∫ x : ℝ, f x * TauCeti.hermiteOscillatorCLM g x := by
  have hderiv_coe : ∀ u : 𝓢(ℝ, ℝ), (⇑(SchwartzMap.derivCLM ℝ ℝ u) : ℝ → ℝ) = deriv u :=
    fun u ↦ funext fun x ↦ SchwartzMap.derivCLM_apply ℝ u x
  have hmul_x : ∀ (u : 𝓢(ℝ, ℝ)) (x : ℝ),
      SchwartzMap.smulLeftCLM ℝ (fun t : ℝ ↦ t) u x = x * u x := fun u x ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id', smul_eq_mul]
  have hibp1 : ∫ x : ℝ, deriv f x * deriv g x = -∫ x : ℝ, deriv (deriv f) x * g x := by
    have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (SchwartzMap.derivCLM ℝ ℝ f) g
    rwa [hderiv_coe] at h
  have hibp2 : ∫ x : ℝ, f x * deriv (deriv g) x = -∫ x : ℝ, deriv f x * deriv g x := by
    have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f (SchwartzMap.derivCLM ℝ ℝ g)
    rwa [hderiv_coe] at h
  have hibp : ∫ x : ℝ, deriv (deriv f) x * g x = ∫ x : ℝ, f x * deriv (deriv g) x := by
    linarith
  have hint1 : Integrable (fun x : ℝ ↦ (-deriv (deriv f) x) * g x) volume := by
    have h := ((SchwartzMap.derivCLM ℝ ℝ (SchwartzMap.derivCLM ℝ ℝ f)).memLp 2 volume
      |>.integrable_mul (g.memLp 2 volume)).neg
    refine h.congr (.of_forall fun x ↦ ?_)
    simp [hderiv_coe]
  have hint2 : Integrable (fun x : ℝ ↦ (x ^ 2 * f x) * g x) volume := by
    let hf2 : 𝓢(ℝ, ℝ) :=
      SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) (SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) f)
    have h := (hf2.memLp 2 volume).integrable_mul (g.memLp 2 volume)
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only [hf2]
    rw [Pi.mul_apply, hmul_x, hmul_x]
    ring
  have hint3 : Integrable (fun x : ℝ ↦ f x * (-deriv (deriv g) x)) volume := by
    have h := ((f.memLp 2 volume).integrable_mul
      ((SchwartzMap.derivCLM ℝ ℝ (SchwartzMap.derivCLM ℝ ℝ g)).memLp 2 volume)).neg
    refine h.congr (.of_forall fun x ↦ ?_)
    simp [hderiv_coe]
  have hint4 : Integrable (fun x : ℝ ↦ f x * (x ^ 2 * g x)) volume := by
    let hg2 : 𝓢(ℝ, ℝ) :=
      SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) (SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) g)
    have h := (f.memLp 2 volume).integrable_mul (hg2.memLp 2 volume)
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only [hg2]
    rw [Pi.mul_apply, hmul_x, hmul_x]
    ring
  have h1 : ∫ x : ℝ, TauCeti.hermiteOscillatorCLM f x * g x =
      (1 / 2 : ℝ) * ((-∫ x : ℝ, deriv (deriv f) x * g x) + ∫ x : ℝ, x ^ 2 * f x * g x) := by
    have heq : (fun x : ℝ ↦ TauCeti.hermiteOscillatorCLM f x * g x) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * ((-deriv (deriv f) x) * g x + (x ^ 2 * f x) * g x) := by
      ext x
      rw [TauCeti.hermiteOscillatorCLM_apply_apply]
      ring
    rw [heq, integral_const_mul, integral_add hint1 hint2]
    congr 2
    have hneg : (fun x : ℝ ↦ (-deriv (deriv f) x) * g x) =
        fun x : ℝ ↦ -(deriv (deriv f) x * g x) := funext fun x ↦ neg_mul _ _
    rw [hneg, integral_neg]
  have h2 : ∫ x : ℝ, f x * TauCeti.hermiteOscillatorCLM g x =
      (1 / 2 : ℝ) * ((-∫ x : ℝ, f x * deriv (deriv g) x) + ∫ x : ℝ, f x * (x ^ 2 * g x)) := by
    have heq : (fun x : ℝ ↦ f x * TauCeti.hermiteOscillatorCLM g x) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * (f x * (-deriv (deriv g) x) + f x * (x ^ 2 * g x)) := by
      ext x
      rw [TauCeti.hermiteOscillatorCLM_apply_apply]
      ring
    rw [heq, integral_const_mul, integral_add hint3 hint4]
    congr 2
    have hneg : (fun x : ℝ ↦ f x * (-deriv (deriv g) x)) =
        fun x : ℝ ↦ -(f x * deriv (deriv g) x) := funext fun x ↦ mul_neg _ _
    rw [hneg, integral_neg]
  rw [h1, h2, hibp]
  congr 2
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

private def iterHermiteOscCLM : ℕ → (𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ))
  | 0 => ContinuousLinearMap.id ℝ 𝓢(ℝ, ℝ)
  | m + 1 => TauCeti.hermiteOscillatorCLM.comp (iterHermiteOscCLM m)

private lemma iterHermiteOscCLM_apply (m : ℕ) (f : 𝓢(ℝ, ℝ)) :
    iterHermiteOscCLM m f = (TauCeti.hermiteOscillatorCLM^[m]) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterHermiteOscCLM, ContinuousLinearMap.comp_apply, ih, Function.iterate_succ_apply']

private lemma paperHermite_coeff_decay_seminorm (m : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (B : ℝ), 0 ≤ B ∧
      ∀ (φ : 𝓢(ℝ, ℂ)) (k : ℕ),
        ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ m ≤
          B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  let iterOsc : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := iterHermiteOscCLM m
  have hiterOsc_apply : ∀ f : 𝓢(ℝ, ℝ), iterOsc f = (TauCeti.hermiteOscillatorCLM^[m]) f :=
    iterHermiteOscCLM_apply m
  let L_op : 𝓢(ℝ, ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp
      ((iterOsc.comp hermiteDilateInvCLM).comp reSchwartz)
  let L_im : 𝓢(ℝ, ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp
      ((iterOsc.comp hermiteDilateInvCLM).comp imSchwartz)
  let q_re : Seminorm ℝ 𝓢(ℝ, ℂ) := (normSeminorm ℝ (Lp ℝ 2 volume)).comp L_op.toLinearMap
  let q_im : Seminorm ℝ 𝓢(ℝ, ℂ) := (normSeminorm ℝ (Lp ℝ 2 volume)).comp L_im.toLinearMap
  obtain ⟨s₁, C₁, _, h₁⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ ℝ ℂ) q_re
    (continuous_norm.comp L_op.continuous)
  obtain ⟨s₂, C₂, _, h₂⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ ℝ ℂ) q_im
    (continuous_norm.comp L_im.continuous)
  let s : Finset (ℕ × ℕ) := s₁ ∪ s₂
  refine ⟨s, (2 : ℝ) ^ m * ((C₁ : ℝ) + (C₂ : ℝ)), by positivity, fun φ k ↦ ?_⟩
  have hreal_bound : ∀ f : 𝓢(ℝ, ℝ),
      |∫ t : ℝ, paperHermiteReal k t * f t| * ((k : ℝ) + 1 / 2) ^ m ≤
        ‖((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM f)).toLp 2 volume‖ := by
    intro f
    have hsc : 0 < Real.sqrt (2 * Real.pi) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    have hiter_hn : ∀ j : ℕ, (TauCeti.hermiteOscillatorCLM^[j]) (TauCeti.hermiteSchwartzMap k) =
        (((k : ℝ) + 1 / 2) ^ j) • TauCeti.hermiteSchwartzMap k := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, map_smul,
          TauCeti.hermiteOscillatorCLM_apply_hermiteSchwartzMap, smul_smul, pow_succ', mul_comm]
    have hcomm : ∀ j : ℕ, ∀ g : 𝓢(ℝ, ℝ),
        ∫ x : ℝ, TauCeti.hermiteSchwartzMap k x * (TauCeti.hermiteOscillatorCLM^[j]) g x =
          ∫ x : ℝ, (TauCeti.hermiteOscillatorCLM^[j]) (TauCeti.hermiteSchwartzMap k) x * g x := by
      intro j
      induction j with
      | zero => intro g; rfl
      | succ j ih =>
        intro g
        rw [Function.iterate_succ_apply, ih, ← integral_hermiteOscillatorCLM_self_adjoint_real,
          ← Function.iterate_succ_apply' (f := ⇑TauCeti.hermiteOscillatorCLM)]
    have hdil : ∫ t : ℝ, paperHermiteReal k t * f t =
        ∫ x : ℝ, TauCeti.hermiteSchwartzMap k x * hermiteDilateInvCLM f x := by
      let g : ℝ → ℝ := fun y ↦ TauCeti.hermiteSchwartzMap k y * hermiteDilateInvCLM f y
      have hcomp := Measure.integral_comp_mul_left g (Real.sqrt (2 * Real.pi))
      rw [abs_inv, abs_of_pos hsc, smul_eq_mul] at hcomp
      have hg_eq : (fun t : ℝ ↦ g (Real.sqrt (2 * Real.pi) * t)) =
          fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (paperHermiteReal k t * f t) := by
        ext t
        dsimp only [g]
        have hdiv : (Real.sqrt (2 * Real.pi) * t) / Real.sqrt (2 * Real.pi) = t :=
          mul_div_cancel_left₀ t hsc.ne'
        simp only [hermiteDilateInvCLM, smul_apply, smul_eq_mul,
          SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
          TauCeti.hermiteSchwartzMap_apply, paperHermiteReal_eq_hermiteFunction]
        change TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * t) *
            ((2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
              f ((Real.sqrt (2 * Real.pi) * t) / Real.sqrt (2 * Real.pi))) = _
        rw [hdiv]
        have hpow : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ (1 / 4 : ℝ) =
            (2 * Real.pi) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos zero_lt_two Real.pi_pos).le,
            ← Real.rpow_add (mul_pos zero_lt_two Real.pi_pos)]
          norm_num
        rw [← hpow]
        ring
      rw [hg_eq, integral_const_mul] at hcomp
      have hmul := congrArg (fun r : ℝ ↦ Real.sqrt (2 * Real.pi) * r) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hsc.ne', one_mul, ← mul_assoc,
        mul_inv_cancel₀ hsc.ne', one_mul] at hmul
      exact hmul
    have hinner_eq :
        ⟪TauCeti.hermiteFunctionLp ℝ k,
          ((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM f)).toLp 2 volume⟫_ℝ =
          ((k : ℝ) + 1 / 2) ^ m * ∫ t : ℝ, paperHermiteReal k t * f t := by
      rw [L2.inner_def]
      have hint_l2 : ∫ x : ℝ,
          ⟪(TauCeti.hermiteFunctionLp ℝ k : ℝ → ℝ) x,
            (((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM f)).toLp 2 volume : ℝ → ℝ)
              x⟫_ℝ =
          ∫ x : ℝ, TauCeti.hermiteSchwartzMap k x *
            (TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM f) x := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real k,
          ((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM f)).coeFn_toLp 2 volume]
          with x hk hf
        rw [hk, hf, TauCeti.hermiteSchwartzMap_apply, RCLike.inner_apply, starRingEnd_apply,
          star_trivial, mul_comm]
      rw [hint_l2, hcomm m (hermiteDilateInvCLM f), hiter_hn m]
      simp_rw [smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, ← hdil]
    have hcs := abs_real_inner_le_norm (TauCeti.hermiteFunctionLp ℝ k)
      (((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM f)).toLp 2 volume)
    rw [TauCeti.norm_hermiteFunctionLp, one_mul, hinner_eq, abs_mul,
      abs_of_pos (pow_pos (by positivity) m)] at hcs
    simpa only [mul_comm] using hcs
  have hsplit : ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ =
      ((∫ t : ℝ, paperHermiteReal k t * reSchwartz φ t : ℝ) : ℂ) +
        Complex.I * ((∫ t : ℝ, paperHermiteReal k t * imSchwartz φ t : ℝ) : ℂ) := by
    rw [inner_paperHermiteLp_toLp_eq_integral]
    have hint_re : Integrable (fun t : ℝ ↦ paperHermiteReal k t * reSchwartz φ t) volume := by
      refine ((paperHermiteSchwartzReal k).memLp 2 volume |>.integrable_mul
        ((reSchwartz φ).memLp 2 volume)).congr (.of_forall fun t ↦ ?_)
      simp [paperHermiteSchwartzReal_apply]
    have hint_im : Integrable (fun t : ℝ ↦ paperHermiteReal k t * imSchwartz φ t) volume := by
      refine ((paperHermiteSchwartzReal k).memLp 2 volume |>.integrable_mul
        ((imSchwartz φ).memLp 2 volume)).congr (.of_forall fun t ↦ ?_)
      simp [paperHermiteSchwartzReal_apply]
    have hfun : (fun t : ℝ ↦ paperHermiteReal k t * φ t) =
        fun t : ℝ ↦ ((paperHermiteReal k t * reSchwartz φ t : ℝ) : ℂ) +
          Complex.I * ((paperHermiteReal k t * imSchwartz φ t : ℝ) : ℂ) := by
      ext t
      have hφt : φ t = ((reSchwartz φ t : ℝ) : ℂ) + ((imSchwartz φ t : ℝ) : ℂ) * Complex.I := by
        simp
      rw [hφt]
      push_cast
      ring
    have hint_re_c : Integrable
        (fun t : ℝ ↦ ((paperHermiteReal k t * reSchwartz φ t : ℝ) : ℂ)) volume := by
      simpa using hint_re.ofReal (𝕜 := ℂ)
    have hint_im_c : Integrable
        (fun t : ℝ ↦ Complex.I * ((paperHermiteReal k t * imSchwartz φ t : ℝ) : ℂ)) volume := by
      simpa using (hint_im.ofReal (𝕜 := ℂ)).const_mul Complex.I
    rw [hfun, integral_add hint_re_c hint_im_c,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  have hnorm_le : ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ ≤
      |∫ t : ℝ, paperHermiteReal k t * reSchwartz φ t| +
        |∫ t : ℝ, paperHermiteReal k t * imSchwartz φ t| := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  have hpow_le : ((k : ℝ) + 1) ^ m ≤ 2 ^ m * ((k : ℝ) + 1 / 2) ^ m := by
    rw [← mul_pow]
    gcongr
    linarith
  have hsem_eq : ∀ (i : ℕ × ℕ) (ψ : 𝓢(ℝ, ℂ)),
      schwartzSeminormFamily ℝ ℝ ℂ i ψ = schwartzSeminormFamily ℂ ℝ ℂ i ψ := by
    intro ⟨a, b⟩ ψ
    rw [SchwartzMap.schwartzSeminormFamily_apply, SchwartzMap.schwartzSeminormFamily_apply,
      SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]
  have hsup_eq : ∀ (t : Finset (ℕ × ℕ)) (ψ : 𝓢(ℝ, ℂ)),
      (t.sup (schwartzSeminormFamily ℝ ℝ ℂ)) ψ = (t.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    intro t ψ
    apply le_antisymm
    · refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi ↦ ?_
      rw [hsem_eq i ψ]
      exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) hi) ψ
    · refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi ↦ ?_
      rw [← hsem_eq i ψ]
      exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) hi) ψ
  have hs1 : (s₁.sup (schwartzSeminormFamily ℝ ℝ ℂ)) φ ≤
      (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
    rw [hsup_eq]
    exact Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) φ
  have hs2 : (s₂.sup (schwartzSeminormFamily ℝ ℝ ℂ)) φ ≤
      (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
    rw [hsup_eq]
    exact Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) φ
  have hb1 : ‖L_op φ‖ ≤ (C₁ : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ :=
    (h₁ φ).trans (mul_le_mul_of_nonneg_left hs1 C₁.coe_nonneg)
  have hb2 : ‖L_im φ‖ ≤ (C₂ : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ :=
    (h₂ φ).trans (mul_le_mul_of_nonneg_left hs2 C₂.coe_nonneg)
  calc ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ m
      ≤ (|∫ t : ℝ, paperHermiteReal k t * reSchwartz φ t| +
          |∫ t : ℝ, paperHermiteReal k t * imSchwartz φ t|) *
          (2 ^ m * ((k : ℝ) + 1 / 2) ^ m) :=
        mul_le_mul hnorm_le hpow_le (by positivity) (by positivity)
    _ = 2 ^ m * (|∫ t : ℝ, paperHermiteReal k t * reSchwartz φ t| * ((k : ℝ) + 1 / 2) ^ m +
          |∫ t : ℝ, paperHermiteReal k t * imSchwartz φ t| * ((k : ℝ) + 1 / 2) ^ m) := by ring
    _ ≤ 2 ^ m * (‖L_op φ‖ + ‖L_im φ‖) := by
        have hre_eq : L_op φ =
            ((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM (reSchwartz φ))).toLp 2
              volume := by
          dsimp only [L_op]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, hiterOsc_apply]
          rfl
        have him_eq : L_im φ =
            ((TauCeti.hermiteOscillatorCLM^[m]) (hermiteDilateInvCLM (imSchwartz φ))).toLp 2
              volume := by
          dsimp only [L_im]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, hiterOsc_apply]
          rfl
        rw [hre_eq, him_eq]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hreal_bound (reSchwartz φ)) (hreal_bound (imSchwartz φ))) (by positivity)
    _ ≤ 2 ^ m * ((C₁ : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ +
          (C₂ : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
    _ = (2 ^ m * ((C₁ : ℝ) + (C₂ : ℝ))) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by ring

private noncomputable def synthTemperedRaw (ω : ℕ → ℝ) (hω : HasLinearGrowth ω) : 𝓢'(ℝ, ℂ) :=
  let C : ℕ := hω.choose
  have hC : ∀ k : ℕ, |ω k| ≤ (C : ℝ) * ((k : ℝ) + 1) := hω.choose_spec
  let s : Finset (ℕ × ℕ) := (paperHermite_coeff_decay_seminorm 3).choose
  let B : ℝ := (paperHermite_coeff_decay_seminorm 3).choose_spec.choose
  have hB : 0 ≤ B := (paperHermite_coeff_decay_seminorm 3).choose_spec.choose_spec.1
  have hdecay : ∀ (φ : 𝓢(ℝ, ℂ)) (k : ℕ),
      ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ 3 ≤
        B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ :=
    (paperHermite_coeff_decay_seminorm 3).choose_spec.choose_spec.2
  let M : ℝ := (C : ℝ) * B * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      simpa only [one_div] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hsumm : ∀ φ : 𝓢(ℝ, ℂ),
      Summable (fun k : ℕ ↦ ((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ) := by
    intro φ
    refine Summable.of_norm_bounded (hsum_inv.mul_left ((C : ℝ) * B *
      (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ)) fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : |ω k| ≤ (C : ℝ) * ((k : ℝ) + 1) := hC k
    have h2 := hdecay φ k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : |ω k| * (‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ 3) ≤
        ((C : ℝ) * ((k : ℝ) + 1)) * (B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hpow3 : ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by ring
    rw [hpow3] at hmul
    have hle1 : |ω k| * ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ 2 ≤
        (C : ℝ) * B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
      nlinarith [hk_pos]
    calc |ω k| * ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖
        ≤ ((C : ℝ) * B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) / ((k : ℝ) + 1) ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hk_pos)).mpr hle1
      _ = (C : ℝ) * B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ * (1 / ((k : ℝ) + 1) ^ 2) :=
          div_eq_mul_one_div _ _
  let g : 𝓢(ℝ, ℂ) → ℂ := fun φ ↦
    ∑' k : ℕ, ((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ
  have hadd : ∀ φ ψ : 𝓢(ℝ, ℂ), g (φ + ψ) = g φ + g ψ := by
    intro φ ψ
    dsimp only [g]
    have hlp : (φ + ψ).toLp 2 volume = φ.toLp 2 volume + ψ.toLp 2 volume := by
      ext1
      filter_upwards [(φ + ψ).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume,
        ψ.coeFn_toLp 2 volume, Lp.coeFn_add (φ.toLp 2 volume) (ψ.toLp 2 volume)] with x h1 h2 h3 h4
      rw [h1, h4, Pi.add_apply, h2, h3, add_apply]
    simp_rw [hlp, inner_add_right, mul_add]
    exact (hsumm φ).tsum_add (hsumm ψ)
  have hsmul : ∀ (c : ℂ) (φ : 𝓢(ℝ, ℂ)), g (c • φ) = c * g φ := by
    intro c φ
    dsimp only [g]
    have hlp : (c • φ).toLp 2 volume = c • φ.toLp 2 volume := by
      ext1
      filter_upwards [(c • φ).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume,
        Lp.coeFn_smul c (φ.toLp 2 volume)] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, smul_apply]
    simp_rw [hlp, inner_smul_right, mul_left_comm ((ω _ : ℝ) : ℂ) c]
    exact (hsumm φ).tsum_mul_left c
  have hbd : ∀ φ : 𝓢(ℝ, ℂ), ‖g φ‖ ≤ M * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
    intro φ
    dsimp only [g, M]
    calc ‖∑' k : ℕ, ((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖
        ≤ ∑' k : ℕ, ‖((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ :=
          norm_tsum_le_tsum_norm (hsumm φ).norm
      _ ≤ ∑' k : ℕ, (C : ℝ) * B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ *
            (1 / ((k : ℝ) + 1) ^ 2) := by
          refine (hsumm φ).norm.tsum_le_tsum (fun k ↦ ?_)
            (hsum_inv.mul_left ((C : ℝ) * B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ))
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h1 : |ω k| ≤ (C : ℝ) * ((k : ℝ) + 1) := hC k
          have h2 := hdecay φ k
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hmul : |ω k| * (‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ 3) ≤
              ((C : ℝ) * ((k : ℝ) + 1)) * (B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have hpow3 : ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by ring
          rw [hpow3] at hmul
          have hle1 : |ω k| * ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ * ((k : ℝ) + 1) ^ 2 ≤
              (C : ℝ) * B * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
            nlinarith [hk_pos]
          rw [← div_eq_mul_one_div]
          exact (le_div_iff₀ (sq_pos_of_pos hk_pos)).mpr hle1
      _ = ((C : ℝ) * B * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) *
            (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
          rw [tsum_mul_left]
          ring
  (SchwartzMap.mkCLMtoNormedSpace g hadd hsmul
    ⟨s, M, by positivity, hbd⟩).toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ

private noncomputable def synthTempered (ω : ℕ → ℝ) : 𝓢'(ℝ, ℂ) := by
  classical
  exact if hω : HasLinearGrowth ω then synthTemperedRaw ω hω else 0

private lemma synthTempered_apply_of_hasLinearGrowth {ω : ℕ → ℝ} (hω : HasLinearGrowth ω)
    (φ : 𝓢(ℝ, ℂ)) :
    synthTempered ω φ =
      ∑' k : ℕ, ((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ := by
  classical
  simp only [synthTempered, hω, ↓reduceDIte, synthTemperedRaw,
    ContinuousLinearMap.toPointwiseConvergenceCLM_apply]
  rfl

private lemma synthTempered_apply_paperHermite {ω : ℕ → ℝ} (hω : HasLinearGrowth ω) (l : ℕ) :
    synthTempered ω (paperHermiteSchwartz l) = ((ω l : ℝ) : ℂ) := by
  rw [synthTempered_apply_of_hasLinearGrowth hω]
  have hlp : (paperHermiteSchwartz l).toLp 2 volume = paperHermiteLp l := by
    rw [paperHermiteLp_eq_toLp]
    ext1
    refine ((paperHermiteSchwartz l).coeFn_toLp 2 volume).trans
      (EventuallyEq.trans ?_ (memLp_two_paperHermite l).coeFn_toLp.symm)
    filter_upwards with x
    exact paperHermiteSchwartz_apply l x
  rw [tsum_eq_single l]
  · rw [hlp, inner_paperHermiteLp]; simp
  · intro k hkl
    rw [hlp, inner_paperHermiteLp, ite_eq_right_iff.mpr (fun h ↦ absurd h hkl), mul_zero]

private lemma inner_paperHermiteLp_ofRealSchwartz (k : ℕ) (φ : 𝓢(ℝ, ℝ)) :
    ⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ =
      ((∫ t : ℝ, paperHermiteReal k t * φ t : ℝ) : ℂ) := by
  rw [inner_paperHermiteLp_toLp_eq_integral]
  have hfun : (fun t : ℝ ↦ paperHermiteReal k t * ofRealSchwartz φ t) =
      fun t : ℝ ↦ ((paperHermiteReal k t * φ t : ℝ) : ℂ) := by
    ext t
    simp [ofRealSchwartz_apply]
  rw [hfun, integral_complex_ofReal]

private lemma isRealTempered_synthTempered (ω : ℕ → ℝ) :
    IsRealTempered (synthTempered ω) := by
  by_cases hω : HasLinearGrowth ω
  · intro φ
    rw [synthTempered_apply_of_hasLinearGrowth hω]
    have hterm : ∀ k : ℕ,
        (((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ).im = 0 := by
      intro k
      rw [inner_paperHermiteLp_ofRealSchwartz, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hsumm : Summable
        (fun k : ℕ ↦ ((ω k : ℝ) : ℂ) * ⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ) := by
      have h := temperedDistribution_hasSum_paperHermite (synthTempered ω) (ofRealSchwartz φ)
      refine h.summable.congr fun k ↦ ?_
      rw [synthTempered_apply_paperHermite hω k, mul_comm]
    rw [Complex.im_tsum hsumm]
    simp [hterm]
  · intro φ
    classical
    simp [synthTempered, hω]

private lemma measurableSet_isRealTempered :
    MeasurableSet {ξ : 𝓢'(ℝ, ℂ) | IsRealTempered ξ} := by
  have heq : {ξ : 𝓢'(ℝ, ℂ) | IsRealTempered ξ} =
      ⋂ k : ℕ, {ξ : 𝓢'(ℝ, ℂ) | (ξ (paperHermiteSchwartz k)).im = 0} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h k ↦ h (paperHermiteSchwartzReal k), fun h φ ↦ ?_⟩
    have hsum := temperedDistribution_hasSum_paperHermite ξ (ofRealSchwartz φ)
    have hterm : ∀ k : ℕ,
        (⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ * ξ (paperHermiteSchwartz k)).im =
          0 := by
      intro k
      rw [inner_paperHermiteLp_ofRealSchwartz, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, h k, mul_zero, zero_mul, add_zero]
    rw [← hsum.tsum_eq, Complex.im_tsum hsum.summable]
    simp [hterm]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  have heval : Measurable[borel 𝓢'(ℝ, ℂ)] (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ (paperHermiteSchwartz k)) := by
    have h := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
      (paperHermiteSchwartz k)).continuous.borel_measurable
    rwa [← BorelSpace.measurable_eq (α := ℂ)] at h
  exact measurableSet_eq_fun (Complex.measurable_im.comp heval) measurable_const

private lemma measurable_synthTempered : Measurable synthTempered := by
  have heval : Measurable
      (fun ω : ℕ → ℝ ↦ fun k : ℕ ↦ synthTempered ω (paperHermiteSchwartz k)) := by
    refine Measurable.of_eval fun k ↦ ?_
    have hfun : (fun ω : ℕ → ℝ ↦ synthTempered ω (paperHermiteSchwartz k)) =
        {ω : ℕ → ℝ | HasLinearGrowth ω}.indicator (fun ω ↦ ((ω k : ℝ) : ℂ)) := by
      ext ω
      classical
      by_cases hω : HasLinearGrowth ω
      · rw [synthTempered_apply_paperHermite hω k, Set.indicator_of_mem hω]
      · simp [synthTempered, hω]
    rw [hfun]
    exact (Complex.measurable_ofReal.comp (measurable_pi_apply k)).indicator
      measurableSet_hasLinearGrowth
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap synthTempered (borel 𝓢'(ℝ, ℂ)) ≤ MeasurableSpace.pi
  rw [borel_temperedDistribution_eq_comap_paperHermite, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp heval

/-- Canonical Gaussian white noise probability measure `μ₁` on `(𝓢'(ℝ, ℂ), 𝓑(𝓢'(ℝ, ℂ)))`,
constructed as the pushforward of `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` along
Hermite series synthesis. -/
def whiteNoiseMeasure : Measure 𝓢'(ℝ, ℂ) :=
  (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).map synthTempered

/-- `whiteNoiseMeasure` is a probability measure on `𝓢'(ℝ, ℂ)`. -/
instance instIsProbabilityMeasureWhiteNoiseMeasure :
    IsProbabilityMeasure whiteNoiseMeasure := by
  unfold whiteNoiseMeasure
  exact (Measure.isProbabilityMeasure_map_iff measurable_synthTempered.aemeasurable).mpr
    inferInstance

/-- `whiteNoiseMeasure`-almost every tempered distribution is real-valued. -/
theorem ae_isRealTempered_whiteNoiseMeasure :
    ∀ᵐ ξ ∂whiteNoiseMeasure, IsRealTempered ξ := by
  rw [whiteNoiseMeasure,
    ae_map_iff measurable_synthTempered.aemeasurable measurableSet_isRealTempered]
  exact .of_forall isRealTempered_synthTempered

/-- Under `whiteNoiseMeasure`, the Hermite coordinates `ξ ↦ (ξ (paperHermiteSchwartz k)).re`
are i.i.d. standard normal random variables. -/
theorem hasLaw_eval_paperHermite_whiteNoiseMeasure :
    HasLaw (fun ξ : 𝓢'(ℝ, ℂ) ↦ fun k : ℕ ↦ (ξ (paperHermiteSchwartz k)).re)
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) whiteNoiseMeasure where
  aemeasurable := by
    refine (Measurable.of_eval fun k ↦ ?_).aemeasurable
    have heval : Measurable[borel 𝓢'(ℝ, ℂ)] (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ (paperHermiteSchwartz k)) := by
      have h := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
        (paperHermiteSchwartz k)).continuous.borel_measurable
      rwa [← BorelSpace.measurable_eq (α := ℂ)] at h
    exact Complex.measurable_re.comp heval
  map_eq := by
    rw [whiteNoiseMeasure, Measure.map_map]
    · have hae : ((fun ξ : 𝓢'(ℝ, ℂ) ↦ fun k : ℕ ↦ (ξ (paperHermiteSchwartz k)).re) ∘
          synthTempered) =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)] id := by
        filter_upwards [ae_hasLinearGrowth_infinitePi] with ω hω
        ext k
        simp [synthTempered_apply_paperHermite hω k]
      rw [Measure.map_congr hae, Measure.map_id]
    · refine Measurable.of_eval fun k ↦ ?_
      have heval : Measurable[borel 𝓢'(ℝ, ℂ)] (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ (paperHermiteSchwartz k)) := by
        have h := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
          (paperHermiteSchwartz k)).continuous.borel_measurable
        rwa [← BorelSpace.measurable_eq (α := ℂ)] at h
      exact Complex.measurable_re.comp heval
    · exact measurable_synthTempered

private lemma measurable_evalSchwartz (φ : 𝓢(ℝ, ℂ)) :
    Measurable[borel 𝓢'(ℝ, ℂ)] (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ φ) := by
  have h := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).continuous.borel_measurable
  rwa [← BorelSpace.measurable_eq (α := ℂ)] at h


private lemma tsum_sq_inner_paperHermite (φ : 𝓢(ℝ, ℂ)) :
    Summable (fun k : ℕ ↦ ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ ^ 2) ∧
      ∑' k : ℕ, ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := by
  have hsum := paperHermiteBasis.hasSum_inner_mul_inner (φ.toLp 2 volume) (φ.toLp 2 volume)
  have hre := hsum.map Complex.reCLM Complex.reCLM.continuous
  have hfun : (⇑Complex.reCLM ∘ fun k : ℕ ↦
      ⟪φ.toLp 2 volume, paperHermiteBasis k⟫_ℂ * ⟪paperHermiteBasis k, φ.toLp 2 volume⟫_ℂ) =
      fun k : ℕ ↦ ‖⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ‖ ^ 2 := by
    ext k
    change (⟪φ.toLp 2 volume, paperHermiteLp k⟫_ℂ * ⟪paperHermiteLp k, φ.toLp 2 volume⟫_ℂ).re = _
    rw [mul_comm, ← inner_conj_symm (φ.toLp 2 volume) (paperHermiteLp k), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hval : Complex.reCLM ⟪φ.toLp 2 volume, φ.toLp 2 volume⟫_ℂ = ‖φ.toLp 2 volume‖ ^ 2 := by
    change (⟪φ.toLp 2 volume, φ.toLp 2 volume⟫_ℂ).re = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [hfun, hval] at hre
  exact ⟨hre.summable, hre.tsum_eq⟩

private lemma norm_sq_ofRealSchwartz_toLp (φ : 𝓢(ℝ, ℝ)) :
    ‖(ofRealSchwartz φ).toLp 2 volume‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := by
  have h1 : ‖(ofRealSchwartz φ).toLp 2 volume‖ ^ 2 = ∫ t : ℝ, (φ t) ^ 2 := by
    have hinner : (⟪(ofRealSchwartz φ).toLp 2 volume,
        (ofRealSchwartz φ).toLp 2 volume⟫_ℂ).re = ‖(ofRealSchwartz φ).toLp 2 volume‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [← hinner, L2.inner_def]
    have hae : (fun t : ℝ ↦
        ⟪((ofRealSchwartz φ).toLp 2 volume : ℝ → ℂ) t,
          ((ofRealSchwartz φ).toLp 2 volume : ℝ → ℂ) t⟫_ℂ) =ᵐ[volume]
        fun t : ℝ ↦ (((φ t) ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(ofRealSchwartz φ).coeFn_toLp 2 volume] with t ht
      rw [ht, ofRealSchwartz_apply, RCLike.inner_apply, starRingEnd_apply,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]
  have h2 : ‖φ.toLp 2 volume‖ ^ 2 = ∫ t : ℝ, (φ t) ^ 2 := by
    have hinner : ⟪φ.toLp 2 volume, φ.toLp 2 volume⟫_ℝ = ‖φ.toLp 2 volume‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [← hinner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with t ht
    rw [ht, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  rw [h1, h2]

private lemma integral_prod_infinitePi_gaussian (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) (gaussianReal 0 1)) :
    ∫ ω : ℕ → ℝ, (∏ k ∈ s, f k (ω k))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) =
      ∏ k ∈ s, ∫ x : ℝ, f k x ∂(gaussianReal 0 1) := by
  let g : (Π i : s, ℝ) → ℂ := fun y ↦ ∏ i : s, f i.1 (y i)
  have hg_meas : AEStronglyMeasurable g (Measure.pi (fun _ : s ↦ gaussianReal 0 1)) := by
    refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ ?_
    exact (hf i.1 i.2).comp_quasiMeasurePreserving
      (measurePreserving_eval _ i).quasiMeasurePreserving
  have hfun : (fun ω : ℕ → ℝ ↦ ∏ k ∈ s, f k (ω k)) = fun ω : ℕ → ℝ ↦ g (s.restrict ω) := by
    ext ω
    dsimp only [g]
    exact (Finset.prod_coe_sort s (fun k ↦ f k (ω k))).symm
  rw [hfun, integral_restrict_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) hg_meas,
    integral_fintype_prod_eq_prod (μ := fun _ : s ↦ gaussianReal 0 1) (fun i : s ↦ f i.1)]
  exact Finset.prod_coe_sort s (fun k ↦ ∫ x : ℝ, f k x ∂(gaussianReal 0 1))

/-- Bochner–Minlos characteristic functional identity for `whiteNoiseMeasure` on real Schwartz
functions `φ ∈ 𝓢(ℝ, ℝ)`:
`∫ exp (i ⟨ξ, φ⟩) dμ₁(ξ) = exp (-‖φ‖_{L²}² / 2)`. -/
theorem charFun_whiteNoiseMeasure_real (φ : 𝓢(ℝ, ℝ)) :
    ∫ ξ : 𝓢'(ℝ, ℂ), Complex.exp (Complex.I * ξ (ofRealSchwartz φ)) ∂whiteNoiseMeasure =
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖φ.toLp 2 volume‖ ^ 2 : ℝ) : ℂ)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let a : ℕ → ℝ := fun k ↦ ∫ t : ℝ, paperHermiteReal k t * φ t
  have ha_inner : ∀ k : ℕ,
      ⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ = ((a k : ℝ) : ℂ) := by
    intro k
    rw [inner_paperHermiteLp_ofRealSchwartz]
  have ha_sum : HasSum (fun k : ℕ ↦ (a k) ^ 2) (‖φ.toLp 2 volume‖ ^ 2) := by
    obtain ⟨hsumm, htsum⟩ := tsum_sq_inner_paperHermite (ofRealSchwartz φ)
    rw [norm_sq_ofRealSchwartz_toLp] at htsum
    have hcongr : (fun k : ℕ ↦ ‖⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ‖ ^ 2) =
        fun k : ℕ ↦ (a k) ^ 2 := by
      ext k
      rw [ha_inner k, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcongr] at hsumm htsum
    exact htsum ▸ hsumm.hasSum
  let F_seq : ℕ → (ℕ → ℝ) → ℂ := fun N ω ↦
    Complex.exp (Complex.I * ∑ k ∈ Finset.range N, ((ω k * a k : ℝ) : ℂ))
  let F_lim : (ℕ → ℝ) → ℂ := fun ω ↦
    Complex.exp (Complex.I * synthTempered ω (ofRealSchwartz φ))
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F_seq N) P₀ := fun N ↦ by
    have hcont : Continuous (F_seq N) := by
      dsimp only [F_seq]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_bd : ∀ N : ℕ, ∀ᵐ ω ∂P₀, ‖F_seq N ω‖ ≤ (1 : ℝ) := fun N ↦
    .of_forall fun ω ↦ by
      dsimp only [F_seq]
      have hreal : (∑ k ∈ Finset.range N, ((ω k * a k : ℝ) : ℂ)) =
          (((∑ k ∈ Finset.range N, ω k * a k : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hreal, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hF_lim : ∀ᵐ ω ∂P₀, Tendsto (fun N : ℕ ↦ F_seq N ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [ae_hasLinearGrowth_infinitePi] with ω hω
    have hsum := temperedDistribution_hasSum_paperHermite (synthTempered ω) (ofRealSchwartz φ)
    have hterm : (fun k : ℕ ↦
        ⟪paperHermiteLp k, (ofRealSchwartz φ).toLp 2 volume⟫_ℂ *
          synthTempered ω (paperHermiteSchwartz k)) =
        fun k : ℕ ↦ ((ω k * a k : ℝ) : ℂ) := by
      ext k
      rw [ha_inner k, synthTempered_apply_paperHermite hω k, ← Complex.ofReal_mul, mul_comm]
    rw [hterm] at hsum
    exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul hsum.tendsto_sum_nat)
  have htend_lhs := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas (integrable_const (1 : ℝ)) hF_bd hF_lim
  have h_eval_N : ∀ N : ℕ, ∫ ω : ℕ → ℝ, F_seq N ω ∂P₀ =
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * (((∑ k ∈ Finset.range N, (a k) ^ 2 : ℝ) : ℝ) : ℂ)) := by
    intro N
    have hprod_fun : F_seq N = fun ω : ℕ → ℝ ↦
        ∏ k ∈ Finset.range N, Complex.exp (Complex.I * ((ω k * a k : ℝ) : ℂ)) := by
      ext ω
      dsimp only [F_seq]
      rw [Finset.mul_sum, Complex.exp_sum]
    rw [hprod_fun, integral_prod_infinitePi_gaussian (Finset.range N)
      (fun k x ↦ Complex.exp (Complex.I * ((x * a k : ℝ) : ℂ)))
      (fun k _ ↦ (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))).aestronglyMeasurable)]
    have h1d : ∀ k : ℕ, ∫ x : ℝ, Complex.exp (Complex.I * ((x * a k : ℝ) : ℂ)) ∂(gaussianReal 0 1) =
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * (((a k) ^ 2 : ℝ) : ℂ)) := by
      intro k
      have hcf := charFun_gaussianReal (μ := 0) (v := 1) (a k)
      rw [charFun_apply_real] at hcf
      have harg : ∀ x : ℝ, Complex.I * ((x * a k : ℝ) : ℂ) = (a k : ℂ) * (x : ℂ) * Complex.I := by
        intro x
        push_cast
        ring
      simp_rw [harg]
      rw [hcf]
      congr 1
      push_cast
      ring
    simp_rw [h1d, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ Complex.exp (-((1 / 2 : ℝ) : ℂ) *
        (((∑ k ∈ Finset.range N, (a k) ^ 2 : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖φ.toLp 2 volume‖ ^ 2 : ℝ) : ℂ)))) := by
    refine (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ?_)
    exact (Complex.continuous_ofReal.tendsto _).comp ha_sum.tendsto_sum_nat
  have h_eq_lim : ∫ ω : ℕ → ℝ, F_lim ω ∂P₀ =
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖φ.toLp 2 volume‖ ^ 2 : ℝ) : ℂ)) := by
    have htend_lhs' := htend_lhs.congr (fun N ↦ h_eval_N N)
    exact tendsto_nhds_unique htend_lhs' htend_rhs
  have hint_map : ∫ ξ : 𝓢'(ℝ, ℂ), Complex.exp (Complex.I * ξ (ofRealSchwartz φ))
      ∂whiteNoiseMeasure = ∫ ω : ℕ → ℝ, F_lim ω ∂P₀ := by
    rw [whiteNoiseMeasure, integral_map measurable_synthTempered.aemeasurable]
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
        (ofRealSchwartz φ)).continuous)).aestronglyMeasurable
  exact hint_map.trans h_eq_lim

private lemma measure_eq_of_map_eval_paperHermite {μ ν : Measure 𝓢'(ℝ, ℂ)}
    (h : μ.map (fun ξ : 𝓢'(ℝ, ℂ) ↦ fun k : ℕ ↦ ξ (paperHermiteSchwartz k)) =
      ν.map (fun ξ : 𝓢'(ℝ, ℂ) ↦ fun k : ℕ ↦ ξ (paperHermiteSchwartz k))) :
    μ = ν := by
  let evalH : 𝓢'(ℝ, ℂ) → (ℕ → ℂ) := fun ξ k ↦ ξ (paperHermiteSchwartz k)
  have heval_cont : Continuous evalH :=
    continuous_pi fun k ↦
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ (paperHermiteSchwartz k)).continuous
  have heval_meas : Measurable evalH := by
    change Measurable[borel 𝓢'(ℝ, ℂ)] evalH
    have hm := heval_cont.borel_measurable
    rwa [← BorelSpace.measurable_eq (α := ℕ → ℂ)] at hm
  refine Measure.ext fun A hA ↦ ?_
  change MeasurableSet[borel 𝓢'(ℝ, ℂ)] A at hA
  rw [borel_temperedDistribution_eq_comap_paperHermite] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply heval_meas hB, ← Measure.map_apply heval_meas hB]
  exact congrFun (congrArg DFunLike.coe h) B

/-- Uniqueness of the Gaussian white noise measure: any probability measure `ν` on `𝓢'(ℝ, ℂ)`
supported on real-valued tempered distributions whose characteristic functional on real Schwartz
functions agrees with `exp (-‖φ‖_{L²}² / 2)` equals `whiteNoiseMeasure`. -/
theorem eq_whiteNoiseMeasure_of_charFun_real {ν : Measure 𝓢'(ℝ, ℂ)} [IsProbabilityMeasure ν]
    (hreal : ∀ᵐ ξ ∂ν, IsRealTempered ξ)
    (hchar : ∀ φ : 𝓢(ℝ, ℝ),
      ∫ ξ : 𝓢'(ℝ, ℂ), Complex.exp (Complex.I * ξ (ofRealSchwartz φ)) ∂ν =
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖φ.toLp 2 volume‖ ^ 2 : ℝ) : ℂ))) :
    ν = whiteNoiseMeasure := by
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  let evalC : 𝓢'(ℝ, ℂ) → (ℕ → ℂ) := fun ξ k ↦ ξ (paperHermiteSchwartz k)
  have hevalRe_meas : Measurable evalRe :=
    Measurable.of_eval fun k ↦ Complex.measurable_re.comp (measurable_evalSchwartz _)
  have hevalC_meas : Measurable evalC :=
    Measurable.of_eval fun k ↦ measurable_evalSchwartz _
  have hmap_re : ν.map evalRe =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) fun s t ht ↦ ?_
    let toEuc : (ℕ → ℝ) → EuclideanSpace ℝ s :=
      fun ω ↦ (WithLp.equiv 2 (s → ℝ)).symm (fun i : s ↦ ω i.1)
    have htoEuc_meas : Measurable toEuc := by
      have hcont : Continuous toEuc :=
        (PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).comp
          (continuous_pi fun i : s ↦ continuous_apply i.1)
      exact hcont.measurable
    let μ₁ : Measure (EuclideanSpace ℝ s) := (ν.map evalRe).map toEuc
    let μ₂ : Measure (EuclideanSpace ℝ s) :=
      (whiteNoiseMeasure.map evalRe).map toEuc
    have hμ₁_fin : IsFiniteMeasure μ₁ := by
      have : IsProbabilityMeasure (ν.map evalRe) :=
        (Measure.isProbabilityMeasure_map_iff hevalRe_meas.aemeasurable).mpr inferInstance
      exact Measure.isFiniteMeasure_map (ν.map evalRe) toEuc
    have hμ₂_fin : IsFiniteMeasure μ₂ := by
      have : IsProbabilityMeasure (whiteNoiseMeasure.map evalRe) :=
        (Measure.isProbabilityMeasure_map_iff hevalRe_meas.aemeasurable).mpr inferInstance
      exact Measure.isFiniteMeasure_map (whiteNoiseMeasure.map evalRe) toEuc
    have hcf : charFunDual μ₁ = charFunDual μ₂ := by
      ext L
      let c : s → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
      let φ : 𝓢(ℝ, ℝ) := ∑ i : s, c i • paperHermiteSchwartzReal i.1
      have hL_apply : ∀ x : EuclideanSpace ℝ s, L x = ∑ i : s, c i * x i := by
        intro x
        have hx : x = ∑ i : s, x i • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
        conv_lhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hcomp_re : ∀ ξ : 𝓢'(ℝ, ℂ),
          L (toEuc (evalRe ξ)) = (ξ (ofRealSchwartz φ)).re := by
        intro ξ
        rw [hL_apply]
        have hφ_of : ofRealSchwartz φ = ∑ i : s, ((c i : ℝ) : ℂ) • paperHermiteSchwartz i.1 := by
          ext t
          simp only [ofRealSchwartz_apply, φ, sum_apply, smul_apply,
            smul_eq_mul, paperHermiteSchwartz_apply, paperHermite_def,
            paperHermiteSchwartzReal_apply]
          push_cast
          rfl
        rw [hφ_of, map_sum]
        simp_rw [map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rfl
      have hcf₁ : charFunDual μ₁ L =
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖φ.toLp 2 volume‖ ^ 2 : ℝ) : ℂ)) := by
        have hcontL : Continuous (fun v : EuclideanSpace ℝ s ↦
            Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
        rw [charFunDual_apply,
          integral_map htoEuc_meas.aemeasurable hcontL.aestronglyMeasurable
            (f := fun v ↦ Complex.exp (((L v : ℝ) : ℂ) * Complex.I)),
          integral_map hevalRe_meas.aemeasurable
            (hcontL.comp ((PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).comp
              (continuous_pi fun i : s ↦ continuous_apply i.1))).aestronglyMeasurable
            (f := fun ω ↦ Complex.exp (((L (toEuc ω) : ℝ) : ℂ) * Complex.I))]
        have hae : (fun ξ : 𝓢'(ℝ, ℂ) ↦
            Complex.exp (((L (toEuc (evalRe ξ)) : ℝ) : ℂ) * Complex.I)) =ᵐ[ν]
            fun ξ : 𝓢'(ℝ, ℂ) ↦ Complex.exp (Complex.I * ξ (ofRealSchwartz φ)) := by
          filter_upwards [hreal] with ξ hξ
          rw [hcomp_re ξ, ← isRealTempered_iff.mp hξ φ, mul_comm]
        rw [integral_congr_ae hae, hchar φ]
      have hcf₂ : charFunDual μ₂ L =
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖φ.toLp 2 volume‖ ^ 2 : ℝ) : ℂ)) := by
        have hcontL : Continuous (fun v : EuclideanSpace ℝ s ↦
            Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
        rw [charFunDual_apply,
          integral_map htoEuc_meas.aemeasurable hcontL.aestronglyMeasurable
            (f := fun v ↦ Complex.exp (((L v : ℝ) : ℂ) * Complex.I)),
          integral_map hevalRe_meas.aemeasurable
            (hcontL.comp ((PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).comp
              (continuous_pi fun i : s ↦ continuous_apply i.1))).aestronglyMeasurable
            (f := fun ω ↦ Complex.exp (((L (toEuc ω) : ℝ) : ℂ) * Complex.I))]
        have hae : (fun ξ : 𝓢'(ℝ, ℂ) ↦
            Complex.exp (((L (toEuc (evalRe ξ)) : ℝ) : ℂ) * Complex.I)) =ᵐ[whiteNoiseMeasure]
            fun ξ : 𝓢'(ℝ, ℂ) ↦ Complex.exp (Complex.I * ξ (ofRealSchwartz φ)) := by
          filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
          rw [hcomp_re ξ, ← isRealTempered_iff.mp hξ φ, mul_comm]
        rw [integral_congr_ae hae, charFun_whiteNoiseMeasure_real φ]
      exact hcf₁.trans hcf₂.symm
    have hμ_eq : μ₁ = μ₂ := Measure.ext_of_charFunDual hcf
    let box : Set (EuclideanSpace ℝ s) := {x | ∀ i : s, x i ∈ t i.1}
    have hbox_meas : MeasurableSet box := by
      have heq : box = ⋂ i : s, (fun x : EuclideanSpace ℝ s ↦ x i) ⁻¹' (t i.1) := by
        ext x
        simp [box]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      exact ((continuous_apply i).measurable.comp
        (PiLp.continuous_ofLp 2 (fun _ : s ↦ ℝ)).measurable) (ht i.1)
    have hpre : toEuc ⁻¹' box = Set.pi s t := by
      ext ω
      simp [box, toEuc, Set.mem_pi]
    have hbox_eq : μ₁ box = μ₂ box := congrFun (congrArg DFunLike.coe hμ_eq) box
    rw [Measure.map_apply htoEuc_meas hbox_meas,
      Measure.map_apply htoEuc_meas hbox_meas, hpre] at hbox_eq
    rw [hbox_eq, hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq,
      Measure.infinitePi_pi (fun _ : ℕ ↦ gaussianReal 0 1) (fun i _ ↦ ht i)]
  have hmap_c : ν.map evalC = whiteNoiseMeasure.map evalC := by
    let emb : (ℕ → ℝ) → (ℕ → ℂ) := fun ω k ↦ ((ω k : ℝ) : ℂ)
    have hemb_meas : Measurable emb :=
      Measurable.of_eval fun k ↦ Complex.measurable_ofReal.comp (measurable_pi_apply k)
    have hae_ν : evalC =ᵐ[ν] emb ∘ evalRe := by
      filter_upwards [hreal] with ξ hξ
      ext k
      exact isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)
    have hae_wn : evalC =ᵐ[whiteNoiseMeasure] emb ∘ evalRe := by
      filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
      ext k
      exact isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)
    rw [Measure.map_congr hae_ν, Measure.map_congr hae_wn,
      ← Measure.map_map hemb_meas hevalRe_meas, ← Measure.map_map hemb_meas hevalRe_meas,
      hmap_re, hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
  exact measure_eq_of_map_eval_paperHermite hmap_c

/-- Orthonormal real Schwartz functions `φ₁, …, φₙ ∈ 𝓢(ℝ, ℝ)` evaluate under `whiteNoiseMeasure`
to an i.i.d. standard Gaussian vector. -/
theorem hasLaw_eval_whiteNoiseMeasure_of_orthonormal {n : ℕ} (φ : Fin n → 𝓢(ℝ, ℝ))
    (horth : Orthonormal ℝ (fun i : Fin n ↦ (φ i).toLp 2 volume)) :
    HasLaw (fun ξ : 𝓢'(ℝ, ℂ) ↦ fun i : Fin n ↦ (ξ (ofRealSchwartz (φ i))).re)
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) whiteNoiseMeasure where
  aemeasurable := (Measurable.of_eval fun i ↦
    Complex.measurable_re.comp (measurable_evalSchwartz (ofRealSchwartz (φ i)))).aemeasurable
  map_eq := by
    let X : 𝓢'(ℝ, ℂ) → (Fin n → ℝ) := fun ξ i ↦ (ξ (ofRealSchwartz (φ i))).re
    have hX_meas : Measurable X := Measurable.of_eval fun i ↦
      Complex.measurable_re.comp (measurable_evalSchwartz (ofRealSchwartz (φ i)))
    let toEuc : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm
    let fromEuc : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) :=
      WithLp.equiv 2 (Fin n → ℝ)
    have htoEuc_meas : Measurable toEuc :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    have hfromEuc_meas : Measurable fromEuc :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    suffices h_euc : (whiteNoiseMeasure.map X).map toEuc =
        (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map toEuc by
      have hcomp_id : fromEuc ∘ toEuc = id := funext fun x ↦ rfl
      have h1 : ((whiteNoiseMeasure.map X).map toEuc).map fromEuc = whiteNoiseMeasure.map X := by
        rw [Measure.map_map hfromEuc_meas htoEuc_meas, hcomp_id, Measure.map_id]
      have h2 : ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map toEuc).map fromEuc =
          Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
        rw [Measure.map_map hfromEuc_meas htoEuc_meas, hcomp_id, Measure.map_id]
      rw [← h1, ← h2, h_euc]
    have hfin₁ : IsFiniteMeasure ((whiteNoiseMeasure.map X).map toEuc) := by
      have : IsProbabilityMeasure (whiteNoiseMeasure.map X) :=
        (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
      exact Measure.isFiniteMeasure_map _ toEuc
    have hfin₂ : IsFiniteMeasure ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map toEuc) := by
      have : IsProbabilityMeasure (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) :=
        Measure.pi.instIsProbabilityMeasure _
      exact Measure.isFiniteMeasure_map _ toEuc
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    let c : Fin n → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
    let ψ : 𝓢(ℝ, ℝ) := ∑ i : Fin n, c i • φ i
    have hL_apply : ∀ x : EuclideanSpace ℝ (Fin n), L x = ∑ i : Fin n, c i * x i := by
      intro x
      have hx : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hψ_lp : ψ.toLp 2 volume = ∑ i : Fin n, c i • (φ i).toLp 2 volume := by
      ext1
      have hlin : ∀ s : Finset (Fin n),
          ((∑ i ∈ s, c i • φ i : 𝓢(ℝ, ℝ)).toLp 2 volume) =
            ∑ i ∈ s, c i • (φ i).toLp 2 volume := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
      rw [hlin]
    have hψ_norm : ‖ψ.toLp 2 volume‖ ^ 2 = ∑ i : Fin n, (c i) ^ 2 := by
      rw [hψ_lp, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · have hi1 : ‖(φ i).toLp 2 volume‖ = 1 := horth.1 i
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hi1]
        ring
      · intro j _ hji
        rw [real_inner_smul_left, real_inner_smul_right, horth.2 hji.symm, mul_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hcf₁ : charFunDual ((whiteNoiseMeasure.map X).map toEuc) L =
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((∑ i : Fin n, (c i) ^ 2 : ℝ) : ℂ)) := by
      have hcontL : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
      have htoEuc_cont : Continuous toEuc := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))
      rw [charFunDual_apply,
        integral_map htoEuc_meas.aemeasurable hcontL.aestronglyMeasurable
          (f := fun v ↦ Complex.exp (((L v : ℝ) : ℂ) * Complex.I)),
        integral_map hX_meas.aemeasurable (hcontL.comp htoEuc_cont).aestronglyMeasurable
          (f := fun x ↦ Complex.exp (((L (toEuc x) : ℝ) : ℂ) * Complex.I))]
      have hae : (fun ξ : 𝓢'(ℝ, ℂ) ↦
          Complex.exp (((L (toEuc (X ξ)) : ℝ) : ℂ) * Complex.I)) =ᵐ[whiteNoiseMeasure]
          fun ξ : 𝓢'(ℝ, ℂ) ↦ Complex.exp (Complex.I * ξ (ofRealSchwartz ψ)) := by
        filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
        have hre : L (toEuc (X ξ)) = (ξ (ofRealSchwartz ψ)).re := by
          rw [hL_apply]
          have hof : ofRealSchwartz ψ = ∑ i : Fin n, ((c i : ℝ) : ℂ) • ofRealSchwartz (φ i) := by
            ext t
            simp only [ofRealSchwartz_apply, ψ, sum_apply, smul_apply,
              smul_eq_mul]
            push_cast
            rfl
          rw [hof, map_sum]
          simp_rw [map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rfl
        rw [hre, ← isRealTempered_iff.mp hξ ψ, mul_comm]
      rw [integral_congr_ae hae, charFun_whiteNoiseMeasure_real ψ, hψ_norm]
    have hcf₂ : charFunDual ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map toEuc) L =
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((∑ i : Fin n, (c i) ^ 2 : ℝ) : ℂ)) := by
      have hcontL : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
      rw [charFunDual_apply,
        integral_map htoEuc_meas.aemeasurable hcontL.aestronglyMeasurable
          (f := fun v ↦ Complex.exp (((L v : ℝ) : ℂ) * Complex.I))]
      have hfun : (fun x : Fin n → ℝ ↦
          Complex.exp (((L (toEuc x) : ℝ) : ℂ) * Complex.I)) =
          fun x : Fin n → ℝ ↦ ∏ i : Fin n, Complex.exp (((c i * x i : ℝ) : ℂ) * Complex.I) := by
        ext x
        rw [hL_apply]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        rfl
      rw [hfun, integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ gaussianReal 0 1)
        (fun i : Fin n ↦ fun t : ℝ ↦ Complex.exp (((c i * t : ℝ) : ℂ) * Complex.I))]
      have h1d : ∀ i : Fin n,
          ∫ t : ℝ, Complex.exp (((c i * t : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
            Complex.exp (-((1 / 2 : ℝ) : ℂ) * (((c i) ^ 2 : ℝ) : ℂ)) := by
        intro i
        have hcf := charFun_gaussianReal (μ := 0) (v := 1) (c i)
        rw [charFun_apply_real] at hcf
        have harg : (fun t : ℝ ↦ Complex.exp (((c i * t : ℝ) : ℂ) * Complex.I)) =
            fun t : ℝ ↦ Complex.exp ((c i : ℂ) * (t : ℂ) * Complex.I) := by
          ext t
          congr 2
          push_cast
          ring
        rw [harg, hcf]
        congr 1
        simp
        ring
      simp_rw [h1d, ← Complex.exp_sum, ← Finset.mul_sum]
      congr 2
      push_cast
      rfl
    exact hcf₁.trans hcf₂.symm


end Papers.arxiv_2105_02471
