module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chirplet Transform and Slow Decay on Linear Chirps

This module formalizes the continuous chirplet transform (CT) on tempered distributions `𝓢'(ℝ, ℂ)`
paired with a Schwartz window `g : 𝓢(ℝ, ℂ)`, the time-frequency-chirp rate (TFC) representation,
the time-frequency (TF) representation obtained by integrating over the chirp rate, exact
closed-form evaluation on a pure linear chirp with a Gaussian window, and the slow decay bounds
along the chirp-rate axis under standard Lean axioms.

## Main declarations

* `chirpletAtom`: the shifted, frequency-modulated, and chirp-modulated Schwartz window atom.
* `chirpletTransform`: the chirplet transform `T_f^{(g)}(t, ξ, λ)` of `f : 𝓢'(ℝ, ℂ)`.
* `chirpletTransform_hasTemperateGrowth_apply`, `chirpletTransform_integrable_apply`: integral
  representations of the chirplet transform for temperate-growth and `L¹` functions.
* `tfcRepresentation`, `tfRepresentationCT`: the TFC magnitude representation `|T_f^{(g)}(t, ξ, λ)|`
  and the projected TF representation `∫ λ, |T_f^{(g)}(t, ξ, λ)|`.
* `linearChirp`, `gaussianWindow`: the unit-amplitude pure linear chirp and the normalized
  Gaussian window `x ↦ exp (-π α x^2)`.
* `chirpletTransform_linearChirp_gaussian`, `norm_chirpletTransform_linearChirp_gaussian`:
  closed-form evaluation and magnitude of the chirplet transform of a pure linear chirp with a
  Gaussian window.
* `ciSup_norm_chirpletTransform_linearChirp_gaussian`,
  `slow_decay_chirpletTransform_linearChirp_lower`,
  `slow_decay_chirpletTransform_linearChirp_upper`,
  `slow_decay_chirpletTransform_linearChirp`: peak value and slow decay bounds in the chirp-rate
  variable.

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 2.1
  (`\label{Sect:Chirptransform}`): Definition 1 (`\label{Definition CT}`), Definition 2,
  Eq. (1) (`\label{CT of linear chirp expansion}`), and Lemma 1
  (`\label{Proposition slow decay of CT}`, proved in Appendix A.1 `\label{proof:lemma1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex MeasureTheory SchwartzMap
open scoped Real

/-! ### Chirplet atom and chirplet transform -/

/-- Temperate growth of the quadratic chirp modulation factor
`x ↦ exp (-2π i ξ (x - t) - π i λ (x - t)^2)`. -/
private theorem hasTemperateGrowth_chirpMod (t ξ lam : ℝ) :
    (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * lam * (x - t) ^ 2)).HasTemperateGrowth := by
  have hpoly : (fun x : ℝ ↦ -2 * Real.pi * ξ * (x - t) -
      Real.pi * lam * (x - t) ^ 2).HasTemperateGrowth := by
    have hshift : (fun x : ℝ ↦ x - t).HasTemperateGrowth :=
      Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const t)
    exact ((Function.HasTemperateGrowth.const (-2 * Real.pi * ξ)).mul hshift).sub
      ((Function.HasTemperateGrowth.const (Real.pi * lam)).mul (hshift.pow 2))
  have hcomp : ((fun y : ℝ ↦ Complex.exp (y * Complex.I)) ∘
      (fun x : ℝ ↦ -2 * Real.pi * ξ * (x - t) -
        Real.pi * lam * (x - t) ^ 2)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp hpoly
  convert hcomp using 1
  ext x
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

/-- The chirplet test atom `x ↦ star (g (x - t)) * exp (-2π i ξ (x - t) - π i λ (x - t)^2)`
associated with a Schwartz window `g : 𝓢(ℝ, ℂ)` at time `t`, frequency `ξ`, and chirp rate `λ`. -/
def chirpletAtom (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * lam * (x - t) ^ 2))
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
      (SchwartzMap.compSubConstCLM ℂ t g))

/-- Definitional equation for `chirpletAtom`. -/
theorem chirpletAtom_def (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletAtom g t ξ lam =
      SchwartzMap.smulLeftCLM ℂ
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2))
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
          (SchwartzMap.compSubConstCLM ℂ t g)) := by
  unfold chirpletAtom
  rfl

/-- Pointwise evaluation of `chirpletAtom`. -/
@[simp]
theorem chirpletAtom_apply (g : 𝓢(ℝ, ℂ)) (t ξ lam x : ℝ) :
    chirpletAtom g t ξ lam x =
      star (g (x - t)) * Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2) := by
  rw [chirpletAtom_def,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpMod t ξ lam),
    SchwartzMap.postcompCLM_apply, SchwartzMap.compSubConstCLM_apply]
  simp [smul_eq_mul, mul_comm]

/-- The chirplet transform `T_f^{(g)}(t, ξ, λ)` of a tempered distribution `f : 𝓢'(ℝ, ℂ)` with
window `g : 𝓢(ℝ, ℂ)` at time `t`, frequency `ξ`, and chirp rate `λ`. -/
def chirpletTransform (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : ℂ :=
  f (chirpletAtom g t ξ lam)

/-- Definitional equation for `chirpletTransform`. -/
theorem chirpletTransform_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform f g t ξ lam = f (chirpletAtom g t ξ lam) := by
  unfold chirpletTransform
  rfl

/-- Evaluation of `chirpletTransform` as pairing with `chirpletAtom`. -/
@[simp]
theorem chirpletTransform_apply (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform f g t ξ lam = f (chirpletAtom g t ξ lam) := by
  unfold chirpletTransform
  rfl

/-- Additivity of `chirpletTransform` in the tempered distribution argument. -/
theorem chirpletTransform_add (f₁ f₂ : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform (f₁ + f₂) g t ξ lam =
      chirpletTransform f₁ g t ξ lam + chirpletTransform f₂ g t ξ lam := by
  simp only [chirpletTransform_apply, add_apply]

/-- Complex scalar homogeneity of `chirpletTransform` in the tempered distribution argument. -/
theorem chirpletTransform_smul (c : ℂ) (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform (c • f) g t ξ lam = c * chirpletTransform f g t ξ lam := by
  simp only [chirpletTransform_apply, smul_apply, smul_eq_mul]

/-- Finite-sum linearity of `chirpletTransform` in the tempered distribution argument. -/
theorem chirpletTransform_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢'(ℝ, ℂ))
    (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform (∑ i ∈ s, f i) g t ξ lam =
      ∑ i ∈ s, chirpletTransform (f i) g t ξ lam := by
  simp only [chirpletTransform_apply, sum_apply]

/-- Integral representation of the chirplet transform for a function `f : ℝ → ℂ` of temperate
growth. -/
theorem chirpletTransform_hasTemperateGrowth_apply {f : ℝ → ℂ} (hf : f.HasTemperateGrowth)
    (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform hf.toTemperedDistribution g t ξ lam =
      ∫ x : ℝ, f x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2) := by
  rw [chirpletTransform_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply volume hf (chirpletAtom g t ξ lam)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [chirpletAtom_apply, smul_eq_mul]
  ring

/-- Integral representation of the chirplet transform for an integrable function
`f : ℝ → ℂ` viewed in `L¹(ℝ, ℂ)`. -/
theorem chirpletTransform_integrable_apply {f : ℝ → ℂ} (hf : Integrable f volume)
    (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform
      (MeasureTheory.Lp.toTemperedDistribution
        ((MeasureTheory.memLp_one_iff_integrable.mpr hf).toLp f))
      g t ξ lam =
      ∫ x : ℝ, f x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2) := by
  rw [chirpletTransform_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(MeasureTheory.memLp_one_iff_integrable.mpr hf).coeFn_toLp] with x hx
  rw [hx, chirpletAtom_apply, smul_eq_mul]
  ring

/-! ### TFC and TF representations -/

/-- The time-frequency-chirp rate (TFC) representation `|T_f^{(g)}(t, ξ, λ)|`. -/
def tfcRepresentation (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : ℝ :=
  ‖chirpletTransform f g t ξ lam‖

/-- Definitional equation for `tfcRepresentation`. -/
theorem tfcRepresentation_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    tfcRepresentation f g t ξ lam = ‖chirpletTransform f g t ξ lam‖ := by
  unfold tfcRepresentation
  rfl

/-- Evaluation of `tfcRepresentation` as the norm of `chirpletTransform`. -/
@[simp]
theorem tfcRepresentation_apply (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    tfcRepresentation f g t ξ lam = ‖chirpletTransform f g t ξ lam‖ := by
  unfold tfcRepresentation
  rfl

/-- Nonnegativity of the TFC representation. -/
theorem tfcRepresentation_nonneg (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    0 ≤ tfcRepresentation f g t ξ lam :=
  norm_nonneg _

/-- The time-frequency (TF) representation `𝔗_f^{(g)}(t, ξ) := ∫ λ, |T_f^{(g)}(t, ξ, λ)|`
determined by projecting the TFC representation along the chirp-rate axis. -/
def tfRepresentationCT (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) : ℝ :=
  ∫ lam : ℝ, tfcRepresentation f g t ξ lam

/-- Definitional equation for `tfRepresentationCT`. -/
theorem tfRepresentationCT_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    tfRepresentationCT f g t ξ = ∫ lam : ℝ, tfcRepresentation f g t ξ lam := by
  unfold tfRepresentationCT
  rfl

/-- Evaluation of `tfRepresentationCT` as the integral of `tfcRepresentation` over `λ`. -/
@[simp]
theorem tfRepresentationCT_apply (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    tfRepresentationCT f g t ξ = ∫ lam : ℝ, tfcRepresentation f g t ξ lam := by
  unfold tfRepresentationCT
  rfl

/-- Nonnegativity of the TF representation determined by the chirplet transform. -/
theorem tfRepresentationCT_nonneg (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    0 ≤ tfRepresentationCT f g t ξ :=
  integral_nonneg (fun lam ↦ tfcRepresentation_nonneg f g t ξ lam)

/-! ### Pure linear chirp and Gaussian window -/

/-- The unit-amplitude pure linear chirp `x ↦ exp (2π i ξ₀ x + π i λ₀ x^2)`. -/
def linearChirp (ξ₀ lam₀ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ξ₀ * x + Real.pi * Complex.I * lam₀ * x ^ 2)

/-- Definitional equation for `linearChirp`. -/
theorem linearChirp_def (ξ₀ lam₀ : ℝ) :
    linearChirp ξ₀ lam₀ = fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ξ₀ * x + Real.pi * Complex.I * lam₀ * x ^ 2) := by
  unfold linearChirp
  rfl

/-- Pointwise evaluation of `linearChirp`. -/
@[simp]
theorem linearChirp_apply (ξ₀ lam₀ x : ℝ) :
    linearChirp ξ₀ lam₀ x =
      Complex.exp (2 * Real.pi * Complex.I * ξ₀ * x + Real.pi * Complex.I * lam₀ * x ^ 2) := by
  unfold linearChirp
  rfl

/-- Every pure linear chirp `x ↦ exp (2π i ξ₀ x + π i λ₀ x^2)` has temperate growth. -/
theorem hasTemperateGrowth_linearChirp (ξ₀ lam₀ : ℝ) :
    (linearChirp ξ₀ lam₀).HasTemperateGrowth := by
  have hpoly : (fun x : ℝ ↦ 2 * Real.pi * ξ₀ * x + Real.pi * lam₀ * x ^ 2).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (2 * Real.pi * ξ₀)).mul
      Function.HasTemperateGrowth.id').add
      ((Function.HasTemperateGrowth.const (Real.pi * lam₀)).mul
        (Function.HasTemperateGrowth.id'.pow 2))
  have hcomp : ((fun y : ℝ ↦ Complex.exp (y * Complex.I)) ∘
      (fun x : ℝ ↦ 2 * Real.pi * ξ₀ * x + Real.pi * lam₀ * x ^ 2)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp hpoly
  convert hcomp using 1
  ext x
  simp only [Function.comp_apply, linearChirp_apply]
  congr 1
  push_cast
  ring

/-- The Gaussian window `x ↦ exp (-π α x^2)` for `α > 0` as a Schwartz function in `𝓢(ℝ, ℂ)`. -/
def gaussianWindow {α : ℝ} (hα : 0 < α) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (b := ((Real.pi * α : ℝ) : ℂ))
    (by simpa using mul_pos Real.pi_pos hα)

/-- Definitional equation for `gaussianWindow`. -/
theorem gaussianWindow_def {α : ℝ} (hα : 0 < α) :
    gaussianWindow hα =
      SchwartzMap.gaussian (b := ((Real.pi * α : ℝ) : ℂ))
        (by simpa using mul_pos Real.pi_pos hα) := by
  unfold gaussianWindow
  rfl

/-- Pointwise evaluation of `gaussianWindow`. -/
@[simp]
theorem gaussianWindow_apply {α : ℝ} (hα : 0 < α) (x : ℝ) :
    gaussianWindow hα x = Complex.exp (-Real.pi * α * x ^ 2) := by
  rw [gaussianWindow_def, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow,
    sq_abs]
  congr 1
  push_cast
  ring

/-- Algebraic completing-the-square identity for the Gaussian chirplet integral exponent. -/
private theorem quadratic_exponent_identity (pi α lam lam₀ ξ ξ₀ t : ℂ)
    (hpi : pi ≠ 0) (hz : α + Complex.I * (lam - lam₀) ≠ 0) :
    (-pi * α * t ^ 2 + 2 * pi * Complex.I * ξ * t - pi * Complex.I * lam * t ^ 2) -
      (2 * pi * (α * t + Complex.I * (ξ₀ - ξ + lam * t))) ^ 2 /
        (4 * (-(pi * (α + Complex.I * (lam - lam₀))))) =
    (2 * pi * Complex.I * ξ₀ * t + pi * Complex.I * lam₀ * t ^ 2) +
      (-pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / (α + Complex.I * (lam - lam₀))) := by
  set z : ℂ := α + Complex.I * (lam - lam₀)
  have h1 : (2 * pi * (α * t + Complex.I * (ξ₀ - ξ + lam * t))) ^ 2 /
      (4 * (-(pi * z))) =
      (-pi * (z * t - Complex.I * (ξ - ξ₀ - lam₀ * t)) ^ 2) / z := by
    have hlin : α * t + Complex.I * (ξ₀ - ξ + lam * t) =
        z * t - Complex.I * (ξ - ξ₀ - lam₀ * t) := by
      simp only [z]
      ring
    rw [hlin]
    have hnum : (2 * pi * (z * t - Complex.I * (ξ - ξ₀ - lam₀ * t))) ^ 2 =
        4 * pi * (pi * (z * t - Complex.I * (ξ - ξ₀ - lam₀ * t)) ^ 2) := by ring
    have hden : 4 * (-(pi * z)) = 4 * pi * (-z) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hpi), div_neg, ← neg_div]
    ring
  have h2 : (-pi * (z * t - Complex.I * (ξ - ξ₀ - lam₀ * t)) ^ 2) / z =
      -pi * (z * t ^ 2 - 2 * Complex.I * (ξ - ξ₀ - lam₀ * t) * t) +
        (pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / z) := by
    have hsq : -pi * (z * t - Complex.I * (ξ - ξ₀ - lam₀ * t)) ^ 2 =
        z * (-pi * (z * t ^ 2 - 2 * Complex.I * (ξ - ξ₀ - lam₀ * t) * t)) -
          Complex.I ^ 2 * (pi * (ξ - ξ₀ - lam₀ * t) ^ 2) := by ring
    rw [hsq, Complex.I_sq, sub_div, mul_div_cancel_left₀ _ hz]
    ring
  rw [h1, h2]
  have h3 : (-pi * α * t ^ 2 + 2 * pi * Complex.I * ξ * t - pi * Complex.I * lam * t ^ 2) -
      (-pi * (z * t ^ 2 - 2 * Complex.I * (ξ - ξ₀ - lam₀ * t) * t)) =
      2 * pi * Complex.I * ξ₀ * t + pi * Complex.I * lam₀ * t ^ 2 := by
    simp only [z]
    ring
  calc (-pi * α * t ^ 2 + 2 * pi * Complex.I * ξ * t - pi * Complex.I * lam * t ^ 2) -
        (-pi * (z * t ^ 2 - 2 * Complex.I * (ξ - ξ₀ - lam₀ * t) * t) +
          (pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / z))
      = ((-pi * α * t ^ 2 + 2 * pi * Complex.I * ξ * t - pi * Complex.I * lam * t ^ 2) -
          (-pi * (z * t ^ 2 - 2 * Complex.I * (ξ - ξ₀ - lam₀ * t) * t))) -
          (pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / z) := by ring
    _ = (2 * pi * Complex.I * ξ₀ * t + pi * Complex.I * lam₀ * t ^ 2) +
          (-pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / z) := by
      rw [h3, sub_eq_add_neg, ← neg_div, neg_mul]

/-- Closed-form evaluation of the chirplet transform of a pure linear chirp with a Gaussian
window `g(x) = exp (-π α x^2)`. -/
theorem chirpletTransform_linearChirp_gaussian {α : ℝ} (hα : 0 < α) (ξ₀ lam₀ t ξ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam =
    Complex.exp (2 * Real.pi * Complex.I * ξ₀ * t + Real.pi * Complex.I * lam₀ * t ^ 2) *
      (Real.pi / (Real.pi * ((α : ℂ) + Complex.I * (lam - lam₀)))) ^ (1 / 2 : ℂ) *
      Complex.exp (-Real.pi * ((ξ - ξ₀ - lam₀ * t : ℝ) : ℂ) ^ 2 /
        ((α : ℂ) + Complex.I * (lam - lam₀))) := by
  rw [chirpletTransform_hasTemperateGrowth_apply]
  set b : ℂ := -((Real.pi : ℂ) * ((α : ℂ) + Complex.I * (lam - lam₀)))
  set c : ℂ := 2 * Real.pi * ((α : ℂ) * t + Complex.I * (ξ₀ - ξ + lam * t))
  set d : ℂ := -Real.pi * α * t ^ 2 + 2 * Real.pi * Complex.I * ξ * t -
    Real.pi * Complex.I * lam * t ^ 2
  have hb_re : b.re < 0 := by
    have hre : b.re = -Real.pi * α := by
      simp [b, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]
    linarith [mul_pos Real.pi_pos hα]
  have hint :
      (∫ x : ℝ, linearChirp ξ₀ lam₀ x * star (gaussianWindow hα (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) =
      ∫ x : ℝ, Complex.exp (b * (x : ℂ) ^ 2 + c * (x : ℂ) + d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [linearChirp_apply, gaussianWindow_apply]
    have hstar : star (Complex.exp (-Real.pi * α * ((x - t : ℝ) : ℂ) ^ 2)) =
        Complex.exp (-Real.pi * α * ((x - t : ℝ) : ℂ) ^ 2) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      have hreal : ((-Real.pi * α * ((x - t : ℝ) : ℂ) ^ 2 : ℂ)) =
          ((-Real.pi * α * (x - t) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hreal, Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [b, c, d]
    push_cast
    ring
  rw [hint, integral_cexp_quadratic hb_re c d]
  have hnegb : -b = Real.pi * ((α : ℂ) + Complex.I * (lam - lam₀)) := by
    simp [b]
  have hz_ne : (α : ℂ) + Complex.I * (lam - lam₀) ≠ 0 := by
    intro hz
    have hre : ((α : ℂ) + Complex.I * (lam - lam₀)).re = α := by simp
    rw [hz, Complex.zero_re] at hre
    linarith
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_eq : d - c ^ 2 / (4 * b) =
      (2 * Real.pi * Complex.I * ξ₀ * t + Real.pi * Complex.I * lam₀ * t ^ 2) +
      (-Real.pi * ((ξ - ξ₀ - lam₀ * t : ℝ) : ℂ) ^ 2 /
        ((α : ℂ) + Complex.I * (lam - lam₀))) := by
    simpa only [b, c, d, Complex.ofReal_sub, Complex.ofReal_mul] using
      quadratic_exponent_identity Real.pi α lam lam₀ ξ ξ₀ t hpi_ne hz_ne
  rw [hnegb, hexp_eq, Complex.exp_add]
  ring

/-- Magnitude of the chirplet transform of a pure linear chirp with a Gaussian window
`g(x) = exp (-π α x^2)`. -/
theorem norm_chirpletTransform_linearChirp_gaussian {α : ℝ} (hα : 0 < α) (ξ₀ lam₀ t ξ lam : ℝ) :
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ =
    (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) *
      Real.exp (-Real.pi * α * (ξ - ξ₀ - lam₀ * t) ^ 2 / (α ^ 2 + (lam - lam₀) ^ 2)) := by
  rw [chirpletTransform_linearChirp_gaussian hα, norm_mul, norm_mul]
  set z : ℂ := (α : ℂ) + Complex.I * (lam - lam₀)
  have hz_re : z.re = α := by simp [z]
  have hz_im : z.im = lam - lam₀ := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hz_re
    linarith
  have hnormSq : Complex.normSq z = α ^ 2 + (lam - lam₀) ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    ring
  have hsum_pos : 0 < α ^ 2 + (lam - lam₀) ^ 2 := by positivity
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * ξ₀ * t +
      Real.pi * Complex.I * lam₀ * t ^ 2)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * ξ₀ * t +
        Real.pi * Complex.I * lam₀ * t ^ 2).re = 0 := by
      simp [← Complex.ofReal_pow]
    rw [hre, Real.exp_zero]
  have h2 : ‖(Real.pi / (Real.pi * z)) ^ (1 / 2 : ℂ)‖ =
      (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : (Real.pi : ℂ) / (Real.pi * z) = z⁻¹ := by
      rw [div_mul_eq_div_div, div_self hpi_ne, one_div]
    rw [hdiv, Complex.norm_cpow_of_ne_zero (inv_ne_zero hz_ne)]
    have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [hhalf_re, hhalf_im, mul_zero, Real.exp_zero, div_one, norm_inv]
    have hznorm : ‖z‖ = (α ^ 2 + (lam - lam₀) ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : ‖z‖ ^ 2 = α ^ 2 + (lam - lam₀) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hnormSq]
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]
    rw [hznorm, ← Real.rpow_neg_one, ← Real.rpow_mul hsum_pos.le,
      ← Real.rpow_mul hsum_pos.le]
    congr 1
    norm_num
  have h3 : ‖Complex.exp (-Real.pi * ((ξ - ξ₀ - lam₀ * t : ℝ) : ℂ) ^ 2 / z)‖ =
      Real.exp (-Real.pi * α * (ξ - ξ₀ - lam₀ * t) ^ 2 / (α ^ 2 + (lam - lam₀) ^ 2)) := by
    rw [Complex.norm_exp]
    congr 1
    have hnum : (-Real.pi * ((ξ - ξ₀ - lam₀ * t : ℝ) : ℂ) ^ 2 : ℂ) =
        ((-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hnum, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hz_re, hnormSq]
    ring
  rw [h1, h2, h3, one_mul]

/-! ### Slow decay of the chirplet transform in the chirp-rate direction -/

/-- Logarithmic representation of the ratio of the chirplet transform magnitude at `λ` to its
value at `λ₀`. -/
private theorem norm_chirpletTransform_linearChirp_gaussian_eq_mul_exp {α : ℝ} (hα : 0 < α)
    (ξ₀ lam₀ t ξ lam : ℝ) :
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ =
    ((1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α)) *
      Real.exp (-(1 / 4 : ℝ) * Real.log (1 + ((lam - lam₀) / α) ^ 2) +
        (4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) *
          ((lam - lam₀) / α) ^ 2 / (4 * (1 + ((lam - lam₀) / α) ^ 2))) := by
  rw [norm_chirpletTransform_linearChirp_gaussian hα]
  set u : ℝ := ((lam - lam₀) / α) ^ 2
  set c : ℝ := 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α
  have hu_nonneg : 0 ≤ u := sq_nonneg _
  have h1u_pos : 0 < 1 + u := by linarith
  have hsum : α ^ 2 + (lam - lam₀) ^ 2 = α ^ 2 * (1 + u) := by
    simp only [u, div_pow]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hα.ne')]
  have hrpow : (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) =
      (1 / Real.sqrt α) * Real.exp (-(1 / 4 : ℝ) * Real.log (1 + u)) := by
    rw [hsum, Real.mul_rpow (sq_nonneg α) h1u_pos.le]
    have hα_term : (α ^ 2) ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt α := by
      have hexp : (↑(2 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le, hexp, Real.rpow_neg hα.le,
        ← Real.sqrt_eq_rpow, one_div]
    have hu_term : (1 + u) ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * Real.log (1 + u)) := by
      rw [Real.rpow_def_of_pos h1u_pos, mul_comm]
    rw [hα_term, hu_term]
  have hexp_diff :
      -Real.pi * α * (ξ - ξ₀ - lam₀ * t) ^ 2 / (α ^ 2 + (lam - lam₀) ^ 2) =
      (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) + c * u / (4 * (1 + u)) := by
    rw [hsum]
    set δ2 : ℝ := (ξ - ξ₀ - lam₀ * t) ^ 2
    have h1 : -Real.pi * α * δ2 / (α ^ 2 * (1 + u)) = -Real.pi * δ2 / (α * (1 + u)) := by
      have hnum : -Real.pi * α * δ2 = α * (-Real.pi * δ2) := by ring
      have hden : α ^ 2 * (1 + u) = α * (α * (1 + u)) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hα.ne']
    have h2 : c * u / (4 * (1 + u)) = Real.pi * δ2 * u / (α * (1 + u)) := by
      simp only [c, δ2]
      rw [div_mul_eq_mul_div, div_div,
        show α * (4 * (1 + u)) = 4 * (α * (1 + u)) by ring,
        show 4 * Real.pi * δ2 * u = 4 * (Real.pi * δ2 * u) by ring,
        mul_div_mul_left _ _ (by norm_num)]
    rw [h1, h2]
    have h3 : -Real.pi * δ2 / α = (-Real.pi * δ2 * (1 + u)) / (α * (1 + u)) :=
      (mul_div_mul_right _ _ h1u_pos.ne').symm
    rw [h3, ← add_div]
    congr 1
    ring
  rw [hrpow, hexp_diff, Real.exp_add (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α), Real.exp_add]
  ring

/-- Pointwise upper bound showing that when `4π (ξ - ξ₀ - λ₀ t)^2 ≤ α`, the magnitude of the
chirplet transform of a pure linear chirp attains its global maximum over `λ` at `λ = λ₀`. -/
private theorem norm_chirpletTransform_linearChirp_gaussian_le_at_lam₀ {α : ℝ} (hα : 0 < α)
    (ξ₀ lam₀ t ξ lam : ℝ) (hξ : 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 ≤ α) :
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ ≤
    (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) := by
  rw [norm_chirpletTransform_linearChirp_gaussian_eq_mul_exp hα]
  set u : ℝ := ((lam - lam₀) / α) ^ 2
  set c : ℝ := 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α
  have hu_nonneg : 0 ≤ u := sq_nonneg _
  have h1u_pos : 0 < 1 + u := by linarith
  have hc_le : c ≤ 1 := (div_le_one hα).mpr hξ
  have hlog : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos h1u_pos
  have hfrac_eq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    rw [← one_div, one_sub_div h1u_pos.ne', add_sub_cancel_left]
  have hcu_le : c * u / (1 + u) ≤ Real.log (1 + u) := by
    calc c * u / (1 + u) = c * (u / (1 + u)) := by ring
      _ ≤ 1 * (u / (1 + u)) := mul_le_mul_of_nonneg_right hc_le (div_nonneg hu_nonneg h1u_pos.le)
      _ = 1 - (1 + u)⁻¹ := by rw [one_mul, hfrac_eq]
      _ ≤ Real.log (1 + u) := hlog
  have hcu4 : c * u / (4 * (1 + u)) = (c * u / (1 + u)) / 4 := by
    calc c * u / (4 * (1 + u)) = c * u / ((1 + u) * 4) := by ring
      _ = (c * u / (1 + u)) / 4 := (div_div _ _ _).symm
  have hexp_le : Real.exp (-(1 / 4 : ℝ) * Real.log (1 + u) + c * u / (4 * (1 + u))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hpref_nonneg :
      0 ≤ (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) := by
    positivity
  calc ((1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α)) *
        Real.exp (-(1 / 4 : ℝ) * Real.log (1 + u) + c * u / (4 * (1 + u)))
      ≤ ((1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hpref_nonneg
    _ = (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) := mul_one _

/-- When `4π (ξ - ξ₀ - λ₀ t)^2 ≤ α`, the supremum over `λ'` of `|T_f^{(g)}(t, ξ, λ')|` for a
pure linear chirp with Gaussian window `g(x) = exp (-π α x^2)` equals
`(1 / √α) exp (-π (ξ - ξ₀ - λ₀ t)^2 / α)` (attained at `λ' = λ₀`). -/
theorem ciSup_norm_chirpletTransform_linearChirp_gaussian {α : ℝ} (hα : 0 < α)
    (ξ₀ lam₀ t ξ : ℝ) (hξ : 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 ≤ α) :
    (⨆ lam', ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam'‖) =
    (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) := by
  set M : ℝ → ℝ := fun lam' ↦
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam'‖
  set M₀ : ℝ := (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α)
  have hle : ∀ lam', M lam' ≤ M₀ := fun lam' ↦
    norm_chirpletTransform_linearChirp_gaussian_le_at_lam₀ hα ξ₀ lam₀ t ξ lam' hξ
  have hat : M lam₀ = M₀ := by
    simp only [M, M₀, norm_chirpletTransform_linearChirp_gaussian hα, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hα_pow : (α ^ 2) ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt α := by
      have hexp : (↑(2 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le, hexp, Real.rpow_neg hα.le,
        ← Real.sqrt_eq_rpow, one_div]
    rw [hα_pow]
    congr 2
    have hnum : -Real.pi * α * (ξ - ξ₀ - lam₀ * t) ^ 2 =
        α * (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2) := by ring
    have hden : α ^ 2 = α * α := sq α
    rw [hnum, hden, mul_div_mul_left _ _ hα.ne']
  refine le_antisymm (ciSup_le hle) ?_
  rw [← hat]
  exact le_ciSup ⟨M₀, Set.forall_mem_range.mpr hle⟩ lam₀

/-- Lower bound in the slow decay estimate along the chirp-rate axis for a pure linear chirp with a
Gaussian window. -/
theorem slow_decay_chirpletTransform_linearChirp_lower {α : ℝ} (hα : 0 < α)
    (ξ₀ lam₀ t ξ lam : ℝ) (hξ : 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 ≤ α) :
    (Real.sqrt α / (|lam - lam₀| ^ 2 + α ^ 2) ^ (1 / 4 : ℝ)) *
      (⨆ lam', ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (gaussianWindow hα) t ξ lam'‖) ≤
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ := by
  rw [ciSup_norm_chirpletTransform_linearChirp_gaussian hα ξ₀ lam₀ t ξ hξ,
    norm_chirpletTransform_linearChirp_gaussian hα]
  set M₀ : ℝ := (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α)
  have hsum_pos : 0 < α ^ 2 + (lam - lam₀) ^ 2 := by positivity
  have hden_eq : |lam - lam₀| ^ 2 + α ^ 2 = α ^ 2 + (lam - lam₀) ^ 2 := by
    rw [sq_abs]
    ring
  have hpref : (Real.sqrt α / (|lam - lam₀| ^ 2 + α ^ 2) ^ (1 / 4 : ℝ)) * (1 / Real.sqrt α) =
      (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [hden_eq, Real.rpow_neg hsum_pos.le, div_mul_div_comm, mul_one,
      div_mul_cancel_right₀ (Real.sqrt_pos.mpr hα).ne', one_div]
  have hexp_le : Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) ≤
      Real.exp (-Real.pi * α * (ξ - ξ₀ - lam₀ * t) ^ 2 / (α ^ 2 + (lam - lam₀) ^ 2)) := by
    rw [Real.exp_le_exp]
    set δ2 : ℝ := (ξ - ξ₀ - lam₀ * t) ^ 2
    set d2 : ℝ := (lam - lam₀) ^ 2
    have h1 : -Real.pi * δ2 / α = (-Real.pi * δ2 * (α ^ 2 + d2)) / (α * (α ^ 2 + d2)) :=
      (mul_div_mul_right _ _ hsum_pos.ne').symm
    have h2 : -Real.pi * α * δ2 / (α ^ 2 + d2) =
        (-Real.pi * α ^ 2 * δ2) / (α * (α ^ 2 + d2)) := by
      have hnum : -Real.pi * α ^ 2 * δ2 = α * (-Real.pi * α * δ2) := by ring
      rw [hnum, mul_div_mul_left _ _ hα.ne']
    rw [h1, h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnonneg : 0 ≤ Real.pi * δ2 * d2 := by positivity
    linarith [show (-Real.pi * α ^ 2 * δ2) - (-Real.pi * δ2 * (α ^ 2 + d2)) =
      Real.pi * δ2 * d2 by ring]
  calc (Real.sqrt α / (|lam - lam₀| ^ 2 + α ^ 2) ^ (1 / 4 : ℝ)) * M₀
      = (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) := by
        simp only [M₀]
        calc (Real.sqrt α / (|lam - lam₀| ^ 2 + α ^ 2) ^ (1 / 4 : ℝ)) *
              ((1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α))
            = ((Real.sqrt α / (|lam - lam₀| ^ 2 + α ^ 2) ^ (1 / 4 : ℝ)) * (1 / Real.sqrt α)) *
                Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α) := by ring
          _ = _ := by rw [hpref]
    _ ≤ (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-Real.pi * α * (ξ - ξ₀ - lam₀ * t) ^ 2 / (α ^ 2 + (lam - lam₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hsum_pos.le _)

/-- Upper bound in the slow decay estimate along the chirp-rate axis for a pure linear chirp with a
Gaussian window (`λ ≠ λ₀`). -/
theorem slow_decay_chirpletTransform_linearChirp_upper {α : ℝ} (hα : 0 < α)
    (ξ₀ lam₀ t ξ lam : ℝ) (hξ : 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 ≤ α)
    (hlam : lam ≠ lam₀) :
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ ≤
    (Real.exp (1 / 4) * Real.sqrt α / Real.sqrt |lam - lam₀|) *
      (⨆ lam', ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (gaussianWindow hα) t ξ lam'‖) := by
  rw [ciSup_norm_chirpletTransform_linearChirp_gaussian hα ξ₀ lam₀ t ξ hξ,
    norm_chirpletTransform_linearChirp_gaussian_eq_mul_exp hα]
  set u : ℝ := ((lam - lam₀) / α) ^ 2
  set c : ℝ := 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α
  set M₀ : ℝ := (1 / Real.sqrt α) * Real.exp (-Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 / α)
  have hd_pos : 0 < |lam - lam₀| := abs_pos.mpr (sub_ne_zero.mpr hlam)
  have hu_pos : 0 < u := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hlam) hα.ne')
  have h1u_pos : 0 < 1 + u := by linarith
  have hc_le : c ≤ 1 := (div_le_one hα).mpr hξ
  have hu_eq : u = (|lam - lam₀| / α) ^ 2 := by
    simp only [u, div_pow, sq_abs]
  have hrhs_coeff : Real.exp (1 / 4) * Real.sqrt α / Real.sqrt |lam - lam₀| =
      Real.exp (1 / 4 - (1 / 4 : ℝ) * Real.log u) := by
    have hu_rpow : Real.exp (-(1 / 4 : ℝ) * Real.log u) = u ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    have hu_val : u ^ (-(1 / 4 : ℝ)) = Real.sqrt α / Real.sqrt |lam - lam₀| := by
      have hnonneg : 0 ≤ |lam - lam₀| / α := div_nonneg hd_pos.le hα.le
      rw [hu_eq, ← Real.rpow_natCast (|lam - lam₀| / α) 2, ← Real.rpow_mul hnonneg]
      have hnum1 : (↑(2 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [hnum1, Real.rpow_neg hnonneg, ← Real.inv_rpow hnonneg, inv_div,
        Real.div_rpow hα.le hd_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [sub_eq_add_neg (1 / 4 : ℝ), Real.exp_add, ← neg_mul, hu_rpow, hu_val]
    ring
  have hcu_le : c * u / (1 + u) ≤ 1 := by
    calc c * u / (1 + u) = c * (u / (1 + u)) := by ring
      _ ≤ 1 * (u / (1 + u)) := mul_le_mul_of_nonneg_right hc_le (div_nonneg hu_pos.le h1u_pos.le)
      _ = u / (1 + u) := one_mul _
      _ ≤ 1 := (div_le_one h1u_pos).mpr (by linarith)
  have hcu4 : c * u / (4 * (1 + u)) = (c * u / (1 + u)) / 4 := by
    calc c * u / (4 * (1 + u)) = c * u / ((1 + u) * 4) := by ring
      _ = (c * u / (1 + u)) / 4 := (div_div _ _ _).symm
  have hlog_le : Real.log u ≤ Real.log (1 + u) := Real.log_le_log hu_pos (by linarith)
  have hexp_le : Real.exp (-(1 / 4 : ℝ) * Real.log (1 + u) + c * u / (4 * (1 + u))) ≤
      Real.exp (1 / 4 - (1 / 4 : ℝ) * Real.log u) := by
    rw [Real.exp_le_exp]
    linarith
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  calc M₀ * Real.exp (-(1 / 4 : ℝ) * Real.log (1 + u) + c * u / (4 * (1 + u)))
      ≤ M₀ * Real.exp (1 / 4 - (1 / 4 : ℝ) * Real.log u) :=
        mul_le_mul_of_nonneg_left hexp_le hM₀_nonneg
    _ = (Real.exp (1 / 4) * Real.sqrt α / Real.sqrt |lam - lam₀|) * M₀ := by
        rw [← hrhs_coeff, mul_comm]

/-- Lemma 1 (slow decay of the chirplet transform along the chirp-rate axis): for a pure linear
chirp `f(x) = exp (2π i ξ₀ x + π i λ₀ x^2)` and Gaussian window `g(x) = exp (-π α x^2)` with
`α > 0`, whenever `4π (ξ - ξ₀ - λ₀ t)^2 ≤ α` and `λ ≠ λ₀`, the magnitude `|T_f^{(g)}(t, ξ, λ)|`
satisfies both the lower and upper chirp-rate decay bounds relative to
`⨆ λ', |T_f^{(g)}(t, ξ, λ')|`. -/
theorem slow_decay_chirpletTransform_linearChirp {α : ℝ} (hα : 0 < α)
    (ξ₀ lam₀ t ξ lam : ℝ) (hξ : 4 * Real.pi * (ξ - ξ₀ - lam₀ * t) ^ 2 ≤ α)
    (hlam : lam ≠ lam₀) :
    (Real.sqrt α / (|lam - lam₀| ^ 2 + α ^ 2) ^ (1 / 4 : ℝ)) *
      (⨆ lam', ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (gaussianWindow hα) t ξ lam'‖) ≤
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ ∧
    ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (gaussianWindow hα) t ξ lam‖ ≤
    (Real.exp (1 / 4) * Real.sqrt α / Real.sqrt |lam - lam₀|) *
      (⨆ lam', ‖chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (gaussianWindow hα) t ξ lam'‖) :=
  ⟨slow_decay_chirpletTransform_linearChirp_lower hα ξ₀ lam₀ t ξ lam hξ,
   slow_decay_chirpletTransform_linearChirp_upper hα ξ₀ lam₀ t ξ lam hξ hlam⟩

end Papers.arxiv_2112_01857
