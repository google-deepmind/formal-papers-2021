module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09651.AucOptimalMixture
public import Papers.arxiv_2110_09651.VariationalTvBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Density

/-!
# Proposition 6 and Appendix H Variational Representation of the Optimal AUC

Formalization of Section 5.2 (Proposition 6, `\label{prop.auc.star}`,
`\label{eq.weighted.arclength}`) and Appendix H (`\label{sec.proof.prop.auc}`) of Song Liu,
*Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC*
(`arXiv:2110.09651v3`, `neurips_2022.tex`):

* **Section 5.2 (`\label{prop.auc.star}`, `\label{eq.weighted.arclength}`)**:
  - `aucWeight`: weight `w(τ) = sin (τ + π / 4) * |F_+*(τ) - F_-*(τ)|`, nonnegative on `[0, π / 2]`
    and bounded by `1` for CDFs.
  - `weightedVariationalArcObj`: Eq. (12) weighted variational arc-length objective.
  - `prop_auc_star`, `prop_auc_star_withDensity`: Proposition 6 proving
    `AUC* = (√2 / 2) * A + 1 / 2` with attainment at `arctan (pPos / pNeg)` whenever the optimal
    score pushforward is atomless (`NullSingletonClass`, matching Section 5.2 line 892).
* **Appendix H (`\label{sec.proof.prop.auc}`)**:
  - `planarCrossNorm_mixture_eq_sqrt_two`: pointwise cross-product factorization at `(τ, α)`.
  - `integral_mixture_crossProduct_eq_weighted_dataRocArcLength` and
    `integral_mixture_crossProduct_eq_aucWeight_dataRocArcLength`: equating the Eq. (11) mixture
    surface integral with the weighted arc-length integral and `AUC - 1 / 2`.
* **Concrete witness**: 1D Gaussian (`gaussianReal 1 1` vs `gaussianReal (-1) 1`) verifying
  Proposition 6 (`gaussian_prop_auc_star_witness`).

## Main declarations

* `aucWeight`, `weightedVariationalArcObj`, `weightedVariationalArcObj_le_optimal`,
  `prop_auc_star`, `prop_auc_star_withDensity`, `planarCrossNorm_mixture_eq_sqrt_two`,
  `integral_mixture_crossProduct_eq_weighted_dataRocArcLength`,
  `integral_mixture_crossProduct_eq_aucWeight_dataRocArcLength`,
  `gaussian_prop_auc_star_witness`.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Section 5.2 (`\label{prop.auc.star}`, `\label{eq.weighted.arclength}`): lines 844–854, 892.
* Appendix H (`\label{sec.proof.prop.auc}`, `\label{auc.cross.product}`): lines 1484–1523.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### Section 5.2 & Appendix H: Weighted variational representation of `AUC*` -/

section WeightedVariationalAuc

/-- Rotation identity: `√2 * sin (θ + π / 4) = sin θ + cos θ`. -/
theorem sin_add_pi_div_four_eq (θ : ℝ) :
    Real.sqrt 2 * Real.sin (θ + Real.pi / 4) = Real.sin θ + Real.cos θ := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linarith [show Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 2 by ring]
  calc Real.sqrt 2 * (Real.sin θ * (Real.sqrt 2 / 2) + Real.cos θ * (Real.sqrt 2 / 2))
      = Real.sin θ * (Real.sqrt 2 * (Real.sqrt 2 / 2)) +
          Real.cos θ * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by ring
    _ = Real.sin θ + Real.cos θ := by rw [hsq, mul_one, mul_one]

private lemma sin_optArctanRatio_mul_sqrt_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sin (optArctanRatio (fun _ : Unit ↦ a) (fun _ ↦ b) ()) *
      Real.sqrt (a ^ 2 + b ^ 2) = a := by
  rw [optArctanRatio_apply]
  split_ifs with hb0
  · rw [hb0, Real.sin_pi_div_two, one_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rw [Real.sin_arctan]
    have h1 : 1 + (a / b) ^ 2 = (Real.sqrt (a ^ 2 + b ^ 2) / b) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hb_pos.ne']; ring
    rw [h1, Real.sqrt_sq (by positivity)]
    have hrt : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hb_pos.ne', hrt]

private lemma cos_optArctanRatio_mul_sqrt_sq_add_sq {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cos (optArctanRatio (fun _ : Unit ↦ a) (fun _ ↦ b) ()) *
      Real.sqrt (a ^ 2 + b ^ 2) = b := by
  rw [optArctanRatio_apply]
  split_ifs with hb0
  · rw [hb0, Real.cos_pi_div_two, zero_mul]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rw [Real.cos_arctan]
    have h1 : 1 + (a / b) ^ 2 = (Real.sqrt (a ^ 2 + b ^ 2) / b) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hb_pos.ne']; ring
    rw [h1, Real.sqrt_sq (by positivity)]
    have hrt : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hb_pos.ne', hrt]

/-- Appendix H angle-to-sum identity: for `a, b ≥ 0`,
`√2 * sin (arctan(a / b) + π / 4) * √(a^2 + b^2) = a + b`. -/
theorem sqrt_two_mul_sin_optArctanRatio_mul_sqrt_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt 2 * Real.sin (optArctanRatio (fun _ : Unit ↦ a) (fun _ ↦ b) () + Real.pi / 4) *
        Real.sqrt (a ^ 2 + b ^ 2) =
      a + b := by
  rw [sin_add_pi_div_four_eq, add_mul, sin_optArctanRatio_mul_sqrt_sq_add_sq ha hb,
    cos_optArctanRatio_mul_sqrt_sq_add_sq ha hb]

private lemma mul_sin_add_mul_cos_le_sqrt_sq_add_sq' (a b θ : ℝ) :
    a * Real.sin θ + b * Real.cos θ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rcases le_or_gt (a * Real.sin θ + b * Real.cos θ) 0 with hle | _
  · exact hle.trans (Real.sqrt_nonneg _)
  · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    have hid : (a ^ 2 + b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
        (a * Real.sin θ + b * Real.cos θ) ^ 2 = (a * Real.cos θ - b * Real.sin θ) ^ 2 := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at hid
    linarith [sq_nonneg (a * Real.cos θ - b * Real.sin θ)]

private lemma mul_sin_add_mul_cos_arctan_eq {r : ℝ} (hr : 0 ≤ r) :
    r * Real.sin (Real.arctan r) + Real.cos (Real.arctan r) = Real.sqrt (r ^ 2 + 1) := by
  have h1 := sin_optArctanRatio_mul_sqrt_sq_add_sq hr zero_le_one
  have h2 := cos_optArctanRatio_mul_sqrt_sq_add_sq hr zero_le_one
  simp only [optArctanRatio_apply, one_ne_zero, ↓reduceIte, div_one, one_pow] at h1 h2
  have hrt_pos : 0 < Real.sqrt (r ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sin (Real.arctan r) = r / Real.sqrt (r ^ 2 + 1) := eq_div_of_mul_eq hrt_pos.ne' h1
  have hc : Real.cos (Real.arctan r) = 1 / Real.sqrt (r ^ 2 + 1) := eq_div_of_mul_eq hrt_pos.ne' h2
  rw [hs, hc]; field_simp [hrt_pos.ne']; rw [Real.sq_sqrt (by positivity)]

/-- Weight function `w(τ) = sin (τ + π / 4) * |F_+*(τ) - F_-*(τ)|` from Proposition 6. -/
noncomputable def aucWeight (FPos FNeg : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.sin (τ + Real.pi / 4) * |FPos τ - FNeg τ|

/-- Function-level unfolding of `aucWeight`. -/
theorem aucWeight_def (FPos FNeg : ℝ → ℝ) :
    aucWeight FPos FNeg = fun τ ↦ Real.sin (τ + Real.pi / 4) * |FPos τ - FNeg τ| := rfl

/-- Pointwise evaluation of `aucWeight`. -/
@[simp, grind =]
theorem aucWeight_apply (FPos FNeg : ℝ → ℝ) (τ : ℝ) :
    aucWeight FPos FNeg τ = Real.sin (τ + Real.pi / 4) * |FPos τ - FNeg τ| := rfl

/-- For `τ ∈ [0, π / 2]`, `aucWeight FPos FNeg τ` is nonnegative. -/
theorem aucWeight_nonneg {FPos FNeg : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ aucWeight FPos FNeg τ := by
  rw [aucWeight_apply]
  refine mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) (abs_nonneg _) <;>
    linarith [hτ.1, hτ.2, Real.pi_pos]

/-- Whenever `FPos τ, FNeg τ ∈ [0, 1]`, `|aucWeight FPos FNeg τ| ≤ 1`. -/
theorem abs_aucWeight_le_one {FPos FNeg : ℝ → ℝ} {τ : ℝ}
    (hPos : FPos τ ∈ Set.Icc (0 : ℝ) 1) (hNeg : FNeg τ ∈ Set.Icc (0 : ℝ) 1) :
    |aucWeight FPos FNeg τ| ≤ 1 := by
  rw [aucWeight_apply, abs_mul, abs_abs]
  have hd : |FPos τ - FNeg τ| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hPos.1, hNeg.2], by linarith [hPos.2, hNeg.1]⟩
  calc |Real.sin (τ + Real.pi / 4)| * |FPos τ - FNeg τ|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) hd (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Measurability of `aucWeight` for measurable `FPos, FNeg`. -/
theorem measurable_aucWeight {FPos FNeg : ℝ → ℝ} (hPos : Measurable FPos) (hNeg : Measurable FNeg) :
    Measurable (aucWeight FPos FNeg) :=
  (Real.continuous_sin.measurable.comp (measurable_id.add measurable_const)).mul
    (continuous_abs.measurable.comp (hPos.sub hNeg))

/-- Weighted variational arc-length objective from Eq. (12) (`\label{eq.weighted.arclength}`):
`𝔼_{P_+}[w(t x) sin(v x)] + 𝔼_{P_-}[w(t x) cos(v x)]`. -/
noncomputable def weightedVariationalArcObj {𝒳 : Type*} [MeasurableSpace 𝒳]
    (PPos PNeg : Measure 𝒳) (t : 𝒳 → ℝ) (w : ℝ → ℝ) (v : 𝒳 → ℝ) : ℝ :=
  (∫ x, w (t x) * Real.sin (v x) ∂PPos) + ∫ x, w (t x) * Real.cos (v x) ∂PNeg

/-- Function-level unfolding of `weightedVariationalArcObj`. -/
theorem weightedVariationalArcObj_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (PPos PNeg : Measure 𝒳) (t : 𝒳 → ℝ) (w : ℝ → ℝ) :
    weightedVariationalArcObj PPos PNeg t w =
      fun v ↦ (∫ x, w (t x) * Real.sin (v x) ∂PPos) + ∫ x, w (t x) * Real.cos (v x) ∂PNeg := rfl

/-- Pointwise evaluation of `weightedVariationalArcObj`. -/
@[simp, grind =]
theorem weightedVariationalArcObj_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (PPos PNeg : Measure 𝒳) (t : 𝒳 → ℝ) (w : ℝ → ℝ) (v : 𝒳 → ℝ) :
    weightedVariationalArcObj PPos PNeg t w v =
      (∫ x, w (t x) * Real.sin (v x) ∂PPos) + ∫ x, w (t x) * Real.cos (v x) ∂PNeg := rfl

private lemma weightedVariationalArcObj_eq_rnDeriv {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {t : 𝒳 → ℝ} (ht_m : Measurable t) {w : ℝ → ℝ} (hw_m : Measurable w)
    {C : ℝ} (hw_bd : ∀ τ, |w τ| ≤ C) {v : 𝒳 → ℝ} (hv_m : Measurable v) :
    weightedVariationalArcObj PPos PNeg t w v =
      ∫ x, w (t x) *
        ((PPos.rnDeriv PNeg x).toReal * Real.sin (v x) + Real.cos (v x)) ∂PNeg := by
  have hC : 0 ≤ C := (abs_nonneg (w 0)).trans (hw_bd 0)
  have hrn : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hwt_m : Measurable (fun x ↦ w (t x)) := hw_m.comp ht_m
  have h1_int : Integrable (fun x ↦ w (t x) * Real.sin (v x) *
      (PPos.rnDeriv PNeg x).toReal) PNeg := by
    refine (hrn.norm.const_mul C).mono' ((hwt_m.mul (Real.continuous_sin.measurable.comp hv_m)).mul
      (PPos.measurable_rnDeriv PNeg).ennreal_toReal).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    calc |w (t x)| * |Real.sin (v x)| * (PPos.rnDeriv PNeg x).toReal
        ≤ C * 1 * (PPos.rnDeriv PNeg x).toReal :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hw_bd _) (Real.abs_sin_le_one _) (abs_nonneg _) hC)
            ENNReal.toReal_nonneg
      _ = C * (PPos.rnDeriv PNeg x).toReal := by rw [mul_one]
  have h2_int : Integrable (fun x ↦ w (t x) * Real.cos (v x)) PNeg := by
    refine Integrable.of_bound ((hwt_m.mul
      (Real.continuous_cos.measurable.comp hv_m)).aestronglyMeasurable) C (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |w (t x)| * |Real.cos (v x)| ≤ C * 1 :=
          mul_le_mul (hw_bd _) (Real.abs_cos_le_one _) (abs_nonneg _) hC
      _ = C := mul_one C
  have hPPos_eq : ∫ x, w (t x) * Real.sin (v x) ∂PPos =
      ∫ x, w (t x) * Real.sin (v x) * (PPos.rnDeriv PNeg x).toReal ∂PNeg := by
    calc ∫ x, w (t x) * Real.sin (v x) ∂PPos
        = ∫ x, w (t x) * Real.sin (v x) ∂(PNeg.withDensity (PPos.rnDeriv PNeg)) := by
          rw [Measure.withDensity_rnDeriv_eq PPos PNeg hPQ]
      _ = ∫ x, (PPos.rnDeriv PNeg x).toReal • (w (t x) * Real.sin (v x)) ∂PNeg :=
          integral_withDensity_eq_integral_toReal_smul (PPos.measurable_rnDeriv PNeg)
            (PPos.rnDeriv_lt_top PNeg) _
      _ = ∫ x, w (t x) * Real.sin (v x) * (PPos.rnDeriv PNeg x).toReal ∂PNeg := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp [mul_comm]
  rw [weightedVariationalArcObj_apply, hPPos_eq, ← integral_add h1_int h2_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; ring

/-- Variational upper bound for `weightedVariationalArcObj`: whenever `w` is measurable, bounded,
and `0 ≤ w (t x)` `PNeg`-a.e., the weighted variational objective at `v` is bounded above by its
value at `tStar x = arctan ((PPos.rnDeriv PNeg x).toReal)`. -/
theorem weightedVariationalArcObj_le_optimal {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {t : 𝒳 → ℝ} (ht_m : Measurable t) {w : ℝ → ℝ} (hw_m : Measurable w)
    {C : ℝ} (hw_bd : ∀ τ, |w τ| ≤ C) (hw_nn : ∀ᵐ x ∂PNeg, 0 ≤ w (t x))
    {v : 𝒳 → ℝ} (hv_m : Measurable v) :
    weightedVariationalArcObj PPos PNeg t w v ≤
      weightedVariationalArcObj PPos PNeg t w
        (fun x ↦ Real.arctan (PPos.rnDeriv PNeg x).toReal) := by
  let tStar : 𝒳 → ℝ := fun x ↦ Real.arctan (PPos.rnDeriv PNeg x).toReal
  have htStar_m : Measurable tStar :=
    Real.continuous_arctan.measurable.comp (PPos.measurable_rnDeriv PNeg).ennreal_toReal
  have hrn : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hwt_m : Measurable (fun x ↦ w (t x)) := hw_m.comp ht_m
  have hC : 0 ≤ C := (abs_nonneg (w 0)).trans (hw_bd 0)
  have hint_fn (u : 𝒳 → ℝ) (hu_m : Measurable u) :
      Integrable (fun x ↦ w (t x) *
        ((PPos.rnDeriv PNeg x).toReal * Real.sin (u x) + Real.cos (u x))) PNeg := by
    refine ((hrn.add (integrable_const (1 : ℝ))).const_mul C).mono'
      (hwt_m.mul (((PPos.measurable_rnDeriv PNeg).ennreal_toReal.mul
        (Real.continuous_sin.measurable.comp hu_m)).add
          (Real.continuous_cos.measurable.comp hu_m))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hb1 : |(PPos.rnDeriv PNeg x).toReal * Real.sin (u x) + Real.cos (u x)| ≤
        (PPos.rnDeriv PNeg x).toReal + 1 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (Real.abs_cos_le_one _))
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.abs_sin_le_one _)
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    exact mul_le_mul (hw_bd _) hb1 (abs_nonneg _) hC
  rw [weightedVariationalArcObj_eq_rnDeriv hPQ ht_m hw_m hw_bd hv_m,
    weightedVariationalArcObj_eq_rnDeriv hPQ ht_m hw_m hw_bd htStar_m]
  refine integral_mono_ae (hint_fn v hv_m) (hint_fn tStar htStar_m) ?_
  filter_upwards [hw_nn] with x hwx
  dsimp only [tStar]
  rw [mul_sin_add_mul_cos_arctan_eq ENNReal.toReal_nonneg]
  have htrig := mul_sin_add_mul_cos_le_sqrt_sq_add_sq' (PPos.rnDeriv PNeg x).toReal 1 (v x)
  rw [one_mul, one_pow] at htrig
  exact mul_le_mul_of_nonneg_left htrig hwx

private lemma nullSingletonClass_of_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ ≪ ν) [NullSingletonClass ν] : NullSingletonClass μ :=
  ⟨fun x ↦ h (measure_singleton x)⟩

/-- **Proposition 6 (`\label{prop.auc.star}`, `\label{eq.weighted.arclength}`)**:
for `PPos ≪ PNeg` whose optimal score pushforward `PNeg.map tStar` is atomless
(`NullSingletonClass`, matching the tie-free continuity scope of Section 5.2 line 892), with
`tStar x = arctan ((PPos.rnDeriv PNeg x).toReal)`, `FPos = cdf (PPos.map tStar)`,
`FNeg = cdf (PNeg.map tStar)`, and `w = aucWeight FPos FNeg`:
1. `tStar` lies in `ℱ = {v | Measurable v ∧ ∀ x, v x ∈ [0, π / 2]}` and attains the supremum
   `A := sSup (weightedVariationalArcObj PPos PNeg tStar w '' ℱ)`;
2. `distributionalAuc (PPos.map tStar) (PNeg.map tStar) = (√2 / 2) * A + 1 / 2`;
3. `sSup ((fun t ↦ distributionalAuc (PPos.map t) (PNeg.map t)) '' {t | Measurable t}) =
   (√2 / 2) * A + 1 / 2`. -/
theorem prop_auc_star {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    [NullSingletonClass (PNeg.map fun x ↦ Real.arctan (PPos.rnDeriv PNeg x).toReal)] :
    let tStar : 𝒳 → ℝ := fun x ↦ Real.arctan (PPos.rnDeriv PNeg x).toReal
    let w : ℝ → ℝ := aucWeight (cdf (PPos.map tStar)) (cdf (PNeg.map tStar))
    let ℱ : Set (𝒳 → ℝ) := {v : 𝒳 → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
    tStar ∈ ℱ ∧
      (∀ v ∈ ℱ, weightedVariationalArcObj PPos PNeg tStar w v ≤
        weightedVariationalArcObj PPos PNeg tStar w tStar) ∧
      sSup (weightedVariationalArcObj PPos PNeg tStar w '' ℱ) =
        weightedVariationalArcObj PPos PNeg tStar w tStar ∧
      distributionalAuc (PPos.map tStar) (PNeg.map tStar) =
        (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg tStar w '' ℱ) + 1 / 2 ∧
      sSup ((fun t : 𝒳 → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
          {t : 𝒳 → ℝ | Measurable t}) =
        (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg tStar w '' ℱ) + 1 / 2 := by
  let tStar : 𝒳 → ℝ := fun x ↦ Real.arctan (PPos.rnDeriv PNeg x).toReal
  let FPos : ℝ → ℝ := cdf (PPos.map tStar)
  let FNeg : ℝ → ℝ := cdf (PNeg.map tStar)
  let w : ℝ → ℝ := aucWeight FPos FNeg
  let ℱ : Set (𝒳 → ℝ) := {v : 𝒳 → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
  have htStar_m : Measurable tStar :=
    Real.continuous_arctan.measurable.comp (PPos.measurable_rnDeriv PNeg).ennreal_toReal
  have htStar_mem : tStar ∈ ℱ := ⟨htStar_m, fun x ↦
    ⟨Real.arctan_nonneg.mpr ENNReal.toReal_nonneg, (Real.arctan_lt_pi_div_two _).le⟩⟩
  have hw_m : Measurable w :=
    measurable_aucWeight (monotone_cdf _).measurable (monotone_cdf _).measurable
  have hw_bd : ∀ τ, |w τ| ≤ 1 := fun τ ↦
    abs_aucWeight_le_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hw_nn : ∀ᵐ x ∂PNeg, 0 ≤ w (tStar x) :=
    ae_of_all _ fun x ↦ aucWeight_nonneg (htStar_mem.2 x)
  have hle : ∀ v ∈ ℱ, weightedVariationalArcObj PPos PNeg tStar w v ≤
      weightedVariationalArcObj PPos PNeg tStar w tStar := fun v hv ↦
    weightedVariationalArcObj_le_optimal hPQ htStar_m hw_m hw_bd hw_nn hv.1
  have hbdd : ∀ y ∈ weightedVariationalArcObj PPos PNeg tStar w '' ℱ,
      y ≤ weightedVariationalArcObj PPos PNeg tStar w tStar := fun _ ⟨v, hv, hy⟩ ↦ hy ▸ hle v hv
  have hsup : sSup (weightedVariationalArcObj PPos PNeg tStar w '' ℱ) =
      weightedVariationalArcObj PPos PNeg tStar w tStar :=
    le_antisymm (csSup_le ⟨_, tStar, htStar_mem, rfl⟩ hbdd)
      (le_csSup ⟨_, hbdd⟩ ⟨tStar, htStar_mem, rfl⟩)
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : NullSingletonClass (PPos.map tStar) := nullSingletonClass_of_ac (hPQ.map htStar_m)
  have hdom : ∀ τ : ℝ, FPos τ ≤ FNeg τ := fun τ ↦
    cdf_map_optimal_le hPQ (fun _ _ _ _ h ↦ Real.arctan_strictMono h) htStar_m
      (EventuallyEq.rfl) τ
  have htrig_id : ∀ x : 𝒳,
      Real.sqrt 2 * (w (tStar x) *
        ((PPos.rnDeriv PNeg x).toReal * Real.sin (tStar x) + Real.cos (tStar x))) =
      (FNeg (tStar x) - FPos (tStar x)) * ((PPos.rnDeriv PNeg x).toReal + 1) := fun x ↦ by
    have hsin_eq : Real.sin (tStar x + Real.pi / 4) *
        ((PPos.rnDeriv PNeg x).toReal * Real.sin (tStar x) + Real.cos (tStar x)) *
          Real.sqrt 2 =
        (PPos.rnDeriv PNeg x).toReal + 1 := by
      have hr : 0 ≤ (PPos.rnDeriv PNeg x).toReal := ENNReal.toReal_nonneg
      have h1 := sqrt_two_mul_sin_optArctanRatio_mul_sqrt_sq_add_sq hr zero_le_one
      simp only [optArctanRatio_apply, one_ne_zero, ↓reduceIte, div_one, one_pow] at h1
      rw [mul_sin_add_mul_cos_arctan_eq hr]
      dsimp [tStar]; linarith
    have habs : |FPos (tStar x) - FNeg (tStar x)| = FNeg (tStar x) - FPos (tStar x) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hdom (tStar x)))]
    dsimp [w, aucWeight]
    rw [habs]
    calc Real.sqrt 2 * (Real.sin (tStar x + Real.pi / 4) * (FNeg (tStar x) - FPos (tStar x)) *
          ((PPos.rnDeriv PNeg x).toReal * Real.sin (tStar x) + Real.cos (tStar x)))
        = (FNeg (tStar x) - FPos (tStar x)) * (Real.sin (tStar x + Real.pi / 4) *
            ((PPos.rnDeriv PNeg x).toReal * Real.sin (tStar x) + Real.cos (tStar x)) *
              Real.sqrt 2) := by ring
      _ = (FNeg (tStar x) - FPos (tStar x)) * ((PPos.rnDeriv PNeg x).toReal + 1) := by
          rw [hsin_eq]
  have hDiff_m : Measurable (fun τ : ℝ ↦ FNeg τ - FPos τ) :=
    (monotone_cdf _).measurable.sub (monotone_cdf _).measurable
  have hTerm1 : ∫ x, (FNeg (tStar x) - FPos (tStar x)) * (PPos.rnDeriv PNeg x).toReal ∂PNeg =
      ∫ τ, FNeg τ - FPos τ ∂(PPos.map tStar) := by
    calc ∫ x, (FNeg (tStar x) - FPos (tStar x)) * (PPos.rnDeriv PNeg x).toReal ∂PNeg
        = ∫ x, (PPos.rnDeriv PNeg x).toReal • (FNeg (tStar x) - FPos (tStar x)) ∂PNeg := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp [mul_comm]
      _ = ∫ x, FNeg (tStar x) - FPos (tStar x) ∂(PNeg.withDensity (PPos.rnDeriv PNeg)) :=
          (integral_withDensity_eq_integral_toReal_smul (PPos.measurable_rnDeriv PNeg)
            (PPos.rnDeriv_lt_top PNeg) _).symm
      _ = ∫ x, FNeg (tStar x) - FPos (tStar x) ∂PPos := by
          rw [Measure.withDensity_rnDeriv_eq PPos PNeg hPQ]
      _ = ∫ τ, FNeg τ - FPos τ ∂(PPos.map tStar) :=
          (integral_map htStar_m.aemeasurable hDiff_m.aestronglyMeasurable).symm
  have hTerm2 : ∫ x, (FNeg (tStar x) - FPos (tStar x)) ∂PNeg =
      ∫ τ, FNeg τ - FPos τ ∂(PNeg.map tStar) :=
    (integral_map htStar_m.aemeasurable hDiff_m.aestronglyMeasurable).symm
  have hrn : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hInt1 : Integrable (fun x ↦
      (FNeg (tStar x) - FPos (tStar x)) * (PPos.rnDeriv PNeg x).toReal) PNeg := by
    refine hrn.norm.mono'
      ((hDiff_m.comp htStar_m).mul
        (PPos.measurable_rnDeriv PNeg).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hdom (tStar x)))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by linarith [cdf_le_one (PNeg.map tStar) (tStar x), cdf_nonneg (PPos.map tStar) (tStar x)])
  have hInt2 : Integrable (fun x ↦ FNeg (tStar x) - FPos (tStar x)) PNeg := by
    refine Integrable.of_bound ((hDiff_m.comp htStar_m).aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hdom (tStar x)))]
    linarith [cdf_le_one (PNeg.map tStar) (tStar x), cdf_nonneg (PPos.map tStar) (tStar x)]
  have hprod_eval : Real.sqrt 2 * weightedVariationalArcObj PPos PNeg tStar w tStar =
      (∫ τ, FNeg τ - FPos τ ∂(PPos.map tStar)) + ∫ τ, FNeg τ - FPos τ ∂(PNeg.map tStar) := by
    rw [weightedVariationalArcObj_eq_rnDeriv hPQ htStar_m hw_m hw_bd htStar_m, ← integral_const_mul]
    simp_rw [htrig_id, mul_add, mul_one]
    rw [integral_add hInt1 hInt2, hTerm1, hTerm2]
  have hFNeg_int_pos : Integrable FNeg (PPos.map tStar) :=
    Integrable.of_mem_Icc 0 1 (monotone_cdf _).measurable.aemeasurable
      (ae_of_all _ fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hFPos_int_pos : Integrable FPos (PPos.map tStar) :=
    Integrable.of_mem_Icc 0 1 (monotone_cdf _).measurable.aemeasurable
      (ae_of_all _ fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hFNeg_int_neg : Integrable FNeg (PNeg.map tStar) :=
    Integrable.of_mem_Icc 0 1 (monotone_cdf _).measurable.aemeasurable
      (ae_of_all _ fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hFPos_int_neg : Integrable FPos (PNeg.map tStar) :=
    Integrable.of_mem_Icc 0 1 (monotone_cdf _).measurable.aemeasurable
      (ae_of_all _ fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  rw [integral_sub hFNeg_int_pos hFPos_int_pos, integral_sub hFNeg_int_neg hFPos_int_neg,
    integral_cdf_mul_eq_distributionalAuc (PPos.map tStar) (PNeg.map tStar),
    integral_cdf_self_eq_half (PPos.map tStar),
    integral_cdf_self_eq_half (PNeg.map tStar),
    integral_cdf_mul_eq_one_sub_distributionalAuc (PPos.map tStar) (PNeg.map tStar)] at hprod_eval
  have hauc_eq : distributionalAuc (PPos.map tStar) (PNeg.map tStar) =
      (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg tStar w '' ℱ) + 1 / 2 := by
    rw [hsup]; linarith
  have hsSup_eq := distributionalAuc_optimal_eq_sSup hPQ
    (fun _ _ _ _ h ↦ Real.arctan_strictMono h) htStar_m EventuallyEq.rfl
  exact ⟨htStar_mem, hle, hsup, hauc_eq, hsSup_eq.symm.trans hauc_eq⟩

/-- **Proposition 6 (`\label{prop.auc.star}`) for `ν`-densities**: specialization to
`ν`-probability densities `pPos, pNeg` (`PPos ≪ PNeg`) and `vStar = optArctanRatio pPos pNeg`. -/
theorem prop_auc_star_withDensity {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    [NullSingletonClass (PNeg.map (optArctanRatio pPos pNeg))] :
    let vStar : 𝒳 → ℝ := optArctanRatio pPos pNeg
    let w : ℝ → ℝ := aucWeight (cdf (PPos.map vStar)) (cdf (PNeg.map vStar))
    let ℱ : Set (𝒳 → ℝ) := {v : 𝒳 → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
    distributionalAuc (PPos.map vStar) (PNeg.map vStar) =
        (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg vStar w '' ℱ) + 1 / 2 ∧
      sSup ((fun t : 𝒳 → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
          {t : 𝒳 → ℝ | Measurable t}) =
        (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg vStar w '' ℱ) + 1 / 2 := by
  let vStar : 𝒳 → ℝ := optArctanRatio pPos pNeg
  let tStar : 𝒳 → ℝ := fun x ↦ Real.arctan (PPos.rnDeriv PNeg x).toReal
  let w : ℝ → ℝ := aucWeight (cdf (PPos.map vStar)) (cdf (PNeg.map vStar))
  let ℱ : Set (𝒳 → ℝ) := {v : 𝒳 → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
  let pNegM : 𝒳 → ℝ := fun x ↦ max (hpNeg_m.mk pNeg x) 0
  have hpNegM_m : Measurable pNegM := (hpNeg_m.measurable_mk).max measurable_const
  have hpNeg_ae : pNeg =ᵐ[ν] pNegM := by
    filter_upwards [hpNeg_m.ae_eq_mk, hpNeg_nn] with x hmk hnn
    dsimp only [Pi.zero_apply] at hnn
    dsimp only [pNegM]; rw [← hmk, max_eq_left hnn]
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hvStar_ae : vStar =ᵐ[PNeg] tStar := by
    have hdata := toReal_rnDeriv_eq_div_withDensity hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
    have hne0M : ∀ᵐ x ∂PNeg, pNegM x ≠ 0 := by
      let S0 : Set 𝒳 := {x | pNegM x = 0}
      have hS0_m : MeasurableSet S0 := hpNegM_m (measurableSet_singleton 0)
      have h0 : PNeg S0 = 0 := by
        have hwd_eq : ν.withDensity (fun x ↦ ENNReal.ofReal (pNeg x)) =
            ν.withDensity (fun x ↦ ENNReal.ofReal (pNegM x)) :=
          withDensity_congr_ae (hpNeg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
        rw [hPNeg, hwd_eq, withDensity_apply' _ S0]
        calc ∫⁻ x in S0, ENNReal.ofReal (pNegM x) ∂ν
            = ∫⁻ x in S0, (0 : ℝ≥0∞) ∂ν := by
              refine setLIntegral_congr_fun hS0_m fun x hx ↦ ?_
              have hx0 : pNegM x = 0 := hx
              simp [hx0]
          _ = 0 := by simp
      exact ae_iff.mpr (by simpa [S0] using h0)
    filter_upwards [hdata, hne0M, hPNeg_ac.ae_le hpNeg_ae] with x hx hnx hEq
    have hpNeg_nz : pNeg x ≠ 0 := by rwa [hEq]
    dsimp [vStar, tStar]
    rw [optArctanRatio_of_ne_zero hpNeg_nz, hx]
  have hmap_neg : PNeg.map vStar = PNeg.map tStar := Measure.map_congr hvStar_ae
  have hmap_pos : PPos.map vStar = PPos.map tStar := Measure.map_congr (hPQ.ae_eq hvStar_ae)
  have _ : NullSingletonClass (PNeg.map tStar) := by rw [← hmap_neg]; infer_instance
  obtain ⟨_, _, _, h1, h2⟩ := prop_auc_star hPQ
  have hobj_eq : ∀ v : 𝒳 → ℝ,
      weightedVariationalArcObj PPos PNeg vStar w v =
        weightedVariationalArcObj PPos PNeg tStar
          (aucWeight (cdf (PPos.map tStar)) (cdf (PNeg.map tStar))) v := fun v ↦ by
    dsimp only [w]
    rw [weightedVariationalArcObj_apply, weightedVariationalArcObj_apply, hmap_pos, hmap_neg]
    congr 1
    · exact integral_congr_ae ((hPQ.ae_eq hvStar_ae).mono fun x hx ↦ by dsimp only; rw [hx])
    · exact integral_congr_ae (hvStar_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have himg : weightedVariationalArcObj PPos PNeg vStar w '' ℱ =
      weightedVariationalArcObj PPos PNeg tStar
        (aucWeight (cdf (PPos.map tStar)) (cdf (PNeg.map tStar))) '' ℱ := by
    ext y; simp only [Set.mem_image]; constructor
    · rintro ⟨v, hv, hy⟩; exact ⟨v, hv, (hobj_eq v) ▸ hy⟩
    · rintro ⟨v, hv, hy⟩; exact ⟨v, hv, (hobj_eq v).symm ▸ hy⟩
  dsimp only [vStar, w, ℱ]
  rw [himg, hmap_pos, hmap_neg]
  exact ⟨h1, h2⟩

/-- **Appendix H pointwise cross-product identity (`\label{auc.cross.product}`)**: for densities
`fPos, fNeg ≥ 0` with `FPos ≤ FNeg`, `planarCrossNorm` factors into
`√2 * sin (optArctanRatio fPos fNeg τ + π / 4) * |FPos τ - FNeg τ| * √(fPos^2 + fNeg^2)`. -/
theorem planarCrossNorm_mixture_eq_sqrt_two {fPos fNeg FPos FNeg : ℝ → ℝ} {τ α : ℝ}
    (hfPos : 0 ≤ fPos τ) (hfNeg : 0 ≤ fNeg τ) (hdom : FPos τ ≤ FNeg τ) :
    planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha FPos FNeg τ) =
      Real.sqrt 2 *
        (Real.sin (optArctanRatio fPos fNeg τ + Real.pi / 4) * |FPos τ - FNeg τ|) *
        Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) := by
  rw [planarCrossNorm_mixture,
    abs_of_nonneg (mul_nonneg (add_nonneg hfNeg hfPos) (sub_nonneg.mpr hdom)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdom), optArctanRatio_apply]
  have h1 := sqrt_two_mul_sin_optArctanRatio_mul_sqrt_sq_add_sq hfPos hfNeg
  simp only [optArctanRatio_apply] at h1
  calc (fNeg τ + fPos τ) * (FNeg τ - FPos τ)
      = (fPos τ + fNeg τ) * (FNeg τ - FPos τ) := by ring
    _ = (Real.sqrt 2 *
          Real.sin ((if fNeg τ = 0 then Real.pi / 2 else Real.arctan (fPos τ / fNeg τ)) +
            Real.pi / 4) *
          Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2)) * (FNeg τ - FPos τ) := by rw [h1]
    _ = Real.sqrt 2 *
          (Real.sin ((if fNeg τ = 0 then Real.pi / 2 else Real.arctan (fPos τ / fNeg τ)) +
            Real.pi / 4) * (FNeg τ - FPos τ)) *
          Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) := by ring

/-- **Appendix H (`\label{sec.proof.prop.auc}`) cross-product integral equivalence**: for
pushforward probability measures `μPos, μNeg` with `volume`-densities `fPos, fNeg ≥ 0` and
`cdf μPos ≤ cdf μNeg`, the Eq. (11) mixture cross-product surface integral equals both the weighted
arc-length integral and `distributionalAuc μPos μNeg - 1 / 2`. -/
theorem integral_mixture_crossProduct_eq_weighted_dataRocArcLength
    {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg]
    {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_nn : ∀ τ, 0 ≤ fNeg τ)
    (hdom : ∀ τ, cdf μPos τ ≤ cdf μNeg τ) :
    let vStar := optArctanRatio fPos fNeg
    ∫ τ : ℝ, ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
        planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ) =
      (Real.sqrt 2 / 2) * ∫ τ : ℝ,
        (Real.sin (vStar τ + Real.pi / 4) * |cdf μPos τ - cdf μNeg τ|) *
          Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) ∧
    (Real.sqrt 2 / 2) * ∫ τ : ℝ,
        (Real.sin (vStar τ + Real.pi / 4) * |cdf μPos τ - cdf μNeg τ|) *
          Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) =
      distributionalAuc μPos μNeg - 1 / 2 := by
  have heq_s := integral_mixture_crossProduct_eq_distributionalAuc_sub_half
    hμPos hμNeg hfPos_m hfNeg_m hfPos_nn hfNeg_nn hdom
  have hinter (τ : ℝ) :
      (∫ α in (0 : ℝ)..(1 / 2 : ℝ),
          planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ)) =
        (Real.sqrt 2 / 2) *
          ((Real.sin (optArctanRatio fPos fNeg τ + Real.pi / 4) *
              |cdf μPos τ - cdf μNeg τ|) *
            Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2)) := by
    have hpt : ∀ α : ℝ,
        planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ) =
          Real.sqrt 2 *
            (Real.sin (optArctanRatio fPos fNeg τ + Real.pi / 4) * |cdf μPos τ - cdf μNeg τ|) *
            Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) := fun α ↦
      planarCrossNorm_mixture_eq_sqrt_two (hfPos_nn τ) (hfNeg_nn τ) (hdom τ)
    simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have h1 : (∫ τ : ℝ, ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
        planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ)) =
      (Real.sqrt 2 / 2) * ∫ τ : ℝ,
        (Real.sin (optArctanRatio fPos fNeg τ + Real.pi / 4) * |cdf μPos τ - cdf μNeg τ|) *
          Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) := by
    simp_rw [hinter, integral_const_mul]
  exact ⟨h1, h1.symm.trans heq_s⟩

/-- **Appendix H (`\label{sec.proof.prop.auc}`) `aucWeight` specialization**: when the score
densities `(fPos, fNeg)` correspond to the optimal score `tStar = arctan (pPos / pNeg)` so that
`optArctanRatio fPos fNeg τ = τ` a.e. on the support `{τ | fPos τ ≠ 0 ∨ fNeg τ ≠ 0}`, the
weighted arc-length integral uses `aucWeight (cdf μPos) (cdf μNeg) τ`. -/
theorem integral_mixture_crossProduct_eq_aucWeight_dataRocArcLength
    {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg]
    {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_nn : ∀ τ, 0 ≤ fNeg τ)
    (hdom : ∀ τ, cdf μPos τ ≤ cdf μNeg τ)
    (hopt : ∀ᵐ τ ∂volume, fPos τ ≠ 0 ∨ fNeg τ ≠ 0 → optArctanRatio fPos fNeg τ = τ) :
    (Real.sqrt 2 / 2) * ∫ τ : ℝ,
        aucWeight (cdf μPos) (cdf μNeg) τ * Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) =
      distributionalAuc μPos μNeg - 1 / 2 := by
  have hae : (fun τ : ℝ ↦
      (Real.sin (optArctanRatio fPos fNeg τ + Real.pi / 4) * |cdf μPos τ - cdf μNeg τ|) *
        Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2)) =ᵐ[volume]
      fun τ : ℝ ↦ aucWeight (cdf μPos) (cdf μNeg) τ * Real.sqrt (fPos τ ^ 2 + fNeg τ ^ 2) := by
    filter_upwards [hopt] with τ hτ
    by_cases hnz : fPos τ ≠ 0 ∨ fNeg τ ≠ 0
    · rw [hτ hnz, aucWeight_apply]
    · push Not at hnz
      simp [hnz.1, hnz.2]
  have h2 := (integral_mixture_crossProduct_eq_weighted_dataRocArcLength
    hμPos hμNeg hfPos_m hfNeg_m hfPos_nn hfNeg_nn hdom).2
  rwa [integral_congr_ae hae] at h2

end WeightedVariationalAuc

/-! ### Concrete 1D Gaussian witness for Proposition 6 -/

section GaussianPropAucWitness

private lemma gaussianPDFReal_div_eq_exp_auc (x : ℝ) :
    gaussianPDFReal 1 1 x / gaussianPDFReal (-1) 1 x = Real.exp (2 * x) := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hpre : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub]
  congr 1; norm_num; ring

/-- **1D Gaussian witness for Proposition 6 (`N(1, 1)` vs `N(-1, 1)`)**:
`vStar x = optArctanRatio (gaussianPDFReal 1 1) (gaussianPDFReal (-1) 1) x = arctan (exp (2x))`
induces an atomless pushforward law, satisfies Proposition 6
`distributionalAuc PPos PNeg = (√2 / 2) * A + 1 / 2`, and attains the maximal variational AUC
supremum `A`. -/
theorem gaussian_prop_auc_star_witness :
    let PPos := gaussianReal 1 1
    let PNeg := gaussianReal (-1) 1
    let vStar := optArctanRatio (gaussianPDFReal 1 1) (gaussianPDFReal (-1) 1)
    let w := aucWeight (cdf (PPos.map vStar)) (cdf (PNeg.map vStar))
    let ℱ : Set (ℝ → ℝ) := {v : ℝ → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
    NullSingletonClass (PNeg.map vStar) ∧
      distributionalAuc (PPos.map vStar) (PNeg.map vStar) = distributionalAuc PPos PNeg ∧
      distributionalAuc PPos PNeg =
        (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg vStar w '' ℱ) + 1 / 2 ∧
      sSup ((fun t : ℝ → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
          {t : ℝ → ℝ | Measurable t}) =
        (Real.sqrt 2 / 2) * sSup (weightedVariationalArcObj PPos PNeg vStar w '' ℱ) + 1 / 2 := by
  let PPos := gaussianReal 1 1
  let PNeg := gaussianReal (-1) 1
  let pPos := gaussianPDFReal 1 1
  let pNeg := gaussianPDFReal (-1) 1
  let vStar := optArctanRatio pPos pNeg
  have hPPos_eq : PPos = volume.withDensity fun x ↦ ENNReal.ofReal (pPos x) := by
    dsimp [PPos, pPos]; rw [gaussianReal_of_var_ne_zero 1 one_ne_zero, gaussianPDF_def]
  have hPNeg_eq : PNeg = volume.withDensity fun x ↦ ENNReal.ofReal (pNeg x) := by
    dsimp [PNeg, pNeg]; rw [gaussianReal_of_var_ne_zero (-1) one_ne_zero, gaussianPDF_def]
  have hpPos_c : Continuous pPos := by dsimp [pPos]; rw [gaussianPDFReal_def]; fun_prop
  have hpNeg_c : Continuous pNeg := by dsimp [pNeg]; rw [gaussianPDFReal_def]; fun_prop
  have hPQ : PPos ≪ PNeg :=
    (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' (-1) one_ne_zero)
  have hvStar_eq (x : ℝ) : vStar x = Real.arctan (Real.exp (2 * x)) := by
    dsimp [vStar, pPos, pNeg]
    rw [optArctanRatio_of_ne_zero (gaussianPDFReal_pos (-1) 1 x one_ne_zero).ne',
      gaussianPDFReal_div_eq_exp_auc]
  have hvStar_mono : StrictMono vStar := fun x y hxy ↦ by
    rw [hvStar_eq, hvStar_eq]
    exact Real.arctan_strictMono (Real.exp_strictMono (by linarith))
  have hvStar_m : Measurable vStar :=
    measurable_optArctanRatio hpPos_c.measurable hpNeg_c.measurable
  have _ : NullSingletonClass PNeg := nullSingletonClass_gaussianReal one_ne_zero
  have hns_map : NullSingletonClass (PNeg.map vStar) := by
    refine ⟨fun τ ↦ ?_⟩
    rw [Measure.map_apply hvStar_m (measurableSet_singleton τ)]
    by_cases hne : (vStar ⁻¹' {τ}).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hsub : vStar ⁻¹' {τ} = {x₀} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ hvStar_mono.injective (hx.trans hx₀.symm), fun hx ↦ hx ▸ hx₀⟩
      rw [hsub, measure_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  obtain ⟨h1, h2⟩ := prop_auc_star_withDensity hPPos_eq hPNeg_eq hpPos_c.aemeasurable
    hpNeg_c.aemeasurable (ae_of_all _ (gaussianPDFReal_nonneg 1 1))
    (ae_of_all _ (gaussianPDFReal_nonneg (-1) 1)) hPQ
  have hmap_auc : distributionalAuc (PPos.map vStar) (PNeg.map vStar) =
      distributionalAuc PPos PNeg :=
    distributionalAuc_map_strictMono PPos PNeg hvStar_mono
  exact ⟨hns_map, hmap_auc, hmap_auc.symm.trans h1, h2⟩

end GaussianPropAucWitness

end Papers.arxiv_2110_09651
