module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Proper-Time Euler Gamma and Macdonald Bessel-K Integrals

Proper-time Mellin-type integrals on `(0, ∞)` evaluating to `Real.Gamma` (zero-mode sector)
and `Real.besselK` (nonzero-mode sector) in the sectorized near-dimensional-reduction and near-bulk
parametric representations (`arXiv:2105.14425v2`).

## Main declarations

* `Papers.arxiv_2105_14425.integrableOn_Ioi_rpow_sub_one_mul_exp_neg`,
  `Papers.arxiv_2105_14425.integral_Ioi_rpow_sub_one_mul_exp_neg`: integrability and evaluation
  `∫ s in Ioi 0, s^(ν - 1) * exp (-a * s) = Real.Gamma ν * a^(-ν)`.
* `Papers.arxiv_2105_14425.integrableOn_Ioi_rpow_sub_one_mul_exp_neg_add_div`,
  `Papers.arxiv_2105_14425.integral_Ioi_rpow_sub_one_mul_exp_neg_add_div`: integrability and
  evaluation
  `∫ s in Ioi 0, s^(ν - 1) * exp (-a * s - b / s) = 2 * (b / a)^(ν / 2) * besselK ν (2 * √(a * b))`.

## Source correspondence

* `CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
  - Section 3 (``), ``, lines 486–500.
  - Section 4 (``), ``, lines 638–655.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2105_14425

private lemma image_const_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (fun s : ℝ ↦ c * s) '' Ioi 0 = Ioi 0 := by
  ext u
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨s, hs, hsu⟩ ↦ hsu ▸ mul_pos hc hs, fun hu ↦ ⟨u / c, div_pos hu hc, ?_⟩⟩
  field_simp [hc.ne']

/-- Integrability of `s ↦ s^(ν - 1) * exp (-a * s)` on `(0, ∞)` for `0 < ν` and `0 < a`. -/
theorem integrableOn_Ioi_rpow_sub_one_mul_exp_neg {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ (ν - 1) * Real.exp (-a * s)) (Ioi 0) := by
  have hg := Real.GammaIntegral_convergent hν
  rw [← image_const_mul_Ioi ha, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun s _ ↦ ((hasDerivAt_id' s).const_mul a).hasDerivWithinAt)
    (mul_right_injective₀ ha.ne').injOn] at hg
  have ha_ne : a ^ ν ≠ 0 := (Real.rpow_pos_of_pos ha ν).ne'
  have h_eq : EqOn (fun s : ℝ ↦ s ^ (ν - 1) * Real.exp (-a * s))
      (fun s : ℝ ↦ (a ^ ν)⁻¹ *
        (|a * 1| • (Real.exp (-(a * s)) * (a * s) ^ (ν - 1)))) (Ioi 0) := by
    intro s (hs : 0 < s)
    simp only [smul_eq_mul, mul_one, abs_of_pos ha, Real.mul_rpow ha.le hs.le]
    have ha1 : a * a ^ (ν - 1) = a ^ ν := by
      rw [Real.rpow_sub_one ha.ne', mul_div_cancel₀ _ ha.ne']
    have hmul : a * (Real.exp (-(a * s)) * (a ^ (ν - 1) * s ^ (ν - 1))) =
        a ^ ν * (s ^ (ν - 1) * Real.exp (-a * s)) := by
      rw [← ha1, neg_mul]
      ring
    rw [hmul]
    field_simp [ha_ne]
  exact IntegrableOn.congr_fun (hg.const_mul (a ^ ν)⁻¹) h_eq.symm measurableSet_Ioi

/-- Evaluation of the proper-time Euler Gamma integral on `(0, ∞)`:
`∫ s in Ioi 0, s^(ν - 1) * exp (-a * s) = Gamma ν * a^(-ν)` for `0 < ν` and `0 < a`. -/
theorem integral_Ioi_rpow_sub_one_mul_exp_neg {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s) = Real.Gamma ν * a ^ (-ν) := by
  have hg := Real.Gamma_eq_integral hν
  rw [← image_const_mul_Ioi ha, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ ((hasDerivAt_id' s).const_mul a).hasDerivWithinAt)
    (mul_right_injective₀ ha.ne').injOn] at hg
  have h_congr : (∫ s in Ioi (0 : ℝ), |a * 1| • (Real.exp (-(a * s)) * (a * s) ^ (ν - 1))) =
      a ^ ν * ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    simp only [smul_eq_mul, mul_one, abs_of_pos ha, Real.mul_rpow ha.le hs.le]
    have ha1 : a * a ^ (ν - 1) = a ^ ν := by
      rw [Real.rpow_sub_one ha.ne', mul_div_cancel₀ _ ha.ne']
    rw [← ha1, neg_mul]
    ring
  rw [h_congr] at hg
  have ha_ne : a ^ ν ≠ 0 := (Real.rpow_pos_of_pos ha ν).ne'
  rw [Real.rpow_neg ha.le, hg]
  field_simp [ha_ne]

/-- Integrability of `s ↦ s^(ν - 1) * exp (-a * s - b / s)` on `(0, ∞)` for `0 < a` and
`0 < b`. -/
theorem integrableOn_Ioi_rpow_sub_one_mul_exp_neg_add_div (ν : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ s ^ (ν - 1) * Real.exp (-a * s - b / s)) (Ioi 0) := by
  let c : ℝ := Real.sqrt (a / b)
  let x : ℝ := 2 * Real.sqrt (a * b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  have hx : 0 < x := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos ha hb))
  have hbasset := Real.integrableOn_bassetMacdonald ν hx
  rw [← image_const_mul_Ioi hc, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun s _ ↦ ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn] at hbasset
  have hc_ne : c ^ ν ≠ 0 := (Real.rpow_pos_of_pos hc ν).ne'
  have h_eq : EqOn (fun s : ℝ ↦ s ^ (ν - 1) * Real.exp (-a * s - b / s))
      (fun s : ℝ ↦ (c ^ ν)⁻¹ *
        (|c * 1| • ((c * s) ^ (ν - 1) * Real.exp (-(x / 2) * (c * s + (c * s)⁻¹))))) (Ioi 0) := by
    intro s (hs : 0 < s)
    simp only [smul_eq_mul, mul_one, abs_of_pos hc, Real.mul_rpow hc.le hs.le]
    have hc1 : c * c ^ (ν - 1) = c ^ ν := by
      rw [Real.rpow_sub_one hc.ne', mul_div_cancel₀ _ hc.ne']
    have hexp_arg : -(x / 2) * (c * s + (c * s)⁻¹) = -a * s - b / s := by
      have h1 : Real.sqrt (a * b) * c = a := by
        simp only [c, ← Real.sqrt_mul (mul_pos ha hb).le]
        rw [show a * b * (a / b) = a ^ 2 by field_simp [hb.ne'], Real.sqrt_sq ha.le]
      have h2 : Real.sqrt (a * b) / c = b := by
        simp only [c, ← Real.sqrt_div (mul_pos ha hb).le]
        rw [show (a * b) / (a / b) = b ^ 2 by field_simp [ha.ne', hb.ne'], Real.sqrt_sq hb.le]
      calc
        -(x / 2) * (c * s + (c * s)⁻¹)
            = -(Real.sqrt (a * b) * c) * s - (Real.sqrt (a * b) / c) / s := by
              simp only [x]
              ring
        _ = -a * s - b / s := by rw [h1, h2]
    rw [hexp_arg]
    calc
      s ^ (ν - 1) * Real.exp (-a * s - b / s)
          = (c ^ ν)⁻¹ * ((c * c ^ (ν - 1)) * (s ^ (ν - 1) * Real.exp (-a * s - b / s))) := by
            rw [hc1]
            field_simp [hc_ne]
      _ = (c ^ ν)⁻¹ * (c * (c ^ (ν - 1) * s ^ (ν - 1) * Real.exp (-a * s - b / s))) := by ring
  exact IntegrableOn.congr_fun (hbasset.const_mul (c ^ ν)⁻¹) h_eq.symm measurableSet_Ioi

/-- Evaluation of the proper-time Macdonald Bessel-K integral on `(0, ∞)`:
`∫ s in Ioi 0, s^(ν - 1) * exp (-a * s - b / s) = 2 * (b / a)^(ν / 2) * besselK ν (2 * √(a * b))`
for `0 < a` and `0 < b`. -/
theorem integral_Ioi_rpow_sub_one_mul_exp_neg_add_div (ν : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s - b / s) =
      2 * (b / a) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (a * b)) := by
  let c : ℝ := Real.sqrt (a / b)
  let x : ℝ := 2 * Real.sqrt (a * b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  have hx : 0 < x := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos ha hb))
  have hbasset := Real.besselK_eq_basset_integral ν hx
  rw [← image_const_mul_Ioi hc, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn] at hbasset
  have h_congr :
      (∫ s in Ioi (0 : ℝ),
        |c * 1| • ((c * s) ^ (ν - 1) * Real.exp (-(x / 2) * (c * s + (c * s)⁻¹)))) =
      c ^ ν * ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s - b / s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    simp only [smul_eq_mul, mul_one, abs_of_pos hc, Real.mul_rpow hc.le hs.le]
    have hc1 : c * c ^ (ν - 1) = c ^ ν := by
      rw [Real.rpow_sub_one hc.ne', mul_div_cancel₀ _ hc.ne']
    have hexp_arg : -(x / 2) * (c * s + (c * s)⁻¹) = -a * s - b / s := by
      have h1 : Real.sqrt (a * b) * c = a := by
        simp only [c, ← Real.sqrt_mul (mul_pos ha hb).le]
        rw [show a * b * (a / b) = a ^ 2 by field_simp [hb.ne'], Real.sqrt_sq ha.le]
      have h2 : Real.sqrt (a * b) / c = b := by
        simp only [c, ← Real.sqrt_div (mul_pos ha hb).le]
        rw [show (a * b) / (a / b) = b ^ 2 by field_simp [ha.ne', hb.ne'], Real.sqrt_sq hb.le]
      calc
        -(x / 2) * (c * s + (c * s)⁻¹)
            = -(Real.sqrt (a * b) * c) * s - (Real.sqrt (a * b) / c) / s := by
              simp only [x]
              ring
        _ = -a * s - b / s := by rw [h1, h2]
    rw [hexp_arg]
    calc
      c * (c ^ (ν - 1) * s ^ (ν - 1) * Real.exp (-a * s - b / s))
          = (c * c ^ (ν - 1)) * (s ^ (ν - 1) * Real.exp (-a * s - b / s)) := by ring
      _ = c ^ ν * (s ^ (ν - 1) * Real.exp (-a * s - b / s)) := by rw [hc1]
  rw [h_congr] at hbasset
  have hc_pow : (c ^ ν)⁻¹ = (b / a) ^ (ν / 2) := by
    simp only [c, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg ha.le hb.le),
      ← Real.rpow_neg (div_nonneg ha.le hb.le)]
    rw [show -(1 / 2 * ν) = -(ν / 2) by ring, Real.rpow_neg (div_nonneg ha.le hb.le),
      ← Real.inv_rpow (div_nonneg ha.le hb.le), inv_div]
  have hc_ne : c ^ ν ≠ 0 := (Real.rpow_pos_of_pos hc ν).ne'
  calc
    ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s - b / s)
        = (c ^ ν)⁻¹ * (c ^ ν * ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s - b / s)) := by
          field_simp [hc_ne]
    _ = (c ^ ν)⁻¹ * (2 * Real.besselK ν x) := by
          congr 1
          linarith
    _ = 2 * (b / a) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (a * b)) := by
          rw [hc_pow]
          ring

end Papers.arxiv_2105_14425

end
