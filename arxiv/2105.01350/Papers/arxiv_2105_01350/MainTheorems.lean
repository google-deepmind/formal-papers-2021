module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, Ueli Maurer, João Ribeiro,
   "Effects of Quantization on the Multiple-Round Secret-Key Capacity", arXiv:2105.01350 (v3),
   https://arxiv.org/abs/2105.01350. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01350.SKConverse
public import Papers.arxiv_2105_01350.EntropyExpansion

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorems: Exponential Error Bounds and Quadratic Capacity Decay

This module formalizes the exponential complementary error function bounds, the Gaussian
asymptotic envelope and its maximizer `w^* = √2`, the uniform explicit bound `1 / (5 Q^2)`,
Theorem 1, Remark 1, and Corollary 1 for Günlü, Maurer, and Ribeiro (`arXiv:2105.01350v3`,
Section II.A and Section III), together with a non-vacuity joint witness on an explicit
non-trivial `2`-round protocol, all proved under standard Lean axioms.

## Main declarations

- `one_sub_erf_le_exp_neg_sq`, `one_sub_two_exp_le_erf_sq`, `one_sub_erf_sq_sq_le`:
  Exponential bounds on `1 - erf(z)` and `(1 - erf(z)^2)^2` (Section III, Eq. (15)).
- `asympLimit_le_gaussian_envelope`, `gaussian_envelope_le_sqrt_two`,
  `gaussian_envelope_sqrt_two_eq`, `gaussian_envelope_sqrt_two_approx`, `asympLimit_lt_one_fifth`:
  Asymptotic upper envelope (Eq. (16)), maximizer `w^* = √2`, numerical approximation `0.6330`,
  and sharp uniform bound `≤ 19 / 100`.
- `condMutualInfoBits_eventually_le_one_div_five_mul_sq`,
  `quantizedSKCapacitySet_le_sSup_le_one_div_five_mul_sq`,
  `quantizedSKCapacitySet_eventually_le_one_div_five_mul_sq`: Explicit `1 / (5 Q^2)` upper
  bounds (Eq. (5)).
- `quantizedSKCapacitySet_isBigO`, `quantizedSKCapacitySet_eventually_bound`,
  `quantizedSKCapacity_isBigO`, `unquantizedEveSKCapacitySet_singleton`,
  `unquantizedEveSKCapacitySet_eventually_le_one_div_five_mul_sq`,
  `unquantizedEveSKCapacitySet_isBigO`, `unquantizedEveSKCapacity_isBigO`: Theorem 1, Remark 1,
  and Corollary 1.
- `exists_nondegenerate_satellite_witness`: Joint satisfiability witness with an explicit
  non-trivial `2`-round protocol.

## Source correspondence

- `arXiv:2105.01350v3`, Section II.A (Theorem 1 ``, Remark 1, Corollary 1
  ``) and Section III (``, Eq. (5)
  ``, Eq. (15) ``, Eq. (16)
  ``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### 1. Exponential Error Function Bounds (Section III, Eq. (15)) -/

/-- Upper bound `1 - erf z ≤ exp (-z^2)` on `[0, ∞)` deduced from Komatsu's upper bound. -/
theorem one_sub_erf_le_exp_neg_sq {z : ℝ} (hz : 0 ≤ z) :
    1 - TauCeti.Real.erf z ≤ Real.exp (-z ^ 2) := by
  have hsqrt4 : Real.sqrt Real.pi * Real.sqrt (4 / Real.pi) = 2 := by
    rw [← Real.sqrt_mul Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_pos.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden_ge : 2 ≤ Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 4 / Real.pi)) := by
    have hsqrt_le : Real.sqrt (4 / Real.pi) ≤ Real.sqrt (z ^ 2 + 4 / Real.pi) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
    calc (2 : ℝ) = Real.sqrt Real.pi * Real.sqrt (4 / Real.pi) := hsqrt4.symm
      _ ≤ Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 4 / Real.pi)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  have hcoeff : 2 / (Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 4 / Real.pi))) ≤ 1 :=
    div_le_one_of_le₀ hden_ge (by linarith)
  calc 1 - TauCeti.Real.erf z
      = TauCeti.Real.erfc z := (TauCeti.Real.erfc_def z).symm
    _ ≤ 2 / (Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 4 / Real.pi))) * Real.exp (-z ^ 2) :=
        TauCeti.Real.erfc_le_komatsu hz
    _ ≤ 1 * Real.exp (-z ^ 2) := mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
    _ = Real.exp (-z ^ 2) := one_mul _

/-- Lower bound `1 - 2 * exp (-z^2) ≤ erf(z)^2` on `[0, ∞)`. -/
theorem one_sub_two_exp_le_erf_sq {z : ℝ} (hz : 0 ≤ z) :
    1 - 2 * Real.exp (-z ^ 2) ≤ TauCeti.Real.erf z ^ 2 := by
  have h1 : 1 - TauCeti.Real.erf z ≤ Real.exp (-z ^ 2) := one_sub_erf_le_exp_neg_sq hz
  have h2 : 0 ≤ (1 - TauCeti.Real.erf z) ^ 2 := sq_nonneg _
  have hid : TauCeti.Real.erf z ^ 2 =
      1 - 2 * (1 - TauCeti.Real.erf z) + (1 - TauCeti.Real.erf z) ^ 2 := by ring
  linarith

/-- Squared complementary bound `(1 - erf(z)^2)^2 ≤ 4 * exp (-2 * z^2)` on `[0, ∞)`. -/
theorem one_sub_erf_sq_sq_le {z : ℝ} (hz : 0 ≤ z) :
    (1 - TauCeti.Real.erf z ^ 2) ^ 2 ≤ 4 * Real.exp (-2 * z ^ 2) := by
  have h0 : 0 ≤ 1 - TauCeti.Real.erf z ^ 2 := by
    have hnonneg : 0 ≤ TauCeti.Real.erf z := TauCeti.Real.erf_nonneg hz
    have hle : TauCeti.Real.erf z ≤ 1 := TauCeti.Real.erf_le_one z
    nlinarith
  have h1 : 1 - TauCeti.Real.erf z ^ 2 ≤ 2 * Real.exp (-z ^ 2) := by
    linarith [one_sub_two_exp_le_erf_sq hz]
  have hsq := pow_le_pow_left₀ h0 h1 2
  have hexp : (2 * Real.exp (-z ^ 2)) ^ 2 = 4 * Real.exp (-2 * z ^ 2) := by
    rw [mul_pow, sq (Real.exp (-z ^ 2)), ← Real.exp_add]
    ring_nf
  exact hsq.trans_eq hexp

/-! ### 2. Asymptotic Upper Envelope, Maximizer `w^* = √2`, and Sharp `< 1 / 5` Bound -/

/-- Upper bound of the asymptotic `Q^2 · I(X_q; Y_q | Z_q)` limit by the Gaussian envelope
`8 w^4 exp (-w^2) / (π^2 ln 2)` for `w ≥ 0`. -/
theorem asympLimit_le_gaussian_envelope {w : ℝ} (hw : 0 ≤ w) :
    2 * w ^ 4 * (1 - TauCeti.Real.erf (w / Real.sqrt 2) ^ 2) ^ 2 / (Real.pi ^ 2 * Real.log 2) ≤
      8 * w ^ 4 * Real.exp (-w ^ 2) / (Real.pi ^ 2 * Real.log 2) := by
  have hz : 0 ≤ w / Real.sqrt 2 := div_nonneg hw (Real.sqrt_nonneg 2)
  have hbound := one_sub_erf_sq_sq_le hz
  have hexp_eq : -2 * (w / Real.sqrt 2) ^ 2 = -w ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hexp_eq] at hbound
  have hden : 0 < Real.pi ^ 2 * Real.log 2 :=
    mul_pos (pow_pos Real.pi_pos 2) (Real.log_pos (by norm_num))
  have hnum : 2 * w ^ 4 * (1 - TauCeti.Real.erf (w / Real.sqrt 2) ^ 2) ^ 2 ≤
      8 * w ^ 4 * Real.exp (-w ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * w ^ 4)
    linarith
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Global maximization of the Gaussian envelope `8 w^4 exp (-w^2) / (π^2 ln 2)` at `w^* = √2`. -/
theorem gaussian_envelope_le_sqrt_two (w : ℝ) :
    8 * w ^ 4 * Real.exp (-w ^ 2) / (Real.pi ^ 2 * Real.log 2) ≤
      8 * (Real.sqrt 2) ^ 4 * Real.exp (-(Real.sqrt 2) ^ 2) / (Real.pi ^ 2 * Real.log 2) := by
  have hlin : w ^ 2 / 2 ≤ Real.exp (w ^ 2 / 2 - 1) := by
    linarith [Real.add_one_le_exp (w ^ 2 / 2 - 1)]
  have hsq : (w ^ 2 / 2) ^ 2 ≤ Real.exp (w ^ 2 - 2) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ w ^ 2 / 2) hlin 2
    rwa [sq (Real.exp (w ^ 2 / 2 - 1)), ← Real.exp_add,
      show (w ^ 2 / 2 - 1) + (w ^ 2 / 2 - 1) = w ^ 2 - 2 by ring] at hp
  have hexp_prod : (w ^ 2 / 2) ^ 2 * Real.exp (-w ^ 2) ≤ Real.exp (-2) := by
    calc (w ^ 2 / 2) ^ 2 * Real.exp (-w ^ 2)
        ≤ Real.exp (w ^ 2 - 2) * Real.exp (-w ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = Real.exp (-2) := by rw [← Real.exp_add]; ring_nf
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_num : 8 * (Real.sqrt 2) ^ 4 * Real.exp (-(Real.sqrt 2) ^ 2) = 32 * Real.exp (-2) := by
    rw [show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, hsqrt2]
    ring
  have hlhs_num : 8 * w ^ 4 * Real.exp (-w ^ 2) ≤ 32 * Real.exp (-2) := by
    calc 8 * w ^ 4 * Real.exp (-w ^ 2)
        = 32 * ((w ^ 2 / 2) ^ 2 * Real.exp (-w ^ 2)) := by ring
      _ ≤ 32 * Real.exp (-2) := by linarith
  have hden : 0 < Real.pi ^ 2 * Real.log 2 :=
    mul_pos (pow_pos Real.pi_pos 2) (Real.log_pos (by norm_num))
  rw [hrhs_num]
  exact div_le_div_of_nonneg_right hlhs_num hden.le

/-- Simplified evaluation of the Gaussian envelope maximum at `w^* = √2`. -/
theorem gaussian_envelope_sqrt_two_eq :
    8 * (Real.sqrt 2) ^ 4 * Real.exp (-(Real.sqrt 2) ^ 2) / (Real.pi ^ 2 * Real.log 2) =
      32 * Real.exp (-2) / (Real.pi ^ 2 * Real.log 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq]
  ring

/-- Numerical approximation `|8 (√2)^4 exp(-(√2)^2) / (π^2 ln 2) - 0.6330| ≤ 1 / 1000`. -/
theorem gaussian_envelope_sqrt_two_approx :
    |8 * (Real.sqrt 2) ^ 4 * Real.exp (-(Real.sqrt 2) ^ 2) / (Real.pi ^ 2 * Real.log 2) -
        0.6330| ≤ 1 / 1000 := by
  rw [gaussian_envelope_sqrt_two_eq]
  have hexp2 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(1 + 1 : ℝ) by norm_num, Real.exp_neg, Real.exp_add, ← sq]
  have hrew : 32 * Real.exp (-2) / (Real.pi ^ 2 * Real.log 2) =
      32 / (Real.exp 1 ^ 2 * (Real.pi ^ 2 * Real.log 2)) := by
    rw [hexp2]; ring
  rw [hrew]
  set D := Real.exp 1 ^ 2 * (Real.pi ^ 2 * Real.log 2)
  have he_lo : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hl_lo : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl_hi : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have he2_lo : (2.7182 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have he2_hi : Real.exp 1 ^ 2 < (2.7183 : ℝ) ^ 2 := by nlinarith
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hpl_lo : (3.1415 : ℝ) ^ 2 * 0.6931 < Real.pi ^ 2 * Real.log 2 := by nlinarith
  have hpl_hi : Real.pi ^ 2 * Real.log 2 < (3.1416 : ℝ) ^ 2 * 0.6932 := by nlinarith
  have hD_lo : (50.53 : ℝ) < D := by
    have hmul : (2.7182 : ℝ) ^ 2 * ((3.1415 : ℝ) ^ 2 * 0.6931) < D := by
      dsimp only [D]; nlinarith
    linarith
  have hD_hi : D < (50.56 : ℝ) := by
    have hmul : D < (2.7183 : ℝ) ^ 2 * ((3.1416 : ℝ) ^ 2 * 0.6932) := by
      dsimp only [D]; nlinarith
    linarith
  have hD_pos : 0 < D := by linarith
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hD_pos]
    linarith
  · rw [sub_le_iff_le_add]
    have hle : (0.6330 - 1 / 1000 : ℝ) * D ≤ 32 := by linarith
    have := (le_div_iff₀ hD_pos).mpr hle
    linarith

/-- Sharp uniform upper bound `≤ 19 / 100 < 1 / 5` on the asymptotic coefficient
`2 w^4 (1 - erf(w / √2)^2)^2 / (π^2 ln 2)` for all `w ≥ 0`. -/
theorem asympLimit_lt_one_fifth {w : ℝ} (hw : 0 ≤ w) :
    2 * w ^ 4 * (1 - TauCeti.Real.erf (w / Real.sqrt 2) ^ 2) ^ 2 / (Real.pi ^ 2 * Real.log 2) ≤
      19 / 100 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden0 : 0 < Real.pi ^ 2 * Real.log 2 := mul_pos (pow_pos hpi_pos 2) hlog_pos
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · norm_num
  set x : ℝ := w / Real.sqrt 2
  have hx_pos : 0 < x := div_pos hw_pos (Real.sqrt_pos.mpr (by norm_num))
  have hx : 0 ≤ x := hx_pos.le
  have hw4 : 2 * w ^ 4 = 8 * x ^ 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hw_eq : w = x * Real.sqrt 2 := by
      dsimp only [x]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
    calc 2 * w ^ 4 = 2 * (x * Real.sqrt 2) ^ 4 := by rw [hw_eq]
      _ = 2 * (x ^ 4 * (Real.sqrt 2 ^ 2) ^ 2) := by ring
      _ = 8 * x ^ 4 := by rw [hsq]; ring
  have h1sub_nonneg : 0 ≤ 1 - TauCeti.Real.erf x ^ 2 := by
    have h0 := TauCeti.Real.erf_nonneg hx
    have h1 := TauCeti.Real.erf_le_one x
    nlinarith
  have h1sub_le : 1 - TauCeti.Real.erf x ^ 2 ≤ 2 * TauCeti.Real.erfc x := by
    have herf1 : 1 + TauCeti.Real.erf x ≤ 2 := by linarith [TauCeti.Real.erf_le_one x]
    have hpos : 0 ≤ TauCeti.Real.erfc x := (TauCeti.Real.erfc_pos x).le
    calc 1 - TauCeti.Real.erf x ^ 2 = TauCeti.Real.erfc x * (1 + TauCeti.Real.erf x) := by
          rw [TauCeti.Real.erfc_def]; ring
      _ ≤ TauCeti.Real.erfc x * 2 := mul_le_mul_of_nonneg_left herf1 hpos
      _ = 2 * TauCeti.Real.erfc x := by ring
  have hpi_lt : 9 / 8 < 4 / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]
    linarith [Real.pi_lt_d4]
  have hsqrt_ge : x / 3 + 1 ≤ Real.sqrt (x ^ 2 + 4 / Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : x ^ 2 + 4 / Real.pi - (x / 3 + 1) ^ 2 =
        8 / 9 * (x - 3 / 8) ^ 2 + (4 / Real.pi - 9 / 8) := by ring
    have hsq_nonneg : 0 ≤ 8 / 9 * (x - 3 / 8) ^ 2 := by positivity
    linarith
  have h4x3_pos : 0 < 4 * x + 3 := by positivity
  have herfc_le : TauCeti.Real.erfc x ≤
      6 / (Real.sqrt Real.pi * (4 * x + 3)) * Real.exp (-x ^ 2) := by
    have hkom := TauCeti.Real.erfc_le_komatsu hx
    have hden_ge : Real.sqrt Real.pi * ((4 * x + 3) / 3) ≤
        Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have hden_pos : 0 < Real.sqrt Real.pi * ((4 * x + 3) / 3) :=
      mul_pos (Real.sqrt_pos.mpr hpi_pos) (by linarith)
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hden_pos hden_ge
    have hsimp : 2 / (Real.sqrt Real.pi * ((4 * x + 3) / 3)) =
        6 / (Real.sqrt Real.pi * (4 * x + 3)) := by
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', h4x3_pos.ne']; ring
    rw [hsimp] at hinv
    exact hkom.trans (mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _))
  have h1sub_le' : 1 - TauCeti.Real.erf x ^ 2 ≤
      12 / (Real.sqrt Real.pi * (4 * x + 3)) * Real.exp (-x ^ 2) :=
    calc 1 - TauCeti.Real.erf x ^ 2 ≤ 2 * TauCeti.Real.erfc x := h1sub_le
      _ ≤ 2 * (6 / (Real.sqrt Real.pi * (4 * x + 3)) * Real.exp (-x ^ 2)) := by linarith
      _ = 12 / (Real.sqrt Real.pi * (4 * x + 3)) * Real.exp (-x ^ 2) := by ring
  have hsq_le : (1 - TauCeti.Real.erf x ^ 2) ^ 2 ≤
      144 / (Real.pi * (4 * x + 3) ^ 2) * Real.exp (-2 * x ^ 2) := by
    have hp := pow_le_pow_left₀ h1sub_nonneg h1sub_le' 2
    have hrew : (12 / (Real.sqrt Real.pi * (4 * x + 3)) * Real.exp (-x ^ 2)) ^ 2 =
        144 / (Real.pi * (4 * x + 3) ^ 2) * Real.exp (-2 * x ^ 2) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hpi_pos.le, sq (Real.exp (-x ^ 2)),
        ← Real.exp_add]
      ring_nf
    exact hp.trans_eq hrew
  have hexp_ge : (3 + 6 * x ^ 2 + 6 * x ^ 4 + 4 * x ^ 6) / 3 ≤ Real.exp (2 * x ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * x ^ 2) 4
    have hval : ∑ i ∈ Finset.range 4, (2 * x ^ 2) ^ i / (Nat.factorial i : ℝ) =
        (3 + 6 * x ^ 2 + 6 * x ^ 4 + 4 * x ^ 6) / 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
      ring
    linarith
  set P := 3 + 6 * x ^ 2 + 6 * x ^ 4 + 4 * x ^ 6
  have hP_pos : 0 < P := by positivity
  have hexp_neg_le : Real.exp (-2 * x ^ 2) ≤ 3 / P := by
    rw [show (-2 : ℝ) * x ^ 2 = -(2 * x ^ 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) hexp_ge).trans_eq (inv_div P 3)
  have hpoly : 890 * x ^ 4 ≤ P * (4 * x + 3) ^ 2 := by
    have hsos : 9 * (P * (4 * x + 3) ^ 2 - 890 * x ^ 4) =
        648 * x * (x ^ 3 - 1) ^ 2 + 1296 * x ^ 3 * (x - 1) ^ 2 +
          9 * (11 * x ^ 3 - 10 * x) ^ 2 + x ^ 2 * (9 * x ^ 2 - 4) ^ 2 +
          2 * x ^ 2 + (24 * x ^ 4 - 15) ^ 2 + 216 * x ^ 7 + 18 * x ^ 6 + 18 := by
      dsimp only [P]; ring
    have hrhs_nonneg : 0 ≤ 9 * (P * (4 * x + 3) ^ 2 - 890 * x ^ 4) := by
      rw [hsos]; positivity
    linarith
  have hmain : 2 * w ^ 4 * (1 - TauCeti.Real.erf x ^ 2) ^ 2 / (Real.pi ^ 2 * Real.log 2) ≤
      3456 / (890 * Real.pi ^ 3 * Real.log 2) := by
    have hnum_le : 2 * w ^ 4 * (1 - TauCeti.Real.erf x ^ 2) ^ 2 ≤
        8 * x ^ 4 * (144 / (Real.pi * (4 * x + 3) ^ 2) * (3 / P)) := by
      rw [hw4]
      exact mul_le_mul_of_nonneg_left
        (hsq_le.trans (mul_le_mul_of_nonneg_left hexp_neg_le (by positivity))) (by positivity)
    have hdiv1 := div_le_div_of_nonneg_right hnum_le hden0.le
    have hrew1 : 8 * x ^ 4 * (144 / (Real.pi * (4 * x + 3) ^ 2) * (3 / P)) /
          (Real.pi ^ 2 * Real.log 2) =
        3456 * x ^ 4 / (Real.pi ^ 3 * Real.log 2 * (P * (4 * x + 3) ^ 2)) := by
      field_simp [hpi_pos.ne', hlog_pos.ne', h4x3_pos.ne', hP_pos.ne']; ring
    have hdiv2 : 3456 * x ^ 4 / (Real.pi ^ 3 * Real.log 2 * (P * (4 * x + 3) ^ 2)) ≤
        3456 * x ^ 4 / (Real.pi ^ 3 * Real.log 2 * (890 * x ^ 4)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hpoly (by positivity))
    have hrew2 : 3456 * x ^ 4 / (Real.pi ^ 3 * Real.log 2 * (890 * x ^ 4)) =
        3456 / (890 * Real.pi ^ 3 * Real.log 2) := by
      field_simp [hx_pos.ne', hpi_pos.ne', hlog_pos.ne']
    exact hdiv1.trans ((hrew1 ▸ hdiv2).trans_eq hrew2)
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hl_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hpi3_gt : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by nlinarith
  have hprod_gt : (890 * 3.1415 ^ 3 * 0.6931 : ℝ) < 890 * Real.pi ^ 3 * Real.log 2 := by
    nlinarith
  have hden_const : 0 < 890 * Real.pi ^ 3 * Real.log 2 := by positivity
  exact hmain.trans ((div_le_iff₀ hden_const).mpr (by linarith))

/-! ### 3. Explicit `1 / (5 Q^2)` Upper Bound (Section III, Eq. (5)) -/

/-- Uniformly over any bounded `W ⊆ (0, ∞)`, `I(X_q; Y_q | Z_q) ≤ 1 / (5 Q^2)` for all
sufficiently large `Q`. -/
theorem condMutualInfoBits_eventually_le_one_div_five_mul_sq {W : Set ℝ}
    (hWsub : W ⊆ Set.Ioi 0) (hWbdd : Bornology.IsBounded W) :
    ∀ᶠ Q : ℝ in Filter.atTop, ∀ w ∈ W,
      condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) ≤
        1 / (5 * Q ^ 2) := by
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · exact Filter.Eventually.of_forall fun _ _ hw ↦ False.elim (Set.notMem_empty _ hw)
  obtain ⟨M₀, hM₀⟩ := hWbdd.bddAbove
  set M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have happrox := uniform_mul_sq_condMutualInfoBits_approx hM (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [happrox, Filter.eventually_gt_atTop (0 : ℝ)] with Q hQapprox hQpos w hw
  have hw_pos : 0 < w := hWsub hw
  have hw_le : w ≤ M := le_trans (hM₀ hw) (le_max_left _ _)
  have habs := hQapprox w hw_pos hw_le
  have hlim := asympLimit_lt_one_fifth hw_pos.le
  have hmul_le : Q ^ 2 *
      condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) ≤ 1 / 5 := by
    linarith [(abs_le.mp habs).2]
  have hQ2_pos : 0 < Q ^ 2 := pow_pos hQpos 2
  rw [show (1 : ℝ) / (5 * Q ^ 2) = (1 / 5) / Q ^ 2 by ring, le_div_iff₀ hQ2_pos]
  linarith

/-- Chained single-letter converse and uniform `1 / (5 Q^2)` upper bound for `S^q_W(Q)`. -/
theorem quantizedSKCapacitySet_le_sSup_le_one_div_five_mul_sq {W : Set ℝ} (hWne : W.Nonempty)
    (hWsub : W ⊆ Set.Ioi 0) (hWbdd : Bornology.IsBounded W) :
    ∀ᶠ Q : ℝ in Filter.atTop,
      1 < Q ∧
      quantizedSKCapacitySet W Q ≤
        sSup ((fun w ↦ condMutualInfoBits singleXq singleYq singleZq
          (satelliteSingleMeasure w Q)) '' W) ∧
      sSup ((fun w ↦ condMutualInfoBits singleXq singleYq singleZq
        (satelliteSingleMeasure w Q)) '' W) ≤ 1 / (5 * Q ^ 2) := by
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    condMutualInfoBits_eventually_le_one_div_five_mul_sq hWsub hWbdd] with Q hQ1 hQ
  refine ⟨hQ1, quantizedSKCapacitySet_le_sSup_condMutualInfoBits W Q, ?_⟩
  refine csSup_le (hWne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hQ w hw

/-- Explicit `1 / (5 Q^2)` upper bound on `S^q_W(Q)` for sufficiently large `Q`. -/
theorem quantizedSKCapacitySet_eventually_le_one_div_five_mul_sq {W : Set ℝ} (hWne : W.Nonempty)
    (hWsub : W ⊆ Set.Ioi 0) (hWbdd : Bornology.IsBounded W) :
    ∀ᶠ Q : ℝ in Filter.atTop, quantizedSKCapacitySet W Q ≤ 1 / (5 * Q ^ 2) := by
  filter_upwards [quantizedSKCapacitySet_le_sSup_le_one_div_five_mul_sq hWne hWsub hWbdd]
    with Q ⟨_, h1, h2⟩
  exact h1.trans h2

/-! ### 4. Main Theorems: Theorem 1, Remark 1, and Corollary 1 (Section II.A) -/

/-- For every nonempty bounded amplitude set `W ⊆ (0, ∞)`, the quantized SK capacity
`S^q_W(Q)` decays as `O(1 / Q^2)` as `Q → ∞`. -/
theorem quantizedSKCapacitySet_isBigO {W : Set ℝ} (hWne : W.Nonempty) (hWsub : W ⊆ Set.Ioi 0)
    (hWbdd : Bornology.IsBounded W) :
    (fun Q : ℝ ↦ quantizedSKCapacitySet W Q) =O[Filter.atTop] (fun Q : ℝ ↦ 1 / Q ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 5) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    quantizedSKCapacitySet_eventually_le_one_div_five_mul_sq hWne hWsub hWbdd] with Q _ hQ
  rw [Real.norm_of_nonneg (quantizedSKCapacitySet_nonneg W Q),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Q ^ 2)]
  calc quantizedSKCapacitySet W Q ≤ 1 / (5 * Q ^ 2) := hQ
    _ = (1 / 5) * (1 / Q ^ 2) := by ring

/-- Explicit constant form of the `O(1 / Q^2)` bound on `S^q_W(Q)` for `Q > 1`. -/
theorem quantizedSKCapacitySet_eventually_bound {W : Set ℝ} (hWne : W.Nonempty)
    (hWsub : W ⊆ Set.Ioi 0) (hWbdd : Bornology.IsBounded W) :
    ∃ C > 0, ∀ᶠ Q : ℝ in Filter.atTop, 1 < Q ∧ quantizedSKCapacitySet W Q ≤ C / Q ^ 2 := by
  refine ⟨1 / 5, by norm_num, ?_⟩
  filter_upwards [quantizedSKCapacitySet_le_sSup_le_one_div_five_mul_sq hWne hWsub hWbdd]
    with Q ⟨hQ1, h1, h2⟩
  refine ⟨hQ1, (h1.trans h2).trans_eq ?_⟩
  ring

/-- For every fixed `w > 0`, the single-amplitude quantized SK capacity `S^q(w, Q)` decays as
`O(1 / Q^2)` as `Q → ∞`. -/
theorem quantizedSKCapacity_isBigO {w : ℝ} (hw : 0 < w) :
    (fun Q : ℝ ↦ quantizedSKCapacity w Q) =O[Filter.atTop] (fun Q : ℝ ↦ 1 / Q ^ 2) := by
  have hbig := quantizedSKCapacitySet_isBigO (Set.singleton_nonempty w)
    (Set.singleton_subset_iff.mpr hw) Bornology.isBounded_singleton
  simpa only [quantizedSKCapacitySet_singleton] using hbig

/-- Singleton evaluation of `unquantizedEveSKCapacitySet` at `{w}`. -/
theorem unquantizedEveSKCapacitySet_singleton (w Q : ℝ) :
    unquantizedEveSKCapacitySet {w} Q = unquantizedEveSKCapacity w Q := by
  rw [unquantizedEveSKCapacitySet_def, Set.image_singleton, csSup_singleton]

/-- Explicit `1 / (5 Q^2)` upper bound on the unquantized-Eve SK capacity for `Q > 1`. -/
theorem unquantizedEveSKCapacitySet_eventually_le_one_div_five_mul_sq {W : Set ℝ}
    (hWne : W.Nonempty) (hWsub : W ⊆ Set.Ioi 0) (hWbdd : Bornology.IsBounded W) :
    ∀ᶠ Q : ℝ in Filter.atTop, 1 < Q ∧ unquantizedEveSKCapacitySet W Q ≤ 1 / (5 * Q ^ 2) := by
  filter_upwards [quantizedSKCapacitySet_le_sSup_le_one_div_five_mul_sq hWne hWsub hWbdd]
    with Q ⟨hQ1, h1, h2⟩
  exact ⟨hQ1, (unquantizedEveSKCapacitySet_le_quantizedSKCapacitySet W Q).trans (h1.trans h2)⟩

/-- For every nonempty bounded `W ⊆ (0, ∞)`, the unquantized-Eve SK capacity decays as
`O(1 / Q^2)` as `Q → ∞`. -/
theorem unquantizedEveSKCapacitySet_isBigO {W : Set ℝ} (hWne : W.Nonempty)
    (hWsub : W ⊆ Set.Ioi 0) (hWbdd : Bornology.IsBounded W) :
    (fun Q : ℝ ↦ unquantizedEveSKCapacitySet W Q) =O[Filter.atTop] (fun Q : ℝ ↦ 1 / Q ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 5) ?_
  filter_upwards [unquantizedEveSKCapacitySet_eventually_le_one_div_five_mul_sq hWne hWsub hWbdd]
    with Q ⟨_, hQ⟩
  rw [Real.norm_of_nonneg (unquantizedEveSKCapacitySet_nonneg W Q),
    Real.norm_of_nonneg (one_div_nonneg.mpr (sq_nonneg Q))]
  calc unquantizedEveSKCapacitySet W Q ≤ 1 / (5 * Q ^ 2) := hQ
    _ = (1 / 5) * (1 / Q ^ 2) := by ring

/-- Fixed-amplitude unquantized-Eve SK capacity decays as `O(1 / Q^2)` as `Q → ∞`. -/
theorem unquantizedEveSKCapacity_isBigO {w : ℝ} (hw : 0 < w) :
    (fun Q : ℝ ↦ unquantizedEveSKCapacity w Q) =O[Filter.atTop] (fun Q : ℝ ↦ 1 / Q ^ 2) := by
  have hbig := unquantizedEveSKCapacitySet_isBigO (Set.singleton_nonempty w)
    (Set.singleton_subset_iff.mpr hw) Bornology.isBounded_singleton
  simpa only [unquantizedEveSKCapacitySet_singleton] using hbig

/-! ### 5. Non-Vacuity and Intended-Domain Joint Witnesses -/

private noncomputable def sampleTwoRoundProtocol : SKProtocol 1 2 where
  RandA := Unit
  μA := Measure.dirac ()
  RandB := Unit
  μB := Measure.dirac ()
  Msg := Bool
  Key := Bool
  aliceSend k x _ hist :=
    if hk : k.val = 0 then x 0 else Bool.xor (x 0) (hist ⟨1, by omega⟩)
  aliceSend_measurable _ _ _ := measurable_const
  bobSend k y _ hist :=
    if hk : k.val = 0 then y 0 else Bool.xor (y 0) (hist ⟨2, by omega⟩)
  bobSend_measurable _ _ _ := measurable_const
  keyA x _ _ := x 0
  keyA_measurable _ _ := measurable_const
  keyB _ _ hist := hist ⟨0, by decide⟩
  keyB_measurable _ _ := measurable_const

private lemma sampleTwoRoundProtocol_transcript_zero
    (ω : ProtocolSpace sampleTwoRoundProtocol) :
    sampleTwoRoundProtocol.transcript ω ⟨0, by decide⟩ = sourceXq ω.1 0 := by
  rw [SKProtocol.transcript_eq_transcriptRoundRV, SKProtocol.transcriptRoundRV_apply,
    SKProtocol.transcriptRound_succ_eq_snoc, SKProtocol.transcriptHalf_eq_snoc,
    SKProtocol.transcriptRound_succ_eq_snoc, SKProtocol.transcriptHalf_eq_snoc]
  have h0 : (⟨0, by decide⟩ : Fin (2 * 2)) =
      Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0))) := rfl
  rw [h0, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- Non-vacuity and intended-domain joint witness on `W = (1, 2)`, `w = √2`, `Q = 2`, together
with an explicit non-trivial `2`-round `Bool`-key interactive protocol. -/
theorem exists_nondegenerate_satellite_witness :
    ∃ (W : Set ℝ) (w Q : ℝ) (P : SKProtocol 1 2),
      W.Nonempty ∧ W ⊆ Set.Ioi 0 ∧ Bornology.IsBounded W ∧
      w ∈ W ∧ 1 < Q ∧
      0 < condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) ∧
      0 ≤ quantizedSKCapacitySet W Q ∧ quantizedSKCapacitySet W Q ≤ 1 ∧
      0 ≤ unquantizedEveSKCapacitySet W Q ∧
      unquantizedEveSKCapacitySet W Q ≤ quantizedSKCapacitySet W Q ∧
      1 < Fintype.card P.Key ∧ P.rate = 1 ∧ P.reliabilityError w Q = 0 ∧
      (∃ x₁ x₂ rA hist,
        P.aliceSend ⟨0, by decide⟩ x₁ rA hist ≠ P.aliceSend ⟨0, by decide⟩ x₂ rA hist) ∧
      (∃ y₁ y₂ rB hist,
        P.bobSend ⟨0, by decide⟩ y₁ rB hist ≠ P.bobSend ⟨0, by decide⟩ y₂ rB hist) ∧
      (∃ x rA h₁ h₂,
        P.aliceSend ⟨1, by decide⟩ x rA h₁ ≠ P.aliceSend ⟨1, by decide⟩ x rA h₂) ∧
      (∃ y rB h₁ h₂,
        P.bobSend ⟨1, by decide⟩ y rB h₁ ≠ P.bobSend ⟨1, by decide⟩ y rB h₂) := by
  let W : Set ℝ := Set.Ioo (1 : ℝ) 2
  let w : ℝ := Real.sqrt 2
  let Q : ℝ := 2
  have hw_mem : w ∈ W := by
    refine ⟨?_, ?_⟩
    · exact Real.lt_sqrt_of_sq_lt (by norm_num)
    · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hWne : W.Nonempty := ⟨w, hw_mem⟩
  have hWsub : W ⊆ Set.Ioi 0 := fun _ hx ↦ lt_trans zero_lt_one hx.1
  have hWbdd : Bornology.IsBounded W := Metric.isBounded_Ioo 1 2
  have hw_pos : 0 < w := hWsub hw_mem
  have hQ_gt : 1 < Q := by norm_num
  have hQ_pos : 0 < Q := by norm_num
  refine ⟨W, w, Q, sampleTwoRoundProtocol, hWne, hWsub, hWbdd, hw_mem, hQ_gt,
    condMutualInfoBits_single_pos hw_pos hQ_pos,
    quantizedSKCapacitySet_nonneg W Q, ?_,
    unquantizedEveSKCapacitySet_nonneg W Q,
    unquantizedEveSKCapacitySet_le_quantizedSKCapacitySet W Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [quantizedSKCapacitySet_def]
    exact csSup_le (hWne.image _) (by rintro _ ⟨u, _, rfl⟩; exact quantizedSKCapacity_le_one u Q)
  · change 1 < Fintype.card Bool; decide
  · rw [SKProtocol.rate_def]
    have hcard : Fintype.card sampleTwoRoundProtocol.Key = 2 := by
      change Fintype.card Bool = 2; decide
    rw [hcard]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [hlog]
  · rw [SKProtocol.reliabilityError_def]
    have hempty : {ω : ProtocolSpace sampleTwoRoundProtocol |
        sampleTwoRoundProtocol.outputKeyA ω ≠ sampleTwoRoundProtocol.outputKeyB ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [SKProtocol.outputKeyA_apply, SKProtocol.outputKeyB_apply]
      change sourceXq ω.1 0 = sampleTwoRoundProtocol.transcript ω ⟨0, by decide⟩
      exact (sampleTwoRoundProtocol_transcript_zero ω).symm
    rw [hempty, measureReal_empty]
  · refine ⟨fun _ ↦ true, fun _ ↦ false, (), fun j ↦ j.elim0, ?_⟩
    dsimp [sampleTwoRoundProtocol]; decide
  · refine ⟨fun _ ↦ true, fun _ ↦ false, (), fun _ ↦ false, ?_⟩
    dsimp [sampleTwoRoundProtocol]; decide
  · refine ⟨fun _ ↦ false, (), fun _ ↦ false, fun _ ↦ true, ?_⟩
    dsimp [sampleTwoRoundProtocol]; decide
  · refine ⟨fun _ ↦ false, (), fun _ ↦ false, fun _ ↦ true, ?_⟩
    dsimp [sampleTwoRoundProtocol]; decide

end

end Papers.arxiv_2105_01350
