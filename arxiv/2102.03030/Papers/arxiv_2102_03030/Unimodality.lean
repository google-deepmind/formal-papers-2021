module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rudolf Frühwirth, Roman Malina, and Winfried Mitaroff, "A new discrete distribution arising from a
generalised random game and its asymptotic properties", arXiv:2102.03030 (v2),
https://arxiv.org/abs/2102.03030, DOI: 10.9734/AJPAS/2021/v11i330267. Original paper copyright (c)
2021 R. Frühwirth, R. Malina and W. Mitaroff, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, also carrying article notice CC BY 2.0
http://creativecommons.org/licenses/by/2.0), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2102_03030.HyperDieGame
public import Mathlib.Probability.CDF

/-!
# Cumulative Distribution Function, Mode Ratio, and Unimodality of the Mlynar Distribution

This file formalizes the cumulative distribution function `P_n(x) = P(G_n ≤ x)`, the consecutive
probability mass ratio `φ_{k,n} = p_{k,n} / p_{k-1,n}`, the closed-form mode formula, and the
unimodality characterization of the Mlynar distribution with parameter `n`.

## Main declarations

* `Papers.arxiv_2102_03030.mlynarCDF`: cumulative distribution function of `mlynarRealMeasure n`,
  together with `Papers.arxiv_2102_03030.mlynarCDF_eq_sum_Icc`,
  `Papers.arxiv_2102_03030.mlynarCDF_eq_one_sub_factorial`,
  `Papers.arxiv_2102_03030.monotone_mlynarCDF`, and
  `Papers.arxiv_2102_03030.mlynarCDF_eq_probReal_hyperDieStopTime`.
* `Papers.arxiv_2102_03030.mlynarModeRatio`: consecutive probability mass ratio
  `φ_{k,n} = (n * k - (k - 1) * k) / (n * k - n)`, together with
  `Papers.arxiv_2102_03030.mlynarPMFReal_eq_mul_mlynarModeRatio`,
  `Papers.arxiv_2102_03030.mlynarModeRatio_strictAntiOn`,
  `Papers.arxiv_2102_03030.one_le_mlynarModeRatio_iff`, and
  `Papers.arxiv_2102_03030.mlynarModeRatio_eq_one_iff`.
* `Papers.arxiv_2102_03030.mlynarMode`: closed-form mode `⌊1 / 2 + √(1 / 4 + n)⌋₊`, together with
  `Papers.arxiv_2102_03030.le_mlynarMode_iff`,
  `Papers.arxiv_2102_03030.isGreatest_mlynarMode`,
  `Papers.arxiv_2102_03030.mlynarMode_of_eq_pred_mul`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_mono_le_mode`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_strictAnti_of_mode_lt`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_le_mode`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_pred_eq_of_eq_pred_mul`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_eq_mode_iff`, and
  `Papers.arxiv_2102_03030.mlynarPMFReal_eq_mode_iff_of_ne`.
* `Papers.arxiv_2102_03030.mlynarMode_six`,
  `Papers.arxiv_2102_03030.mlynarModeRatio_six_three`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_six_double_mode`, and
  `Papers.arxiv_2102_03030.mlynarMode_twentyFive`: concrete mode calculations for `n = 6`
  (bimodal at `2` and `3` with mass `5 / 18`) and `n = 25` (unique mode `5`).

## Source correspondence

From `arXiv:2102.03030v2` (`FMM_AJPS_Final.tex`):
* Section 2 (``), Eq. ``: `mlynarCDF`,
  `mlynarCDF_eq_sum_Icc`, `mlynarCDF_eq_one_sub_factorial`, `mlynarCDF_of_lt_one`,
  `mlynarCDF_of_le`, `mlynarCDF_eq_probReal_hyperDieStopTime`.
* Section 2 (``), Eq. ``: `mlynarModeRatio`,
  `mlynarModeRatio_eq`, `mlynarPMFReal_eq_mul_mlynarModeRatio`, `mlynarModeRatio_pos`,
  `mlynarModeRatio_strictAntiOn`, `one_le_mlynarModeRatio_iff`, `mlynarModeRatio_eq_one_iff`.
* Section 2 (``), Eq. `` and lines 239–250: `mlynarMode`,
  `le_mlynarMode_iff`, `isGreatest_mlynarMode`, `mlynarMode_of_eq_pred_mul`,
  `mlynarPMFReal_mono_le_mode`, `mlynarPMFReal_strictAnti_of_mode_lt`,
  `mlynarPMFReal_le_mode`, `mlynarPMFReal_pred_eq_of_eq_pred_mul`,
  `mlynarPMFReal_eq_mode_iff`, `mlynarPMFReal_eq_mode_iff_of_ne`, `mlynarMode_six`,
  `mlynarModeRatio_six_three`, `mlynarPMFReal_six_double_mode`, `mlynarMode_twentyFive`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03030

open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Cumulative distribution function of the Mlynar distribution -/

/-- Cumulative distribution function `P_n(x) = P(G_n ≤ x)` of the Mlynar distribution with
parameter `n`. -/
def mlynarCDF (n : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (mlynarRealMeasure n) x

/-- Unfolding identity for `mlynarCDF`. -/
theorem mlynarCDF_def (n : ℕ) (x : ℝ) :
    mlynarCDF n x = ProbabilityTheory.cdf (mlynarRealMeasure n) x := by
  rfl

/-- `mlynarCDF n x` is nonnegative everywhere. -/
theorem mlynarCDF_nonneg (n : ℕ) (x : ℝ) : 0 ≤ mlynarCDF n x :=
  cdf_nonneg (mlynarRealMeasure n) x

/-- `mlynarCDF n x` never exceeds `1`. -/
theorem mlynarCDF_le_one (n : ℕ) (x : ℝ) : mlynarCDF n x ≤ 1 :=
  cdf_le_one (mlynarRealMeasure n) x

/-- `mlynarCDF n` is monotone nondecreasing on `ℝ`. -/
theorem monotone_mlynarCDF (n : ℕ) : Monotone (mlynarCDF n) :=
  monotone_cdf (mlynarRealMeasure n)

/-- For `n ≥ 1`, `mlynarCDF n x` equals the real measure of `(-∞, x]` under
`mlynarRealMeasure n`. -/
theorem mlynarCDF_eq_measureReal_Iic {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    mlynarCDF n x = (mlynarRealMeasure n).real (Iic x) := by
  have := isProbabilityMeasure_mlynarRealMeasure hn
  rw [mlynarCDF_def, cdf_eq_real]

/-- Finite weighted sum representation of `mlynarCDF n x` for `n ≥ 1`. -/
theorem mlynarCDF_eq_sum_ite {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    mlynarCDF n x = ∑ k ∈ Finset.Icc 1 n, if (k : ℝ) ≤ x then mlynarPMFReal n k else 0 := by
  rw [mlynarCDF_eq_measureReal_Iic hn, measureReal_def, mlynarRealMeasure_eq_sum_dirac,
    sum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, indicator_apply,
      mem_Iic, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact ENNReal.toReal_ofReal (mlynarPMFReal_nonneg n k)
    · rfl
  · intro k _
    simp only [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, indicator_apply,
      mem_Iic, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top

/-- Below the support (`x < 1`), `mlynarCDF n x` vanishes for every `n ≥ 1`. -/
theorem mlynarCDF_of_lt_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x < 1) : mlynarCDF n x = 0 := by
  rw [mlynarCDF_eq_sum_ite hn]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  rw [ite_eq_right fun h ↦ by linarith]

/-- Above the support (`(n : ℝ) ≤ x`, `n ≥ 1`), `mlynarCDF n x` equals `1`. -/
theorem mlynarCDF_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    mlynarCDF n x = 1 := by
  rw [mlynarCDF_eq_sum_ite hn]
  have hsum : (∑ k ∈ Finset.Icc 1 n, if (k : ℝ) ≤ x then mlynarPMFReal n k else 0) =
      ∑ k ∈ Finset.Icc 1 n, mlynarPMFReal n k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    rw [ite_eq_left (hk_real.trans hx)]
  rw [hsum, sum_mlynarPMFReal hn]

/-- Prefix-sum formula `P_n(x) = ∑_{i=1}^{⌊x⌋₊} p_{i,n}` for `n ≥ 1` and `0 ≤ x`. -/
theorem mlynarCDF_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    mlynarCDF n x = ∑ i ∈ Finset.Icc 1 ⌊x⌋₊, mlynarPMFReal n i := by
  rw [mlynarCDF_eq_sum_ite hn]
  have h1 : (∑ k ∈ Finset.Icc 1 n, if (k : ℝ) ≤ x then mlynarPMFReal n k else 0) =
      ∑ k ∈ Finset.Icc 1 (min n ⌊x⌋₊), mlynarPMFReal n k := by
    have hfilter :
        (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) ≤ x) = Finset.Icc 1 (min n ⌊x⌋₊) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, ← Nat.le_floor_iff hx, Nat.le_min]
      omega
    rw [← hfilter, Finset.sum_filter]
  have h2 : (∑ i ∈ Finset.Icc 1 ⌊x⌋₊, mlynarPMFReal n i) =
      ∑ i ∈ Finset.Icc 1 (min n ⌊x⌋₊), mlynarPMFReal n i := by
    have hfilter :
        (Finset.Icc 1 ⌊x⌋₊).filter (fun i : ℕ ↦ i ≤ n) = Finset.Icc 1 (min n ⌊x⌋₊) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_min]
      omega
    rw [← hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hin
    · rfl
    · exact mlynarPMFReal_of_gt (n := n) (k := i) (by omega)
  rw [h1, h2]

/-- Closed-form cumulative distribution function `P_n(x) = 1 - (n - 1)! / (n^⌊x⌋₊ (n - 1 - ⌊x⌋₊)!)`
on `0 ≤ x < n` for `n ≥ 1`. -/
theorem mlynarCDF_eq_one_sub_factorial {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hxn : x < (n : ℝ)) :
    mlynarCDF n x =
      1 - ((n - 1).factorial : ℝ) / ((n : ℝ) ^ ⌊x⌋₊ * ((n - 1 - ⌊x⌋₊).factorial : ℝ)) := by
  have hfl_lt : ⌊x⌋₊ < n := (Nat.floor_lt hx0).mpr hxn
  rw [mlynarCDF_eq_sum_Icc hn hx0, sum_Icc_mlynarPMFReal_eq_one_sub hn (by omega)]

/-- For any independent uniform throw sequence `X` on `{1, ..., n}` (`n ≥ 1`), the cumulative
distribution function `mlynarCDF n x` equals `P {ω | (hyperDieStopTime n X ω : ℝ) ≤ x}`. -/
theorem mlynarCDF_eq_probReal_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ))
    (x : ℝ) :
    mlynarCDF n x = P.real {ω | (hyperDieStopTime n X ω : ℝ) ≤ x} := by
  have hcast_meas : Measurable (fun ω ↦ (hyperDieStopTime n X ω : ℝ)) :=
    Measurable.of_discrete.comp (measurable_hyperDieStopTime hmeas)
  rw [mlynarCDF_eq_measureReal_Iic hn,
    ← map_natCast_hyperDieStopTime_eq_mlynarRealMeasure hn hmeas hindep hunif,
    map_measureReal_apply hcast_meas measurableSet_Iic]
  rfl

/-- Canonical sample-space specialization of `mlynarCDF_eq_probReal_hyperDieStopTime` on
`ℕ → Fin n`. -/
theorem mlynarCDF_eq_probReal_canonical_hyperDieStopTime {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    mlynarCDF n x =
      (hyperDieSampleMeasure n).real {ω | (hyperDieStopTime n (hyperDieThrow n) ω : ℝ) ≤ x} := by
  have := isProbabilityMeasure_hyperDieSampleMeasure hn
  exact mlynarCDF_eq_probReal_hyperDieStopTime hn (measurable_hyperDieThrow n)
    (iIndepFun_hyperDieThrow hn) (fun k _ _ hj ↦ probReal_hyperDieThrow_eq_one_div hn k hj) x

/-! ### Part 2: Consecutive probability ratio `φ_{k,n}` -/

/-- Consecutive probability ratio `φ_{k,n} = (n * k - (k - 1) * k) / (n * k - n)` of the Mlynar
distribution with parameter `n`. -/
def mlynarModeRatio (n k : ℕ) : ℝ :=
  ((n : ℝ) * (k : ℝ) - ((k : ℝ) - 1) * (k : ℝ)) / ((n : ℝ) * (k : ℝ) - (n : ℝ))

/-- Unfolding identity for `mlynarModeRatio`. -/
theorem mlynarModeRatio_def (n k : ℕ) :
    mlynarModeRatio n k =
      ((n : ℝ) * (k : ℝ) - ((k : ℝ) - 1) * (k : ℝ)) / ((n : ℝ) * (k : ℝ) - (n : ℝ)) := by
  rfl

/-- Factored form `φ_{k,n} = (k * (n - k + 1)) / (n * (k - 1))`. -/
theorem mlynarModeRatio_eq (n k : ℕ) :
    mlynarModeRatio n k =
      ((k : ℝ) * ((n : ℝ) - (k : ℝ) + 1)) / ((n : ℝ) * ((k : ℝ) - 1)) := by
  rw [mlynarModeRatio_def]
  congr 1 <;> ring

/-- Multiplicative ratio identity `p_{k,n} = p_{k-1,n} * φ_{k,n}` for `2 ≤ k ≤ n`. -/
theorem mlynarPMFReal_eq_mul_mlynarModeRatio {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    mlynarPMFReal n k = mlynarPMFReal n (k - 1) * mlynarModeRatio n k := by
  rw [mlynarPMFReal_rec_prev hk2 hkn, mlynarModeRatio_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hden_ne : (n : ℝ) * (k : ℝ) - (n : ℝ) ≠ 0 := by
    have hfac : (n : ℝ) * (k : ℝ) - (n : ℝ) = (n : ℝ) * ((k : ℝ) - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hn_pos.ne' hk1_pos.ne'
  field_simp

/-- The consecutive ratio `mlynarModeRatio n k` is strictly positive for `2 ≤ k ≤ n`. -/
theorem mlynarModeRatio_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    0 < mlynarModeRatio n k := by
  rw [mlynarModeRatio_eq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  positivity

/-- For fixed `n ≥ 2`, `k ↦ mlynarModeRatio n k` is strictly decreasing on `{2, ..., n}`. -/
theorem mlynarModeRatio_strictAntiOn {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (mlynarModeRatio n) (Set.Icc 2 n) := by
  intro a ha b hb hab
  rw [Set.mem_Icc] at ha hb
  rw [mlynarModeRatio_eq, mlynarModeRatio_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    linarith
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
    linarith
  have hab_real : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  rw [div_lt_div_iff₀ (mul_pos hn_pos hb1_pos) (mul_pos hn_pos ha1_pos)]
  have hdiff :
      (a : ℝ) * ((n : ℝ) - (a : ℝ) + 1) * ((n : ℝ) * ((b : ℝ) - 1)) -
        (b : ℝ) * ((n : ℝ) - (b : ℝ) + 1) * ((n : ℝ) * ((a : ℝ) - 1)) =
      (n : ℝ) * ((b : ℝ) - (a : ℝ)) * ((n : ℝ) + ((a : ℝ) - 1) * ((b : ℝ) - 1)) := by
    ring
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab_real
  have hprod : 0 < ((a : ℝ) - 1) * ((b : ℝ) - 1) := mul_pos ha1_pos hb1_pos
  have hpos :
      0 < (n : ℝ) * ((b : ℝ) - (a : ℝ)) * ((n : ℝ) + ((a : ℝ) - 1) * ((b : ℝ) - 1)) := by
    positivity
  linarith

/-- For `2 ≤ k ≤ n`, `1 ≤ mlynarModeRatio n k` holds if and only if `k ^ 2 - k ≤ n`. -/
theorem one_le_mlynarModeRatio_iff {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    1 ≤ mlynarModeRatio n k ↔ k ^ 2 - k ≤ n := by
  rw [mlynarModeRatio_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  rw [one_le_div (mul_pos hn_pos hk1_pos)]
  have hcast_sub : (((k ^ 2 - k : ℕ) : ℝ)) = (k : ℝ) ^ 2 - (k : ℝ) := by
    rw [Nat.cast_sub (by nlinarith), Nat.cast_pow]
  rw [← Nat.cast_le (α := ℝ), hcast_sub]
  constructor <;> intro h <;> linarith

/-- For `2 ≤ k ≤ n`, `mlynarModeRatio n k = 1` if and only if `n = (k - 1) * k`. -/
theorem mlynarModeRatio_eq_one_iff {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    mlynarModeRatio n k = 1 ↔ n = (k - 1) * k := by
  rw [mlynarModeRatio_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  rw [div_eq_one_iff_eq (mul_pos hn_pos hk1_pos).ne']
  have hcast : ((((k - 1) * k : ℕ) : ℝ)) = ((k : ℝ) - 1) * (k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Nat.cast_inj (R := ℝ), hcast]
  constructor <;> intro h <;> linarith

/-! ### Part 3: Mode formula and unimodality of the Mlynar distribution -/

/-- Closed-form mode `m = ⌊1 / 2 + √(1 / 4 + n)⌋₊` of the Mlynar distribution with parameter `n`. -/
def mlynarMode (n : ℕ) : ℕ :=
  ⌊(1 / 2 : ℝ) + √(1 / 4 + (n : ℝ))⌋₊

/-- Unfolding identity for `mlynarMode`. -/
theorem mlynarMode_def (n : ℕ) :
    mlynarMode n = ⌊(1 / 2 : ℝ) + √(1 / 4 + (n : ℝ))⌋₊ := by
  rfl

/-- Characterization `k ≤ mlynarMode n ↔ k ^ 2 - k ≤ n` for all `n, k : ℕ`. -/
theorem le_mlynarMode_iff (n k : ℕ) : k ≤ mlynarMode n ↔ k ^ 2 - k ≤ n := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) + √(1 / 4 + (n : ℝ)) := by
    have := Real.sqrt_nonneg (1 / 4 + (n : ℝ))
    linarith
  rw [mlynarMode_def, Nat.le_floor_iff hnonneg]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), Nat.sub_self, zero_le, iff_true]
    exact hnonneg
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
      linarith
    have hrad_nonneg : 0 ≤ 1 / 4 + (n : ℝ) := by positivity
    have hcast_sub : ((((k + 1) ^ 2 - (k + 1) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_pow]
    rw [← Nat.cast_le (α := ℝ), hcast_sub]
    constructor
    · intro hle
      have hsub : ((k + 1 : ℕ) : ℝ) - 1 / 2 ≤ √(1 / 4 + (n : ℝ)) := by linarith
      have hsq : (((k + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 ≤ (√(1 / 4 + (n : ℝ))) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hk_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsub)
      rw [Real.sq_sqrt hrad_nonneg] at hsq
      linarith
    · intro hle
      have hsq : (((k + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4 + (n : ℝ) := by linarith
      have hsub : ((k + 1 : ℕ) : ℝ) - 1 / 2 ≤ √(1 / 4 + (n : ℝ)) := by
        rw [← Real.sqrt_sq hk_pos.le]
        exact Real.sqrt_le_sqrt hsq
      linarith

/-- At `n = 0`, `mlynarMode 0 = 1`. -/
@[simp]
theorem mlynarMode_zero : mlynarMode 0 = 1 := by
  have h1 : 1 ≤ mlynarMode 0 := (le_mlynarMode_iff 0 1).mpr (by decide)
  have h2 : ¬ (2 ≤ mlynarMode 0) := by
    rw [le_mlynarMode_iff]
    decide
  omega

/-- At `n = 1`, `mlynarMode 1 = 1`. -/
@[simp]
theorem mlynarMode_one : mlynarMode 1 = 1 := by
  have h1 : 1 ≤ mlynarMode 1 := (le_mlynarMode_iff 1 1).mpr (by decide)
  have h2 : ¬ (2 ≤ mlynarMode 1) := by
    rw [le_mlynarMode_iff]
    decide
  omega

/-- For every `n : ℕ`, `1 ≤ mlynarMode n`. -/
theorem one_le_mlynarMode (n : ℕ) : 1 ≤ mlynarMode n :=
  (le_mlynarMode_iff n 1).mpr (by simp)

/-- For `n ≥ 1`, `mlynarMode n ≤ n`. -/
theorem mlynarMode_le {n : ℕ} (hn : 1 ≤ n) : mlynarMode n ≤ n := by
  have hquad : (mlynarMode n) ^ 2 - mlynarMode n ≤ n := (le_mlynarMode_iff n _).mp le_rfl
  by_cases hm : mlynarMode n ≤ 1
  · omega
  · have hmul : 2 * mlynarMode n ≤ (mlynarMode n) ^ 2 := by nlinarith
    omega

/-- For `n ≥ 2`, `mlynarMode n` is the largest integer `k ∈ {2, ..., n}` with
`1 ≤ mlynarModeRatio n k`. -/
theorem isGreatest_mlynarMode {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {k ∈ Set.Icc 2 n | 1 ≤ mlynarModeRatio n k} (mlynarMode n) := by
  have hm2 : 2 ≤ mlynarMode n := (le_mlynarMode_iff n 2).mpr (by omega)
  have hmn : mlynarMode n ≤ n := mlynarMode_le (by omega)
  have hquad : (mlynarMode n) ^ 2 - mlynarMode n ≤ n := (le_mlynarMode_iff n _).mp le_rfl
  have hratio : 1 ≤ mlynarModeRatio n (mlynarMode n) :=
    (one_le_mlynarModeRatio_iff hm2 hmn).mpr hquad
  refine ⟨⟨⟨hm2, hmn⟩, hratio⟩, ?_⟩
  rintro k ⟨⟨hk2, hkn⟩, hk_ratio⟩
  exact (le_mlynarMode_iff n k).mpr ((one_le_mlynarModeRatio_iff hk2 hkn).mp hk_ratio)

/-- When `n = (m - 1) * m` with `m ≥ 1`, `mlynarMode n = m`. -/
theorem mlynarMode_of_eq_pred_mul {n m : ℕ} (hm : 1 ≤ m) (hn : n = (m - 1) * m) :
    mlynarMode n = m := by
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hsub1 : m ^ 2 - m = n := by
    zify [hm, hm2]
    rw [hn, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    ring
  have hle : m ≤ mlynarMode n := (le_mlynarMode_iff n m).mpr (le_of_eq hsub1)
  have hm1_sq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  have hlt_quad : n < (m + 1) ^ 2 - (m + 1) := by
    zify [hm, hm2, hm1_sq]
    rw [hn, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    have hm_pos : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  have hnot_le : ¬ (m + 1 ≤ mlynarMode n) := by
    rw [le_mlynarMode_iff]
    omega
  omega

/-- The Mlynar probability mass function is nondecreasing up to `mlynarMode n`. -/
theorem mlynarPMFReal_mono_le_mode {n k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ mlynarMode n) :
    mlynarPMFReal n (k - 1) ≤ mlynarPMFReal n k := by
  have hquad : k ^ 2 - k ≤ n := (le_mlynarMode_iff n k).mp hkm
  have hmul : 2 * k ≤ k ^ 2 := by nlinarith
  have hkn : k ≤ n := by omega
  rw [mlynarPMFReal_eq_mul_mlynarModeRatio hk2 hkn]
  have hratio : 1 ≤ mlynarModeRatio n k := (one_le_mlynarModeRatio_iff hk2 hkn).mpr hquad
  have hnonneg : 0 ≤ mlynarPMFReal n (k - 1) := mlynarPMFReal_nonneg n (k - 1)
  nlinarith

/-- Strictly below `mlynarMode n`, the Mlynar probability mass function is strictly increasing. -/
theorem mlynarPMFReal_strictMono_lt_mode {n k : ℕ} (hk2 : 2 ≤ k) (hkm : k < mlynarMode n) :
    mlynarPMFReal n (k - 1) < mlynarPMFReal n k := by
  have hquad_next : (k + 1) ^ 2 - (k + 1) ≤ n := (le_mlynarMode_iff n (k + 1)).mp hkm
  have h1 : k ≤ k ^ 2 := by nlinarith
  have h2 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
  have h3 : k ^ 2 + 2 ≤ (k + 1) ^ 2 := by nlinarith
  have hquad : k ^ 2 - k ≤ n := by omega
  have hkn : k ≤ n := by
    have : 2 * k ≤ k ^ 2 := by nlinarith
    omega
  have hmul_eq : (k - 1) * k = k ^ 2 - k := by
    zify [show 1 ≤ k by omega, h1]
    ring
  have hne : n ≠ (k - 1) * k := by omega
  have hge1 : 1 ≤ mlynarModeRatio n k := (one_le_mlynarModeRatio_iff hk2 hkn).mpr hquad
  have hne1 : mlynarModeRatio n k ≠ 1 :=
    mt (mlynarModeRatio_eq_one_iff hk2 hkn).mp hne
  have hgt1 : 1 < mlynarModeRatio n k := lt_of_le_of_ne hge1 hne1.symm
  have hpos : 0 < mlynarPMFReal n (k - 1) := mlynarPMFReal_pos (by omega) (by omega)
  rw [mlynarPMFReal_eq_mul_mlynarModeRatio hk2 hkn]
  nlinarith

/-- Above `mlynarMode n`, the Mlynar probability mass function is strictly decreasing on
`{1, ..., n}`. -/
theorem mlynarPMFReal_strictAnti_of_mode_lt {n k : ℕ} (hmk : mlynarMode n < k) (hkn : k ≤ n) :
    mlynarPMFReal n k < mlynarPMFReal n (k - 1) := by
  have hm1 : 1 ≤ mlynarMode n := one_le_mlynarMode n
  have hk2 : 2 ≤ k := by omega
  have hnquad : ¬ (k ^ 2 - k ≤ n) := by
    rw [← le_mlynarMode_iff]
    omega
  have hnratio : ¬ (1 ≤ mlynarModeRatio n k) :=
    mt (one_le_mlynarModeRatio_iff hk2 hkn).mp hnquad
  have hratio_lt : mlynarModeRatio n k < 1 := lt_of_not_ge hnratio
  have hpos : 0 < mlynarPMFReal n (k - 1) := mlynarPMFReal_pos (by omega) (by omega)
  rw [mlynarPMFReal_eq_mul_mlynarModeRatio hk2 hkn]
  nlinarith

private lemma mlynarPMFReal_le_of_le_mode {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ mlynarMode n) :
    mlynarPMFReal n a ≤ mlynarPMFReal n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    exact (ih (by omega)).trans (mlynarPMFReal_mono_le_mode (by omega) hb)

private lemma mlynarPMFReal_lt_of_mode_lt {n a b : ℕ} (ha : mlynarMode n ≤ a) (hab : a < b)
    (hb : b ≤ n) :
    mlynarPMFReal n b < mlynarPMFReal n a := by
  have hstep : mlynarMode n + 1 ≤ b := by omega
  induction b, hstep using Nat.le_induction with
  | base =>
    have ha_eq : a = mlynarMode n := by omega
    subst ha_eq
    simpa using mlynarPMFReal_strictAnti_of_mode_lt (Nat.lt_succ_self (mlynarMode n)) hb
  | succ m hm ih =>
    rcases eq_or_lt_of_le (show a ≤ m by omega) with rfl | ham
    · simpa using mlynarPMFReal_strictAnti_of_mode_lt (by omega) hb
    · exact (mlynarPMFReal_strictAnti_of_mode_lt (by omega) hb).trans (ih ham (by omega))

/-- Global maximality of `mlynarMode n`: `mlynarPMFReal n k ≤ mlynarPMFReal n (mlynarMode n)` for
all `n, k : ℕ`. -/
theorem mlynarPMFReal_le_mode (n k : ℕ) :
    mlynarPMFReal n k ≤ mlynarPMFReal n (mlynarMode n) := by
  by_cases hn : 1 ≤ n
  · by_cases hk1 : k < 1
    · rw [mlynarPMFReal_of_lt_one hk1]
      exact mlynarPMFReal_nonneg n (mlynarMode n)
    by_cases hkn : n < k
    · rw [mlynarPMFReal_of_gt hkn]
      exact mlynarPMFReal_nonneg n (mlynarMode n)
    rcases le_or_gt k (mlynarMode n) with hle | hgt
    · exact mlynarPMFReal_le_of_le_mode (by omega) hle le_rfl
    · exact (mlynarPMFReal_lt_of_mode_lt le_rfl hgt (by omega)).le
  · obtain rfl : n = 0 := by omega
    simp

/-- When `n = (m - 1) * m` with `m ≥ 2`, the consecutive values `m - 1` and `m` have equal
probability mass. -/
theorem mlynarPMFReal_pred_eq_of_eq_pred_mul {n m : ℕ} (hm : 2 ≤ m) (hn : n = (m - 1) * m) :
    mlynarPMFReal n (m - 1) = mlynarPMFReal n m := by
  have hmn : m ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left m (by omega)
  have hratio : mlynarModeRatio n m = 1 := (mlynarModeRatio_eq_one_iff hm hmn).mpr hn
  rw [mlynarPMFReal_eq_mul_mlynarModeRatio hm hmn, hratio, mul_one]

/-- Exact characterization of all maximizers of `mlynarPMFReal n` for `n ≥ 1`: the maximum is
attained uniquely at `m = mlynarMode n`, except when `n = (m - 1) * m`, in which case both `m - 1`
and `m` attain the maximum. -/
theorem mlynarPMFReal_eq_mode_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    mlynarPMFReal n k = mlynarPMFReal n (mlynarMode n) ↔
      k = mlynarMode n ∨ (n = (mlynarMode n - 1) * mlynarMode n ∧ k = mlynarMode n - 1) := by
  set m := mlynarMode n
  have hm1 : 1 ≤ m := one_le_mlynarMode n
  have hmn : m ≤ n := mlynarMode_le hn
  have hm_pos : 0 < mlynarPMFReal n m := mlynarPMFReal_pos hm1 hmn
  constructor
  · intro heq
    have hk_pos : 0 < mlynarPMFReal n k := heq ▸ hm_pos
    have hk1 : 1 ≤ k := by
      by_contra hlt
      rw [mlynarPMFReal_of_lt_one (by omega)] at hk_pos
      exact lt_irrefl 0 hk_pos
    have hkn : k ≤ n := by
      by_contra hgt
      rw [mlynarPMFReal_of_gt (by omega)] at hk_pos
      exact lt_irrefl 0 hk_pos
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · by_cases hlt' : k < m - 1
      · have h1 : mlynarPMFReal n k < mlynarPMFReal n (k + 1) := by
          simpa using
            mlynarPMFReal_strictMono_lt_mode (n := n) (k := k + 1) (by omega) (by omega)
        have h2 : mlynarPMFReal n (k + 1) ≤ mlynarPMFReal n m :=
          mlynarPMFReal_le_of_le_mode (by omega) (by omega) le_rfl
        linarith
      · have hk_eq : k = m - 1 := by omega
        have hm2 : 2 ≤ m := by omega
        have hrec : mlynarPMFReal n m = mlynarPMFReal n (m - 1) * mlynarModeRatio n m :=
          mlynarPMFReal_eq_mul_mlynarModeRatio hm2 hmn
        rw [← hk_eq, heq] at hrec
        have hratio_one : mlynarModeRatio n m = 1 := by
          have : mlynarPMFReal n m * (mlynarModeRatio n m - 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · linarith
          · linarith
        exact Or.inr ⟨(mlynarModeRatio_eq_one_iff hm2 hmn).mp hratio_one, hk_eq⟩
    · exact Or.inl rfl
    · have hlt : mlynarPMFReal n k < mlynarPMFReal n m :=
        mlynarPMFReal_lt_of_mode_lt le_rfl hgt hkn
      linarith
  · rintro (rfl | ⟨hn_eq, rfl⟩)
    · rfl
    · have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        rw [hm_eq] at hn_eq
        omega
      have hratio_one : mlynarModeRatio n m = 1 :=
        (mlynarModeRatio_eq_one_iff hm2 hmn).mpr hn_eq
      rw [mlynarPMFReal_eq_mul_mlynarModeRatio hm2 hmn, hratio_one, mul_one]

/-- When `n ≥ 1` is not of the form `(m - 1) * m`, `mlynarMode n` is the unique maximizer of
`mlynarPMFReal n`. -/
theorem mlynarPMFReal_eq_mode_iff_of_ne {n : ℕ} (hn : 1 ≤ n)
    (hne : ∀ m : ℕ, n ≠ (m - 1) * m) (k : ℕ) :
    mlynarPMFReal n k = mlynarPMFReal n (mlynarMode n) ↔ k = mlynarMode n := by
  rw [mlynarPMFReal_eq_mode_iff hn k]
  have hne_mode : n ≠ (mlynarMode n - 1) * mlynarMode n := hne (mlynarMode n)
  tauto

/-! ### Part 4: Concrete Section 2 examples (`n = 6` and `n = 25`) -/

/-- For the classical 6-sided die (`n = 6 = 2 * 3`), `mlynarMode 6 = 3`. -/
theorem mlynarMode_six : mlynarMode 6 = 3 := by
  have h1 : 3 ≤ mlynarMode 6 := (le_mlynarMode_iff 6 3).mpr (by decide)
  have h2 : ¬ (4 ≤ mlynarMode 6) := by
    rw [le_mlynarMode_iff]
    decide
  omega

/-- For `n = 6 = 2 * 3`, the consecutive ratio at `k = 3` equals `1`. -/
theorem mlynarModeRatio_six_three : mlynarModeRatio 6 3 = 1 :=
  (mlynarModeRatio_eq_one_iff (by decide) (by decide)).mpr (by decide)

/-- For `n = 6`, the Mlynar distribution has a double mode at `k = 2` and `k = 3`, both with
probability `5 / 18`. -/
theorem mlynarPMFReal_six_double_mode :
    mlynarPMFReal 6 2 = 5 / 18 ∧ mlynarPMFReal 6 3 = 5 / 18 := by
  constructor <;>
  · rw [mlynarPMFReal_def]
    norm_num [Nat.factorial]

/-- For `n = 25`, `mlynarMode 25 = 5`. -/
theorem mlynarMode_twentyFive : mlynarMode 25 = 5 := by
  have h1 : 5 ≤ mlynarMode 25 := (le_mlynarMode_iff 25 5).mpr (by decide)
  have h2 : ¬ (6 ≤ mlynarMode 25) := by
    rw [le_mlynarMode_iff]
    decide
  omega

/-- For `n = 25`, `k = 5` is the unique maximizer of `mlynarPMFReal 25`. -/
theorem mlynarPMFReal_twentyFive_eq_mode_iff (k : ℕ) :
    mlynarPMFReal 25 k = mlynarPMFReal 25 5 ↔ k = 5 := by
  rw [← mlynarMode_twentyFive, mlynarPMFReal_eq_mode_iff (by omega), mlynarMode_twentyFive]
  omega

end Papers.arxiv_2102_03030

end
