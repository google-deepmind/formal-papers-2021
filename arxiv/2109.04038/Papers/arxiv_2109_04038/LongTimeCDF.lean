module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl A. Wesolowski, Jane Alcorn, Geoffrey
   T. Tucker, "A series acceleration algorithm for the gamma-Pareto (type I) convolution and
   related functions of interest for pharmacokinetics", arXiv:2109.04038,
   https://arxiv.org/abs/2109.04038, DOI: https://doi.org/10.1007/s10928-021-09779-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2109_04038.LongTime

import Mathlib.Analysis.PSeries
import Papers.arxiv_2109_04038.ShortTime

/-!
# Long-Time Accelerated Cumulative Distribution Function for the GPC

Long-time accelerated series representation for the cumulative distribution function
`gammaParetoCDF` (`GPC_F`) from Carl A. Wesolowski, Jane Alcorn, and Geoffrey T. Tucker, *A series
acceleration algorithm for the gamma-Pareto (type I) convolution and related functions of interest
for pharmacokinetics* (`arXiv:2109.04038v2`), proved in Lean with standard Lean axioms.

## Main declarations

* `gpcCDFLongTerm`, `gpcCDFLongTerm_def`, `gpcCDFLongTermReg`, `gpcCDFLongTermReg_def`,
  `gpcCDFLongTermReg_eq_gpcCDFLongTerm`: unregularized (`Real.kummerM`) and regularized
  (`Real.regularizedKummerM`) `k`-th long-time series summands for `gammaParetoCDF` and their
  agreement away from `a ∈ ℕ_{≥ 1}`.
* `summable_norm_gpcCDFLongTermReg`, `continuousOn_tsum_gpcCDFLongTermReg`: absolute summability
  and continuity on `[β, ∞)` of the regularized long-time CDF series.
* `gammaParetoCDF_eq_longSeries_regularized`, `gammaParetoCDF_eq_longSeries`: global long-time
  accelerated series identities across all `t : ℝ` in regularized and unregularized forms.
* `gammaParetoCDF_one_ne_unregularized_longSeries`: disproof at unit shape `a = 1` showing that
  vanishing rising factorials `(-1)_k = 0` (`k ≥ 2`) annihilate the unregularized tail and fail to
  reproduce `gammaParetoCDF 1 b α β t`.

## Source correspondence

* `arXiv:2109.04038v2` (`New_GPC_algorithm_accepted_pdflatex.tex`):
  * Subsection `Other long-t functions; the integrals and derivative` (``):
    `gpcCDFLongTerm`, `gpcCDFLongTermReg`, `gpcCDFLongTermReg_eq_gpcCDFLongTerm`,
    `summable_norm_gpcCDFLongTermReg`, `continuousOn_tsum_gpcCDFLongTermReg`,
    `gammaParetoCDF_eq_longSeries_regularized`, `gammaParetoCDF_eq_longSeries`,
    `gammaParetoCDF_one_ne_unregularized_longSeries`.

## Formalization Notes

* **Positive-integer shape parameters `a ∈ ℕ_{≥ 1}` in ``**: writing the `k`-th
  long-time CDF summand with unregularized rising factorials and Kummer factors
  `(-a)_k * ₁F₁(a, a - k + 1; -b * t)` encounters nonpositive integer lower-parameter poles
  `a - k + 1 ≤ 0` of `₁F₁` and vanishing Pochhammer factors `(-a)_k = 0` for `k ≥ a + 1`. At
  `a = 1`, `(-1)_k = 0` for every `k ≥ 2`, annihilating the entire `k ≥ 2` tail
  (`gammaParetoCDF_one_ne_unregularized_longSeries`). Formulating the summands via
  `Real.regularizedKummerM` holds unconditionally across all `0 < a` and agrees with the literal
  `Real.kummerM` series whenever `∀ m : ℕ, a ≠ m + 1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### Private Pochhammer, Gamma, and Incomplete-Gamma Power-Series Helpers -/

private lemma ne_intCast_of_pos_of_ne_natCast_cdf {α : ℝ} (hα : 0 < α)
    (hα_nat : ∀ m : ℕ, α ≠ m) (k : ℤ) : α ≠ k := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    exact hα_nat k
  · intro h
    have hk_neg : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
    linarith

private lemma exists_pos_le_abs_nat_sub_cdf {α : ℝ} (hα_int : ∀ m : ℕ, α ≠ m) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ |(k : ℝ) - α| := by
  let M : ℕ := ⌈|α|⌉₊ + 1
  have hM_nonempty : (range M).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  let δ : ℝ := (range M).inf' hM_nonempty fun k ↦ min 1 |(k : ℝ) - α|
  have hδ_pos : 0 < δ := by
    rw [lt_inf'_iff]
    intro k _
    exact lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr (hα_int k).symm))
  have hδ_le_one : δ ≤ 1 :=
    (inf'_le _ (mem_range.mpr (Nat.succ_pos _))).trans (min_le_left _ _)
  refine ⟨δ, hδ_pos, fun k ↦ ?_⟩
  rcases lt_or_ge k M with hk | hk
  · exact (inf'_le _ (mem_range.mpr hk)).trans (min_le_right _ _)
  · have hkR : (⌈|α|⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hα_le : α ≤ |α| := le_abs_self α
    have hceil : |α| ≤ (⌈|α|⌉₊ : ℝ) := Nat.le_ceil |α|
    have hsub : 1 ≤ (k : ℝ) - α := by linarith
    exact hδ_le_one.trans (hsub.trans (le_abs_self _))

private lemma sub_nat_add_one_ne_zero_cdf {a : ℝ} (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ))
    (k n : ℕ) : (a - (k : ℝ) + 1) + n ≠ 0 := by
  intro h
  have hlt : (n + 1 : ℝ) < (k : ℝ) := by linarith
  have hnat : n + 1 < k := by exact_mod_cast hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnat
  apply ha_int m
  push_cast at h
  linarith

private lemma neg_one_pow_mul_gamma_add_one_eq_cdf {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (k : ℕ) :
    (-1 : ℝ) ^ k * Real.Gamma (a + 1) =
      (ascPochhammer ℝ k).eval (-a) * Real.Gamma (a - k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : a - ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
      simpa using sub_nat_add_one_ne_zero_cdf ha ha_int (k + 1) 0
    have hstep : a - (k : ℝ) + 1 = (a - ((k + 1 : ℕ) : ℝ) + 1) + 1 := by
      push_cast
      ring
    rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ih, hstep,
      Real.Gamma_add_one h0, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_eval_neg_sub_succ_cdf (a : ℝ) (n k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (1 - (a + 1) - n) =
      -(a + n) * (ascPochhammer ℝ k).eval (1 - a - n) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X]
  have hcomp : ((ascPochhammer ℝ k).comp (X + 1)).eval (1 - (a + 1) - n) =
      (ascPochhammer ℝ k).eval (1 - a - n) := by
    rw [eval_comp, eval_add, eval_X, eval_one]
    congr 1
    ring
  rw [hcomp]
  ring

private lemma gamma_add_nat_eq_mul_cdf {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0), ih,
      ascPochhammer_succ_eval]
    ring

private lemma regularizedUpperGamma_compl_eq_rpow_mul_tsum_cdf {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    1 - Real.regularizedUpperGamma a (b * t) =
      b ^ a * t ^ a / Real.Gamma a *
        ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) := by
  have hbt : 0 < b * t := mul_pos hb ht
  have hreg : 1 - Real.regularizedUpperGamma a (b * t) =
      TauCeti.lowerIncompleteGamma a (b * t) / Real.Gamma a := by
    rw [Real.regularizedUpperGamma_eq_one_sub ha (b * t), TauCeti.regularizedGamma_eq_div]
    ring
  rw [hreg, TauCeti.lowerIncompleteGamma_eq_integral hbt.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-x)) hbt.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hint_unit :
      (∫ x in (0 : ℝ)..(b * t), x ^ (a - 1) * Real.exp (-x)) =
        (b * t) ^ a *
          ∫ w in (0 : ℝ)..(1 : ℝ), Real.exp (-(b * t) * w) * w ^ (a - 1) := by
    have hmul :
        (b * t) * ∫ w in (0 : ℝ)..(1 : ℝ), ((b * t) * w) ^ (a - 1) * Real.exp (-((b * t) * w)) =
          (b * t) ^ a * ∫ w in (0 : ℝ)..(1 : ℝ), Real.exp (-(b * t) * w) * w ^ (a - 1) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hw
      rw [Real.mul_rpow hbt.le hw.1, show -((b * t) * w) = -(b * t) * w by ring]
      have hbt_pow : (b * t) * ((b * t) ^ (a - 1) * w ^ (a - 1)) =
          (b * t) ^ a * w ^ (a - 1) := by
        have hp : (b * t) ^ a = (b * t) * (b * t) ^ (a - 1) := by
          conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hbt, Real.rpow_one]
        rw [hp]
        ring
      calc (b * t) * ((b * t) ^ (a - 1) * w ^ (a - 1) * Real.exp (-(b * t) * w))
          = ((b * t) * ((b * t) ^ (a - 1) * w ^ (a - 1))) * Real.exp (-(b * t) * w) := by ring
        _ = (b * t) ^ a * (Real.exp (-(b * t) * w) * w ^ (a - 1)) := by rw [hbt_pow]; ring
    calc (∫ x in (0 : ℝ)..(b * t), x ^ (a - 1) * Real.exp (-x))
        = (b * t) * ((b * t)⁻¹ * ∫ x in (0 : ℝ)..(b * t), x ^ (a - 1) * Real.exp (-x)) := by
          field_simp [hbt.ne']
      _ = (b * t) *
            ∫ w in (0 : ℝ)..(1 : ℝ), ((b * t) * w) ^ (a - 1) * Real.exp (-((b * t) * w)) := by
          rw [hcomp]
      _ = (b * t) ^ a *
            ∫ w in (0 : ℝ)..(1 : ℝ), Real.exp (-(b * t) * w) * w ^ (a - 1) := hmul
  let F : ℕ → ℝ → ℝ := fun n w ↦ (-(b * t) * w) ^ n / (n ! : ℝ) * w ^ (a - 1)
  let bound : ℕ → ℝ → ℝ := fun n w ↦ ((b * t) ^ n / (n ! : ℝ)) * w ^ (a - 1)
  have hint_w : ∀ n : ℕ, IntervalIntegrable (fun w : ℝ ↦ w ^ (a + (n : ℝ) - 1)) volume 0 1 := by
    intro n
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ w in (0 : ℝ)..(1 : ℝ), F n w)
      (∫ w in (0 : ℝ)..(1 : ℝ), Real.exp (-(b * t) * w) * w ^ (a - 1)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (by fun_prop : Measurable (F n)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun w hw ↦ ?_
      rw [uIoc_of_le zero_le_one] at hw
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
        abs_of_nonneg (Real.rpow_nonneg hw.1.le _)]
      have habs_w : |-(b * t) * w| ≤ b * t := by
        rw [abs_mul, abs_neg, abs_of_pos hbt, abs_of_pos hw.1]
        exact mul_le_of_le_one_right hbt.le hw.2
      dsimp only [bound]
      gcongr
      exact Real.rpow_nonneg hw.1.le _
    · refine Eventually.of_forall fun w _ ↦ ?_
      exact (Real.summable_pow_div_factorial (b * t)).mul_right _
    · have htsum_eq : (fun w : ℝ ↦ ∑' n : ℕ, bound n w) =
          fun w ↦ (∑' n : ℕ, (b * t) ^ n / (n ! : ℝ)) * w ^ (a - 1) := by
        funext w
        exact tsum_mul_right
      rw [htsum_eq]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    · refine Eventually.of_forall fun w _ ↦ ?_
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (-(b * t) * w)).mul_right _
  have hterm_eq : ∀ n : ℕ,
      (∫ w in (0 : ℝ)..(1 : ℝ), F n w) = (-b * t) ^ n / ((a + n) * (n ! : ℝ)) := by
    intro n
    have han_ne : a + (n : ℝ) ≠ 0 := by positivity
    have hcongr : EqOn (F n) (fun w : ℝ ↦ ((-b * t) ^ n / (n ! : ℝ)) * w ^ (a + (n : ℝ) - 1))
        (uIoc 0 1) := by
      intro w hw
      rw [uIoc_of_le zero_le_one] at hw
      dsimp only [F]
      rw [mul_pow, ← Real.rpow_natCast w n, show -(b * t) = -b * t by ring]
      have hw_pow : w ^ (n : ℝ) * w ^ (a - 1) = w ^ (a + (n : ℝ) - 1) := by
        rw [← Real.rpow_add hw.1]
        congr 1
        ring
      calc (-b * t) ^ n * w ^ (n : ℝ) / (n ! : ℝ) * w ^ (a - 1)
          = (-b * t) ^ n / (n ! : ℝ) * (w ^ (n : ℝ) * w ^ (a - 1)) := by ring
        _ = (-b * t) ^ n / (n ! : ℝ) * w ^ (a + (n : ℝ) - 1) := by rw [hw_pow]
    have hint_eq : (∫ w in (0 : ℝ)..(1 : ℝ), F n w) =
        ∫ w in (0 : ℝ)..(1 : ℝ), ((-b * t) ^ n / (n ! : ℝ)) * w ^ (a + (n : ℝ) - 1) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun w hw ↦ hcongr hw)
    rw [hint_eq, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n])),
      show a + (n : ℝ) - 1 + 1 = a + n by ring, Real.one_rpow, Real.zero_rpow han_ne, sub_zero]
    field_simp [han_ne, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [hint_unit, ← hsum_int.tsum_eq, Real.mul_rpow hb.le ht.le]
  have htsum : (∑' n : ℕ, ∫ w in (0 : ℝ)..(1 : ℝ), F n w) =
      ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) :=
    tsum_congr hterm_eq
  rw [htsum]
  ring

private lemma regularizedKummerM_one_neg_nat_pos_cdf (k : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < (-1 : ℝ) ^ k * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-u) := by
  have hfin := Real.neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg zero_lt_one k u
  rw [Real.Gamma_one, mul_one] at hfin
  have hsum_pos : 0 < Real.exp (-u) *
      ∑ j ∈ range (k + 1), u ^ j / (j ! : ℝ) *
        ((ascPochhammer ℝ (k - j)).eval (1 - (1 : ℝ)) / ((k - j)! : ℝ)) := by
    refine mul_pos (Real.exp_pos (-u)) ?_
    refine sum_pos' (fun j _ ↦ ?_) ⟨k, mem_range.mpr (Nat.lt_succ_self k), ?_⟩
    · have hp_nn : 0 ≤ (ascPochhammer ℝ (k - j)).eval (1 - (1 : ℝ)) := by
        rw [sub_self]
        rcases eq_or_ne (k - j) 0 with hkj | hkj
        · simp [hkj]
        · rw [ascPochhammer_ne_zero_eval_zero ℝ hkj]
      positivity
    · simp only [Nat.sub_self, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one]
      positivity
  rw [← hfin] at hsum_pos
  have hfac_pos : 0 < (k ! : ℝ) := by positivity
  have hmul := mul_pos hsum_pos hfac_pos
  have heq : ((-1 : ℝ) ^ k / (k ! : ℝ) * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-u)) *
      (k ! : ℝ) = (-1 : ℝ) ^ k * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-u) := by
    field_simp [hfac_pos.ne']
  rwa [heq] at hmul

/-! ### Long-Time Accelerated Cumulative Distribution `gammaParetoCDF` (``) -/

/-- The `k`-th unregularized long-time series summand of the GPC cumulative distribution
`gammaParetoCDF` (``). -/
def gpcCDFLongTerm (a b α β t : ℝ) (k : ℕ) : ℝ :=
  -α * b ^ a / Real.Gamma (1 + a) * t ^ a *
    ((β / t) ^ k *
      ((ascPochhammer ℝ k).eval (-a) / ((k ! : ℝ) * ((k : ℝ) - α)) *
        Real.kummerM a (a - k + 1) (-b * t)))

/-- Defining formula for `gpcCDFLongTerm`. -/
theorem gpcCDFLongTerm_def (a b α β t : ℝ) (k : ℕ) :
    gpcCDFLongTerm a b α β t k =
      -α * b ^ a / Real.Gamma (1 + a) * t ^ a *
        ((β / t) ^ k *
          ((ascPochhammer ℝ k).eval (-a) / ((k ! : ℝ) * ((k : ℝ) - α)) *
            Real.kummerM a (a - k + 1) (-b * t))) := by
  rfl

/-- Regularized `k`-th long-time series summand of `gammaParetoCDF`, eliminating the removable
poles at positive integer shape parameters `a ∈ ℕ_{≥ 1}`. -/
def gpcCDFLongTermReg (a b α β t : ℝ) (k : ℕ) : ℝ :=
  -α * b ^ a * t ^ a *
    ((β / t) ^ k *
      ((-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
        Real.regularizedKummerM a (a - k + 1) (-b * t)))

/-- Defining formula for `gpcCDFLongTermReg`. -/
theorem gpcCDFLongTermReg_def (a b α β t : ℝ) (k : ℕ) :
    gpcCDFLongTermReg a b α β t k =
      -α * b ^ a * t ^ a *
        ((β / t) ^ k *
          ((-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
            Real.regularizedKummerM a (a - k + 1) (-b * t))) := by
  rfl

/-- Agreement between the regularized and literal `k`-th long-time CDF summands whenever `0 < a`
and `a ∉ ℕ_{≥ 1}`. -/
theorem gpcCDFLongTermReg_eq_gpcCDFLongTerm {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (b α β t : ℝ) (k : ℕ) :
    gpcCDFLongTermReg a b α β t k = gpcCDFLongTerm a b α β t k := by
  have h1a : 1 + a = a + 1 := add_comm 1 a
  have hGa1_ne : Real.Gamma (1 + a) ≠ 0 := by
    rw [h1a]
    exact (Real.Gamma_pos_of_pos (by positivity : 0 < a + 1)).ne'
  have hpoch := neg_one_pow_mul_gamma_add_one_eq_cdf ha ha_int k
  rw [← h1a] at hpoch
  have h1 : (-1 : ℝ) ^ k =
      (ascPochhammer ℝ k).eval (-a) * Real.Gamma (a - k + 1) / Real.Gamma (1 + a) :=
    eq_div_of_mul_eq hGa1_ne hpoch
  have hkum := Real.kummerM_eq_Gamma_mul_regularizedKummerM a
    (sub_nat_add_one_ne_zero_cdf ha ha_int k) (-b * t)
  rw [gpcCDFLongTermReg_def, gpcCDFLongTerm_def, hkum, h1]
  ring

private lemma exists_summable_majorant_gpcCDFLongTermReg_Icc {a b α β B : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (hB : β ≤ B) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ t ∈ Set.Icc β B, ‖gpcCDFLongTermReg a b α β t (k + 1)‖ ≤ u k := by
  have hB_pos : 0 < B := hβ.trans_le hB
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_nat_sub_cdf hα
  obtain ⟨C_K, hCK_pos, hCK⟩ :=
    Real.exists_abs_regularizedKummerM_neg_le_rpow ha (U := b * B) (by positivity)
  let K_t : ℝ := max (β ^ a) (B ^ a)
  have hKt_pos : 0 < K_t := lt_of_lt_of_le (Real.rpow_pos_of_pos hβ a) (le_max_left _ _)
  let d : ℝ := min a (1 / 2)
  have hd_pos : 0 < d := lt_min ha (by norm_num)
  let M_const : ℝ := (|α| * b ^ a / Real.Gamma a) * K_t * C_K / δ
  let M0 : ℝ := |α| * b ^ a * K_t / |(1 : ℝ) - α| * (Real.exp (b * B) / Real.Gamma a)
  let u : ℕ → ℝ := fun k ↦ if k = 0 then M0 else M_const * (((k : ℝ) ^ (1 + d))⁻¹)
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + d))
    refine (hp.mul_left M_const).congr fun k ↦ ?_
    dsimp only [u]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
  refine ⟨u, hu_sum, fun k t ⟨htβ, htB⟩ ↦ ?_⟩
  have ht_pos : 0 < t := hβ.trans_le htβ
  have ht_pow_le : t ^ a ≤ K_t :=
    (Real.rpow_le_rpow ht_pos.le htB ha.le).trans (le_max_right _ _)
  have hratio_le : β / t ≤ 1 := (div_le_one ht_pos).mpr htβ
  rcases eq_or_ne k 0 with rfl | hk
  · dsimp only [u, M0]
    simp only [↓reduceIte]
    rw [Real.norm_eq_abs, gpcCDFLongTermReg_def]
    have hshift0 : a - ((0 + 1 : ℕ) : ℝ) + 1 = a := by push_cast; ring
    have ha_nat : ∀ m : ℕ, a + m ≠ 0 := fun m ↦ by positivity
    rw [hshift0, Real.regularizedKummerM_self ha_nat (-b * t)]
    have hexp_le : Real.exp (-b * t) ≤ Real.exp (b * B) := Real.exp_le_exp.mpr (by nlinarith)
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, one_mul, abs_mul, abs_neg,
      abs_div, abs_one, abs_of_nonneg (rpow_nonneg hb a), abs_of_pos (rpow_pos_of_pos ht_pos a),
      abs_of_nonneg (div_nonneg hβ.le ht_pos.le), abs_of_pos (Real.exp_pos _),
      abs_of_pos hGa_pos]
    calc |α| * b ^ a * t ^ a * (β / t * (1 / |1 - α| * (Real.exp (-b * t) / Real.Gamma a)))
        ≤ |α| * b ^ a * K_t * (1 * (1 / |1 - α| * (Real.exp (b * B) / Real.Gamma a))) := by
          gcongr
      _ = |α| * b ^ a * K_t / |1 - α| * (Real.exp (b * B) / Real.Gamma a) := by ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    dsimp only [u, M_const]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.succ_eq_add_one]
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hbt_mem : b * t ∈ Set.Icc (0 : ℝ) (b * B) :=
      ⟨mul_nonneg hb ht_pos.le, mul_le_mul_of_nonneg_left htB hb⟩
    have hK_bound := hCK (m + 1) hm1 (b * t) hbt_mem
    rw [show -(b * t) = -b * t by ring] at hK_bound
    have hm2_α : δ ≤ |((m + 2 : ℕ) : ℝ) - α| := hδ (m + 2)
    have hshift : a - ((m + 2 : ℕ) : ℝ) + 1 = a - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hfact : (((m + 2)! : ℝ)) = ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [show m + 1 + 1 = m + 2 by ring, Real.norm_eq_abs, gpcCDFLongTermReg_def, hshift, hfact,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
      abs_neg, abs_neg, abs_one,
      one_pow, abs_of_nonneg (rpow_nonneg hb a), abs_of_pos (rpow_pos_of_pos ht_pos a),
      abs_of_nonneg (div_nonneg hβ.le ht_pos.le),
      abs_of_pos (by positivity : 0 < ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ))]
    have hrewrite :
        1 / (((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) * |((m + 2 : ℕ) : ℝ) - α|) *
            |Real.regularizedKummerM a (a - ((m + 1 : ℕ) : ℝ)) (-b * t)| =
          |(-1 : ℝ) ^ (m + 1) * Real.Gamma a / ((m + 1)! : ℝ) *
              Real.regularizedKummerM a (a - ((m + 1 : ℕ) : ℝ)) (-b * t)| /
            (Real.Gamma a * ((m + 2 : ℕ) : ℝ) * |((m + 2 : ℕ) : ℝ) - α|) := by
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hGa_pos, abs_of_pos (by positivity : 0 < ((m + 1)! : ℝ))]
      field_simp [hGa_pos.ne']
    rw [hrewrite]
    have hp_le : ((m + 1 : ℕ) : ℝ) ^ (1 + d) ≤
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ d := by
      have hm12 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      rw [Real.rpow_add hm_pos 1 d, Real.rpow_one]
      gcongr
    calc |α| * b ^ a * t ^ a *
          ((β / t) ^ (m + 2) *
            (|(-1 : ℝ) ^ (m + 1) * Real.Gamma a / ((m + 1)! : ℝ) *
                Real.regularizedKummerM a (a - ((m + 1 : ℕ) : ℝ)) (-b * t)| /
              (Real.Gamma a * ((m + 2 : ℕ) : ℝ) * |((m + 2 : ℕ) : ℝ) - α|)))
        ≤ |α| * b ^ a * K_t *
            (1 ^ (m + 2) * ((C_K / ((m + 1 : ℕ) : ℝ) ^ d) /
              (Real.Gamma a * ((m + 2 : ℕ) : ℝ) * δ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ht_pow_le (by positivity))
            (mul_le_mul (pow_le_pow_left₀ (div_nonneg hβ.le ht_pos.le) hratio_le (m + 2))
              (div_le_div₀ (by positivity) hK_bound (by positivity)
                (mul_le_mul_of_nonneg_left hm2_α (by positivity)))
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ ≤ (|α| * b ^ a / Real.Gamma a) * K_t * C_K / δ *
            (((m + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹ := by
          rw [one_pow, one_mul, inv_eq_one_div]
          have hdiv_le : (C_K / ((m + 1 : ℕ) : ℝ) ^ d) /
              (Real.Gamma a * ((m + 2 : ℕ) : ℝ) * δ) ≤
              C_K / (Real.Gamma a * δ * ((m + 1 : ℕ) : ℝ) ^ (1 + d)) := by
            rw [div_div]
            refine div_le_div_of_nonneg_left hCK_pos.le (by positivity) ?_
            nlinarith [mul_pos hGa_pos hδ_pos]
          calc |α| * b ^ a * K_t *
                ((C_K / ((m + 1 : ℕ) : ℝ) ^ d) / (Real.Gamma a * ((m + 2 : ℕ) : ℝ) * δ))
              ≤ |α| * b ^ a * K_t *
                  (C_K / (Real.Gamma a * δ * ((m + 1 : ℕ) : ℝ) ^ (1 + d))) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = (|α| * b ^ a / Real.Gamma a) * K_t * C_K / δ *
                  (1 / ((m + 1 : ℕ) : ℝ) ^ (1 + d)) := by ring

/-- Absolute summability of the regularized long-time CDF series for `0 < a`, `0 ≤ b`, `α ∉ ℕ`,
and `0 < β ≤ t`. -/
theorem summable_norm_gpcCDFLongTermReg {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) :
    Summable fun k : ℕ ↦ ‖gpcCDFLongTermReg a b α β t (k + 1)‖ := by
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_gpcCDFLongTermReg_Icc ha hb hα_int hβ ht
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hu_le k t ⟨ht, le_rfl⟩) hu_sum

/-- Continuity on `[β, ∞)` of the regularized long-time CDF series sum. -/
theorem continuousOn_tsum_gpcCDFLongTermReg {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) :
    ContinuousOn (fun u : ℝ ↦ ∑' k : ℕ, gpcCDFLongTermReg a b α β u (k + 1)) (Ici β) := by
  intro t₀ ht₀
  let B : ℝ := t₀ + 1
  have ht₀B : t₀ < B := by dsimp only [B]; linarith
  have hβB : β ≤ B := ht₀.trans ht₀B.le
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_gpcCDFLongTermReg_Icc ha hb hα_int hβ hβB
  have hcont_term : ∀ k : ℕ,
      ContinuousOn (fun u : ℝ ↦ gpcCDFLongTermReg a b α β u (k + 1)) (Icc β B) := by
    intro k
    have hu_ne : ∀ u ∈ Icc β B, u ≠ 0 := fun u hu ↦ (hβ.trans_le hu.1).ne'
    have hc1 : ContinuousOn (fun u : ℝ ↦ -α * b ^ a * u ^ a) (Icc β B) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hu_ne u hu))
    have hc2 : ContinuousOn (fun u : ℝ ↦ (β / u) ^ (k + 1)) (Icc β B) :=
      (continuousOn_const.div continuousOn_id hu_ne).pow (k + 1)
    have hc3 : ContinuousOn (fun u : ℝ ↦
        (-1 : ℝ) ^ (k + 1) / (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
          Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ) + 1) (-b * u)) (Icc β B) :=
      continuousOn_const.mul ((Real.continuous_regularizedKummerM a _).comp
        (continuous_const.mul continuous_id)).continuousOn
    exact hc1.mul (hc2.mul hc3)
  have hcont_Icc := continuousOn_tsum hcont_term hu_sum hu_le
  exact (hcont_Icc.continuousWithinAt ⟨ht₀, ht₀B.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici β) (Iio_mem_nhds ht₀B)) fun _ hx ↦ ⟨hx.1, hx.2.le⟩)

private lemma gammaParetoCDF_eq_longSeries_reg_of_gt {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    gammaParetoCDF a b α β t =
      (∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1)) +
        (1 - Real.regularizedUpperGamma a (b * t) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hα_z : ∀ k : ℤ, α ≠ k := ne_intCast_of_pos_of_ne_natCast_cdf hα hα_int
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hrefl : (-Real.pi / Real.sin (Real.pi * α)) / Real.Gamma α = α * Real.Gamma (-α) := by
    rw [neg_pi_div_sin_pi_mul_eq_mul_gamma_mul_gamma hα_z, mul_div_cancel_right₀ _ hGα_ne]
  have hshort := hasSum_gammaParetoCDF_shortSeries ha hb hα hβ ht
  have hasymp := (Real.hasSum_regularizedKummerM a (a - α + 1) (-b * t)).mul_left
    ((-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) * t ^ (a - α))
  have hsub := hshort.sub hasymp
  have hpartial :
      gammaParetoCDF a b α β t +
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t) =
        -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α) *
          ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (-α) (1 + a + n) (β / t) := by
    have hcongr :
        HasSum
          (fun n : ℕ ↦
            -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α) *
              ((-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
                Real.meromorphicIncompleteBeta (-α) (1 + a + n) (β / t)))
          (gammaParetoCDF a b α β t +
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t)) := by
      have hsum_eq :
          gammaParetoCDF a b α β t -
              (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) *
                t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t) =
            gammaParetoCDF a b α β t +
              Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
                t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t) := by ring
      rw [hsum_eq] at hsub
      refine hsub.congr_fun fun n ↦ ?_
      have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
        gamma_add_nat_eq_mul_cdf ha n
      have han_ne : a + (n : ℝ) ≠ 0 := by positivity
      have hGan1 : Real.Gamma (1 + a + n) = (a + n) * Real.Gamma (a + n) := by
        rw [show 1 + a + (n : ℝ) = (a + n) + 1 by ring, Real.Gamma_add_one han_ne]
      have hbeta := meromorphicIncompleteBeta_one_sub_div_eq_sub (a := 1 + a) (by positivity)
        hα_z hβ ht n
      rw [show 1 + a + (n : ℝ) - α = a - α + 1 + n by ring] at hbeta
      have hcoeff :
          (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) =
            α * Real.Gamma (-α) * b ^ a * β ^ α := by
        calc (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α)
            = ((-Real.pi / Real.sin (Real.pi * α)) / Real.Gamma α) * (b ^ a * β ^ α) := by ring
          _ = α * Real.Gamma (-α) * b ^ a * β ^ α := by rw [hrefl]; ring
      have hp_eq : (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) * (Real.Gamma a)⁻¹ := by
        rw [hGan, mul_inv_cancel_right₀ hGa_ne]
      rw [hbeta, hcoeff, hp_eq, hGan1]
      field_simp [han_ne, hGa_ne]
      ring
    rw [← hcongr.tsum_eq, tsum_mul_left]
  let d : ℕ → ℕ → ℝ := fun n k ↦
    (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
      ((β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 1) - n) /
        ((k ! : ℝ) * ((k : ℝ) - α)))
  have hd_sum : Summable (Function.uncurry d) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
        a⁻¹ * ‖(-b * t) ^ p.1 / (p.1 ! : ℝ) *
          ((β / t) ^ p.2 * (ascPochhammer ℝ p.2).eval (1 - (a + 1) - p.1) /
            ((p.2 ! : ℝ) * ((p.2 : ℝ) - α)))‖)
      ((summable_norm_gpcDoubleSeries (by positivity : 0 < a + 1) b hα_int hβ ht).mul_left a⁻¹)
      fun ⟨n, k⟩ ↦ ?_
    dsimp only [Function.uncurry, d]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_div,
      abs_of_pos (by positivity : 0 < (a + n) * (n ! : ℝ)),
      abs_of_pos (by positivity : 0 < (n ! : ℝ))]
    have han_ge : a * (n ! : ℝ) ≤ (a + n) * (n ! : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, (by positivity : 0 < (n ! : ℝ))]
    calc |(-b * t) ^ n| / ((a + n) * (n ! : ℝ)) *
          (|(β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 1) - n)| /
            |(k ! : ℝ) * ((k : ℝ) - α)|)
        ≤ (|(-b * t) ^ n| / (a * (n ! : ℝ))) *
            (|(β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 1) - n)| /
              |(k ! : ℝ) * ((k : ℝ) - α)|) := by
          gcongr
      _ = a⁻¹ * (|(-b * t) ^ n| / (n ! : ℝ) *
            (|(β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 1) - n)| /
              |(k ! : ℝ) * ((k : ℝ) - α)|)) := by ring
  have houter_series :
      (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
          Real.meromorphicIncompleteBeta (-α) (1 + a + n) (β / t)) =
        (β / t) ^ (-α) * ∑' n : ℕ, ∑' k : ℕ, d n k := by
    calc (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (-α) (1 + a + n) (β / t))
        = ∑' n : ℕ, (β / t) ^ (-α) * ∑' k : ℕ, d n k := by
          refine tsum_congr fun n ↦ ?_
          have h1a : 1 + a = a + 1 := add_comm 1 a
          rw [h1a, meromorphicIncompleteBeta_neg_div_eq_rpow_mul_tsum (a + 1) hα_int hβ ht n,
            ← mul_assoc, mul_comm ((-b * t) ^ n / ((a + n) * (n ! : ℝ))), mul_assoc,
            ← tsum_mul_left]
      _ = (β / t) ^ (-α) * ∑' n : ℕ, ∑' k : ℕ, d n k := tsum_mul_left
  have hpref :
      -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α) * (β / t) ^ (-α) =
        -(α * b ^ a / Real.Gamma a) * t ^ a := by
    have hβt_rpow : (β / t) ^ (-α) = β ^ (-α) * t ^ α := by
      rw [Real.div_rpow hβ.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, neg_neg]
    have hβ_cancel : β ^ α * β ^ (-α) = 1 := by
      rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
    have ht_comb : t ^ (a - α) * t ^ α = t ^ a := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel]
    rw [hβt_rpow]
    calc -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α) * (β ^ (-α) * t ^ α)
        = -(α * b ^ a / Real.Gamma a) * (β ^ α * β ^ (-α)) * (t ^ (a - α) * t ^ α) := by ring
      _ = -(α * b ^ a / Real.Gamma a) * t ^ a := by rw [hβ_cancel, ht_comb, mul_one]
  have hk0 :
      (-(α * b ^ a / Real.Gamma a) * t ^ a) * (∑' n : ℕ, d n 0) =
        1 - Real.regularizedUpperGamma a (b * t) := by
    have hd0 : (∑' n : ℕ, d n 0) =
        (1 / (-α)) * ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [d]
      simp only [pow_zero, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
        Nat.cast_zero, zero_sub]
      ring
    rw [hd0, regularizedUpperGamma_compl_eq_rpow_mul_tsum_cdf ha hb ht_pos]
    field_simp [hα.ne', hGa_ne]
  have hk_succ : ∀ k : ℕ,
      (-(α * b ^ a / Real.Gamma a) * t ^ a) * (∑' n : ℕ, d n (k + 1)) =
        gpcCDFLongTermReg a b α β t (k + 1) := by
    intro k
    have hdk : (∑' n : ℕ, d n (k + 1)) =
        -((β / t) ^ (k + 1) / (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α))) *
          ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * (ascPochhammer ℝ k).eval (1 - a - n) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [d]
      rw [ascPochhammer_eval_neg_sub_succ_cdf]
      have han_ne : a + (n : ℝ) ≠ 0 := by positivity
      field_simp [han_ne]
    rw [hdk, Real.tsum_pow_div_factorial_mul_ascPochhammer ha k (-b * t), gpcCDFLongTermReg_def]
    have hshift : a - ((k + 1 : ℕ) : ℝ) + 1 = a - (k : ℝ) := by push_cast; ring
    rw [hshift, pow_succ (-1 : ℝ) k]
    field_simp [hGa_ne]
  have hfubini :
      (-(α * b ^ a / Real.Gamma a) * t ^ a) * (∑' n : ℕ, ∑' k : ℕ, d n k) =
        (1 - Real.regularizedUpperGamma a (b * t)) +
          ∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1) := by
    rw [← hd_sum.tsum_comm, ← tsum_mul_left]
    have hsum_term : Summable fun k : ℕ ↦
        (-(α * b ^ a / Real.Gamma a) * t ^ a) * (∑' n : ℕ, d n k) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_norm_gpcCDFLongTermReg ha hb.le hα_int hβ ht.le).of_norm.congr fun k ↦
        (hk_succ k).symm
    rw [hsum_term.tsum_eq_zero_add, hk0]
    congr 1
    exact tsum_congr hk_succ
  rw [houter_series, ← mul_assoc, hpref, hfubini] at hpartial
  linarith

private lemma gammaParetoCDF_eq_longSeries_reg_of_ge {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β ≤ t) :
    gammaParetoCDF a b α β t =
      (∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1)) +
        (1 - Real.regularizedUpperGamma a (b * t) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · let R : ℝ → ℝ := fun u ↦
      (∑' k : ℕ, gpcCDFLongTermReg a b α β u (k + 1)) +
        (1 - Real.regularizedUpperGamma a (b * u) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            u ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * u))
    have hL_cont : ContinuousWithinAt (gammaParetoCDF a b α β) (Ioi β) β :=
      (hasDerivAt_gammaParetoCDF ha hb hα hβ β).continuousAt.continuousWithinAt
    have hR_cont : ContinuousWithinAt R (Ioi β) β := by
      have hc1 := ((continuousOn_tsum_gpcCDFLongTermReg ha hb.le hα_int hβ) β le_rfl).mono
        Ioi_subset_Ici_self
      have hc2 : ContinuousAt (fun u : ℝ ↦
          1 - Real.regularizedUpperGamma a (b * u) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              u ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * u)) β := by
        have hq := (Real.continuous_regularizedUpperGamma a).comp
          ((continuous_const (y := b)).mul continuous_id)
        have hp : ContinuousAt (fun u : ℝ ↦ u ^ (a - α)) β :=
          ContinuousAt.rpow_const continuousAt_id (Or.inl hβ.ne')
        have hk : ContinuousAt (fun u : ℝ ↦ Real.regularizedKummerM a (a - α + 1) (-b * u)) β :=
          ((Real.continuous_regularizedKummerM a (a - α + 1)).comp
            ((continuous_const (y := -b)).mul continuous_id)).continuousAt
        exact ((continuous_const.sub hq).continuousAt).sub
          ((continuousAt_const.mul hp).mul hk)
      exact hc1.add hc2.continuousWithinAt
    have heq_Ioi : R =ᶠ[nhdsWithin β (Ioi β)] gammaParetoCDF a b α β := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (gammaParetoCDF_eq_longSeries_reg_of_gt ha hb hα hα_int hβ hu).symm
    exact tendsto_nhds_unique hL_cont (hR_cont.tendsto.congr' heq_Ioi)
  · exact gammaParetoCDF_eq_longSeries_reg_of_gt ha hb hα hα_int hβ ht_gt

/-- **Long-time accelerated series representation of `gammaParetoCDF` (``,
regularized form)**: for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), `0 < β`, and every `t : ℝ`,
`gammaParetoCDF a b α β t` equals the regularized Kummer `₁F̃₁` long-time series plus the gamma
CDF `1 - Q(a, b * t)` and reflection asymptote terms, holding unconditionally across positive
integer shapes `a ∈ ℕ_{≥ 1}` and at the threshold `t = β`. -/
theorem gammaParetoCDF_eq_longSeries_regularized {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gammaParetoCDF a b α β t =
      -unitStep (t - β) * (α * b ^ a) * t ^ a *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 1 : ℕ) + 1) (-b * t)) +
        unitStep (t - β) *
          (1 - Real.regularizedUpperGamma a (b * t) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t)) := by
  rcases lt_or_ge t β with ht | ht
  · rw [gammaParetoCDF_eq_zero_of_le a b α hβ.le ht.le, unitStep_of_neg (sub_neg.mpr ht)]
    ring
  · rw [gammaParetoCDF_eq_longSeries_reg_of_ge ha hb hα hα_int hβ ht,
      unitStep_of_nonneg (sub_nonneg.mpr ht), one_mul]
    have htsum : (∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1)) =
        -(α * b ^ a) * t ^ a *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 1 : ℕ) + 1) (-b * t)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp only [gpcCDFLongTermReg]; ring
    rw [htsum]
    ring

/-- **Literal unregularized long-time accelerated series for `gammaParetoCDF`
(``)**: valid across all `t : ℝ` when `0 < a` avoids positive integers
(`∀ m : ℕ, a ≠ m + 1`), `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem gammaParetoCDF_eq_longSeries {a b α β : ℝ}
    (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (hb : 0 < b)
    (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gammaParetoCDF a b α β t =
      -unitStep (t - β) * (α * b ^ a / Real.Gamma (1 + a)) * t ^ a *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (-a) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.kummerM a (a - (k + 1 : ℕ) + 1) (-b * t)) +
        unitStep (t - β) *
          (1 - Real.regularizedUpperGamma a (b * t) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t)) := by
  rw [gammaParetoCDF_eq_longSeries_regularized ha hb hα hα_int hβ t]
  congr 1
  have htsum :
      (∑' k : ℕ,
        (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
          Real.regularizedKummerM a (a - (k + 1 : ℕ) + 1) (-b * t)) =
      (Real.Gamma (1 + a))⁻¹ *
        (∑' k : ℕ,
          (β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (-a) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            Real.kummerM a (a - (k + 1 : ℕ) + 1) (-b * t)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have h1a : 1 + a = a + 1 := add_comm 1 a
    have hGa1_ne : Real.Gamma (1 + a) ≠ 0 := by
      rw [h1a]
      exact (Real.Gamma_pos_of_pos (by positivity : 0 < a + 1)).ne'
    have hpoch := neg_one_pow_mul_gamma_add_one_eq_cdf ha ha_int (k + 1)
    rw [← h1a] at hpoch
    have h1 : (-1 : ℝ) ^ (k + 1) =
        (ascPochhammer ℝ (k + 1)).eval (-a) * Real.Gamma (a - (k + 1 : ℕ) + 1) /
          Real.Gamma (1 + a) :=
      eq_div_of_mul_eq hGa1_ne hpoch
    have hkum := Real.kummerM_eq_Gamma_mul_regularizedKummerM a
      (sub_nat_add_one_ne_zero_cdf ha ha_int (k + 1)) (-b * t)
    rw [hkum, h1]
    ring
  rw [htsum]
  ring

/-- **Source erratum disproof at unit shape `a = 1` for ``**: for `a = 1`,
`0 < α < 1`, and `β < t`, every `k ≥ 2` rising factorial `(-1)_k` vanishes, so for any real
sequence `F : ℕ → ℝ` substituting `F k` for `₁F₁(1, 2 - k; -b * t)` drops the entire `k ≥ 2`
tail and fails to equal `gammaParetoCDF 1 b α β t`. -/
theorem gammaParetoCDF_one_ne_unregularized_longSeries {b α β t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : β < t) (F : ℕ → ℝ) :
    gammaParetoCDF 1 b α β t ≠
      -unitStep (t - β) * (α * b ^ (1 : ℝ) / Real.Gamma (1 + 1)) * t ^ (1 : ℝ) *
          (gpcCDFLongTerm 1 b α β t 1 / (-α * b ^ (1 : ℝ) / Real.Gamma (1 + 1) * t ^ (1 : ℝ)) +
            ∑' k : ℕ,
              (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) /
                (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) * F k) +
        unitStep (t - β) *
          (1 - Real.regularizedUpperGamma 1 (b * t) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ (1 : ℝ) * β ^ α / Real.Gamma α) *
              t ^ ((1 : ℝ) - α) * Real.regularizedKummerM 1 ((1 : ℝ) - α + 1) (-b * t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hα_int : ∀ m : ℕ, α ≠ m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using hα0.ne'
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      linarith
  have hzero_tail :
      (∑' k : ℕ,
        (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) /
          (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) * F k) = 0 := by
    have hterm0 : ∀ k : ℕ,
        (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) /
          (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) * F k = 0 := by
      intro k
      have hpoch : (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨1, by omega, by norm_num⟩
      simp [hpoch]
    simp only [hterm0, tsum_zero]
  rw [gammaParetoCDF_eq_longSeries_reg_of_gt zero_lt_one hb hα0 hα_int hβ ht,
    unitStep_of_nonneg (sub_nonneg.mpr ht.le), hzero_tail, add_zero]
  have hsum_reg := (summable_norm_gpcCDFLongTermReg zero_lt_one hb.le hα_int hβ ht.le).of_norm
  rw [hsum_reg.tsum_eq_zero_add]
  have hterm1 : gpcCDFLongTermReg 1 b α β t 1 =
      -1 * (α * b ^ (1 : ℝ) / Real.Gamma (1 + 1)) * t ^ (1 : ℝ) *
        (gpcCDFLongTerm 1 b α β t 1 /
          (-α * b ^ (1 : ℝ) / Real.Gamma (1 + 1) * t ^ (1 : ℝ))) := by
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hpref_ne : -α * b ^ (1 : ℝ) / Real.Gamma (1 + 1) * t ^ (1 : ℝ) ≠ 0 := by
      rw [hG2, Real.rpow_one, Real.rpow_one]
      have hpos : 0 < α * b / 1 * t := by positivity
      linarith
    have hneg_eq : -1 * (α * b ^ (1 : ℝ) / Real.Gamma (1 + 1)) * t ^ (1 : ℝ) =
        -α * b ^ (1 : ℝ) / Real.Gamma (1 + 1) * t ^ (1 : ℝ) := by ring
    rw [hneg_eq, mul_div_cancel₀ _ hpref_ne, gpcCDFLongTermReg_def, gpcCDFLongTerm_def]
    have h1_nat : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
    rw [hG2, show (1 : ℝ) - ((1 : ℕ) : ℝ) + 1 = 1 by push_cast; ring,
      Real.kummerM_self h1_nat (-b * t), Real.regularizedKummerM_self h1_nat (-b * t),
      Real.Gamma_one, div_one, ascPochhammer_one, eval_X]
    ring
  rw [hterm1]
  have htail_pos : 0 < ∑' k : ℕ, gpcCDFLongTermReg 1 b α β t (k + 2) := by
    have hsum_tail : Summable fun k : ℕ ↦ gpcCDFLongTermReg 1 b α β t (k + 2) :=
      (summable_nat_add_iff 1).mpr hsum_reg
    have hterm_pos : ∀ k : ℕ, 0 < gpcCDFLongTermReg 1 b α β t (k + 2) := by
      intro k
      rw [gpcCDFLongTermReg_def]
      have hshift : (1 : ℝ) - ((k + 2 : ℕ) : ℝ) + 1 = 1 - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hk2_sub : 0 < ((k + 2 : ℕ) : ℝ) - α := by
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
        linarith
      have hpos_kum : 0 < (-1 : ℝ) ^ (k + 1) *
          Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t) := by
        have h := regularizedKummerM_one_neg_nat_pos_cdf (k + 1) (mul_pos hb ht_pos)
        rwa [show -(b * t) = -b * t by ring] at h
      rw [hshift, pow_succ (-1 : ℝ) (k + 1)]
      have hrew :
          -α * b ^ (1 : ℝ) * t ^ (1 : ℝ) *
              ((β / t) ^ (k + 2) *
                ((-1 : ℝ) ^ (k + 1) * (-1) / (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
                  Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t))) =
            α * b ^ (1 : ℝ) * t ^ (1 : ℝ) *
              ((β / t) ^ (k + 2) *
                (((-1 : ℝ) ^ (k + 1) *
                    Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t)) /
                  (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)))) := by ring
      rw [hrew]
      have hβt_pos : 0 < β / t := div_pos hβ ht_pos
      positivity
    exact hsum_tail.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
  linarith

end Papers.arxiv_2109_04038

end
