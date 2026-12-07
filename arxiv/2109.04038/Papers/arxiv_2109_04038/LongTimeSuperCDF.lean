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

public import Papers.arxiv_2109_04038.LongTimeCDF

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Papers.arxiv_2109_04038.ShortTime

/-!
# Long-Time Accelerated Super-Cumulative Distribution Function for the GPC

Long-time accelerated series representation for the super-cumulative double integral
`gammaParetoSuperCDF` (`GPC_ℱ`) from Carl A. Wesolowski, Jane Alcorn, and Geoffrey T. Tucker,
*A series acceleration algorithm for the gamma-Pareto (type I) convolution and related
functions of interest for pharmacokinetics* (`arXiv:2109.04038v2`), proved in Lean with
standard Lean axioms.

## Main declarations

* `gpcSuperCDFLongTerm`, `gpcSuperCDFLongTerm_def`, `gpcSuperCDFLongTermReg`,
  `gpcSuperCDFLongTermReg_def`, `gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm`,
  `gpcSuperCDFLongTermReg_two_eq_gpcSuperCDFLongTerm_two`: unregularized (`Real.kummerM`) and
  regularized (`Real.regularizedKummerM`) `k`-th long-time series summands for
  `gammaParetoSuperCDF`, their general agreement away from `a ∈ ℕ_{≥ 1}`, and `k = 2` agreement
  across all `0 < a` with `a ≠ 1` (including positive integers `a ≥ 2`).
* `summable_norm_gpcSuperCDFLongTermReg`, `continuousOn_tsum_gpcSuperCDFLongTermReg`: absolute
  summability and continuity on `[β, ∞)` of the `k ≥ 2` regularized long-time super-CDF series.
* `gammaParetoSuperCDF_eq_longSeries_regularized`, `gammaParetoSuperCDF_eq_longSeries`: global
  long-time accelerated series identities across all `t : ℝ` in regularized and unregularized
  forms.
* `gammaParetoSuperCDF_one_ne_unregularized_longSeries`: disproof at unit shape `a = 1` showing
  that vanishing rising factorials `(-1)_k = 0` (`k ≥ 2`) annihilate the unregularized `k ≥ 2`
  sum and fail to reproduce `gammaParetoSuperCDF 1 b α β t`.
* `gpcSuperCDFLongTermReg_neg_of_le_one`, `gpcSuperCDFLongTerm_neg_of_lt_one`,
  `gpcSuperCDFLongTermReg_pos_of_le_one`, `gpcSuperCDFLongTerm_pos_of_lt_one`: exact sign
  characterization on `0 < a ≤ 1` (`0 < a < 1` unregularized) for `k ≥ 2` (`< 0` when `α < k`,
  `> 0` when `k < α`).
* `gpcSuperCDFLongTermReg_two_neg_of_lt_two`, `gpcSuperCDFLongTerm_two_neg_of_lt_two`,
  `gpcSuperCDFLongTerm_two_neg_counterexample`, `gpcSuperCDFLongTermReg_two_pos_of_gt_two`,
  `gpcSuperCDFLongTerm_two_pos_of_gt_two`: exact `k = 2` sign characterization across all
  `0 < a` (`a ≠ 1` unregularized): strictly negative for `0 < α < 2` and strictly positive for
  `2 < α`.
* `gpcSuperCDFLongTerm_one_eq_zero`, `gpcSuperCDFLongTerm_pos_counterexample_of_gt_one`,
  `gpcSuperCDFLongTermReg_pos_counterexample_of_gt_one`: vanishing of `gpcSuperCDFLongTerm` at
  `a = 1` (`k ≥ 2`) and counterexamples at `(5 / 2, 1 / 16, 1 / 4, 1, 4, 3)` (`k = 3 > α`)
  refuting unrestricted `k > α` negativity when `a > 1`.

## Source correspondence

* `arXiv:2109.04038v2` (`New_GPC_algorithm_accepted_pdflatex.tex`):
  * Subsection `Other long-t functions; the integrals and derivative`:
    `gpcSuperCDFLongTerm`, `gpcSuperCDFLongTermReg`,
    `gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm`,
    `gpcSuperCDFLongTermReg_two_eq_gpcSuperCDFLongTerm_two`,
    `summable_norm_gpcSuperCDFLongTermReg`, `continuousOn_tsum_gpcSuperCDFLongTermReg`,
    `gammaParetoSuperCDF_eq_longSeries_regularized`, `gammaParetoSuperCDF_eq_longSeries`,
    `gammaParetoSuperCDF_one_ne_unregularized_longSeries`,
    `gpcSuperCDFLongTermReg_neg_of_le_one`, `gpcSuperCDFLongTerm_neg_of_lt_one`,
    `gpcSuperCDFLongTermReg_pos_of_le_one`, `gpcSuperCDFLongTerm_pos_of_lt_one`,
    `gpcSuperCDFLongTermReg_two_neg_of_lt_two`, `gpcSuperCDFLongTerm_two_neg_of_lt_two`,
    `gpcSuperCDFLongTerm_two_neg_counterexample`, `gpcSuperCDFLongTermReg_two_pos_of_gt_two`,
    `gpcSuperCDFLongTerm_two_pos_of_gt_two`, `gpcSuperCDFLongTerm_one_eq_zero`,
    `gpcSuperCDFLongTerm_pos_counterexample_of_gt_one`,
    `gpcSuperCDFLongTermReg_pos_counterexample_of_gt_one`.

## Formalization Notes

* **Positive-integer shape parameters `a ∈ ℕ_{≥ 1}` in the long-time super-CDF series**: writing
  the `k`-th long-time summand with unregularized rising factorials and Kummer factors
  `(-a)_k / (a - k + 1) * ₁F₁(a, a - k + 2; -b * t)` encounters nonpositive integer
  lower-parameter poles `a - k + 2 ≤ 0` of `₁F₁`, a zero denominator `a - k + 1 = 0` at
  `k = a + 1`, and vanishing Pochhammer factors `(-a)_k = 0` for `k ≥ a + 1`. At `a = 1`,
  `(-1)_k = 0` for every `k ≥ 2`, annihilating the entire `k ≥ 2` sum
  (`gammaParetoSuperCDF_one_ne_unregularized_longSeries`, `gpcSuperCDFLongTerm_one_eq_zero`).
  Formulating the summands via `Real.regularizedKummerM` holds unconditionally across all `0 < a`
  and agrees with the literal `Real.kummerM` series whenever `∀ m : ℕ, a ≠ m + 1` (and at
  `k = 2` whenever `a ≠ 1`, `gpcSuperCDFLongTermReg_two_eq_gpcSuperCDFLongTerm_two`).
* **Summand sign claims for the long-time super-CDF series
  (`New_GPC_algorithm_accepted_pdflatex.tex`, following the super-CDF equation)**: the text states
  that every `k ≥ 2` summand is negative when `k > α` and that the `k = 2` first term is positive
  when `α < 2`. Both claims fail as stated under `a > 0, b > 0, α > 0, β > 0, t > 0`:
  - Because `(-1)^2 / (2! * (2 - α)) > 0` for `0 < α < 2` and
    `₁F̃₁(a, a; -b * t) = e^{-bt}/Γ(a) > 0`, the leading `-α * b^a * t^(a + 1)` factor makes the
    `k = 2` term strictly negative across all `0 < α < 2`
    (`gpcSuperCDFLongTermReg_two_neg_of_lt_two`, `gpcSuperCDFLongTerm_two_neg_of_lt_two`,
    counterexample `gpcSuperCDFLongTerm_two_neg_counterexample`); the sharp condition for a
    positive `k = 2` term is `2 < α` (`gpcSuperCDFLongTermReg_two_pos_of_gt_two`,
    `gpcSuperCDFLongTerm_two_pos_of_gt_two`).
  - Strict negativity for `k > α` (`k ≥ 2`) and strict positivity for `2 ≤ k < α` hold on
    `0 < a ≤ 1` (`0 < a < 1` unregularized; `gpcSuperCDFLongTermReg_neg_of_le_one`,
    `gpcSuperCDFLongTerm_neg_of_lt_one`, `gpcSuperCDFLongTermReg_pos_of_le_one`,
    `gpcSuperCDFLongTerm_pos_of_lt_one`), whereas outside `0 < a ≤ 1` unregularized terms vanish
    at `a = 1` (`gpcSuperCDFLongTerm_one_eq_zero`) and `k > α` terms can become positive for
    `a > 1` (`gpcSuperCDFLongTerm_pos_counterexample_of_gt_one`,
    `gpcSuperCDFLongTermReg_pos_counterexample_of_gt_one` at `(5 / 2, 1 / 16, 1 / 4, 1, 4, 3)`).
-/

public section

noncomputable section

open Filter Finset Polynomial ProbabilityTheory Real Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### Private Pochhammer, Gamma, and Incomplete-Gamma Power-Series Helpers -/

private lemma ne_intCast_of_pos_of_ne_natCast_super {α : ℝ} (hα : 0 < α)
    (hα_nat : ∀ m : ℕ, α ≠ m) (k : ℤ) : α ≠ k := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    exact hα_nat k
  · intro h
    have hk_neg : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
    linarith

private lemma sub_nat_add_one_ne_zero_super {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (k n : ℕ) : (a - (k : ℝ) + 1) + n ≠ 0 := by
  intro h
  have hlt : (n + 1 : ℝ) < (k : ℝ) := by linarith
  have hnat : n + 1 < k := by exact_mod_cast hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnat
  apply ha_int m
  push_cast at h
  linarith

private lemma neg_one_pow_mul_gamma_add_one_eq_super {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (k : ℕ) :
    (-1 : ℝ) ^ k * Real.Gamma (a + 1) =
      (ascPochhammer ℝ k).eval (-a) * Real.Gamma (a - k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : a - ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
      simpa using sub_nat_add_one_ne_zero_super ha ha_int (k + 1) 0
    have hstep : a - (k : ℝ) + 1 = (a - ((k + 1 : ℕ) : ℝ) + 1) + 1 := by
      push_cast
      ring
    rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ih, hstep,
      Real.Gamma_add_one h0, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_eval_neg_sub_succ_super (a : ℝ) (n k : ℕ) :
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

private lemma ascPochhammer_eval_neg_sub_two_add_super (a : ℝ) (n k : ℕ) :
    (ascPochhammer ℝ (k + 2)).eval (1 - (a + 2) - n) =
      (a + n) * (1 + a + n) * (ascPochhammer ℝ k).eval (1 - a - n) := by
  have h1 := ascPochhammer_eval_neg_sub_succ_super (a + 1) n (k + 1)
  have h2 := ascPochhammer_eval_neg_sub_succ_super a n k
  rw [show a + 1 + 1 = a + 2 by ring] at h1
  rw [h1, h2]
  ring

private lemma gamma_add_nat_eq_mul_super {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0), ih,
      ascPochhammer_succ_eval]
    ring

private lemma regularizedUpperGamma_compl_eq_rpow_mul_tsum_super {a b t : ℝ}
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

private lemma exists_pos_le_abs_nat_sub_super {α : ℝ} (hα_int : ∀ m : ℕ, α ≠ m) :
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

private lemma superCDF_k0_integral_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    b ^ a * t ^ (a + 1) / Real.Gamma a *
        (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ))) =
      t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) +
        (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) := by
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  have hQ0 := regularizedUpperGamma_compl_eq_rpow_mul_tsum_super ha hb ht
  have hsum1 : Summable fun n : ℕ ↦ (-b * t) ^ n / ((a + n) * (n ! : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ |b * t| ^ n / (a * (n ! : ℝ)))
      ((Real.summable_pow_div_factorial |b * t|).mul_left a⁻¹ |>.congr fun n ↦ by ring)
      fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, show |-b * t| = |b * t| by rw [neg_mul, abs_neg],
      abs_of_pos (by positivity : 0 < (a + n) * (n ! : ℝ))]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum3 : Summable fun n : ℕ ↦ (-b * t) ^ n / ((1 + a + n) * (n ! : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ |b * t| ^ n / (a * (n ! : ℝ)))
      ((Real.summable_pow_div_factorial |b * t|).mul_left a⁻¹ |>.congr fun n ↦ by ring)
      fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, show |-b * t| = |b * t| by rw [neg_mul, abs_neg],
      abs_of_pos (by positivity : 0 < (1 + a + n) * (n ! : ℝ))]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrel : (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ))) =
      (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ))) -
        (∑' n : ℕ, (-b * t) ^ n / ((1 + a + n) * (n ! : ℝ))) := by
    rw [← hsum1.tsum_sub hsum3]
    refine tsum_congr fun n ↦ ?_
    have han : a + (n : ℝ) ≠ 0 := by positivity
    have h1an : 1 + a + (n : ℝ) ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [han, h1an, hnf]
    ring
  have hQ_a1 :=
    regularizedUpperGamma_compl_eq_rpow_mul_tsum_super (by positivity : 0 < a + 1) hb ht
  rw [hGa1] at hQ_a1
  have hcongr1 : (∑' n : ℕ, (-b * t) ^ n / ((a + 1 + n) * (n ! : ℝ))) =
      ∑' n : ℕ, (-b * t) ^ n / ((1 + a + n) * (n ! : ℝ)) :=
    tsum_congr fun n ↦ by ring
  rw [hcongr1] at hQ_a1
  have hQ_step := Real.regularizedUpperGamma_add_one ha (by positivity : 0 ≤ b * t)
  have ht_pow : t ^ (a + 1) = t * t ^ a := by rw [Real.rpow_add ht, Real.rpow_one]; ring
  have hb_pow : b ^ (a + 1) = b * b ^ a := by rw [Real.rpow_add hb, Real.rpow_one]; ring
  have hterm1 :
      b ^ a * t ^ (a + 1) / Real.Gamma a * (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ))) =
        t * (1 - Real.regularizedUpperGamma a (b * t)) := by
    rw [hQ0, ht_pow]
    ring
  have hterm2 :
      b ^ a * t ^ (a + 1) / Real.Gamma a *
          (∑' n : ℕ, (-b * t) ^ n / ((1 + a + n) * (n ! : ℝ))) =
        a / b * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) := by
    rw [hQ_a1, hb_pow]
    field_simp [ha.ne', hb.ne', hGa_ne]
  rw [hrel, mul_sub, hterm1, hterm2, hQ_step, show -(b * t) = -b * t by ring,
    Real.mul_rpow hb.le ht.le, hGa1]
  field_simp [ha.ne', hb.ne', hGa_ne]
  ring

private lemma regularizedKummerM_one_neg_nat_pos_super (k : ℕ) {u : ℝ} (hu : 0 < u) :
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

/-! ### Long-Time Accelerated Super-Cumulative Distribution `gammaParetoSuperCDF` -/

/-- The `k`-th unregularized long-time series summand of the GPC super-cumulative distribution
`gammaParetoSuperCDF`. -/
def gpcSuperCDFLongTerm (a b α β t : ℝ) (k : ℕ) : ℝ :=
  -α * b ^ a * t ^ (a + 1) / Real.Gamma (a + 1) *
    ((β / t) ^ k *
      ((ascPochhammer ℝ k).eval (-a) / ((k ! : ℝ) * ((k : ℝ) - α) * (a - k + 1)) *
        Real.kummerM a (a - k + 2) (-b * t)))

/-- Defining formula for `gpcSuperCDFLongTerm`. -/
theorem gpcSuperCDFLongTerm_def (a b α β t : ℝ) (k : ℕ) :
    gpcSuperCDFLongTerm a b α β t k =
      -α * b ^ a * t ^ (a + 1) / Real.Gamma (a + 1) *
        ((β / t) ^ k *
          ((ascPochhammer ℝ k).eval (-a) / ((k ! : ℝ) * ((k : ℝ) - α) * (a - k + 1)) *
            Real.kummerM a (a - k + 2) (-b * t))) := by
  rfl

/-- Regularized `k`-th long-time series summand of `gammaParetoSuperCDF`, eliminating the
removable poles at positive integer shape parameters `a ∈ ℕ_{≥ 1}`. -/
def gpcSuperCDFLongTermReg (a b α β t : ℝ) (k : ℕ) : ℝ :=
  -α * b ^ a * t ^ (a + 1) *
    ((β / t) ^ k *
      ((-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
        Real.regularizedKummerM a (a - k + 2) (-b * t)))

/-- Defining formula for `gpcSuperCDFLongTermReg`. -/
theorem gpcSuperCDFLongTermReg_def (a b α β t : ℝ) (k : ℕ) :
    gpcSuperCDFLongTermReg a b α β t k =
      -α * b ^ a * t ^ (a + 1) *
        ((β / t) ^ k *
          ((-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
            Real.regularizedKummerM a (a - k + 2) (-b * t))) := by
  rfl

/-- Agreement between the regularized and literal `k`-th long-time super-CDF summands whenever
`0 < a` and `a ∉ ℕ_{≥ 1}`. -/
theorem gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (b α β t : ℝ) (k : ℕ) :
    gpcSuperCDFLongTermReg a b α β t k = gpcSuperCDFLongTerm a b α β t k := by
  have hGa1_ne : Real.Gamma (a + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < a + 1)).ne'
  have hak1_ne : a - (k : ℝ) + 1 ≠ 0 := by
    simpa using sub_nat_add_one_ne_zero_super ha ha_int k 0
  have hGamma_step : Real.Gamma (a - (k : ℝ) + 2) =
      (a - (k : ℝ) + 1) * Real.Gamma (a - (k : ℝ) + 1) := by
    rw [show a - (k : ℝ) + 2 = (a - (k : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hak1_ne]
  have hpoch := neg_one_pow_mul_gamma_add_one_eq_super ha ha_int k
  have h1 : (-1 : ℝ) ^ k =
      (ascPochhammer ℝ k).eval (-a) * Real.Gamma (a - k + 1) / Real.Gamma (a + 1) :=
    eq_div_of_mul_eq hGa1_ne hpoch
  have hsub2 : ∀ n : ℕ, (a - (k : ℝ) + 2) + n ≠ 0 := by
    intro n h0
    apply sub_nat_add_one_ne_zero_super ha ha_int k (n + 1)
    push_cast at h0 ⊢
    linarith
  have hkum := Real.kummerM_eq_Gamma_mul_regularizedKummerM a hsub2 (-b * t)
  rw [gpcSuperCDFLongTermReg_def, gpcSuperCDFLongTerm_def, hkum, hGamma_step, h1]
  field_simp [hGa1_ne, hak1_ne]

private lemma gpcSuperCDFLongTermReg_add_two_eq {α : ℝ} (hα_int : ∀ m : ℕ, α ≠ m)
    (a b β t : ℝ) (k : ℕ) :
    gpcSuperCDFLongTermReg a b α β t (k + 2) =
      -(β * (((k + 1 : ℕ) : ℝ) - α) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - α))) *
        gpcCDFLongTermReg a b α β t (k + 1) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [gpcSuperCDFLongTermReg_def, gpcCDFLongTermReg_def]
  · have hshift : a - ((k + 2 : ℕ) : ℝ) + 2 = a - ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hfact : (((k + 2)! : ℝ)) = ((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) - α ≠ 0 := sub_ne_zero.mpr (hα_int (k + 1)).symm
    rw [gpcSuperCDFLongTermReg_def, gpcCDFLongTermReg_def, hshift, hfact,
      Real.rpow_add_one ht0, pow_succ (β / t) (k + 1), pow_succ (-1 : ℝ) (k + 1)]
    field_simp [ht0, hk1_ne]

/-- Absolute summability of the regularized long-time super-CDF series for `0 < a`, `0 ≤ b`,
`α ∉ ℕ`, and `0 < β ≤ t`. -/
theorem summable_norm_gpcSuperCDFLongTermReg {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) :
    Summable fun k : ℕ ↦ ‖gpcSuperCDFLongTermReg a b α β t (k + 2)‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_nat_sub_super hα_int
  let C : ℝ := β * (1 + 1 / δ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_gpcCDFLongTermReg ha hb hα_int hβ ht).mul_left C)
  rw [gpcSuperCDFLongTermReg_add_two_eq hα_int, norm_mul, Real.norm_eq_abs, abs_neg, abs_div,
    abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
  have hk2_α : δ ≤ |((k + 2 : ℕ) : ℝ) - α| := hδ (k + 2)
  have hnum_le : |((k + 1 : ℕ) : ℝ) - α| ≤ |((k + 2 : ℕ) : ℝ) - α| + 1 := by
    have hsub : ((k + 1 : ℕ) : ℝ) - α = (((k + 2 : ℕ) : ℝ) - α) - 1 := by push_cast; ring
    rw [hsub]
    calc |(((k + 2 : ℕ) : ℝ) - α) - 1|
        ≤ |((k + 2 : ℕ) : ℝ) - α| + |(1 : ℝ)| := abs_sub _ _
      _ = |((k + 2 : ℕ) : ℝ) - α| + 1 := by rw [abs_one]
  have hk2_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k + 1))
  have hk2_abs_pos : 0 < |((k + 2 : ℕ) : ℝ) - α| := hδ_pos.trans_le hk2_α
  have hcoeff_le :
      β * |((k + 1 : ℕ) : ℝ) - α| /
          (((k + 2 : ℕ) : ℝ) * |((k + 2 : ℕ) : ℝ) - α|) ≤ C := by
    have h1 : β * |((k + 1 : ℕ) : ℝ) - α| /
          (((k + 2 : ℕ) : ℝ) * |((k + 2 : ℕ) : ℝ) - α|) ≤
        β * (|((k + 2 : ℕ) : ℝ) - α| + 1) / (1 * |((k + 2 : ℕ) : ℝ) - α|) := by
      gcongr
    have h2 : β * (|((k + 2 : ℕ) : ℝ) - α| + 1) / (1 * |((k + 2 : ℕ) : ℝ) - α|) =
        β * (1 + 1 / |((k + 2 : ℕ) : ℝ) - α|) := by
      rw [one_mul, mul_div_assoc, add_div, div_self hk2_abs_pos.ne']
    have h3 : β * (1 + 1 / |((k + 2 : ℕ) : ℝ) - α|) ≤ β * (1 + 1 / δ) := by gcongr
    exact h1.trans ((le_of_eq h2).trans h3)
  exact mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)

/-- Continuity on `[β, ∞)` of the regularized long-time super-CDF series sum. -/
theorem continuousOn_tsum_gpcSuperCDFLongTermReg {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) :
    ContinuousOn (fun u : ℝ ↦ ∑' k : ℕ, gpcSuperCDFLongTermReg a b α β u (k + 2)) (Ici β) := by
  intro t₀ ht₀
  let B : ℝ := t₀ + 1
  have ht₀B : t₀ < B := by dsimp only [B]; linarith
  have hβB : β ≤ B := ht₀.trans ht₀B.le
  have hB_pos : 0 < B := hβ.trans_le hβB
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_nat_sub_super hα_int
  obtain ⟨C_K, hCK_pos, hCK⟩ :=
    Real.exists_abs_regularizedKummerM_neg_le_rpow ha (U := b * B) (by positivity)
  let K_t : ℝ := max (β ^ (a + 1)) (B ^ (a + 1))
  have hKt_pos : 0 < K_t := lt_of_lt_of_le (Real.rpow_pos_of_pos hβ (a + 1)) (le_max_left _ _)
  let d : ℝ := min a (1 / 2)
  have hd_pos : 0 < d := lt_min ha (by norm_num)
  let M_const : ℝ := (|α| * b ^ a / Real.Gamma a) * K_t * C_K / δ
  let M0 : ℝ := |α| * b ^ a * K_t / (2 * |(2 : ℝ) - α|) * (Real.exp (b * B) / Real.Gamma a)
  let v : ℕ → ℝ := fun k ↦ if k = 0 then M0 else M_const * (((k : ℝ) ^ (1 + d))⁻¹)
  have hv_sum : Summable v := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + d))
    refine (hp.mul_left M_const).congr fun k ↦ ?_
    dsimp only [v]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
  have hbound_Icc :
      ∀ k : ℕ, ∀ u ∈ Set.Icc β B, ‖gpcSuperCDFLongTermReg a b α β u (k + 2)‖ ≤ v k := by
    intro k u ⟨huβ, huB⟩
    have hu_pos : 0 < u := hβ.trans_le huβ
    have hu_pow_le : u ^ (a + 1) ≤ K_t :=
      (Real.rpow_le_rpow hu_pos.le huB (by positivity)).trans (le_max_right _ _)
    have hratio_le : β / u ≤ 1 := (div_le_one hu_pos).mpr huβ
    rcases eq_or_ne k 0 with rfl | hk
    · dsimp only [v, M0]
      simp only [↓reduceIte]
      rw [Real.norm_eq_abs, gpcSuperCDFLongTermReg_def]
      have hshift0 : a - ((0 + 2 : ℕ) : ℝ) + 2 = a := by push_cast; ring
      have ha_nat : ∀ m : ℕ, a + m ≠ 0 := fun m ↦ by positivity
      have hmid : |(-1 : ℝ) ^ (0 + 2) / (((0 + 2)! : ℝ) * (((0 + 2 : ℕ) : ℝ) - α))| =
          1 / (2 * |(2 : ℝ) - α|) := by
        norm_num [abs_div, abs_mul]
      have hexp_le : Real.exp (-b * u) ≤ Real.exp (b * B) := Real.exp_le_exp.mpr (by nlinarith)
      have hsq_le : (β / u) ^ (0 + 2) ≤ 1 := by
        simpa using pow_le_pow_left₀ (div_nonneg hβ.le hu_pos.le) hratio_le 2
      rw [hshift0, Real.regularizedKummerM_self ha_nat (-b * u), abs_mul, abs_mul, abs_mul,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg hb a),
        abs_of_pos (rpow_pos_of_pos hu_pos (a + 1)),
        abs_of_nonneg (pow_nonneg (div_nonneg hβ.le hu_pos.le) _), hmid, abs_div,
        abs_of_pos (Real.exp_pos _), abs_of_pos hGa_pos]
      calc |α| * b ^ a * u ^ (a + 1) *
            ((β / u) ^ (0 + 2) * (1 / (2 * |(2 : ℝ) - α|) * (Real.exp (-b * u) / Real.Gamma a)))
          ≤ |α| * b ^ a * K_t *
              (1 * (1 / (2 * |(2 : ℝ) - α|) * (Real.exp (b * B) / Real.Gamma a))) := by
            gcongr
        _ = |α| * b ^ a * K_t / (2 * |(2 : ℝ) - α|) * (Real.exp (b * B) / Real.Gamma a) := by
            ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      dsimp only [v, M_const]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.succ_eq_add_one]
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hbu_mem : b * u ∈ Set.Icc (0 : ℝ) (b * B) :=
        ⟨mul_nonneg hb hu_pos.le, mul_le_mul_of_nonneg_left huB hb⟩
      have hK_bound := hCK (m + 1) hm1 (b * u) hbu_mem
      rw [show -(b * u) = -b * u by ring] at hK_bound
      have hm3_α : δ ≤ |((m + 3 : ℕ) : ℝ) - α| := hδ (m + 3)
      have hshift : a - ((m + 3 : ℕ) : ℝ) + 2 = a - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hfact : (((m + 3)! : ℝ)) =
          ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [show m + 1 + 2 = m + 3 by ring, Real.norm_eq_abs, gpcSuperCDFLongTermReg_def,
        hshift, hfact, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_pow,
        abs_pow, abs_neg, abs_neg, abs_one, one_pow, abs_of_nonneg (rpow_nonneg hb a),
        abs_of_pos (rpow_pos_of_pos hu_pos (a + 1)), abs_of_nonneg (div_nonneg hβ.le hu_pos.le),
        abs_of_pos (by positivity :
          0 < ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ))]
      have hrewrite :
          1 / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) *
                |((m + 3 : ℕ) : ℝ) - α|) *
              |Real.regularizedKummerM a (a - ((m + 1 : ℕ) : ℝ)) (-b * u)| =
            |(-1 : ℝ) ^ (m + 1) * Real.Gamma a / ((m + 1)! : ℝ) *
                Real.regularizedKummerM a (a - ((m + 1 : ℕ) : ℝ)) (-b * u)| /
              (Real.Gamma a * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
                |((m + 3 : ℕ) : ℝ) - α|) := by
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hGa_pos, abs_of_pos (by positivity : 0 < ((m + 1)! : ℝ))]
        field_simp [hGa_pos.ne']
      rw [hrewrite]
      have hp_le : ((m + 1 : ℕ) : ℝ) ^ (1 + d) ≤
          (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ d := by
        have hm13 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_right _ 2
          have h2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
          nlinarith
        rw [Real.rpow_add hm_pos 1 d, Real.rpow_one]
        gcongr
      calc |α| * b ^ a * u ^ (a + 1) *
            ((β / u) ^ (m + 3) *
              (|(-1 : ℝ) ^ (m + 1) * Real.Gamma a / ((m + 1)! : ℝ) *
                  Real.regularizedKummerM a (a - ((m + 1 : ℕ) : ℝ)) (-b * u)| /
                (Real.Gamma a * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
                  |((m + 3 : ℕ) : ℝ) - α|)))
          ≤ |α| * b ^ a * K_t *
              (1 ^ (m + 3) * ((C_K / ((m + 1 : ℕ) : ℝ) ^ d) /
                (Real.Gamma a * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * δ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hu_pow_le (by positivity))
              (mul_le_mul (pow_le_pow_left₀ (div_nonneg hβ.le hu_pos.le) hratio_le (m + 3))
                (div_le_div₀ (by positivity) hK_bound (by positivity)
                  (mul_le_mul_of_nonneg_left hm3_α (by positivity)))
                (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ ≤ (|α| * b ^ a / Real.Gamma a) * K_t * C_K / δ *
              (((m + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹ := by
            rw [one_pow, one_mul, inv_eq_one_div]
            have hdiv_le : (C_K / ((m + 1 : ℕ) : ℝ) ^ d) /
                (Real.Gamma a * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * δ) ≤
                C_K / (Real.Gamma a * δ * ((m + 1 : ℕ) : ℝ) ^ (1 + d)) := by
              rw [div_div]
              refine div_le_div_of_nonneg_left hCK_pos.le (by positivity) ?_
              nlinarith [mul_pos hGa_pos hδ_pos]
            calc |α| * b ^ a * K_t *
                  ((C_K / ((m + 1 : ℕ) : ℝ) ^ d) /
                    (Real.Gamma a * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * δ))
                ≤ |α| * b ^ a * K_t *
                    (C_K / (Real.Gamma a * δ * ((m + 1 : ℕ) : ℝ) ^ (1 + d))) :=
                  mul_le_mul_of_nonneg_left hdiv_le (by positivity)
              _ = (|α| * b ^ a / Real.Gamma a) * K_t * C_K / δ *
                    (1 / ((m + 1 : ℕ) : ℝ) ^ (1 + d)) := by ring
  have hcont_term : ∀ k : ℕ,
      ContinuousOn (fun u : ℝ ↦ gpcSuperCDFLongTermReg a b α β u (k + 2)) (Icc β B) := by
    intro k
    have hu_ne : ∀ u ∈ Icc β B, u ≠ 0 := fun u hu ↦ (hβ.trans_le hu.1).ne'
    have hc1 : ContinuousOn (fun u : ℝ ↦ -α * b ^ a * u ^ (a + 1)) (Icc β B) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hu_ne u hu))
    have hc2 : ContinuousOn (fun u : ℝ ↦ (β / u) ^ (k + 2)) (Icc β B) :=
      (continuousOn_const.div continuousOn_id hu_ne).pow (k + 2)
    have hc3 : ContinuousOn (fun u : ℝ ↦
        (-1 : ℝ) ^ (k + 2) / (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
          Real.regularizedKummerM a (a - ((k + 2 : ℕ) : ℝ) + 2) (-b * u)) (Icc β B) :=
      continuousOn_const.mul ((Real.continuous_regularizedKummerM a _).comp
        (continuous_const.mul continuous_id)).continuousOn
    exact hc1.mul (hc2.mul hc3)
  have hcont_Icc := continuousOn_tsum hcont_term hv_sum hbound_Icc
  exact (hcont_Icc.continuousWithinAt ⟨ht₀, ht₀B.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici β) (Iio_mem_nhds ht₀B))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩)

private lemma gammaParetoSuperCDF_eq_longSeries_reg_of_gt {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    gammaParetoSuperCDF a b α β t =
      (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2)) +
        (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
          α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
          (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hα_z : ∀ k : ℤ, α ≠ k := ne_intCast_of_pos_of_ne_natCast_super hα hα_int
  have h1_α : 1 - α ≠ 0 := sub_ne_zero.mpr (by simpa using (hα_int 1).symm)
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hrefl : (-Real.pi / Real.sin (Real.pi * α)) / Real.Gamma α = α * Real.Gamma (-α) := by
    rw [neg_pi_div_sin_pi_mul_eq_mul_gamma_mul_gamma hα_z, mul_div_cancel_right₀ _ hGα_ne]
  have hshort := hasSum_gammaParetoSuperCDF_shortSeries ha hb hα hβ ht
  have hasymp := (Real.hasSum_regularizedKummerM a (a - α + 2) (-b * t)).mul_left
    ((-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) * t ^ (a - α + 1))
  have hsub := hshort.sub hasymp
  have hpartial :
      gammaParetoSuperCDF a b α β t +
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t) =
        -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α + 1) *
          ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (-α) (2 + a + n) (β / t) := by
    have hcongr :
        HasSum
          (fun n : ℕ ↦
            -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α + 1) *
              ((-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
                Real.meromorphicIncompleteBeta (-α) (2 + a + n) (β / t)))
          (gammaParetoSuperCDF a b α β t +
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t)) := by
      have hsum_eq :
          gammaParetoSuperCDF a b α β t -
              (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) *
                t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t) =
            gammaParetoSuperCDF a b α β t +
              Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
                t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t) := by ring
      rw [hsum_eq] at hsub
      refine hsub.congr_fun fun n ↦ ?_
      have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
        gamma_add_nat_eq_mul_super ha n
      have han_ne : a + (n : ℝ) ≠ 0 := by positivity
      have h1an_ne : 1 + a + (n : ℝ) ≠ 0 := by positivity
      have hGan2 : Real.Gamma (2 + a + n) = (a + n) * (1 + a + n) * Real.Gamma (a + n) := by
        rw [show 2 + a + (n : ℝ) = (1 + a + n) + 1 by ring, Real.Gamma_add_one h1an_ne,
          show 1 + a + (n : ℝ) = (a + n) + 1 by ring, Real.Gamma_add_one han_ne]
        ring
      have hbeta := meromorphicIncompleteBeta_one_sub_div_eq_sub (a := 2 + a) (by positivity)
        hα_z hβ ht n
      rw [show 2 + a + (n : ℝ) - α = a - α + 2 + n by ring] at hbeta
      have hcoeff :
          (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) =
            α * Real.Gamma (-α) * b ^ a * β ^ α := by
        calc (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α)
            = ((-Real.pi / Real.sin (Real.pi * α)) / Real.Gamma α) * (b ^ a * β ^ α) := by ring
          _ = α * Real.Gamma (-α) * b ^ a * β ^ α := by rw [hrefl]; ring
      have hp_eq : (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) * (Real.Gamma a)⁻¹ := by
        rw [hGan, mul_inv_cancel_right₀ hGa_ne]
      rw [hbeta, hcoeff, hp_eq, hGan2]
      field_simp [han_ne, h1an_ne, hGa_ne]
      ring
    rw [← hcongr.tsum_eq, tsum_mul_left]
  let d : ℕ → ℕ → ℝ := fun n k ↦
    (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
      ((β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 2) - n) /
        ((k ! : ℝ) * ((k : ℝ) - α)))
  have hd_sum : Summable (Function.uncurry d) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
        (a * (1 + a))⁻¹ * ‖(-b * t) ^ p.1 / (p.1 ! : ℝ) *
          ((β / t) ^ p.2 * (ascPochhammer ℝ p.2).eval (1 - (a + 2) - p.1) /
            ((p.2 ! : ℝ) * ((p.2 : ℝ) - α)))‖)
      ((summable_norm_gpcDoubleSeries (by positivity : 0 < a + 2) b hα_int hβ ht).mul_left
        (a * (1 + a))⁻¹)
      fun ⟨n, k⟩ ↦ ?_
    dsimp only [Function.uncurry, d]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_div,
      abs_of_pos (by positivity : 0 < (a + n) * (1 + a + n) * (n ! : ℝ)),
      abs_of_pos (by positivity : 0 < (n ! : ℝ))]
    have han_ge : a * (1 + a) * (n ! : ℝ) ≤ (a + n) * (1 + a + n) * (n ! : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity) (by positivity))
        (by positivity)
    calc |(-b * t) ^ n| / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
          (|(β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 2) - n)| /
            |(k ! : ℝ) * ((k : ℝ) - α)|)
        ≤ (|(-b * t) ^ n| / (a * (1 + a) * (n ! : ℝ))) *
            (|(β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 2) - n)| /
              |(k ! : ℝ) * ((k : ℝ) - α)|) := by
          gcongr
      _ = (a * (1 + a))⁻¹ * (|(-b * t) ^ n| / (n ! : ℝ) *
            (|(β / t) ^ k * (ascPochhammer ℝ k).eval (1 - (a + 2) - n)| /
              |(k ! : ℝ) * ((k : ℝ) - α)|)) := by
          field_simp [ha.ne', (by positivity : 0 < 1 + a).ne',
            (by positivity : 0 < (n ! : ℝ)).ne']
  have houter_series :
      (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
          Real.meromorphicIncompleteBeta (-α) (2 + a + n) (β / t)) =
        (β / t) ^ (-α) * ∑' n : ℕ, ∑' k : ℕ, d n k := by
    calc (∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (-α) (2 + a + n) (β / t))
        = ∑' n : ℕ, (β / t) ^ (-α) * ∑' k : ℕ, d n k := by
          refine tsum_congr fun n ↦ ?_
          have h2a : 2 + a = a + 2 := add_comm 2 a
          rw [h2a, meromorphicIncompleteBeta_neg_div_eq_rpow_mul_tsum (a + 2) hα_int hβ ht n,
            ← mul_assoc, mul_comm ((-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ))),
            mul_assoc, ← tsum_mul_left]
      _ = (β / t) ^ (-α) * ∑' n : ℕ, ∑' k : ℕ, d n k := tsum_mul_left
  have hpref :
      -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α + 1) * (β / t) ^ (-α) =
        -(α * b ^ a / Real.Gamma a) * t ^ (a + 1) := by
    have hβt_rpow : (β / t) ^ (-α) = β ^ (-α) * t ^ α := by
      rw [Real.div_rpow hβ.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, neg_neg]
    have hβ_cancel : β ^ α * β ^ (-α) = 1 := by
      rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
    have ht_comb : t ^ (a - α + 1) * t ^ α = t ^ (a + 1) := by
      rw [← Real.rpow_add ht_pos, show a - α + 1 + α = a + 1 by ring]
    rw [hβt_rpow]
    calc -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α + 1) * (β ^ (-α) * t ^ α)
        = -(α * b ^ a / Real.Gamma a) * (β ^ α * β ^ (-α)) * (t ^ (a - α + 1) * t ^ α) := by ring
      _ = -(α * b ^ a / Real.Gamma a) * t ^ (a + 1) := by rw [hβ_cancel, ht_comb, mul_one]
  have hk0 :
      (-(α * b ^ a / Real.Gamma a) * t ^ (a + 1)) * (∑' n : ℕ, d n 0) =
        t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) +
          (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) := by
    have hd0 : (∑' n : ℕ, d n 0) =
        (1 / (-α)) * ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [d]
      simp only [pow_zero, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
        Nat.cast_zero, zero_sub]
      ring
    rw [hd0, ← mul_assoc,
      show -(α * b ^ a / Real.Gamma a) * t ^ (a + 1) * (1 / -α) =
        b ^ a * t ^ (a + 1) / Real.Gamma a by field_simp [hα.ne'],
      superCDF_k0_integral_eq ha hb ht_pos]
  have hk1 :
      (-(α * b ^ a / Real.Gamma a) * t ^ (a + 1)) * (∑' n : ℕ, d n 1) =
        -(α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t))) := by
    have hd1 : (∑' n : ℕ, d n 1) =
        -((β / t) / (1 - α)) * ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [d]
      simp only [pow_one, ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one, one_mul]
      have han_ne : a + (n : ℝ) ≠ 0 := by positivity
      have h1an_ne : 1 + a + (n : ℝ) ≠ 0 := by positivity
      have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hnum : 1 - (a + 2) - (n : ℝ) = -(1 + a + (n : ℝ)) := by ring
      rw [hnum]
      field_simp [han_ne, h1an_ne, hnf]
    rw [hd1, regularizedUpperGamma_compl_eq_rpow_mul_tsum_super ha hb ht_pos,
      Real.rpow_add ht_pos, Real.rpow_one, show 1 - α = -(α - 1) by ring]
    have hα_sub1 : α - 1 ≠ 0 := fun h ↦ h1_α (by linarith)
    field_simp [hα_sub1, hGa_ne, ht_pos.ne']
  have hk_add2 : ∀ k : ℕ,
      (-(α * b ^ a / Real.Gamma a) * t ^ (a + 1)) * (∑' n : ℕ, d n (k + 2)) =
        gpcSuperCDFLongTermReg a b α β t (k + 2) := by
    intro k
    have hdk : (∑' n : ℕ, d n (k + 2)) =
        ((β / t) ^ (k + 2) / (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α))) *
          ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * (ascPochhammer ℝ k).eval (1 - a - n) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [d]
      rw [ascPochhammer_eval_neg_sub_two_add_super]
      have han_ne : a + (n : ℝ) ≠ 0 := by positivity
      have h1an_ne : 1 + a + (n : ℝ) ≠ 0 := by positivity
      field_simp [han_ne, h1an_ne]
    rw [hdk, Real.tsum_pow_div_factorial_mul_ascPochhammer ha k (-b * t),
      gpcSuperCDFLongTermReg_def]
    have hshift : a - ((k + 2 : ℕ) : ℝ) + 2 = a - (k : ℝ) := by push_cast; ring
    rw [hshift, show k + 2 = (k + 1) + 1 by ring, pow_succ (-1 : ℝ) (k + 1),
      pow_succ (-1 : ℝ) k]
    field_simp [hGa_ne]
  have hfubini :
      (-(α * b ^ a / Real.Gamma a) * t ^ (a + 1)) * (∑' n : ℕ, ∑' k : ℕ, d n k) =
        (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
            α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
            (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t))) +
          ∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2) := by
    rw [← hd_sum.tsum_comm, ← tsum_mul_left]
    have hsum_term : Summable fun k : ℕ ↦
        (-(α * b ^ a / Real.Gamma a) * t ^ (a + 1)) * (∑' n : ℕ, d n k) := by
      rw [← summable_nat_add_iff 2]
      exact (summable_norm_gpcSuperCDFLongTermReg ha hb.le hα_int hβ ht.le).of_norm.congr fun k ↦
        (hk_add2 k).symm
    rw [hsum_term.tsum_eq_zero_add, (summable_nat_add_iff 1).mpr hsum_term |>.tsum_eq_zero_add,
      hk0, hk1]
    have htsum_congr : (∑' k : ℕ,
        (-(α * b ^ a / Real.Gamma a) * t ^ (a + 1)) * (∑' n : ℕ, d n (k + 2))) =
        ∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2) :=
      tsum_congr hk_add2
    rw [htsum_congr]
    ring
  rw [houter_series, ← mul_assoc, hpref, hfubini] at hpartial
  linarith

private lemma gammaParetoSuperCDF_eq_longSeries_reg_of_ge {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β ≤ t) :
    gammaParetoSuperCDF a b α β t =
      (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2)) +
        (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
          α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
          (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · let R : ℝ → ℝ := fun u ↦
      (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β u (k + 2)) +
        (u * Real.exp (-b * u) * (b * u) ^ a / Real.Gamma (a + 1) -
          α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * u)) +
          (u - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * u)) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            u ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * u))
    have hL_cont : ContinuousWithinAt (gammaParetoSuperCDF a b α β) (Ioi β) β :=
      (hasDerivAt_gammaParetoSuperCDF ha hb hα hβ β).continuousAt.continuousWithinAt
    have hR_cont : ContinuousWithinAt R (Ioi β) β := by
      have hc1 := ((continuousOn_tsum_gpcSuperCDFLongTermReg ha hb.le hα_int hβ) β le_rfl).mono
        Ioi_subset_Ici_self
      have hc2 : ContinuousAt (fun u : ℝ ↦
          u * Real.exp (-b * u) * (b * u) ^ a / Real.Gamma (a + 1) -
            α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * u)) +
            (u - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * u)) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              u ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * u)) β := by
        have he : Continuous (fun u : ℝ ↦ Real.exp (-b * u)) :=
          Real.continuous_exp.comp ((continuous_const (y := -b)).mul continuous_id)
        have hbu : Continuous (fun u : ℝ ↦ (b * u) ^ a) :=
          ((continuous_const (y := b)).mul continuous_id).rpow_const (fun _ ↦ Or.inr ha.le)
        have hq0 : Continuous (fun u : ℝ ↦ Real.regularizedUpperGamma a (b * u)) :=
          (Real.continuous_regularizedUpperGamma a).comp
            ((continuous_const (y := b)).mul continuous_id)
        have hq1 : Continuous (fun u : ℝ ↦ Real.regularizedUpperGamma (a + 1) (b * u)) :=
          (Real.continuous_regularizedUpperGamma (a + 1)).comp
            ((continuous_const (y := b)).mul continuous_id)
        have hp : ContinuousAt (fun u : ℝ ↦ u ^ (a - α + 1)) β :=
          ContinuousAt.rpow_const continuousAt_id (Or.inl hβ.ne')
        have hk : ContinuousAt (fun u : ℝ ↦ Real.regularizedKummerM a (a - α + 2) (-b * u)) β :=
          ((Real.continuous_regularizedKummerM a (a - α + 2)).comp
            ((continuous_const (y := -b)).mul continuous_id)).continuousAt
        exact ((((continuous_id.mul he).mul hbu).div_const _).continuousAt.sub
          ((continuous_const.mul (continuous_const.sub hq0)).continuousAt)).add
            (((continuous_id.sub continuous_const).mul (continuous_const.sub hq1)).continuousAt)
            |>.sub ((continuousAt_const.mul hp).mul hk)
      exact hc1.add hc2.continuousWithinAt
    have heq_Ioi : R =ᶠ[nhdsWithin β (Ioi β)] gammaParetoSuperCDF a b α β := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (gammaParetoSuperCDF_eq_longSeries_reg_of_gt ha hb hα hα_int hβ hu).symm
    exact tendsto_nhds_unique hL_cont (hR_cont.tendsto.congr' heq_Ioi)
  · exact gammaParetoSuperCDF_eq_longSeries_reg_of_gt ha hb hα hα_int hβ ht_gt

/-- **Long-time accelerated series representation of `gammaParetoSuperCDF` (regularized form)**:
for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), `0 < β`, and every `t : ℝ`,
`gammaParetoSuperCDF a b α β t` equals the `k ≥ 2` regularized Kummer `₁F̃₁` long-time series plus
the gamma-exponential and reflection asymptote terms, holding unconditionally across positive
integer shapes `a ∈ ℕ_{≥ 1}` and at the threshold `t = β`. -/
theorem gammaParetoSuperCDF_eq_longSeries_regularized {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gammaParetoSuperCDF a b α β t =
      -unitStep (t - β) * (α * b ^ a * t ^ (a + 1)) *
          (∑' k : ℕ,
            (β / t) ^ (k + 2) * (-1 : ℝ) ^ (k + 2) /
              (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 2 : ℕ) + 2) (-b * t)) +
        unitStep (t - β) *
          (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
            α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
            (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t)) := by
  rcases lt_or_ge t β with ht | ht
  · rw [gammaParetoSuperCDF_eq_zero_of_le a b α hβ.le ht.le, unitStep_of_neg (sub_neg.mpr ht)]
    ring
  · rw [gammaParetoSuperCDF_eq_longSeries_reg_of_ge ha hb hα hα_int hβ ht,
      unitStep_of_nonneg (sub_nonneg.mpr ht), one_mul]
    have htsum : (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2)) =
        -(α * b ^ a * t ^ (a + 1)) *
          (∑' k : ℕ,
            (β / t) ^ (k + 2) * (-1 : ℝ) ^ (k + 2) /
              (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 2 : ℕ) + 2) (-b * t)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp only [gpcSuperCDFLongTermReg]; ring
    rw [htsum]
    ring

/-- **Literal unregularized long-time accelerated series for `gammaParetoSuperCDF`**: valid
across all `t : ℝ` when `0 < a` avoids positive integers (`∀ m : ℕ, a ≠ m + 1`), `0 < b`,
`0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem gammaParetoSuperCDF_eq_longSeries {a b α β : ℝ}
    (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (hb : 0 < b)
    (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gammaParetoSuperCDF a b α β t =
      -unitStep (t - β) * (α * b ^ a * t ^ (a + 1) / Real.Gamma (a + 1)) *
          (∑' k : ℕ,
            (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-a) /
              (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α) * (a - (k + 2 : ℕ) + 1)) *
              Real.kummerM a (a - (k + 2 : ℕ) + 2) (-b * t)) +
        unitStep (t - β) *
          (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
            α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
            (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t)) := by
  rw [gammaParetoSuperCDF_eq_longSeries_regularized ha hb hα hα_int hβ t]
  congr 1
  have htsum :
      (∑' k : ℕ,
        (β / t) ^ (k + 2) * (-1 : ℝ) ^ (k + 2) /
          (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
          Real.regularizedKummerM a (a - (k + 2 : ℕ) + 2) (-b * t)) =
      (Real.Gamma (a + 1))⁻¹ *
        (∑' k : ℕ,
          (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-a) /
            (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α) * (a - (k + 2 : ℕ) + 1)) *
            Real.kummerM a (a - (k + 2 : ℕ) + 2) (-b * t)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hGa1_ne : Real.Gamma (a + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : 0 < a + 1)).ne'
    have hak1_ne : a - ((k + 2 : ℕ) : ℝ) + 1 ≠ 0 := by
      simpa using sub_nat_add_one_ne_zero_super ha ha_int (k + 2) 0
    have hGamma_step : Real.Gamma (a - ((k + 2 : ℕ) : ℝ) + 2) =
        (a - ((k + 2 : ℕ) : ℝ) + 1) * Real.Gamma (a - ((k + 2 : ℕ) : ℝ) + 1) := by
      rw [show a - ((k + 2 : ℕ) : ℝ) + 2 = (a - ((k + 2 : ℕ) : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one hak1_ne]
    have hpoch := neg_one_pow_mul_gamma_add_one_eq_super ha ha_int (k + 2)
    have h1 : (-1 : ℝ) ^ (k + 2) =
        (ascPochhammer ℝ (k + 2)).eval (-a) * Real.Gamma (a - (k + 2 : ℕ) + 1) /
          Real.Gamma (a + 1) :=
      eq_div_of_mul_eq hGa1_ne hpoch
    have hsub2 : ∀ n : ℕ, (a - ((k + 2 : ℕ) : ℝ) + 2) + n ≠ 0 := by
      intro n h0
      apply sub_nat_add_one_ne_zero_super ha ha_int (k + 2) (n + 1)
      push_cast at h0 ⊢
      linarith
    have hkum := Real.kummerM_eq_Gamma_mul_regularizedKummerM a hsub2 (-b * t)
    rw [hkum, hGamma_step, h1]
    field_simp [hGa1_ne, hak1_ne]
  rw [htsum]
  ring

/-- **Source erratum disproof at unit shape `a = 1` for the long-time super-CDF**: for `a = 1`,
`0 < α < 1`, and `β < t`, every `k ≥ 2` rising factorial `(-1)_k` vanishes, so for any real
sequence `F : ℕ → ℝ` substituting `F k` for `₁F₁(1, 3 - k; -b * t)` annihilates the entire `k ≥ 2`
sum and fails to equal `gammaParetoSuperCDF 1 b α β t`. -/
theorem gammaParetoSuperCDF_one_ne_unregularized_longSeries {b α β t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : β < t) (F : ℕ → ℝ) :
    gammaParetoSuperCDF 1 b α β t ≠
      -unitStep (t - β) * (α * b ^ (1 : ℝ) * t ^ ((1 : ℝ) + 1) / Real.Gamma (1 + 1)) *
          (∑' k : ℕ,
            (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) /
              (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α) * ((1 : ℝ) - (k + 2 : ℕ) + 1)) * F k) +
        unitStep (t - β) *
          (t * Real.exp (-b * t) * (b * t) ^ (1 : ℝ) / Real.Gamma (1 + 1) -
            α * β / (α - 1) * (1 - Real.regularizedUpperGamma 1 (b * t)) +
            (t - 1 / b) * (1 - Real.regularizedUpperGamma (1 + 1) (b * t)) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ (1 : ℝ) * β ^ α / Real.Gamma α) *
              t ^ ((1 : ℝ) - α + 1) * Real.regularizedKummerM 1 ((1 : ℝ) - α + 2) (-b * t)) := by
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
          (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α) * ((1 : ℝ) - (k + 2 : ℕ) + 1)) *
          F k) = 0 := by
    have hterm0 : ∀ k : ℕ,
        (β / t) ^ (k + 2) * (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) /
          (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α) * ((1 : ℝ) - (k + 2 : ℕ) + 1)) * F k = 0 := by
      intro k
      have hpoch : (ascPochhammer ℝ (k + 2)).eval (-(1 : ℝ)) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨1, by omega, by norm_num⟩
      simp [hpoch]
    simp only [hterm0, tsum_zero]
  rw [gammaParetoSuperCDF_eq_longSeries_reg_of_gt zero_lt_one hb hα0 hα_int hβ ht,
    unitStep_of_nonneg (sub_nonneg.mpr ht.le), hzero_tail, mul_zero, one_mul, zero_add]
  have hsum_tail :=
    (summable_norm_gpcSuperCDFLongTermReg zero_lt_one hb.le hα_int hβ ht.le).of_norm
  have htail_neg : (∑' k : ℕ, gpcSuperCDFLongTermReg 1 b α β t (k + 2)) < 0 := by
    have hterm_pos : ∀ k : ℕ, 0 < -gpcSuperCDFLongTermReg 1 b α β t (k + 2) := by
      intro k
      rw [gpcSuperCDFLongTermReg_def]
      have hshift : (1 : ℝ) - ((k + 2 : ℕ) : ℝ) + 2 = 1 - (k : ℝ) := by push_cast; ring
      have hk2_sub : 0 < ((k + 2 : ℕ) : ℝ) - α := by
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
        linarith
      have hpos_kum : 0 < (-1 : ℝ) ^ k *
          Real.regularizedKummerM 1 (1 - (k : ℝ)) (-b * t) := by
        have h := regularizedKummerM_one_neg_nat_pos_super k (mul_pos hb ht_pos)
        rwa [show -(b * t) = -b * t by ring] at h
      rw [hshift, show k + 2 = (k + 1) + 1 by ring, pow_succ (-1 : ℝ) (k + 1),
        pow_succ (-1 : ℝ) k]
      have hrew :
          -(-α * b ^ (1 : ℝ) * t ^ ((1 : ℝ) + 1) *
              ((β / t) ^ (k + 2) *
                ((-1 : ℝ) ^ k * (-1) * (-1) / (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
                  Real.regularizedKummerM 1 (1 - (k : ℝ)) (-b * t)))) =
            α * b ^ (1 : ℝ) * t ^ ((1 : ℝ) + 1) *
              ((β / t) ^ (k + 2) *
                (((-1 : ℝ) ^ k * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-b * t)) /
                  (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)))) := by ring
      rw [hrew]
      have hβt_pos : 0 < β / t := div_pos hβ ht_pos
      positivity
    have hpos_sum := hsum_tail.neg.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
    rw [tsum_neg] at hpos_sum
    linarith
  linarith

/-! ### Summand Sign Characterization and Source Discrepancy Disproofs -/

private lemma ascPochhammer_nonneg_of_nonneg_super {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma lt_one_ne_nat_succ_super {a : ℝ} (ha1 : a < 1) (m : ℕ) : a ≠ (m + 1 : ℝ) :=
  fun hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma five_halves_ne_nat_succ_super (m : ℕ) : (5 / 2 : ℝ) ≠ (m + 1 : ℝ) := by
  intro hm
  have h2 : (2 * m + 2 : ℕ) = 5 := by
    exact_mod_cast (by push_cast; linarith : ((2 * m + 2 : ℕ) : ℝ) = 5)
  omega

private lemma gpcSuperCDFLongTermReg_add_two_eq_neg_mul_finite_sum {a : ℝ} (ha0 : 0 < a)
    (b α β t : ℝ) (m : ℕ) :
    gpcSuperCDFLongTermReg a b α β t (m + 2) =
      -((α * b ^ a * t ^ (a + 1) * (β / t) ^ (m + 2) * Real.exp (-b * t) / Real.Gamma a) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - α))) *
        ∑ j ∈ range (m + 1),
          (b * t) ^ j / (j ! : ℝ) *
            ((ascPochhammer ℝ (m - j)).eval (1 - a) / ((m - j)! : ℝ)) := by
  have hfin :=
    Real.neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg ha0 m (b * t)
  rw [show -(b * t) = -b * t by ring] at hfin
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  have hshift : a - ((m + 2 : ℕ) : ℝ) + 2 = a - (m : ℝ) := by push_cast; ring
  have hpow : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; norm_num
  have hfact : (((m + 2)! : ℝ)) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; ring
  let D : ℝ := ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - α)
  have hmid : (-1 : ℝ) ^ m / (D * (m ! : ℝ)) * Real.regularizedKummerM a (a - (m : ℝ)) (-b * t) =
      (Real.Gamma a * D)⁻¹ *
        ((-1 : ℝ) ^ m * Real.Gamma a / (m ! : ℝ) *
          Real.regularizedKummerM a (a - (m : ℝ)) (-b * t)) := by
    have hG_cancel : (Real.Gamma a)⁻¹ * Real.Gamma a = 1 := inv_mul_cancel₀ hGa_ne
    rw [div_eq_mul_inv ((-1 : ℝ) ^ m) (D * (m ! : ℝ)), mul_inv_rev D (m ! : ℝ),
      div_eq_mul_inv ((-1 : ℝ) ^ m * Real.Gamma a) (m ! : ℝ), mul_inv_rev (Real.Gamma a) D]
    calc (-1 : ℝ) ^ m * ((m ! : ℝ)⁻¹ * D⁻¹) * Real.regularizedKummerM a (a - (m : ℝ)) (-b * t)
        = (-1 : ℝ) ^ m * ((m ! : ℝ)⁻¹ * D⁻¹) * ((Real.Gamma a)⁻¹ * Real.Gamma a) *
            Real.regularizedKummerM a (a - (m : ℝ)) (-b * t) := by rw [hG_cancel, mul_one]
      _ = (D⁻¹ * (Real.Gamma a)⁻¹) *
            ((-1 : ℝ) ^ m * Real.Gamma a * (m ! : ℝ)⁻¹ *
              Real.regularizedKummerM a (a - (m : ℝ)) (-b * t)) := by ring
  have hden : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) * (((m + 2 : ℕ) : ℝ) - α) =
      D * (m ! : ℝ) := by dsimp only [D]; ring
  rw [gpcSuperCDFLongTermReg_def, hshift, hpow, hfact, hden, hmid, hfin,
    mul_inv_rev (Real.Gamma a), div_eq_mul_inv _ D, div_eq_mul_inv _ (Real.Gamma a)]
  ring

private lemma gpcSuperCDFLongTermReg_finite_sum_pos {a b t : ℝ} (ha1 : a ≤ 1)
    (hb : 0 < b) (ht : 0 < t) (m : ℕ) :
    0 < ∑ j ∈ range (m + 1),
      (b * t) ^ j / (j ! : ℝ) *
        ((ascPochhammer ℝ (m - j)).eval (1 - a) / ((m - j)! : ℝ)) := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hbt : 0 < b * t := mul_pos hb ht
  refine sum_pos' (fun j _ ↦ ?_) ⟨m, mem_range.mpr (Nat.lt_succ_self m), ?_⟩
  · exact mul_nonneg (div_nonneg (pow_nonneg hbt.le j) (by positivity))
      (div_nonneg (ascPochhammer_nonneg_of_nonneg_super h1a _) (by positivity))
  · simp only [Nat.sub_self, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
    exact div_pos (pow_pos hbt m) (by positivity)

private lemma gpcSuperCDFLongTermReg_two_eq {a : ℝ} (ha0 : 0 < a) (b α β t : ℝ) :
    gpcSuperCDFLongTermReg a b α β t 2 =
      -((α * b ^ a * t ^ (a + 1) * (β / t) ^ 2 * (Real.exp (-b * t) / Real.Gamma a)) /
          (2 * ((2 : ℝ) - α))) := by
  have ha_nat : ∀ n : ℕ, a + n ≠ 0 := fun n ↦ by positivity
  have hsub : a - ((2 : ℕ) : ℝ) + 2 = a := by push_cast; ring
  have h2 : (-1 : ℝ) ^ 2 / (((2 : ℕ)! : ℝ) * (((2 : ℕ) : ℝ) - α)) = (2 * ((2 : ℝ) - α))⁻¹ := by
    norm_num [Nat.factorial]
  rw [gpcSuperCDFLongTermReg_def, hsub, Real.regularizedKummerM_self ha_nat (-b * t), h2,
    div_eq_mul_inv _ (2 * ((2 : ℝ) - α))]
  ring

/-- Agreement at index `k = 2` between the regularized and literal unregularized long-time
super-CDF summands for all `0 < a` with `a ≠ 1` (including positive integers `a ≥ 2`). -/
theorem gpcSuperCDFLongTermReg_two_eq_gpcSuperCDFLongTerm_two {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≠ 1) (b α β t : ℝ) :
    gpcSuperCDFLongTermReg a b α β t 2 = gpcSuperCDFLongTerm a b α β t 2 := by
  have ha_nat : ∀ n : ℕ, a + n ≠ 0 := fun n ↦ by positivity
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  have hGa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha0.ne'
  have hsub1 : a - ((2 : ℕ) : ℝ) + 1 = a - 1 := by push_cast; ring
  have hsub2 : a - ((2 : ℕ) : ℝ) + 2 = a := by push_cast; ring
  have hpoch2 : (ascPochhammer ℝ 2).eval (-a) = a * (a - 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; ring
  have hkum : Real.kummerM a a (-b * t) = Real.Gamma a * Real.regularizedKummerM a a (-b * t) :=
    Real.kummerM_eq_Gamma_mul_regularizedKummerM a ha_nat (-b * t)
  have hreg : Real.regularizedKummerM a a (-b * t) = Real.exp (-b * t) / Real.Gamma a :=
    Real.regularizedKummerM_self ha_nat (-b * t)
  have hinv : a * (a * Real.Gamma a)⁻¹ = (Real.Gamma a)⁻¹ := by field_simp [ha0.ne', hGa_ne]
  rw [gpcSuperCDFLongTermReg_def, gpcSuperCDFLongTerm_def, hsub1, hsub2, hkum, hreg, hGa1,
    hpoch2, mul_div_mul_right _ _ (sub_ne_zero.mpr ha1), mul_div_cancel₀ _ hGa_ne,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, div_eq_mul_inv (1 : ℝ), div_eq_mul_inv a,
    div_eq_mul_inv (Real.exp (-b * t)), div_eq_mul_inv (-α * b ^ a * t ^ (a + 1))]
  calc -α * b ^ a * t ^ (a + 1) *
        ((β / t) ^ 2 *
          (1 * (((2 : ℕ)! : ℝ) * ((2 : ℝ) - α))⁻¹ * (Real.exp (-b * t) * (Real.Gamma a)⁻¹)))
      = -α * b ^ a * t ^ (a + 1) * (a * (a * Real.Gamma a)⁻¹) *
          ((β / t) ^ 2 * ((((2 : ℕ)! : ℝ) * ((2 : ℝ) - α))⁻¹ * Real.exp (-b * t))) := by
        rw [hinv]; ring
    _ = -α * b ^ a * t ^ (a + 1) * (a * Real.Gamma a)⁻¹ *
          ((β / t) ^ 2 * (a * (((2 : ℕ)! : ℝ) * ((2 : ℝ) - α))⁻¹ * Real.exp (-b * t))) := by
        ring

/-- For `0 < a ≤ 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 2` with `α < k`,
the regularized `k`-th long-time super-CDF summand is strictly negative. -/
theorem gpcSuperCDFLongTermReg_neg_of_le_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) (hαk : α < k) :
    gpcSuperCDFLongTermReg a b α β t k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gpcSuperCDFLongTermReg_add_two_eq_neg_mul_finite_sum ha0]
  have hβt : 0 < β / t := div_pos hβ ht
  have hsub : 0 < ((m + 2 : ℕ) : ℝ) - α := sub_pos.mpr hαk
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (gpcSuperCDFLongTermReg_finite_sum_pos ha1 hb ht m)

/-- For `0 < a < 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 2` with `α < k`,
the unregularized `k`-th long-time super-CDF summand is strictly negative. -/
theorem gpcSuperCDFLongTerm_neg_of_lt_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) (hαk : α < k) :
    gpcSuperCDFLongTerm a b α β t k < 0 := by
  rw [← gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm ha0 (lt_one_ne_nat_succ_super ha1)]
  exact gpcSuperCDFLongTermReg_neg_of_le_one ha0 ha1.le hb hα hβ ht hk hαk

/-- For `0 < a ≤ 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 2` with `k < α`,
the regularized `k`-th long-time super-CDF summand is strictly positive. -/
theorem gpcSuperCDFLongTermReg_pos_of_le_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k)
    (hkα : (k : ℝ) < α) :
    0 < gpcSuperCDFLongTermReg a b α β t k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gpcSuperCDFLongTermReg_add_two_eq_neg_mul_finite_sum ha0]
  have hβt : 0 < β / t := div_pos hβ ht
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hden_neg :
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - α) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hkα)
  rw [← div_neg]
  exact mul_pos (div_pos (by positivity) (neg_pos.mpr hden_neg))
    (gpcSuperCDFLongTermReg_finite_sum_pos ha1 hb ht m)

/-- For `0 < a < 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 2` with `k < α`,
the unregularized `k`-th long-time super-CDF summand is strictly positive. -/
theorem gpcSuperCDFLongTerm_pos_of_lt_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k)
    (hkα : (k : ℝ) < α) :
    0 < gpcSuperCDFLongTerm a b α β t k := by
  rw [← gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm ha0 (lt_one_ne_nat_succ_super ha1)]
  exact gpcSuperCDFLongTermReg_pos_of_le_one ha0 ha1.le hb hα hβ ht hk hkα

/-- For all `0 < a`, `0 < b`, `0 < α < 2`, `0 < β`, and `0 < t`, the regularized `k = 2`
long-time super-CDF summand is strictly negative, refuting the claim of a positive first term
when `α < 2`. -/
theorem gpcSuperCDFLongTermReg_two_neg_of_lt_two {a b α β t : ℝ} (ha0 : 0 < a) (hb : 0 < b)
    (hα0 : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (ht : 0 < t) :
    gpcSuperCDFLongTermReg a b α β t 2 < 0 := by
  rw [gpcSuperCDFLongTermReg_two_eq ha0]
  have hβt : 0 < β / t := div_pos hβ ht
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  exact neg_neg_of_pos (div_pos (by positivity) (by linarith))

/-- For all `0 < a` with `a ≠ 1`, `0 < b`, `0 < α < 2`, `0 < β`, and `0 < t`, the unregularized
`k = 2` long-time super-CDF summand is strictly negative, refuting the claim of a positive first
term when `α < 2`. -/
theorem gpcSuperCDFLongTerm_two_neg_of_lt_two {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hb : 0 < b) (hα0 : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (ht : 0 < t) :
    gpcSuperCDFLongTerm a b α β t 2 < 0 := by
  rw [← gpcSuperCDFLongTermReg_two_eq_gpcSuperCDFLongTerm_two ha0 ha1]
  exact gpcSuperCDFLongTermReg_two_neg_of_lt_two ha0 hb hα0 hα2 hβ ht

/-- Concrete counterexample at `(a, b, α, β, t) = (1 / 2, 1, 1 / 4, 1, 4)` showing that the
`k = 2` first term of the long-time super-CDF series is strictly negative for `α = 1 / 4 < 2`. -/
theorem gpcSuperCDFLongTerm_two_neg_counterexample :
    gpcSuperCDFLongTerm (1 / 2) 1 (1 / 4) 1 4 2 < 0 :=
  gpcSuperCDFLongTerm_two_neg_of_lt_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Sharp repair for the `k = 2` first-term sign: for all `0 < a`, `0 < b`, `2 < α`, `0 < β`,
and `0 < t`, the regularized `k = 2` long-time super-CDF summand is strictly positive. -/
theorem gpcSuperCDFLongTermReg_two_pos_of_gt_two {a b α β t : ℝ} (ha0 : 0 < a) (hb : 0 < b)
    (hα2 : 2 < α) (hβ : 0 < β) (ht : 0 < t) :
    0 < gpcSuperCDFLongTermReg a b α β t 2 := by
  rw [gpcSuperCDFLongTermReg_two_eq ha0]
  have hα0 : 0 < α := by linarith
  have hβt : 0 < β / t := div_pos hβ ht
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  rw [← div_neg]
  exact div_pos (by positivity) (by linarith)

/-- Sharp repair for the unregularized `k = 2` first-term sign: for all `0 < a` with `a ≠ 1`,
`0 < b`, `2 < α`, `0 < β`, and `0 < t`, `gpcSuperCDFLongTerm a b α β t 2 > 0`. -/
theorem gpcSuperCDFLongTerm_two_pos_of_gt_two {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hb : 0 < b) (hα2 : 2 < α) (hβ : 0 < β) (ht : 0 < t) :
    0 < gpcSuperCDFLongTerm a b α β t 2 := by
  rw [← gpcSuperCDFLongTermReg_two_eq_gpcSuperCDFLongTerm_two ha0 ha1]
  exact gpcSuperCDFLongTermReg_two_pos_of_gt_two ha0 hb hα2 hβ ht

/-- At unit shape `a = 1`, every `k ≥ 2` unregularized long-time super-CDF summand vanishes
identically because `(-1)_k = 0`, refuting `k > α` negativity at `a = 1`. -/
theorem gpcSuperCDFLongTerm_one_eq_zero (b α β t : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    gpcSuperCDFLongTerm 1 b α β t k = 0 := by
  have hpoch : (ascPochhammer ℝ k).eval (-(1 : ℝ)) = 0 := by
    rw [ascPochhammer_eval_eq_zero_iff]
    exact ⟨1, by omega, by norm_num⟩
  rw [gpcSuperCDFLongTerm_def, hpoch]
  ring

/-- Concrete counterexample for `a = 5 / 2 > 1` with `k = 3 > 1 / 4 = α`:
`gpcSuperCDFLongTerm (5 / 2) (1 / 16) (1 / 4) 1 4 3 > 0`, refuting the unrestricted claim that
every `k > α` long-time super-CDF summand is negative. -/
theorem gpcSuperCDFLongTerm_pos_counterexample_of_gt_one :
    0 < gpcSuperCDFLongTerm (5 / 2) (1 / 16) (1 / 4) 1 4 3 := by
  have ha0 : (0 : ℝ) < 5 / 2 := by norm_num
  have hGa : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos ha0
  have hreg :=
    gpcSuperCDFLongTermReg_add_two_eq_neg_mul_finite_sum ha0 (1 / 16) (1 / 4) 1 4 1
  rw [← gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm ha0 five_halves_ne_nat_succ_super, hreg]
  have hpref_neg :
      -((1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (5 / 2 : ℝ) * (4 : ℝ) ^ ((5 / 2 : ℝ) + 1) *
          ((1 : ℝ) / 4) ^ (1 + 2) * Real.exp (-(1 / 16 : ℝ) * 4) / Real.Gamma (5 / 2) /
          (((1 + 2 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) * (((1 + 2 : ℕ) : ℝ) - 1 / 4))) < 0 :=
    neg_neg_of_pos (div_pos (by positivity) (by norm_num))
  have hsum_neg : ∑ j ∈ range (1 + 1),
      ((1 / 16 : ℝ) * 4) ^ j / (j ! : ℝ) *
        ((ascPochhammer ℝ (1 - j)).eval (1 - (5 / 2 : ℝ)) / ((1 - j)! : ℝ)) = -(5 / 4) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X]
    norm_num
  rw [hsum_neg]
  exact mul_pos_of_neg_of_neg hpref_neg (by norm_num)

/-- Regularized counterpart of `gpcSuperCDFLongTerm_pos_counterexample_of_gt_one`. -/
theorem gpcSuperCDFLongTermReg_pos_counterexample_of_gt_one :
    0 < gpcSuperCDFLongTermReg (5 / 2) (1 / 16) (1 / 4) 1 4 3 := by
  rw [gpcSuperCDFLongTermReg_eq_gpcSuperCDFLongTerm (by norm_num) five_halves_ne_nat_succ_super]
  exact gpcSuperCDFLongTerm_pos_counterexample_of_gt_one

end Papers.arxiv_2109_04038

end
