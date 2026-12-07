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

public import PaperLib.Analysis.SpecialFunctions.IncompleteBeta.Meromorphic
public import PaperLib.Analysis.SpecialFunctions.IncompleteBeta.RegularizedKummer

import Mathlib.Analysis.PSeries

/-!
# Short-Time and Long-Time Series Convergence for the Gamma-Pareto Type I Convolution

Formalization of the series convergence, reflection identities, asymptotic consecutive-term ratios,
monotonicity regime, and boundary counterexamples for the short-time and long-time Gamma-Pareto
type I convolution (GPC) algorithms of Carl A. Wesolowski, Jane Alcorn, and Geoffrey T. Tucker,
*A series acceleration algorithm for the gamma-Pareto (type I) convolution and related functions of
interest for pharmacokinetics* (`arXiv:2109.04038v2`).

## Main declarations

* **Short-time GPC summand and absolute/alternating convergence**:
  - `gpcShortTerm`, `gpcShortTerm_def`, `gpcShortTerm_zero_pos`, `abs_gpcShortTerm_pos`.
  - `abs_gpcShortTerm_succ_div_lt`, `tendsto_abs_gpcShortTerm_ratio_zero`,
    `abs_gpcShortTerm_le`, `summable_abs_gpcShortTerm`, `summable_gpcShortTerm`,
    `tsum_abs_gpcShortTerm_le_exp`, `tsum_abs_gpcShortTerm_le_exp_three_mul`.
  - `tsum_gpcShortTerm_comp_equiv`, `abs_tsum_sub_sum_gpcShortTerm_le`.
* **Euler cosecant reflection and meromorphic incomplete Beta identities**:
  - `neg_pi_div_sin_pi_mul_eq_gamma_mul_gamma`,
    `neg_pi_div_sin_pi_mul_eq_mul_gamma_mul_gamma`,
    `meromorphicIncompleteBeta_one_sub_div_eq_sub`,
    `hasSum_meromorphicIncompleteBeta_neg_div`,
    `meromorphicIncompleteBeta_neg_div_eq_rpow_mul_tsum`.
* **Long-time GPC summand, regularized Kummer continuation, ratio asymptotics, and errata**:
  - `gpcLongTerm`, `gpcLongTerm_def`, `gpcLongTermReg`, `gpcLongTermReg_def`,
    `gpcLongTermReg_eq_gpcLongTerm`.
  - `summable_norm_gpcLongTermReg`, `continuousOn_tsum_gpcLongTermReg`,
    `tendsto_gpcLongTerm_kummer_one`, `tendsto_gpcLongTerm_ratio`,
    `tendsto_gpcLongTerm_ratio_four_mul`.
  - `gpcLongTermReg_neg_of_le_one`, `gpcLongTerm_neg_of_lt_one`,
    `gpcLongTermReg_pos_of_le_one`, `gpcLongTerm_pos_of_lt_one`,
    `abs_gpcLongTermReg_succ_lt_mul`, `abs_gpcLongTermReg_succ_lt_of_add_le_one`,
    `abs_gpcLongTerm_succ_lt_of_add_le_one`.
  - `not_tendsto_gpcLongTerm_ratio_zero`, `not_tendsto_gpcLongTerm_ratio_div_inv_k`,
    `gpcLongTerm_one_eq_zero`, `not_abs_gpcLongTerm_one_succ_lt`,
    `gpcLongTerm_pos_counterexample_of_gt_one`, `gpcLongTermReg_pos_counterexample_of_gt_one`,
    `gpcLongTerm_neg_counterexample_of_gt_one`, `gpcLongTermReg_neg_counterexample_of_gt_one`,
    `abs_gpcLongTerm_one_lt_two_counterexample`,
    `abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample`,
    `abs_gpcLongTermReg_one_lt_two_of_a_gt_one_counterexample`,
    `abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample`,
    `abs_gpcLongTermReg_one_lt_two_of_alpha_gt_one_counterexample`,
    `pochhammer_inner_tsum_one_eq`, `pochhammer_inner_tsum_one_ne_mul`.

## Source correspondence

* `New_GPC_algorithm_accepted_pdflatex.tex` (`arXiv:2109.04038v2`):
  - Proof of `` intermediate identities:
    - ``: `meromorphicIncompleteBeta_one_sub_div_eq_sub`.
    - Euler cosecant reflection identities preceding ``:
      `neg_pi_div_sin_pi_mul_eq_gamma_mul_gamma`,
      `neg_pi_div_sin_pi_mul_eq_mul_gamma_mul_gamma`.
    - ``: `hasSum_meromorphicIncompleteBeta_neg_div`,
      `meromorphicIncompleteBeta_neg_div_eq_rpow_mul_tsum`.
    - `` to ``: `gpcLongTerm`, `gpcLongTermReg`,
      `gpcLongTermReg_eq_gpcLongTerm`, `pochhammer_inner_tsum_one_eq`,
      `pochhammer_inner_tsum_one_ne_mul`.
  - Post-proof sign and monotonicity discussion following ``:
    `gpcLongTermReg_neg_of_le_one`, `gpcLongTerm_neg_of_lt_one`,
    `gpcLongTermReg_pos_of_le_one`, `gpcLongTerm_pos_of_lt_one`,
    `abs_gpcLongTermReg_succ_lt_mul`, `abs_gpcLongTermReg_succ_lt_of_add_le_one`,
    `abs_gpcLongTerm_succ_lt_of_add_le_one`, and boundary counterexamples
    `gpcLongTerm_one_eq_zero`, `not_abs_gpcLongTerm_one_succ_lt`,
    `gpcLongTerm_pos_counterexample_of_gt_one`, `gpcLongTerm_neg_counterexample_of_gt_one`,
    `abs_gpcLongTerm_one_lt_two_counterexample`,
    `abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample`,
    `abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample`.
  - Appendix Subsection `Short-t GPC convergence` (``) and ``:
    `gpcShortTerm`, `gpcShortTerm_zero_pos`, `abs_gpcShortTerm_pos`,
    `abs_gpcShortTerm_succ_div_lt`, `tendsto_abs_gpcShortTerm_ratio_zero`,
    `abs_gpcShortTerm_le`, `summable_abs_gpcShortTerm`, `summable_gpcShortTerm`,
    `tsum_abs_gpcShortTerm_le_exp`, `tsum_gpcShortTerm_comp_equiv`,
    `abs_tsum_sub_sum_gpcShortTerm_le`.
  - Appendix Subsection `Long-t GPC algorithm convergence rapidity` (``) and
    Subsection `Choosing when to use the short-t and long-t algorithms` (``):
    `tsum_abs_gpcShortTerm_le_exp_three_mul`, `summable_norm_gpcLongTermReg`,
    `continuousOn_tsum_gpcLongTermReg`, `tendsto_gpcLongTerm_kummer_one`,
    `tendsto_gpcLongTerm_ratio`, `tendsto_gpcLongTerm_ratio_four_mul`,
    `not_tendsto_gpcLongTerm_ratio_zero`, `not_tendsto_gpcLongTerm_ratio_div_inv_k`.

## Formalization Notes

* **Positive-integer shape parameter `a` in `` to ``**: rewriting the
  inner Pochhammer generating series `∑_{n=0}^∞ (-b * t)^n / n! * (1 - a - n)_k` as
  `(1 - a)_k * ₁F₁(a, a - k; -b * t)` encounters nonpositive integer lower-parameter poles
  `a - k ≤ 0` of `₁F₁` and a vanishing rising factorial `(1 - a)_k = 0` when `a ∈ ℕ_{≥ 1}` and
  `k ≥ a`. At `a = 1` and `k ≥ 1`, the inner series equals `(b * t)^k * exp (-b * t)`
  (`pochhammer_inner_tsum_one_eq`), so `(1 - 1)_k * F = 0` cannot match the inner sum for any
  real value `F` when `b > 0` and `t > 0` (`pochhammer_inner_tsum_one_ne_mul`). Formulating the
  summand with `Real.regularizedKummerM` (`gpcLongTermReg`) removes all positive-integer `a`
  singularities and agrees with `gpcLongTerm` for all `a > 0` with `a ∉ ℕ_{≥ 1}`
  (`gpcLongTermReg_eq_gpcLongTerm`).
* **Asymptotic consecutive-term ratio in `` and ``**: the displayed
  ratio of the `(k + 1)`-st to `k`-th long-time summand omits the rising-factorial quotient
  `(1 - a)_{k + 1} / (1 - a)_k = k + 1 - a`, leading to the stated `β / (k * t)` decay to `0`
  (`1 / (4 * k)` at `t = 4 * β`). Retaining `(1 - a)_k` cancels the `(k + 1)` factorial factor, so
  for `a ∉ ℤ` and `α ∉ ℕ` the consecutive-term ratio converges to `β / t`
  (`tendsto_gpcLongTerm_ratio`), equal to `1 / 4` at `t = 4 * β`
  (`tendsto_gpcLongTerm_ratio_four_mul`); concrete counterexamples at
  `(a, b, α, β, t) = (1 / 2, 1, 1 / 4, 1, 4)` are recorded in
  `not_tendsto_gpcLongTerm_ratio_zero` and `not_tendsto_gpcLongTerm_ratio_div_inv_k`.
* **Parameter conditions for long-time summand signs and strict magnitude monotonicity**: the
  discussion following `` states unconditionally that terms are negative for `k > α`,
  positive for `1 ≤ k < α`, and strictly decreasing in magnitude. The sign claims hold for
  `gpcLongTermReg` when `0 < a ≤ 1` (`gpcLongTermReg_neg_of_le_one`,
  `gpcLongTermReg_pos_of_le_one`) and for `gpcLongTerm` when `0 < a < 1`, whereas `a = 1`
  annihilates `gpcLongTerm` (`gpcLongTerm_one_eq_zero`) and `a = 3 / 2 > 1` flips signs even when
  `β / t + b * β ≤ 1` (`gpcLongTerm_pos_counterexample_of_gt_one`,
  `gpcLongTerm_neg_counterexample_of_gt_one`). Strict magnitude decrease requires `0 < a ≤ 1`
  (`0 < a < 1` for `gpcLongTerm`), `0 < α < 1`, and `β / t + b * β ≤ 1`
  (`abs_gpcLongTermReg_succ_lt_of_add_le_one`, `abs_gpcLongTerm_succ_lt_of_add_le_one`), failing
  when `b * β` is large (`abs_gpcLongTerm_one_lt_two_counterexample`), at `a = 1`
  (`not_abs_gpcLongTerm_one_succ_lt`), at `a = 3 / 2` with `β / t + b * β = 3 / 8 ≤ 1`
  (`abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample`), and at `α = 19 / 10` with
  `β / t + b * β = 26 / 100 ≤ 1` (`abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample`).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### 1. Short-Time GPC Summand and Convergence -/

/-- The `n`-th series summand `(-b * t) ^ n / n! * B_{1 - β / t}(a + n, -α)` of the short-time
Gamma-Pareto type I convolution expansion. -/
def gpcShortTerm (a b α β t : ℝ) (n : ℕ) : ℝ :=
  (-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t)

/-- Defining formula for `gpcShortTerm`. -/
theorem gpcShortTerm_def (a b α β t : ℝ) (n : ℕ) :
    gpcShortTerm a b α β t n =
      (-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) := by
  rfl

private lemma one_sub_div_mem_Ioo {β t : ℝ} (hβ : 0 < β) (ht : β < t) :
    1 - β / t ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht_pos : 0 < t := hβ.trans ht
  exact ⟨sub_pos.mpr ((div_lt_one ht_pos).mpr ht), sub_lt_self 1 (div_pos hβ ht_pos)⟩

private lemma gpcShortTerm_zero_eq (a b α β t : ℝ) :
    gpcShortTerm a b α β t 0 = Real.meromorphicIncompleteBeta a (-α) (1 - β / t) := by
  simp [gpcShortTerm_def]

/-- For `0 < a` and `0 < β < t`, the initial (`n = 0`) short-time GPC summand is strictly
positive. -/
theorem gpcShortTerm_zero_pos {a : ℝ} (ha : 0 < a) (b α : ℝ) {β t : ℝ} (hβ : 0 < β)
    (ht : β < t) :
    0 < gpcShortTerm a b α β t 0 := by
  have hz := one_sub_div_mem_Ioo hβ ht
  rw [gpcShortTerm_zero_eq]
  exact Real.meromorphicIncompleteBeta_pos ha (-α) hz.1 hz.2

private lemma abs_gpcShortTerm_eq {a : ℝ} (ha : 0 < a) (b α : ℝ) {β t : ℝ} (hβ : 0 < β)
    (ht : β < t) (n : ℕ) :
    |gpcShortTerm a b α β t n| =
      (|b| * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) := by
  have ht_pos : 0 < t := hβ.trans ht
  have han : 0 < a + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz := one_sub_div_mem_Ioo hβ ht
  have hib_pos : 0 < Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) :=
    Real.meromorphicIncompleteBeta_pos han (-α) hz.1 hz.2
  rw [gpcShortTerm_def, abs_mul, abs_div, abs_pow, abs_mul, abs_neg,
    abs_of_pos ht_pos, abs_of_pos (by positivity : 0 < (n ! : ℝ)), abs_of_pos hib_pos]

/-- For `0 < a`, `0 < b`, and `0 < β < t`, every short-time GPC summand has strictly positive
absolute value. -/
theorem abs_gpcShortTerm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    0 < |gpcShortTerm a b α β t n| := by
  have ht_pos : 0 < t := hβ.trans ht
  have han : 0 < a + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz := one_sub_div_mem_Ioo hβ ht
  rw [abs_gpcShortTerm_eq ha b α hβ ht n, abs_of_pos hb]
  exact mul_pos (div_pos (pow_pos (mul_pos hb ht_pos) n) (by positivity))
    (Real.meromorphicIncompleteBeta_pos han (-α) hz.1 hz.2)

/-- Strict consecutive-term ratio bound
`|gpcShortTerm a b α β t (n + 1)| / |gpcShortTerm a b α β t n| < b * (t - β) / (n + 1)`
for `0 < a`, `0 < b`, and `0 < β < t`. -/
theorem abs_gpcShortTerm_succ_div_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    |gpcShortTerm a b α β t (n + 1)| / |gpcShortTerm a b α β t n| <
      b * (t - β) / ((n : ℝ) + 1) := by
  have ht_pos : 0 < t := hβ.trans ht
  have han : 0 < a + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz := one_sub_div_mem_Ioo hβ ht
  have hib_step : Real.meromorphicIncompleteBeta (a + (n + 1 : ℕ)) (-α) (1 - β / t) <
      (1 - β / t) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) := by
    rw [Nat.cast_succ, ← add_assoc]
    exact Real.meromorphicIncompleteBeta_add_one_lt_mul han (-α) hz.1 hz.2
  have hden_pos : 0 < |gpcShortTerm a b α β t n| := abs_gpcShortTerm_pos ha hb α hβ ht n
  rw [div_lt_iff₀ hden_pos, abs_gpcShortTerm_eq ha b α hβ ht (n + 1),
    abs_gpcShortTerm_eq ha b α hβ ht n, abs_of_pos hb]
  have hpow_pos : 0 < (b * t) ^ (n + 1) / ((n + 1)! : ℝ) := by positivity
  calc (b * t) ^ (n + 1) / ((n + 1)! : ℝ) *
        Real.meromorphicIncompleteBeta (a + (n + 1 : ℕ)) (-α) (1 - β / t)
      < (b * t) ^ (n + 1) / ((n + 1)! : ℝ) *
          ((1 - β / t) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t)) :=
        mul_lt_mul_of_pos_left hib_step hpow_pos
    _ = b * (t - β) / ((n : ℝ) + 1) *
          ((b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t)) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ht_pos.ne', hn_ne, hn1_ne]

/-- For `0 < a`, `0 < b`, and `0 < β < t`, the absolute consecutive-term ratio of the short-time
GPC series tends to `0` as `n → ∞`. -/
theorem tendsto_abs_gpcShortTerm_ratio_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ)
    {β t : ℝ} (hβ : 0 < β) (ht : β < t) :
    Filter.Tendsto
      (fun n : ℕ ↦ |gpcShortTerm a b α β t (n + 1)| / |gpcShortTerm a b α β t n|)
      Filter.atTop (nhds 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ b * (t - β) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun n ↦ (abs_gpcShortTerm_succ_div_lt ha hb α hβ ht n).le)

private lemma meromorphicIncompleteBeta_add_nat_le_pow_mul {a : ℝ} (ha : 0 < a) (b_param : ℝ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) :
    Real.meromorphicIncompleteBeta (a + n) b_param z ≤
      z ^ n * Real.meromorphicIncompleteBeta a b_param z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : 0 < a + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep := (Real.meromorphicIncompleteBeta_add_one_lt_mul han b_param hz0 hz1).le
    calc Real.meromorphicIncompleteBeta (a + (n + 1 : ℕ)) b_param z
        = Real.meromorphicIncompleteBeta (a + n + 1) b_param z := by rw [Nat.cast_succ, add_assoc]
      _ ≤ z * Real.meromorphicIncompleteBeta (a + n) b_param z := hstep
      _ ≤ z * (z ^ n * Real.meromorphicIncompleteBeta a b_param z) :=
          mul_le_mul_of_nonneg_left ih hz0.le
      _ = z ^ (n + 1) * Real.meromorphicIncompleteBeta a b_param z := by rw [pow_succ']; ring

/-- Termwise factorial-power bound
`|gpcShortTerm a b α β t n| ≤ gpcShortTerm a b α β t 0 * ((b * (t - β)) ^ n / n!)`
for `0 < a`, `0 ≤ b`, and `0 < β < t`. -/
theorem abs_gpcShortTerm_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    |gpcShortTerm a b α β t n| ≤
      gpcShortTerm a b α β t 0 * ((b * (t - β)) ^ n / (n ! : ℝ)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hz := one_sub_div_mem_Ioo hβ ht
  have hib := meromorphicIncompleteBeta_add_nat_le_pow_mul ha (-α) hz.1 hz.2 n
  rw [abs_gpcShortTerm_eq ha b α hβ ht n, abs_of_nonneg hb, gpcShortTerm_zero_eq]
  have hbt : b * t * (1 - β / t) = b * (t - β) := by
    field_simp [ht_pos.ne']
  calc (b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t)
      ≤ (b * t) ^ n / (n ! : ℝ) *
          ((1 - β / t) ^ n * Real.meromorphicIncompleteBeta a (-α) (1 - β / t)) :=
        mul_le_mul_of_nonneg_left hib (by positivity)
    _ = Real.meromorphicIncompleteBeta a (-α) (1 - β / t) *
          ((b * t * (1 - β / t)) ^ n / (n ! : ℝ)) := by
        rw [mul_pow (b * t) (1 - β / t) n]; ring
    _ = Real.meromorphicIncompleteBeta a (-α) (1 - β / t) * ((b * (t - β)) ^ n / (n ! : ℝ)) := by
        rw [hbt]

/-- Absolute summability of the short-time GPC series for `0 < a`, arbitrary `b α : ℝ`, and
`0 < β < t`. -/
theorem summable_abs_gpcShortTerm {a : ℝ} (ha : 0 < a) (b α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) :
    Summable fun n : ℕ ↦ |gpcShortTerm a b α β t n| := by
  have hmaj : Summable fun n : ℕ ↦
      gpcShortTerm a |b| α β t 0 * ((|b| * (t - β)) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (|b| * (t - β))).mul_left (gpcShortTerm a |b| α β t 0)
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) hmaj
  have heq : |gpcShortTerm a b α β t n| = |gpcShortTerm a |b| α β t n| := by
    rw [abs_gpcShortTerm_eq ha b α hβ ht n, abs_gpcShortTerm_eq ha |b| α hβ ht n, abs_abs]
  rw [heq]
  exact abs_gpcShortTerm_le ha (abs_nonneg b) α hβ ht n

/-- Summability of the short-time GPC series for `0 < a`, arbitrary `b α : ℝ`, and `0 < β < t`. -/
theorem summable_gpcShortTerm {a : ℝ} (ha : 0 < a) (b α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) :
    Summable fun n : ℕ ↦ gpcShortTerm a b α β t n :=
  (summable_abs_gpcShortTerm ha b α hβ ht).of_abs

/-- Exponential majorant
`∑' n, |gpcShortTerm a b α β t n| ≤ gpcShortTerm a b α β t 0 * exp (b * (t - β))`
for `0 < a`, `0 ≤ b`, and `0 < β < t`. -/
theorem tsum_abs_gpcShortTerm_le_exp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) :
    (∑' n : ℕ, |gpcShortTerm a b α β t n|) ≤
      gpcShortTerm a b α β t 0 * Real.exp (b * (t - β)) := by
  have hexp : HasSum (fun n : ℕ ↦ (b * (t - β)) ^ n / (n ! : ℝ)) (Real.exp (b * (t - β))) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      NormedSpace.expSeries_div_hasSum_exp (b * (t - β))
  have hmaj : HasSum
      (fun n : ℕ ↦ gpcShortTerm a b α β t 0 * ((b * (t - β)) ^ n / (n ! : ℝ)))
      (gpcShortTerm a b α β t 0 * Real.exp (b * (t - β))) :=
    hexp.mul_left (gpcShortTerm a b α β t 0)
  rw [← hmaj.tsum_eq]
  exact (summable_abs_gpcShortTerm ha b α hβ ht).tsum_le_tsum
    (abs_gpcShortTerm_le ha hb α hβ ht) hmaj.summable

/-- Uniform exponential majorant
`∑' n, |gpcShortTerm a b α β t n| ≤ gpcShortTerm a b α β t 0 * exp (3 * b * β)`
across the short-time switching window `β < t ≤ 4 * β` for `0 < a` and `0 ≤ b`. -/
theorem tsum_abs_gpcShortTerm_le_exp_three_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (α : ℝ)
    {β t : ℝ} (hβ : 0 < β) (ht : β < t) (ht4 : t ≤ 4 * β) :
    (∑' n : ℕ, |gpcShortTerm a b α β t n|) ≤
      gpcShortTerm a b α β t 0 * Real.exp (3 * b * β) := by
  have h0_pos : 0 < gpcShortTerm a b α β t 0 := gpcShortTerm_zero_pos ha b α hβ ht
  have hexp_le : Real.exp (b * (t - β)) ≤ Real.exp (3 * b * β) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (tsum_abs_gpcShortTerm_le_exp ha hb α hβ ht).trans
    (mul_le_mul_of_nonneg_left hexp_le h0_pos.le)

/-- Permutation invariance of the absolutely convergent short-time GPC infinite sum under any
bijection `σ : ℕ ≃ ℕ` when `0 < a` and `0 < β < t`. -/
theorem tsum_gpcShortTerm_comp_equiv {a : ℝ} (ha : 0 < a) (b α : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : β < t) (σ : ℕ ≃ ℕ) :
    (∑' n : ℕ, gpcShortTerm a b α β t (σ n)) = ∑' n : ℕ, gpcShortTerm a b α β t n :=
  (σ.hasSum_iff.mpr (summable_gpcShortTerm ha b α hβ ht).hasSum).tsum_eq

private lemma abs_tsum_alternating_le_zero {f : ℕ → ℝ} (hfa : Antitone f) (hfs : Summable f) :
    |∑' k : ℕ, (-1 : ℝ) ^ k * f k| ≤ f 0 := by
  have htend : Tendsto (fun m ↦ ∑ i ∈ range m, (-1 : ℝ) ^ i * f i) atTop
      (𝓝 (∑' i : ℕ, (-1 : ℝ) ^ i * f i)) :=
    hfs.alternating.hasSum.tendsto_sum_nat
  have hlow := hfa.alternating_series_le_tendsto htend 0
  have hupp := hfa.tendsto_le_alternating_series htend 0
  simp only [mul_zero, range_zero, sum_empty, zero_add, range_one, sum_singleton, pow_zero,
    one_mul] at hlow hupp
  exact abs_le.mpr ⟨by linarith, hupp⟩

private lemma abs_tsum_sub_sum_alternating_le {f : ℕ → ℝ} (hf : Summable fun n ↦ |f n|)
    (hsign : ∀ n : ℕ, f n = (-1 : ℝ) ^ n * |f n|) (N : ℕ)
    (hanti : Antitone fun k : ℕ ↦ |f (k + (N + 1))|) :
    |(∑' n : ℕ, f n) - ∑ n ∈ range (N + 1), f n| ≤ |f (N + 1)| := by
  have hg_sum : Summable (fun k : ℕ ↦ |f (k + (N + 1))|) :=
    (summable_nat_add_iff (N + 1)).mpr hf
  have hsplit := hf.of_abs.sum_add_tsum_nat_add (N + 1)
  have hhas : HasSum (fun k : ℕ ↦ f (k + (N + 1)))
      ((-1 : ℝ) ^ (N + 1) * ∑' k : ℕ, (-1 : ℝ) ^ k * |f (k + (N + 1))|) := by
    refine (hg_sum.alternating.hasSum.mul_left ((-1 : ℝ) ^ (N + 1))).congr_fun fun k ↦ ?_
    conv_lhs => rw [hsign (k + (N + 1)), pow_add]
    ring
  rw [(eq_sub_of_add_eq' hsplit).symm, hhas.tsum_eq, abs_mul, abs_neg_one_pow, one_mul]
  simpa [Nat.zero_add] using abs_tsum_alternating_le_zero hanti hg_sum

/-- Alternating-series remainder bound for the short-time GPC expansion: once
`b * (t - β) ≤ N + 2`, truncating after `N` terms incurs absolute error at most
`|gpcShortTerm a b α β t (N + 1)|`. -/
theorem abs_tsum_sub_sum_gpcShortTerm_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ)
    {β t : ℝ} (hβ : 0 < β) (ht : β < t) {N : ℕ} (hN : b * (t - β) ≤ (N : ℝ) + 2) :
    |(∑' n : ℕ, gpcShortTerm a b α β t n) -
        ∑ n ∈ Finset.range (N + 1), gpcShortTerm a b α β t n| ≤
      |gpcShortTerm a b α β t (N + 1)| := by
  refine abs_tsum_sub_sum_alternating_le (summable_abs_gpcShortTerm ha b α hβ ht) (fun n ↦ ?_) N
    (antitone_nat_of_succ_le fun k ↦ ?_)
  · rw [abs_gpcShortTerm_eq ha b α hβ ht n, gpcShortTerm_def, abs_of_pos hb,
      show (-b * t : ℝ) = (-1 : ℝ) * (b * t) by ring, mul_pow]
    ring
  · have hpos := abs_gpcShortTerm_pos ha hb α hβ ht (k + (N + 1))
    have hratio : |gpcShortTerm a b α β t (k + 1 + (N + 1))| /
        |gpcShortTerm a b α β t (k + (N + 1))| < b * (t - β) / (((k + (N + 1) : ℕ) : ℝ) + 1) := by
      rw [show k + 1 + (N + 1) = (k + (N + 1)) + 1 by omega]
      exact abs_gpcShortTerm_succ_div_lt ha hb α hβ ht (k + (N + 1))
    have hbound : b * (t - β) / (((k + (N + 1) : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_le_one hpos).mp (hratio.le.trans hbound)

/-! ### 2. Euler Cosecant Reflection and Meromorphic Incomplete Beta Identities -/

private lemma sin_pi_mul_ne_zero {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    Real.sin (Real.pi * α) ≠ 0 := by
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hkeq : α = k := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    exact mul_left_cancel₀ hpi (by linarith)
  exact hα k hkeq

private lemma gamma_neg_mul_gamma_add_one_mul_sin {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    Real.Gamma (-α) * Real.Gamma (α + 1) * Real.sin (Real.pi * α) = -Real.pi := by
  have hsin : Real.sin (Real.pi * α) ≠ 0 := sin_pi_mul_ne_zero hα
  have hrefl := Real.Gamma_mul_Gamma_one_sub (-α)
  rw [show 1 - -α = α + 1 by ring, mul_neg, Real.sin_neg, div_neg] at hrefl
  rw [hrefl, neg_mul, div_mul_cancel₀ _ hsin]

/-- Euler reflection identity `-π / sin(π * α) = Γ(-α) * Γ(α + 1)` away from integer poles
`α ∉ ℤ`. -/
theorem neg_pi_div_sin_pi_mul_eq_gamma_mul_gamma {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    -Real.pi / Real.sin (Real.pi * α) = Real.Gamma (-α) * Real.Gamma (α + 1) := by
  rw [div_eq_iff (sin_pi_mul_ne_zero hα), gamma_neg_mul_gamma_add_one_mul_sin hα]

/-- Shifted Euler reflection identity `-π / sin(π * α) = α * Γ(-α) * Γ(α)` away from integer
poles `α ∉ ℤ`. -/
theorem neg_pi_div_sin_pi_mul_eq_mul_gamma_mul_gamma {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    -Real.pi / Real.sin (Real.pi * α) = α * Real.Gamma (-α) * Real.Gamma α := by
  have hα0 : α ≠ 0 := by simpa using hα 0
  rw [neg_pi_div_sin_pi_mul_eq_gamma_mul_gamma hα, Real.Gamma_add_one hα0]
  ring

/-- Meromorphic incomplete Beta reflection identity
`B_{1 - β / t}(a + n, -α) = Γ(-α) * Γ(a + n) / Γ(a + n - α) - B_{β / t}(-α, a + n)`
for `0 < a`, `α ∉ ℤ`, and `0 < β < t`. -/
theorem meromorphicIncompleteBeta_one_sub_div_eq_sub {a α β t : ℝ} (ha : 0 < a)
    (hα : ∀ k : ℤ, α ≠ k) (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) =
      Real.Gamma (-α) * Real.Gamma (a + n) / Real.Gamma (a + n - α) -
        Real.meromorphicIncompleteBeta (-α) (a + n) (β / t) := by
  have han : ∀ m : ℕ, (a + n) + m ≠ 0 := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hneg_α : ∀ k : ℤ, -α ≠ k := fun k hk ↦
    hα (-k) (by push_cast; linarith)
  have hz := one_sub_div_mem_Ioo hβ ht
  have hrefl := Real.meromorphicIncompleteBeta_add_meromorphicIncompleteBeta_one_sub han hneg_α hz
  rw [show 1 - (1 - β / t) = β / t by ring,
    show a + (n : ℝ) + -α = a + n - α by ring,
    mul_comm (Real.Gamma (a + n)) (Real.Gamma (-α))] at hrefl
  linarith

/-- Binomial power-series expansion of `Real.meromorphicIncompleteBeta (-α) (a + n) (β / t)`
in `HasSum` form for `α ∉ ℕ` and `0 < β < t`. -/
theorem hasSum_meromorphicIncompleteBeta_neg_div (a : ℝ) {α β t : ℝ} (hα : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        (β / t) ^ (-α) *
          ((β / t) ^ k * (ascPochhammer ℝ k).eval (1 - a - n) / ((k ! : ℝ) * ((k : ℝ) - α))))
      (Real.meromorphicIncompleteBeta (-α) (a + n) (β / t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hneg_α : ∀ k : ℕ, -α + k ≠ 0 := fun k hk ↦ hα k (by linarith)
  have hz_abs : |β / t| < 1 := by
    rw [abs_of_pos (div_pos hβ ht_pos)]
    exact (div_lt_one ht_pos).mpr ht
  refine (Real.hasSum_meromorphicIncompleteBeta_series hneg_α (a + n) hz_abs).congr_fun fun k ↦ ?_
  rw [show 1 - (a + (n : ℝ)) = 1 - a - n by ring, show -α + (k : ℝ) = (k : ℝ) - α by ring]
  ring

/-- Power-series identity
`B_{β / t}(-α, a + n) = (β / t) ^ (-α) * ∑' k, (β / t) ^ k * (1 - a - n)_k / (k! * (k - α))`
for `α ∉ ℕ` and `0 < β < t`. -/
theorem meromorphicIncompleteBeta_neg_div_eq_rpow_mul_tsum (a : ℝ) {α β t : ℝ} (hα : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    Real.meromorphicIncompleteBeta (-α) (a + n) (β / t) =
      (β / t) ^ (-α) *
        ∑' k : ℕ, (β / t) ^ k * (ascPochhammer ℝ k).eval (1 - a - n) /
          ((k ! : ℝ) * ((k : ℝ) - α)) := by
  rw [← (hasSum_meromorphicIncompleteBeta_neg_div a hα hβ ht n).tsum_eq, tsum_mul_left]

/-! ### 3. Long-Time GPC Summand, Regularized Kummer Continuation, Ratio Limit, and Errata -/

/-- The `k`-th series summand
`-(α * b ^ a / Γ(a)) * t ^ (a - 1) * ((β / t) ^ k * (1 - a)_k / (k! * (k - α)))`
multiplied by `₁F₁(a; a - k; -b * t)` in the unregularized long-time GPC expansion. -/
def gpcLongTerm (a b α β t : ℝ) (k : ℕ) : ℝ :=
  -(α * b ^ a / Real.Gamma a) * t ^ (a - 1) *
    ((β / t) ^ k * (ascPochhammer ℝ k).eval (1 - a) / ((k ! : ℝ) * ((k : ℝ) - α)) *
      Real.kummerM a (a - k) (-b * t))

/-- Defining formula for `gpcLongTerm`. -/
theorem gpcLongTerm_def (a b α β t : ℝ) (k : ℕ) :
    gpcLongTerm a b α β t k =
      -(α * b ^ a / Real.Gamma a) * t ^ (a - 1) *
        ((β / t) ^ k * (ascPochhammer ℝ k).eval (1 - a) / ((k ! : ℝ) * ((k : ℝ) - α)) *
          Real.kummerM a (a - k) (-b * t)) := by
  rfl

/-- Regularized `k`-th summand
`-(α * b ^ a) * t ^ (a - 1) * ((β / t) ^ k * (-1) ^ k / (k! * (k - α)) * ₁F̃₁(a; a - k; -b * t))`
of the long-time Gamma-Pareto type I convolution expansion, analytic across positive integer
shape parameters `a ∈ ℕ_{≥ 1}`. -/
def gpcLongTermReg (a b α β t : ℝ) (k : ℕ) : ℝ :=
  -(α * b ^ a) * t ^ (a - 1) *
    ((β / t) ^ k * (-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
      Real.regularizedKummerM a (a - k) (-b * t))

/-- Defining formula for `gpcLongTermReg`. -/
theorem gpcLongTermReg_def (a b α β t : ℝ) (k : ℕ) :
    gpcLongTermReg a b α β t k =
      -(α * b ^ a) * t ^ (a - 1) *
        ((β / t) ^ k * (-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
          Real.regularizedKummerM a (a - k) (-b * t)) := by
  rfl

/-- When `0 < a` and `a ≠ m + 1` for every `m : ℕ`, the regularized long-time summand
`gpcLongTermReg` agrees termwise with the unregularized summand `gpcLongTerm`. -/
theorem gpcLongTermReg_eq_gpcLongTerm {a : ℝ} (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ))
    (b α β t : ℝ) (k : ℕ) :
    gpcLongTermReg a b α β t k = gpcLongTerm a b α β t k := by
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hbridge :=
    Real.neg_one_pow_mul_gamma_mul_regularizedKummerM_eq_kummerM ha ha_int k (-b * t)
  have hdiv : (-1 : ℝ) ^ k * Real.regularizedKummerM a (a - k) (-b * t) =
      (ascPochhammer ℝ k).eval (1 - a) * Real.kummerM a (a - k) (-b * t) / Real.Gamma a :=
    (eq_div_iff hGa_ne).mpr (by linear_combination hbridge)
  rw [gpcLongTermReg_def]
  calc -(α * b ^ a) * t ^ (a - 1) *
        ((β / t) ^ k * (-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
          Real.regularizedKummerM a (a - k) (-b * t))
      = -(α * b ^ a) * t ^ (a - 1) * ((β / t) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
          ((-1 : ℝ) ^ k * Real.regularizedKummerM a (a - k) (-b * t))) := by ring
    _ = gpcLongTerm a b α β t k := by rw [hdiv, gpcLongTerm_def]; ring

private lemma exists_nat_div_sub_bound_of_forall_nat {α : ℝ} (hα : ∀ m : ℕ, α ≠ m) :
    ∃ C_α > 0, ∀ m : ℕ, 1 ≤ m → 1 / |(m : ℝ) - α| ≤ C_α / (m : ℝ) := by
  let M : ℕ := 2 * (⌈|α|⌉₊ + 1)
  let C_α : ℝ := 2 + ∑ i ∈ range M, (i : ℝ) / |(i : ℝ) - α|
  have hsum_nn : 0 ≤ ∑ i ∈ range M, (i : ℝ) / |(i : ℝ) - α| :=
    sum_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg i) (abs_nonneg _)
  have hC_pos : 0 < C_α := by dsimp only [C_α]; linarith
  refine ⟨C_α, hC_pos, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub_ne : (m : ℝ) - α ≠ 0 := sub_ne_zero.mpr (hα m).symm
  have habs_pos : 0 < |(m : ℝ) - α| := abs_pos.mpr hsub_ne
  rw [div_le_div_iff₀ habs_pos hm_pos, one_mul]
  suffices hdiv : (m : ℝ) / |(m : ℝ) - α| ≤ C_α by
    exact (div_le_iff₀ habs_pos).mp hdiv
  rcases le_or_gt M m with hMm | hmM
  · have hα_le : |α| ≤ (⌈|α|⌉₊ : ℝ) := Nat.le_ceil |α|
    have hM_le : (M : ℝ) ≤ m := by exact_mod_cast hMm
    have hM_def : (M : ℝ) = 2 * ((⌈|α|⌉₊ : ℝ) + 1) := by dsimp only [M]; push_cast; ring
    have htri : (m : ℝ) - |α| ≤ |(m : ℝ) - α| := by
      simpa [abs_of_pos hm_pos] using abs_sub_abs_le_abs_sub (m : ℝ) α
    have hden_ge : (m : ℝ) / 2 ≤ |(m : ℝ) - α| := by linarith
    refine (div_le_div_of_nonneg_left hm_pos.le (by linarith) hden_ge).trans ?_
    rw [show (m : ℝ) / ((m : ℝ) / 2) = 2 by field_simp [hm_pos.ne']]
    dsimp only [C_α]; linarith
  · have hle_sum := single_le_sum (f := fun i : ℕ ↦ (i : ℝ) / |(i : ℝ) - α|)
      (fun i _ ↦ div_nonneg (Nat.cast_nonneg i) (abs_nonneg _)) (mem_range.mpr hmM)
    dsimp only [C_α]; linarith

private lemma exists_summable_majorant_gpcLongTermReg_Icc {a b α β B : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (hB : β ≤ B) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ t ∈ Set.Icc β B, ‖gpcLongTermReg a b α β t (k + 1)‖ ≤ u k := by
  have hB_pos : 0 < B := hβ.trans_le hB
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  obtain ⟨C_α, hCα_pos, hCα⟩ := exists_nat_div_sub_bound_of_forall_nat hα
  obtain ⟨C_K, hCK_pos, hCK⟩ :=
    Real.exists_abs_regularizedKummerM_neg_le_rpow ha (U := b * B) (by positivity)
  let K_t : ℝ := max (β ^ (a - 1)) (B ^ (a - 1))
  have hKt_pos : 0 < K_t := lt_of_lt_of_le (Real.rpow_pos_of_pos hβ (a - 1)) (le_max_left _ _)
  let δ : ℝ := min a (1 / 2)
  have hδ_pos : 0 < δ := lt_min ha (by norm_num)
  let M_const : ℝ := (|α * b ^ a| / Real.Gamma a) * K_t * C_α * C_K
  let u : ℕ → ℝ := fun k ↦ M_const * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ))
  have hu_sum : Summable u :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith))).mul_left M_const
  refine ⟨u, hu_sum, fun k t ⟨htβ, htB⟩ ↦ ?_⟩
  have ht_pos : 0 < t := hβ.trans_le htβ
  have ht_pow_le : t ^ (a - 1) ≤ K_t := by
    rcases le_or_gt 0 (a - 1) with ha1 | ha1
    · exact (Real.rpow_le_rpow ht_pos.le htB ha1).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hβ htβ ha1.le).trans (le_max_left _ _)
  have hratio_le : (β / t) ^ (k + 1) ≤ 1 :=
    pow_le_one₀ (div_nonneg hβ.le ht_pos.le) ((div_le_one ht_pos).mpr htβ)
  have hbt_mem : b * t ∈ Set.Icc (0 : ℝ) (b * B) :=
    ⟨mul_nonneg hb ht_pos.le, mul_le_mul_of_nonneg_left htB hb⟩
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hK_bound := hCK (k + 1) hk1 (b * t) hbt_mem
  rw [show -(b * t) = -b * t by ring] at hK_bound
  have hα_bound := hCα (k + 1) hk1
  have hrewrite : gpcLongTermReg a b α β t (k + 1) =
      -(α * b ^ a / Real.Gamma a) * t ^ (a - 1) * (β / t) ^ (k + 1) *
        (1 / (((k + 1 : ℕ) : ℝ) - α)) *
        ((-1 : ℝ) ^ (k + 1) * Real.Gamma a / (((k + 1)! : ℝ)) *
          Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)) := by
    rw [gpcLongTermReg_def]
    field_simp [hGa_pos.ne']
  rw [Real.norm_eq_abs, hrewrite, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_div,
    abs_of_pos hGa_pos, abs_of_pos (Real.rpow_pos_of_pos ht_pos (a - 1)),
    abs_of_pos (pow_pos (div_pos hβ ht_pos) (k + 1)), abs_one_div]
  have hprod1 : |α * b ^ a| / Real.Gamma a * t ^ (a - 1) * (β / t) ^ (k + 1) ≤
      |α * b ^ a| / Real.Gamma a * K_t :=
    (mul_le_mul_of_nonneg_left hratio_le (by positivity)).trans
      ((mul_one _).le.trans (mul_le_mul_of_nonneg_left ht_pow_le (by positivity)))
  have hprod2 : (1 / |((k + 1 : ℕ) : ℝ) - α|) *
      |(-1 : ℝ) ^ (k + 1) * Real.Gamma a / (((k + 1)! : ℝ)) *
        Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)| ≤
      (C_α * C_K) * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ)) := by
    refine (mul_le_mul hα_bound hK_bound (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_add hk_pos 1 δ, Real.rpow_one]; ring
  refine (le_of_eq (by ring)).trans ((mul_le_mul hprod1 hprod2 (by positivity)
    (by positivity)).trans_eq ?_)
  dsimp only [u, M_const]; ring

/-- Norm summability of the regularized long-time GPC series `∑_{k ≥ 1} gpcLongTermReg a b α β t k`
for all `t ≥ β` (including at the boundary `t = β`) when `0 < a`, `0 ≤ b`, `α ∉ ℕ`, and `0 < β`. -/
theorem summable_norm_gpcLongTermReg {a b α β t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) :
    Summable fun k : ℕ ↦ ‖gpcLongTermReg a b α β t (k + 1)‖ := by
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_gpcLongTermReg_Icc ha hb hα hβ ht
  exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _)
    (fun k ↦ hu_le k t ⟨ht, le_rfl⟩) hu_sum

/-- Continuity of the regularized long-time infinite sum
`t ↦ ∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)` on `[β, ∞)` for `0 < a`, `0 ≤ b`, `α ∉ ℕ`,
and `0 < β`. -/
theorem continuousOn_tsum_gpcLongTermReg {a b α β : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) :
    ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) (Set.Ici β) := by
  intro t₀ ht₀
  have hβt₀ : β ≤ t₀ := ht₀
  let B : ℝ := t₀ + 1
  have hβB : β ≤ B := by dsimp only [B]; linarith
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_gpcLongTermReg_Icc ha hb hα hβ hβB
  have hcont_term : ∀ k : ℕ,
      ContinuousOn (fun t : ℝ ↦ gpcLongTermReg a b α β t (k + 1)) (Set.Icc β B) := by
    intro k
    have ht_ne : ∀ t ∈ Set.Icc β B, t ≠ 0 := fun t ht ↦ (hβ.trans_le ht.1).ne'
    have hc1 : ContinuousOn (fun t : ℝ ↦ -(α * b ^ a) * t ^ (a - 1)) (Set.Icc β B) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ht_ne t ht))
    have hc2 : ContinuousOn (fun t : ℝ ↦ (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
        (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α))) (Set.Icc β B) :=
      (((continuousOn_const.div continuousOn_id ht_ne).pow (k + 1)).mul
        continuousOn_const).div_const _
    have hc3 : ContinuousOn
        (fun t : ℝ ↦ Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)) (Set.Icc β B) :=
      ((Real.continuous_regularizedKummerM a (a - (k + 1 : ℕ))).comp
        (continuous_const.mul continuous_id)).continuousOn
    exact (hc1.mul (hc2.mul hc3)).congr fun t _ ↦ gpcLongTermReg_def a b α β t (k + 1)
  have hcont_Icc := continuousOn_tsum hcont_term hu_sum fun k t ht ↦ hu_le k t ht
  have hnhds : Set.Icc β B ∈ nhdsWithin t₀ (Set.Ici β) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio B, Iio_mem_nhds (by dsimp only [B]; linarith), fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
  exact (hcont_Icc t₀ ⟨hβt₀, by dsimp only [B]; linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Large-`k` Kummer factor limit `lim_{k → ∞} ₁F₁(a; a - k; -b * t) = 1` for `a ∉ ℤ` and
all `b, t : ℝ`. -/
theorem tendsto_gpcLongTerm_kummer_one {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) (b t : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ Real.kummerM a (a - k) (-b * t)) Filter.atTop (nhds 1) :=
  Real.tendsto_kummerM_sub_natCast ha (-b * t)

/-- Consecutive-term ratio limit
`lim_{k → ∞} gpcLongTerm a b α β t (k + 1) / gpcLongTerm a b α β t k = β / t`
for `0 < a`, `a ∉ ℤ`, `0 < b`, `0 < α`, `α ∉ ℕ`, `0 < β`, and `0 < t`. -/
theorem tendsto_gpcLongTerm_ratio {a b α β t : ℝ} (ha : 0 < a) (ha_int : ∀ m : ℤ, a ≠ m)
    (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : 0 < t) :
    Filter.Tendsto
      (fun k : ℕ ↦ gpcLongTerm a b α β t (k + 1) / gpcLongTerm a b α β t k)
      Filter.atTop (nhds (β / t)) := by
  have hpref_ne : -(α * b ^ a / Real.Gamma a) * t ^ (a - 1) ≠ 0 := by
    have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hpos : 0 < α * b ^ a / Real.Gamma a :=
      div_pos (mul_pos hα (Real.rpow_pos_of_pos hb a)) hGa_pos
    exact mul_ne_zero (neg_ne_zero.mpr hpos.ne') (Real.rpow_pos_of_pos ht (a - 1)).ne'
  have hβt_ne : β / t ≠ 0 := (div_pos hβ ht).ne'
  have hpoch_ne : ∀ k : ℕ, (ascPochhammer ℝ k).eval (1 - a) ≠ 0 := by
    intro k hzero
    obtain ⟨i, _, hi⟩ := (ascPochhammer_eval_eq_zero_iff k (1 - a)).mp hzero
    exact ha_int ((i : ℤ) + 1) (by push_cast; linarith)
  have hkα_ne : ∀ k : ℕ, (k : ℝ) - α ≠ 0 := fun k ↦ sub_ne_zero.mpr (hα_int k).symm
  have hkum_lim : Tendsto (fun k : ℕ ↦ Real.kummerM a (a - k) (-b * t)) atTop (nhds 1) :=
    tendsto_gpcLongTerm_kummer_one ha_int b t
  have hkum_succ_lim :
      Tendsto (fun k : ℕ ↦ Real.kummerM a (a - (k + 1 : ℕ)) (-b * t)) atTop (nhds 1) :=
    hkum_lim.comp (tendsto_add_atTop_nat 1)
  have hkum_ne : ∀ᶠ k : ℕ in atTop, Real.kummerM a (a - k) (-b * t) ≠ 0 :=
    hkum_lim.eventually_ne one_ne_zero
  have hrat1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1 - a) / ((k : ℝ) + 1)) atTop (nhds 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ 1 - a / ((k : ℝ) + 1)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]
  have hrat2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) - α) / ((k : ℝ) + 1 - α)) atTop (nhds 1) := by
    have hnum : Tendsto (fun k : ℕ ↦ 1 - α / (k : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun k : ℕ ↦ 1 + (1 - α) / (k : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hnum
    rw [add_zero] at hden
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := (by exact_mod_cast hk : (1 : ℝ) ≤ k).trans_lt' zero_lt_one |>.ne'
    have h1 : 1 - α / (k : ℝ) = ((k : ℝ) - α) / (k : ℝ) := by field_simp [hk_ne]
    have h2 : 1 + (1 - α) / (k : ℝ) = ((k : ℝ) + 1 - α) / (k : ℝ) := by
      field_simp [hk_ne]; ring
    dsimp only [Pi.div_apply]
    rw [h1, h2, div_div_div_cancel_right₀ hk_ne]
  have hkum_div : Tendsto
      (fun k : ℕ ↦
        Real.kummerM a (a - (k + 1 : ℕ)) (-b * t) / Real.kummerM a (a - k) (-b * t))
      atTop (nhds 1) := by
    simpa only [Pi.div_def, div_one] using hkum_succ_lim.div hkum_lim one_ne_zero
  have hprod := ((tendsto_const_nhds (x := β / t)).mul hrat1).mul (hrat2.mul hkum_div)
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hkum_ne] with k hk_kum
  have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkα : (k : ℝ) - α ≠ 0 := hkα_ne k
  have hk1α : ((k + 1 : ℕ) : ℝ) - α ≠ 0 := hkα_ne (k + 1)
  have hpoch : (ascPochhammer ℝ k).eval (1 - a) ≠ 0 := hpoch_ne k
  have hpow_ne : (β / t) ^ k ≠ 0 := pow_ne_zero k hβt_ne
  rw [gpcLongTerm_def, gpcLongTerm_def, pow_succ, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hpref_ne, hk_fac, hk1_ne, hkα, hk1α, hpoch, hpow_ne, hk_kum]
  ring

/-- At the algorithm transition point `t = 4 * β`, the consecutive-term ratio of the long-time GPC
series converges to `1 / 4`. -/
theorem tendsto_gpcLongTerm_ratio_four_mul {a b α β : ℝ} (ha : 0 < a) (ha_int : ∀ m : ℤ, a ≠ m)
    (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) :
    Filter.Tendsto
      (fun k : ℕ ↦ gpcLongTerm a b α β (4 * β) (k + 1) / gpcLongTerm a b α β (4 * β) k)
      Filter.atTop (nhds (1 / 4)) := by
  have ht : 0 < 4 * β := by linarith
  have h := tendsto_gpcLongTerm_ratio ha ha_int hb hα hα_int hβ ht
  rwa [show β / (4 * β) = (1 / 4 : ℝ) by field_simp [hβ.ne']] at h

private lemma half_ne_int (m : ℤ) : (1 / 2 : ℝ) ≠ m := by
  intro hm
  have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
  omega

private lemma quarter_ne_nat (m : ℕ) : (1 / 4 : ℝ) ≠ m := by
  intro hm
  have h4 : 4 * m = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * m = 1)
  omega

/-- Concrete counterexample at `(a, b, α, β, t) = (1 / 2, 1, 1 / 4, 1, 4)` showing that the
consecutive-term ratio of the long-time GPC series does not converge to `0`. -/
theorem not_tendsto_gpcLongTerm_ratio_zero :
    ¬ Filter.Tendsto
      (fun k : ℕ ↦
        gpcLongTerm (1 / 2) 1 (1 / 4) 1 4 (k + 1) / gpcLongTerm (1 / 2) 1 (1 / 4) 1 4 k)
      Filter.atTop (nhds 0) := by
  intro h0
  have hlim := tendsto_gpcLongTerm_ratio (a := 1 / 2) (b := 1) (α := 1 / 4) (β := 1) (t := 4)
    (by norm_num) half_ne_int (by norm_num) (by norm_num) quarter_ne_nat (by norm_num) (by norm_num)
  have heq : ((1 : ℝ) / 4) = 0 := tendsto_nhds_unique hlim h0
  norm_num at heq

/-- Concrete counterexample at `(a, b, α, β, t) = (1 / 2, 1, 1 / 4, 1, 4)` refuting the asymptotic
equivalence `v_{k + 1} / v_k ~ β / (k * t)` (`1 / (4 * k)`). -/
theorem not_tendsto_gpcLongTerm_ratio_div_inv_k :
    ¬ Filter.Tendsto
      (fun k : ℕ ↦
        (gpcLongTerm (1 / 2) 1 (1 / 4) 1 4 (k + 1) / gpcLongTerm (1 / 2) 1 (1 / 4) 1 4 k) /
          (1 / ((k : ℝ) * 4)))
      Filter.atTop (nhds 1) := by
  intro h1
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) * 4)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  have hprod := h1.mul hinv
  rw [mul_zero] at hprod
  refine not_tendsto_gpcLongTerm_ratio_zero (hprod.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_mul_cancel₀ _ (by positivity : (1 : ℝ) / ((k : ℝ) * 4) ≠ 0)

private lemma ascPochhammer_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma ascPochhammer_pos_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma gpcLongTermReg_eq_neg_mul_finite_sum {a : ℝ} (ha0 : 0 < a)
    (b α β : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    gpcLongTermReg a b α β t k =
      -((α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) / ((k : ℝ) - α)) *
        ∑ j ∈ range (k + 1),
          (b * β) ^ j / (j ! : ℝ) *
            ((β / t) ^ (k - j) * (ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ)) := by
  have hfin := Real.neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg ha0 k (b * t)
  rw [show -(b * t) = -b * t by ring] at hfin
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  rw [gpcLongTermReg_def]
  have hrewrite :
      -(α * b ^ a) * t ^ (a - 1) *
        ((β / t) ^ k * (-1 : ℝ) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
          Real.regularizedKummerM a (a - k) (-b * t)) =
      -(α * b ^ a * t ^ (a - 1) / (Real.Gamma a * ((k : ℝ) - α))) *
        ((β / t) ^ k * ((-1 : ℝ) ^ k * Real.Gamma a / (k ! : ℝ) *
          Real.regularizedKummerM a (a - k) (-b * t))) := by
    field_simp [hGa_ne]
  rw [hrewrite, hfin]
  have hsum_eq : (β / t) ^ k *
      (Real.exp (-b * t) * ∑ j ∈ range (k + 1),
        (b * t) ^ j / (j ! : ℝ) *
          ((ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ))) =
      Real.exp (-b * t) * ∑ j ∈ range (k + 1),
        (b * β) ^ j / (j ! : ℝ) *
          ((β / t) ^ (k - j) * (ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ)) := by
    rw [← mul_assoc, mul_comm ((β / t) ^ k), mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow_split : (β / t) ^ k = (β / t) ^ j * (β / t) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjk]
    have hprod_pow : (β / t) ^ j * (b * t) ^ j = (b * β) ^ j := by
      rw [← mul_pow, show β / t * (b * t) = b * β by field_simp [ht.ne']]
    rw [hpow_split, ← hprod_pow]; ring
  rw [hsum_eq, ← div_div]; ring

private lemma gpcLongTerm_eq_neg_mul_finite_sum {a : ℝ} (ha0 : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (b α β : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    gpcLongTerm a b α β t k =
      -((α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) / ((k : ℝ) - α)) *
        ∑ j ∈ range (k + 1),
          (b * β) ^ j / (j ! : ℝ) *
            ((β / t) ^ (k - j) * (ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ)) := by
  rw [← gpcLongTermReg_eq_gpcLongTerm ha0 ha_int]
  exact gpcLongTermReg_eq_neg_mul_finite_sum ha0 b α β ht k

private lemma lt_one_ne_nat_succ {a : ℝ} (ha1 : a < 1) (m : ℕ) : a ≠ (m + 1 : ℝ) :=
  fun hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma gpcLongTermReg_finite_sum_pos {a b β t : ℝ} (ha1 : a ≤ 1) (hb : 0 < b)
    (hβ : 0 < β) (ht : 0 < t) (k : ℕ) :
    0 < ∑ j ∈ range (k + 1),
      (b * β) ^ j / (j ! : ℝ) *
        ((β / t) ^ (k - j) * (ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ)) := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hβt : 0 < β / t := div_pos hβ ht
  have hbβ : 0 < b * β := mul_pos hb hβ
  refine sum_pos' (fun j _ ↦ ?_) ⟨k, mem_range.mpr (Nat.lt_succ_self k), ?_⟩
  · exact mul_nonneg (div_nonneg (pow_nonneg hbβ.le j) (by positivity))
      (div_nonneg (mul_nonneg (pow_nonneg hβt.le _)
        (ascPochhammer_nonneg_of_nonneg h1a _)) (by positivity))
  · simp only [Nat.sub_self, pow_zero, ascPochhammer_zero, eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact div_pos (pow_pos hbβ k) (by positivity)

/-- For `0 < a ≤ 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 1` with `α < k`,
the regularized `k`-th long-time GPC summand is strictly negative. -/
theorem gpcLongTermReg_neg_of_le_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (_hk : 1 ≤ k) (hαk : α < k) :
    gpcLongTermReg a b α β t k < 0 := by
  rw [gpcLongTermReg_eq_neg_mul_finite_sum ha0 b α β ht k]
  have hpref_pos :
      0 < (α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) / ((k : ℝ) - α) :=
    div_pos (mul_pos (mul_pos (div_pos (mul_pos hα (Real.rpow_pos_of_pos hb a))
      (Real.Gamma_pos_of_pos ha0)) (Real.rpow_pos_of_pos ht (a - 1))) (Real.exp_pos (-b * t)))
      (sub_pos.mpr hαk)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpref_pos)
    (gpcLongTermReg_finite_sum_pos ha1 hb hβ ht k)

/-- For `0 < a < 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 1` with `α < k`,
the `k`-th long-time GPC summand is strictly negative. -/
theorem gpcLongTerm_neg_of_lt_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) (hαk : α < k) :
    gpcLongTerm a b α β t k < 0 := by
  rw [← gpcLongTermReg_eq_gpcLongTerm ha0 (lt_one_ne_nat_succ ha1)]
  exact gpcLongTermReg_neg_of_le_one ha0 ha1.le hb hα hβ ht hk hαk

/-- For `0 < a ≤ 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 1` with `k < α`,
the regularized `k`-th long-time GPC summand is strictly positive. -/
theorem gpcLongTermReg_pos_of_le_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (_hk : 1 ≤ k) (hkα : (k : ℝ) < α) :
    0 < gpcLongTermReg a b α β t k := by
  rw [gpcLongTermReg_eq_neg_mul_finite_sum ha0 b α β ht k]
  have hnum_pos : 0 < α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t) :=
    mul_pos (mul_pos (div_pos (mul_pos hα (Real.rpow_pos_of_pos hb a))
      (Real.Gamma_pos_of_pos ha0)) (Real.rpow_pos_of_pos ht (a - 1))) (Real.exp_pos (-b * t))
  have hpref_pos :
      0 < -((α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) / ((k : ℝ) - α)) := by
    rw [← div_neg]
    exact div_pos hnum_pos (by linarith)
  exact mul_pos hpref_pos (gpcLongTermReg_finite_sum_pos ha1 hb hβ ht k)

/-- For `0 < a < 1`, `0 < b`, `0 < α`, `0 < β`, `0 < t`, and every index `k ≥ 1` with `k < α`,
the unregularized `k`-th long-time GPC summand is strictly positive. -/
theorem gpcLongTerm_pos_of_lt_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) (hkα : (k : ℝ) < α) :
    0 < gpcLongTerm a b α β t k := by
  rw [← gpcLongTermReg_eq_gpcLongTerm ha0 (lt_one_ne_nat_succ ha1)]
  exact gpcLongTermReg_pos_of_le_one ha0 ha1.le hb hα hβ ht hk hkα

/-- Strict geometric contraction bound for the regularized long-time GPC summand magnitudes: for
`0 < a ≤ 1`, `0 < b`, `0 < α`, `0 < β < t`, and `k ≥ 1` with `α < k`,
`|gpcLongTermReg a b α β t (k + 1)| < (β / t + b * β) * |gpcLongTermReg a b α β t k|`. -/
theorem abs_gpcLongTermReg_succ_lt_mul {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) {k : ℕ} (hk : 1 ≤ k) (hαk : α < k) :
    |gpcLongTermReg a b α β t (k + 1)| < (β / t + b * β) * |gpcLongTermReg a b α β t k| := by
  have ht_pos : 0 < t := hβ.trans ht
  have hp_pos : 0 < β / t := div_pos hβ ht_pos
  have hq_pos : 0 < b * β := mul_pos hb hβ
  have hαk1 : α < ((k + 1 : ℕ) : ℝ) := hαk.trans (by exact_mod_cast Nat.lt_succ_self k)
  have hpref_pos : 0 < α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t) :=
    mul_pos (mul_pos (div_pos (mul_pos hα (Real.rpow_pos_of_pos hb a))
      (Real.Gamma_pos_of_pos ha0)) (Real.rpow_pos_of_pos ht_pos (a - 1))) (Real.exp_pos (-b * t))
  have hden_lt : (k : ℝ) - α < ((k + 1 : ℕ) : ℝ) - α := by push_cast; linarith
  rcases lt_or_eq_of_le ha1 with ha_lt | rfl
  · have h1a : 0 < 1 - a := sub_pos.mpr ha_lt
    let c : ℕ → ℝ := fun r ↦ (β / t) ^ r * (ascPochhammer ℝ r).eval (1 - a) / (r ! : ℝ)
    let S : ℕ → ℝ := fun m ↦ ∑ j ∈ range (m + 1), (b * β) ^ j / (j ! : ℝ) * c (m - j)
    have hc_pos : ∀ r : ℕ, 0 < c r := fun r ↦
      div_pos (mul_pos (pow_pos hp_pos r) (ascPochhammer_pos_of_pos h1a r)) (by positivity)
    have hc_step : ∀ r : ℕ, c (r + 1) < (β / t) * c r := by
      intro r
      dsimp only [c]
      rw [pow_succ', ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hratio : (1 - a + (r : ℝ)) / ((r : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have hfac : (β / t * (β / t) ^ r) * ((ascPochhammer ℝ r).eval (1 - a) * (1 - a + (r : ℝ))) /
          (((r : ℝ) + 1) * (r ! : ℝ)) =
          ((1 - a + (r : ℝ)) / ((r : ℝ) + 1)) *
            ((β / t) * ((β / t) ^ r * (ascPochhammer ℝ r).eval (1 - a) / (r ! : ℝ))) := by
        have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
        have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
        field_simp [hr1_ne, hr_ne]
      rw [hfac]
      exact mul_lt_of_lt_one_left (mul_pos hp_pos (hc_pos r)) hratio
    have hS_pos : 0 < S k := by
      refine sum_pos (fun j _ ↦ ?_) ⟨0, mem_range.mpr (Nat.succ_pos k)⟩
      exact mul_pos (div_pos (pow_pos hq_pos j) (by positivity)) (hc_pos (k - j))
    have hck_le_Sk : c k ≤ S k := by
      have h0_mem : (0 : ℕ) ∈ range (k + 1) := mem_range.mpr (Nat.succ_pos k)
      have hle := single_le_sum (f := fun j ↦ (b * β) ^ j / (j ! : ℝ) * c (k - j))
        (fun j _ ↦ mul_nonneg (div_nonneg (pow_nonneg hq_pos.le j) (by positivity))
          (hc_pos (k - j)).le) h0_mem
      simpa using hle
    have htail_le : ∑ m ∈ range (k + 1), (b * β) ^ (m + 1) / ((m + 1)! : ℝ) * c (k - m) ≤
        (b * β) * S k := by
      dsimp only [S]
      rw [mul_sum]
      refine sum_le_sum fun m _ ↦ ?_
      have hq_step :
          (b * β) ^ (m + 1) / ((m + 1)! : ℝ) ≤ (b * β) * ((b * β) ^ m / (m ! : ℝ)) := by
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have heq : b * β * (b * β) ^ m / (((m : ℝ) + 1) * (m ! : ℝ)) =
            ((b * β) * ((b * β) ^ m / (m ! : ℝ))) / ((m : ℝ) + 1) := by
          field_simp [hm1_ne, hm_ne]
        rw [heq]
        exact div_le_self (by positivity) hm1
      exact (mul_le_mul_of_nonneg_right hq_step (hc_pos (k - m)).le).trans_eq (mul_assoc _ _ _)
    have hS_succ_lt : S (k + 1) < (β / t + b * β) * S k := by
      have hsplit : S (k + 1) = c (k + 1) +
          ∑ m ∈ range (k + 1), (b * β) ^ (m + 1) / ((m + 1)! : ℝ) * c (k - m) := by
        dsimp only [S]; rw [sum_range_succ']; simp [add_comm]
      have h1 := add_lt_add_of_lt_of_le (hc_step k) htail_le
      have h2 := mul_le_mul_of_nonneg_left hck_le_Sk hp_pos.le
      linarith
    have habs_eq : ∀ m : ℕ, α < (m : ℝ) →
        |gpcLongTermReg a b α β t m| =
          (α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) * (S m / ((m : ℝ) - α)) := by
      intro m hαm
      have hSm_nn : 0 ≤ S m := sum_nonneg fun j _ ↦
        mul_nonneg (div_nonneg (pow_nonneg hq_pos.le j) (by positivity)) (hc_pos (m - j)).le
      rw [gpcLongTermReg_eq_neg_mul_finite_sum ha0 b α β ht_pos m, abs_mul, abs_neg, abs_div,
        abs_of_pos hpref_pos, abs_of_pos (sub_pos.mpr hαm), abs_of_nonneg hSm_nn]
      dsimp only [S, c]
      ring
    rw [habs_eq (k + 1) hαk1, habs_eq k hαk]
    have hquot : S (k + 1) / (((k + 1 : ℕ) : ℝ) - α) <
        ((β / t + b * β) * S k) / ((k : ℝ) - α) := by
      calc S (k + 1) / (((k + 1 : ℕ) : ℝ) - α)
          < ((β / t + b * β) * S k) / (((k + 1 : ℕ) : ℝ) - α) :=
            div_lt_div_of_pos_right hS_succ_lt (sub_pos.mpr hαk1)
        _ < ((β / t + b * β) * S k) / ((k : ℝ) - α) :=
            div_lt_div_of_pos_left (mul_pos (add_pos hp_pos hq_pos) hS_pos)
              (sub_pos.mpr hαk) hden_lt
    calc (α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) *
            (S (k + 1) / (((k + 1 : ℕ) : ℝ) - α))
        < (α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) *
            (((β / t + b * β) * S k) / ((k : ℝ) - α)) :=
          mul_lt_mul_of_pos_left hquot hpref_pos
      _ = (β / t + b * β) *
            ((α * b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-b * t)) *
              (S k / ((k : ℝ) - α))) := by
          ring
  · have hsum_one : ∀ m : ℕ, ∑ j ∈ range (m + 1),
        (b * β) ^ j / (j ! : ℝ) *
          ((β / t) ^ (m - j) * (ascPochhammer ℝ (m - j)).eval (1 - (1 : ℝ)) / ((m - j)! : ℝ)) =
        (b * β) ^ m / (m ! : ℝ) := by
      intro m
      rw [sub_self, sum_eq_single m]
      · simp
      · intro j hj hne
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hsub_ne : m - j ≠ 0 := by omega
        simp [ascPochhammer_ne_zero_eval_zero ℝ hsub_ne]
      · intro hnot
        exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hnot
    have habs_one : ∀ m : ℕ, α < (m : ℝ) →
        |gpcLongTermReg 1 b α β t m| =
          (α * b ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) * Real.exp (-b * t)) *
            ((b * β) ^ m / (m ! : ℝ) / ((m : ℝ) - α)) := by
      intro m hαm
      rw [gpcLongTermReg_eq_neg_mul_finite_sum zero_lt_one b α β ht_pos m, hsum_one m,
        abs_mul, abs_neg, abs_div, abs_of_pos hpref_pos, abs_of_pos (sub_pos.mpr hαm),
        abs_of_pos (div_pos (pow_pos hq_pos m) (by positivity))]
      ring
    rw [habs_one (k + 1) hαk1, habs_one k hαk]
    have hpow_step : (b * β) ^ (k + 1) / ((k + 1)! : ℝ) <
        (β / t + b * β) * ((b * β) ^ k / (k ! : ℝ)) := by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hk1_gt : (1 : ℝ) < (k : ℝ) + 1 := by
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hfac : b * β * (b * β) ^ k / (((k : ℝ) + 1) * (k ! : ℝ)) =
          (b * β / ((k : ℝ) + 1)) * ((b * β) ^ k / (k ! : ℝ)) := by
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        field_simp [hk1_ne, hk_ne]
      have hcoef : b * β / ((k : ℝ) + 1) < β / t + b * β := by
        have hlt1 : b * β / ((k : ℝ) + 1) < b * β := div_lt_self hq_pos hk1_gt
        linarith
      rw [hfac]
      exact mul_lt_mul_of_pos_right hcoef (by positivity)
    have hquot : (b * β) ^ (k + 1) / ((k + 1)! : ℝ) / (((k + 1 : ℕ) : ℝ) - α) <
        ((β / t + b * β) * ((b * β) ^ k / (k ! : ℝ))) / ((k : ℝ) - α) := by
      calc (b * β) ^ (k + 1) / ((k + 1)! : ℝ) / (((k + 1 : ℕ) : ℝ) - α)
          < ((β / t + b * β) * ((b * β) ^ k / (k ! : ℝ))) / (((k + 1 : ℕ) : ℝ) - α) :=
            div_lt_div_of_pos_right hpow_step (sub_pos.mpr hαk1)
        _ < ((β / t + b * β) * ((b * β) ^ k / (k ! : ℝ))) / ((k : ℝ) - α) :=
            div_lt_div_of_pos_left (mul_pos (add_pos hp_pos hq_pos) (by positivity))
              (sub_pos.mpr hαk) hden_lt
    calc (α * b ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) * Real.exp (-b * t)) *
            ((b * β) ^ (k + 1) / ((k + 1)! : ℝ) / (((k + 1 : ℕ) : ℝ) - α))
        < (α * b ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) * Real.exp (-b * t)) *
            (((β / t + b * β) * ((b * β) ^ k / (k ! : ℝ))) / ((k : ℝ) - α)) :=
          mul_lt_mul_of_pos_left hquot hpref_pos
      _ = (β / t + b * β) *
            ((α * b ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) * Real.exp (-b * t)) *
              ((b * β) ^ k / (k ! : ℝ) / ((k : ℝ) - α))) := by
          ring

/-- On the parameter regime `0 < a ≤ 1`, `0 < b`, `0 < α < 1`, `0 < β < t`, and
`β / t + b * β ≤ 1`, the regularized long-time GPC summand magnitudes `|gpcLongTermReg a b α β t k|`
are strictly decreasing for all `k ≥ 1`. -/
theorem abs_gpcLongTermReg_succ_lt_of_add_le_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : β < t)
    (hsum : β / t + b * β ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    |gpcLongTermReg a b α β t (k + 1)| < |gpcLongTermReg a b α β t k| := by
  have hαk : α < (k : ℝ) := hα1.trans_le (by exact_mod_cast hk)
  have hmul := abs_gpcLongTermReg_succ_lt_mul ha0 ha1 hb hα0 hβ ht hk hαk
  exact hmul.trans_le ((mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans_eq (one_mul _))

/-- On the parameter regime `0 < a < 1`, `0 < b`, `0 < α < 1`, `0 < β < t`, and
`β / t + b * β ≤ 1`, the long-time GPC summand magnitudes `|gpcLongTerm a b α β t k|` are strictly
decreasing for all `k ≥ 1`. -/
theorem abs_gpcLongTerm_succ_lt_of_add_le_one {a b α β t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : β < t)
    (hsum : β / t + b * β ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    |gpcLongTerm a b α β t (k + 1)| < |gpcLongTerm a b α β t k| := by
  rw [← gpcLongTermReg_eq_gpcLongTerm ha0 (lt_one_ne_nat_succ ha1),
    ← gpcLongTermReg_eq_gpcLongTerm ha0 (lt_one_ne_nat_succ ha1)]
  exact abs_gpcLongTermReg_succ_lt_of_add_le_one ha0 ha1.le hb hα0 hα1 hβ ht hsum hk

/-- At `a = 1`, every `k ≥ 1` unregularized long-time summand `gpcLongTerm 1 b α β t k` vanishes
identically because `(1 - 1)_k = 0`, refuting both `k > α` negativity and `1 ≤ k < α` positivity
claims at `a = 1`. -/
theorem gpcLongTerm_one_eq_zero (b α β t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gpcLongTerm 1 b α β t k = 0 := by
  rw [gpcLongTerm_def, sub_self, ascPochhammer_ne_zero_eval_zero ℝ (Nat.one_le_iff_ne_zero.mp hk)]
  ring

/-- At `a = 1`, strict magnitude decrease `|gpcLongTerm 1 b α β t (k + 1)| < |gpcLongTerm 1 ... k|`
fails for every `k ≥ 1` since both sides vanish. -/
theorem not_abs_gpcLongTerm_one_succ_lt (b α β t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (|gpcLongTerm 1 b α β t (k + 1)| < |gpcLongTerm 1 b α β t k|) := by
  rw [gpcLongTerm_one_eq_zero b α β t (by omega), gpcLongTerm_one_eq_zero b α β t hk]
  simp

private lemma three_halves_ne_nat_succ (m : ℕ) : (3 / 2 : ℝ) ≠ (m + 1 : ℝ) := by
  intro hm
  have h2 : (2 * m + 2 : ℕ) = 3 := by
    exact_mod_cast (by push_cast; linarith : ((2 * m + 2 : ℕ) : ℝ) = 3)
  omega

/-- Concrete counterexample for `a = 3 / 2 > 1` with `β / t + b * β = 5 / 16 ≤ 1` and `k = 1 > α`:
`gpcLongTerm (3 / 2) (1 / 16) (1 / 4) 1 4 1 > 0` (and identically for `gpcLongTermReg`), refuting
the unrestricted claim that every `k > α` long-time summand is negative. -/
theorem gpcLongTerm_pos_counterexample_of_gt_one :
    0 < gpcLongTerm (3 / 2) (1 / 16) (1 / 4) 1 4 1 := by
  have ha0 : (0 : ℝ) < 3 / 2 := by norm_num
  have ht0 : (0 : ℝ) < 4 := by norm_num
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos ha0
  rw [gpcLongTerm_eq_neg_mul_finite_sum ha0 three_halves_ne_nat_succ (1 / 16) (1 / 4) 1 ht0 1]
  have hpref_neg :
      -((1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) *
          (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 16 : ℝ) * 4)) /
        ((1 : ℕ) - (1 / 4 : ℝ)) < 0 := by
    rw [neg_div, Left.neg_neg_iff]
    positivity
  have hsum_neg : ∑ j ∈ range (1 + 1),
      ((1 / 16 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (3 / 2 : ℝ)) /
          ((1 - j)! : ℝ)) = -(1 / 16) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X]
    norm_num
  have hrew : -(((1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) *
          (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 16 : ℝ) * 4)) /
        ((1 : ℕ) - (1 / 4 : ℝ))) *
      ∑ j ∈ range (1 + 1), ((1 / 16 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (3 / 2 : ℝ)) /
          ((1 - j)! : ℝ)) =
      (-((1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) *
          (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 16 : ℝ) * 4)) /
        ((1 : ℕ) - (1 / 4 : ℝ))) * (-(1 / 16 : ℝ)) := by
    rw [hsum_neg]; ring
  rw [hrew]
  exact mul_pos_of_neg_of_neg hpref_neg (by norm_num)

/-- Regularized counterpart of `gpcLongTerm_pos_counterexample_of_gt_one`. -/
theorem gpcLongTermReg_pos_counterexample_of_gt_one :
    0 < gpcLongTermReg (3 / 2) (1 / 16) (1 / 4) 1 4 1 := by
  rw [gpcLongTermReg_eq_gpcLongTerm (by norm_num) three_halves_ne_nat_succ]
  exact gpcLongTerm_pos_counterexample_of_gt_one

/-- Concrete counterexample for `a = 3 / 2 > 1` with `β / t + b * β = 5 / 16 ≤ 1` and
`1 ≤ k < α`: `gpcLongTerm (3 / 2) (1 / 16) (3 / 2) 1 4 1 < 0`, refuting the unrestricted claim that
initial `1 ≤ k < α` terms are positive. -/
theorem gpcLongTerm_neg_counterexample_of_gt_one :
    gpcLongTerm (3 / 2) (1 / 16) (3 / 2) 1 4 1 < 0 := by
  have ha0 : (0 : ℝ) < 3 / 2 := by norm_num
  have ht0 : (0 : ℝ) < 4 := by norm_num
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos ha0
  rw [gpcLongTerm_eq_neg_mul_finite_sum ha0 three_halves_ne_nat_succ (1 / 16) (3 / 2) 1 ht0 1]
  have hpref_pos :
      0 < -(((3 / 2 : ℝ) * (1 / 16 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) *
          (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 16 : ℝ) * 4)) /
        ((1 : ℕ) - (3 / 2 : ℝ))) := by
    rw [show (1 : ℕ) - (3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, div_neg, neg_neg]
    positivity
  have hsum_neg : ∑ j ∈ range (1 + 1),
      ((1 / 16 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (3 / 2 : ℝ)) /
          ((1 - j)! : ℝ)) = -(1 / 16) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X]
    norm_num
  rw [hsum_neg]
  exact mul_neg_of_pos_of_neg hpref_pos (by norm_num)

/-- Regularized counterpart of `gpcLongTerm_neg_counterexample_of_gt_one`. -/
theorem gpcLongTermReg_neg_counterexample_of_gt_one :
    gpcLongTermReg (3 / 2) (1 / 16) (3 / 2) 1 4 1 < 0 := by
  rw [gpcLongTermReg_eq_gpcLongTerm (by norm_num) three_halves_ne_nat_succ]
  exact gpcLongTerm_neg_counterexample_of_gt_one

/-- Concrete counterexample at `(a, b, α, β, t) = (1 / 2, 6, 1 / 4, 1, 4)` (`t = 4 * β`) showing
that `|gpcLongTerm a b α β t 1| < |gpcLongTerm a b α β t 2|` when `b * β` is large. -/
theorem abs_gpcLongTerm_one_lt_two_counterexample :
    |gpcLongTerm (1 / 2) 6 (1 / 4) 1 4 1| < |gpcLongTerm (1 / 2) 6 (1 / 4) 1 4 2| := by
  have ht_pos : (0 : ℝ) < 4 := by norm_num
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos ha0
  rw [gpcLongTerm_eq_neg_mul_finite_sum ha0 (lt_one_ne_nat_succ ha1) 6 (1 / 4) 1 ht_pos 1,
    gpcLongTerm_eq_neg_mul_finite_sum ha0 (lt_one_ne_nat_succ ha1) 6 (1 / 4) 1 ht_pos 2]
  let P : ℝ := (1 / 4 : ℝ) * (6 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
    (4 : ℝ) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-6 * 4)
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have h1 : |-(P / ((1 : ℕ) - (1 / 4 : ℝ))) *
      ∑ j ∈ range (1 + 1), ((6 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (1 / 2 : ℝ)) /
          ((1 - j)! : ℝ))| = P * (49 / 6) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X]
    norm_num [abs_mul, abs_div, abs_of_pos hP_pos]; ring
  have h2 : |-(P / ((2 : ℕ) - (1 / 4 : ℝ))) *
      ∑ j ∈ range (2 + 1), ((6 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (2 - j) * (ascPochhammer ℝ (2 - j)).eval (1 - (1 / 2 : ℝ)) /
          ((2 - j)! : ℝ))| = P * (2403 / 224) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one]
    norm_num [abs_mul, abs_div, abs_of_pos hP_pos]; ring
  change |-(P / ((1 : ℕ) - (1 / 4 : ℝ))) * _| < |-(P / ((2 : ℕ) - (1 / 4 : ℝ))) * _|
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (by norm_num) hP_pos

/-- Concrete counterexample showing necessity of `a ≤ 1` for strict term-magnitude monotonicity
even when `0 < α < 1` and `β / t + b * β = 3 / 8 ≤ 1`: at
`(a, b, α, β, t) = (3 / 2, 1 / 8, 1 / 4, 1, 4)`, the `k = 1` summand vanishes whereas the `k = 2`
summand is nonzero. -/
theorem abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample :
    gpcLongTerm (3 / 2) (1 / 8) (1 / 4) 1 4 1 = 0 ∧
      |gpcLongTerm (3 / 2) (1 / 8) (1 / 4) 1 4 1| <
        |gpcLongTerm (3 / 2) (1 / 8) (1 / 4) 1 4 2| := by
  have ha0 : (0 : ℝ) < 3 / 2 := by norm_num
  have ht0 : (0 : ℝ) < 4 := by norm_num
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos ha0
  rw [gpcLongTerm_eq_neg_mul_finite_sum ha0 three_halves_ne_nat_succ (1 / 8) (1 / 4) 1 ht0 1,
    gpcLongTerm_eq_neg_mul_finite_sum ha0 three_halves_ne_nat_succ (1 / 8) (1 / 4) 1 ht0 2]
  have hs1 : ∑ j ∈ range (1 + 1), ((1 / 8 : ℝ) * 1) ^ j / (j ! : ℝ) *
      (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (3 / 2 : ℝ)) /
        ((1 - j)! : ℝ)) = 0 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X]
    norm_num
  have hs2 : ∑ j ∈ range (2 + 1), ((1 / 8 : ℝ) * 1) ^ j / (j ! : ℝ) *
      (((1 : ℝ) / 4) ^ (2 - j) * (ascPochhammer ℝ (2 - j)).eval (1 - (3 / 2 : ℝ)) /
        ((2 - j)! : ℝ)) = -(1 / 64) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one]
    norm_num
  have ht1 : -((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) *
        (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 8 : ℝ) * 4) / ((1 : ℕ) - (1 / 4 : ℝ))) *
      ∑ j ∈ range (1 + 1), ((1 / 8 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (3 / 2 : ℝ)) /
          ((1 - j)! : ℝ)) = 0 := by
    rw [hs1, mul_zero]
  have ht2_pos : 0 < |-((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) *
        (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 8 : ℝ) * 4) / ((2 : ℕ) - (1 / 4 : ℝ))) *
      ∑ j ∈ range (2 + 1), ((1 / 8 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (2 - j) * (ascPochhammer ℝ (2 - j)).eval (1 - (3 / 2 : ℝ)) /
          ((2 - j)! : ℝ))| := by
    rw [hs2, abs_mul, abs_neg, abs_div]
    positivity
  refine ⟨ht1, ?_⟩
  rw [ht1, abs_zero]
  exact ht2_pos

/-- Regularized counterpart of `abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample`. -/
theorem abs_gpcLongTermReg_one_lt_two_of_a_gt_one_counterexample :
    |gpcLongTermReg (3 / 2) (1 / 8) (1 / 4) 1 4 1| <
      |gpcLongTermReg (3 / 2) (1 / 8) (1 / 4) 1 4 2| := by
  rw [gpcLongTermReg_eq_gpcLongTerm (by norm_num) three_halves_ne_nat_succ,
    gpcLongTermReg_eq_gpcLongTerm (by norm_num) three_halves_ne_nat_succ]
  exact abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample.2

/-- Concrete counterexample showing necessity of `α < 1` for strict term-magnitude monotonicity
even when `0 < a < 1` and `β / t + b * β = 26 / 100 ≤ 1`: at
`(a, b, α, β, t) = (1 / 2, 1 / 100, 19 / 10, 1, 4)`, one has `|term 1| < |term 2|`. -/
theorem abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample :
    |gpcLongTerm (1 / 2) (1 / 100) (19 / 10) 1 4 1| <
      |gpcLongTerm (1 / 2) (1 / 100) (19 / 10) 1 4 2| := by
  have ht_pos : (0 : ℝ) < 4 := by norm_num
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos ha0
  rw [gpcLongTerm_eq_neg_mul_finite_sum ha0 (lt_one_ne_nat_succ ha1) (1 / 100) (19 / 10) 1 ht_pos 1,
    gpcLongTerm_eq_neg_mul_finite_sum ha0 (lt_one_ne_nat_succ ha1) (1 / 100) (19 / 10) 1 ht_pos 2]
  let P : ℝ := (19 / 10 : ℝ) * (1 / 100 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
    (4 : ℝ) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 / 100 : ℝ) * 4)
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have h1 : |-(P / ((1 : ℕ) - (19 / 10 : ℝ))) *
      ∑ j ∈ range (1 + 1), ((1 / 100 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (1 - j) * (ascPochhammer ℝ (1 - j)).eval (1 - (1 / 2 : ℝ)) /
          ((1 - j)! : ℝ))| = P * (3 / 20) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X]
    norm_num [abs_mul, abs_div, abs_of_pos hP_pos]; ring
  have h2 : |-(P / ((2 : ℕ) - (19 / 10 : ℝ))) *
      ∑ j ∈ range (2 + 1), ((1 / 100 : ℝ) * 1) ^ j / (j ! : ℝ) *
        (((1 : ℝ) / 4) ^ (2 - j) * (ascPochhammer ℝ (2 - j)).eval (1 - (1 / 2 : ℝ)) /
          ((2 - j)! : ℝ))| = P * (1979 / 8000) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one]
    norm_num [abs_mul, abs_div, abs_of_pos hP_pos]; ring
  change |-(P / ((1 : ℕ) - (19 / 10 : ℝ))) * _| < |-(P / ((2 : ℕ) - (19 / 10 : ℝ))) * _|
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (by norm_num) hP_pos

/-- Regularized counterpart of `abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample`. -/
theorem abs_gpcLongTermReg_one_lt_two_of_alpha_gt_one_counterexample :
    |gpcLongTermReg (1 / 2) (1 / 100) (19 / 10) 1 4 1| <
      |gpcLongTermReg (1 / 2) (1 / 100) (19 / 10) 1 4 2| := by
  rw [gpcLongTermReg_eq_gpcLongTerm (by norm_num) (lt_one_ne_nat_succ (by norm_num)),
    gpcLongTermReg_eq_gpcLongTerm (by norm_num) (lt_one_ne_nat_succ (by norm_num))]
  exact abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample

/-- Exact evaluation at `a = 1` of the inner Pochhammer generating series for every `k ≥ 1`:
`∑' n : ℕ, (-b * t) ^ n * (1 - 1 - n)_k / n! = (b * t) ^ k * exp (-b * t)`. -/
theorem pochhammer_inner_tsum_one_eq {b t : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, (-b * t) ^ n * (ascPochhammer ℝ k).eval (1 - (1 : ℝ) - n) / (n ! : ℝ)) =
      (b * t) ^ k * Real.exp (-b * t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have htsum := Real.tsum_pow_div_factorial_mul_ascPochhammer zero_lt_one (1 + m) (-b * t)
  have hfin :=
    Real.neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg zero_lt_one (1 + m) (b * t)
  rw [show -(b * t) = -b * t by ring] at hfin
  have hsum_single : ∑ j ∈ range (1 + m + 1),
      (b * t) ^ j / (j ! : ℝ) *
        ((ascPochhammer ℝ (1 + m - j)).eval (1 - (1 : ℝ)) / ((1 + m - j)! : ℝ)) =
      (b * t) ^ (1 + m) / ((1 + m)! : ℝ) := by
    rw [sub_self, sum_eq_single (1 + m)]
    · simp
    · intro j hj hne
      have hj_le : j ≤ 1 + m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub_ne : 1 + m - j ≠ 0 := by omega
      simp [ascPochhammer_ne_zero_eval_zero ℝ hsub_ne]
    · intro hnot
      exact absurd (mem_range.mpr (Nat.lt_succ_self (1 + m))) hnot
  rw [hsum_single] at hfin
  have hfac_ne : (((1 + m)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (1 + m).factorial_ne_zero
  have hmul : (-1 : ℝ) ^ (1 + m) * Real.Gamma 1 *
      Real.regularizedKummerM 1 (1 - ((1 + m : ℕ) : ℝ)) (-b * t) =
      (b * t) ^ (1 + m) * Real.exp (-b * t) := by
    have h1 := congrArg (· * ((1 + m)! : ℝ)) hfin
    field_simp [hfac_ne] at h1
    rw [show -(b * t) = -b * t by ring] at h1
    linear_combination h1
  have hcongr : (∑' n : ℕ,
      (-b * t) ^ n * (ascPochhammer ℝ (1 + m)).eval (1 - (1 : ℝ) - n) / (n ! : ℝ)) =
      ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * (ascPochhammer ℝ (1 + m)).eval (1 - (1 : ℝ) - n) :=
    tsum_congr fun n ↦ by ring
  rw [hcongr, htsum, hmul]

/-- At `a = 1`, for every `b > 0`, `t > 0`, `k ≥ 1`, and arbitrary real substitute `F : ℝ`,
the factored product `(1 - 1)_k * F` vanishes and therefore never equals the inner Pochhammer
generating series `∑' n : ℕ, (-b * t) ^ n * (1 - 1 - n)_k / n!`. -/
theorem pochhammer_inner_tsum_one_ne_mul {b t : ℝ} (hb : 0 < b) (ht : 0 < t) {k : ℕ}
    (hk : 1 ≤ k) (F : ℝ) :
    (ascPochhammer ℝ k).eval (1 - (1 : ℝ)) * F ≠
      ∑' n : ℕ, (-b * t) ^ n * (ascPochhammer ℝ k).eval (1 - (1 : ℝ) - n) / (n ! : ℝ) := by
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  rw [pochhammer_inner_tsum_one_eq hk, sub_self, ascPochhammer_ne_zero_eval_zero ℝ hk_ne, zero_mul]
  exact (mul_pos (pow_pos (mul_pos hb ht) k) (Real.exp_pos (-b * t))).ne

end Papers.arxiv_2109_04038

end
