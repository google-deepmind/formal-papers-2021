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

public import Papers.arxiv_2109_04038.Convergence
public import Papers.arxiv_2109_04038.Defs

import Mathlib.Analysis.Analytic.Binomial
import Papers.arxiv_2109_04038.ShortTime

/-!
# Long-Time Accelerated Series and Combined Evaluation for the Gamma–Pareto Type I Convolution

Long-time series acceleration, double-series Fubini reorganization, piecewise short- and long-time
combined evaluation, positive-integer shape boundary analysis, and canine metformin parameter
non-vacuity for the gamma–Pareto type I convolution (GPC) density from Carl A. Wesolowski,
Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration algorithm for the gamma-Pareto (type I)
convolution and related functions of interest for pharmacokinetics* (`arXiv:2109.04038v2`), proved
in Lean with standard Lean axioms.

## Main declarations

* **Partially accelerated intermediate representation**:
  - `hasSum_gammaParetoConv_partialLongSeries`, `gammaParetoConv_eq_partialLongSeries`:
    decomposition of `gammaParetoConv` on `(β, ∞)` into the lower-argument meromorphic
    incomplete-Beta series `B_{β / t}(-α, a + n)` and the regularized Kummer asymptotic term.
* **Double-series absolute summability**:
  - `summable_norm_gpcDoubleSeries`: absolute convergence on `ℕ × ℕ` of the binomial–Maclaurin
    double series arising from expanding `B_{β / t}(-α, a + n)` for `β < t`.
* **Long-time accelerated series and `a = 1` boundary disproof**:
  - `gammaParetoConv_eq_longSeries_regularized`: global long-time accelerated series identity
    across all `t : ℝ` and all `0 < a` (including positive integers `a ∈ ℕ_{≥ 1}`) in terms of
    `Real.regularizedKummerM`.
  - `gammaParetoConv_eq_longSeries`: literal unregularized `Real.kummerM` long-time accelerated
    series across all `t : ℝ` for `0 < a` with `∀ m : ℕ, a ≠ m + 1`.
  - `gammaParetoConv_one_ne_unregularized_longSeries`: disproof at unit shape `a = 1` for
    `0 < α < 1` and `β < t`, showing that for every sequence `F : ℕ → ℝ` the unregularized
    product `(1 - 1)_{k + 1} * F k` annihilates the infinite sum and fails to equal
    `gammaParetoConv 1 b α β t`.
* **Combined short- and long-time series acceleration algorithm**:
  - `gpcCombinedWithCutoff`, `gpcCombinedWithCutoff_def`, `gpcCombinedWithCutoff_of_le`,
    `gpcCombinedWithCutoff_eq_gammaParetoConv`: piecewise short/long-time evaluation with
    arbitrary transition cutoff `c : ℝ`, proved equal to `gammaParetoConv` across all `t : ℝ`.
  - `gpcCombined`, `gpcCombined_def`, `gpcCombined_of_le`, `gpcCombined_eq_gammaParetoConv`:
    combined evaluation at the transition cutoff `4 * β`.
  - `gpcCombinedUnreg`, `gpcCombinedUnreg_def`, `gpcCombinedUnreg_of_le`,
    `gpcCombinedUnreg_eq_gammaParetoConv`: unregularized `₁F₁` combined evaluation at cutoff `4 * β`
    for `∀ m : ℕ, a ≠ m + 1`.
* **Intended-domain joint non-vacuity witness**:
  - `dog1ShapeA`, `dog1RateB`, `dog1ParetoAlpha`, `dog1ParetoBeta`,
    `dog1_metformin_joint_nonvacuity`: Dog 1 intravenous metformin disposition parameters
    simultaneously inhabiting all non-integrality, transition-cutoff, positivity,
    combined-algorithm equivalence, and strict long-time term-magnitude monotonicity properties.

## Source correspondence

* `arXiv:2109.04038v2` (`New_GPC_algorithm_accepted_pdflatex.tex`):
  * Partially accelerated intermediate identity (``):
    `hasSum_gammaParetoConv_partialLongSeries`, `gammaParetoConv_eq_partialLongSeries`.
  * Double-series absolute convergence and Fubini swap (``, ``):
    `summable_norm_gpcDoubleSeries`.
  * Long-time accelerated GPC series (``, ``):
    `gammaParetoConv_eq_longSeries_regularized`, `gammaParetoConv_eq_longSeries`,
    `gammaParetoConv_one_ne_unregularized_longSeries`.
  * Combined short- and long-time algorithm (``, ``):
    `gpcCombinedWithCutoff`, `gpcCombined`, `gpcCombinedUnreg`,
    `gpcCombinedWithCutoff_eq_gammaParetoConv`, `gpcCombined_eq_gammaParetoConv`,
    `gpcCombinedUnreg_eq_gammaParetoConv`.
  * Dog 1 metformin parameter vector (``, ``):
    `dog1ShapeA`, `dog1RateB`, `dog1ParetoAlpha`, `dog1ParetoBeta`,
    `dog1_metformin_joint_nonvacuity`.

## Formalization Notes

* Statement discrepancy in `` (``) at positive integer shape
  parameters `a ∈ ℕ_{≥ 1}`: writing the `k`-th long-time summand with the unregularized rising
  factorial and Kummer factor `(1 - a)_k * ₁F₁(a, a - k; -b * t)` encounters nonpositive integer
  lower-parameter poles `a - k ≤ 0` of `₁F₁` together with `(1 - a)_k = 0` for `k ≥ a`. At `a = 1`
  (exponential–Pareto convolution), `(1 - 1)_{k + 1} = 0` for every `k ≥ 0`, so replacing
  `₁F₁(1, -k; -b * t)` by any real sequence `F k` forces the entire series to vanish while the true
  analytic-continuation series is strictly negative
  (`gammaParetoConv_one_ne_unregularized_longSeries`). Formulating the series via
  `Real.regularizedKummerM` (`gammaParetoConv_eq_longSeries_regularized`, `gpcCombined`) holds
  unconditionally for all `0 < a`, and the literal `Real.kummerM` formula holds whenever
  `∀ m : ℕ, a ≠ m + 1` (`gammaParetoConv_eq_longSeries`, `gpcCombinedUnreg`).
-/

public section

noncomputable section

open Filter Finset Polynomial ProbabilityTheory Real Set
open scoped Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### Private Binomial and Arithmetic Helpers -/

private lemma ne_intCast_of_pos_of_ne_natCast {α : ℝ} (hα : 0 < α)
    (hα_nat : ∀ m : ℕ, α ≠ m) (k : ℤ) : α ≠ k := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    exact hα_nat k
  · intro h
    have hk_neg : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
    linarith

private lemma ne_natCast_of_mem_Ioo_zero_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) :
    x ≠ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using hx0.ne'
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    linarith

private lemma neg_one_pow_mul_ringChoose_neg_real (c : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose (-c) k = (ascPochhammer ℝ k).eval c / (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : (-1 : ℝ) ^ k * Ring.choose (-c) k * (k ! : ℝ) = (ascPochhammer ℝ k).eval c :=
      (eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ih
    have hchoose : ((k + 1 : ℕ) : ℝ) * Ring.choose (-c) (k + 1) =
        Ring.choose (-c) k * (-c - k) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-c) (Nat.le_add_right k 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ k * (k ! : ℝ) * (-hchoose) + (c + (k : ℝ)) * hprev

private lemma hasSum_binomial_rpow_neg (c : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval c / (k ! : ℝ) * z ^ k) ((1 - z) ^ (-c)) := by
  have hz_ball : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -c)).hasSum hz_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-c) k),
    neg_one_pow_mul_ringChoose_neg_real]

private lemma ascPochhammer_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma abs_ascPochhammer_eval_le {x y : ℝ} (hxy : |x| ≤ y) (k : ℕ) :
    |(ascPochhammer ℝ k).eval x| ≤ (ascPochhammer ℝ k).eval y := by
  have hy : 0 ≤ y := (abs_nonneg x).trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hstep : |x + (k : ℝ)| ≤ y + (k : ℝ) := by
      calc |x + (k : ℝ)|
          ≤ |x| + |(k : ℝ)| := abs_add_le _ _
        _ = |x| + (k : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ y + (k : ℝ) := by linarith
    exact mul_le_mul ih hstep (abs_nonneg _) (ascPochhammer_nonneg_of_nonneg hy k)

private lemma gamma_add_nat_eq_ascPochhammer_mul {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0), ih,
      ascPochhammer_succ_eval]
    ring

private lemma exists_pos_le_abs_nat_sub {α : ℝ} (hα_int : ∀ m : ℕ, α ≠ m) :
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
    have habs : 1 ≤ |(k : ℝ) - α| := hsub.trans (le_abs_self _)
    exact hδ_le_one.trans habs

/-! ### 1. Partially Accelerated Intermediate Representation -/

/-- Partially accelerated series decomposition of `gammaParetoConv a b α β t` on `(β, ∞)` for
`0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β`: separating the reflection asymptote from the
short-time Maclaurin–incomplete-Beta series yields a convergent lower-argument series in
`Real.meromorphicIncompleteBeta (-α) (a + n) (β / t)`. -/
theorem hasSum_gammaParetoConv_partialLongSeries {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    HasSum
      (fun n : ℕ ↦
        -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          ((-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (-α) (a + n) (β / t)))
      (gammaParetoConv a b α β t +
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  have hα_z : ∀ k : ℤ, α ≠ k := ne_intCast_of_pos_of_ne_natCast hα hα_int
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hrefl : (-Real.pi / Real.sin (Real.pi * α)) / Real.Gamma α = α * Real.Gamma (-α) := by
    rw [neg_pi_div_sin_pi_mul_eq_mul_gamma_mul_gamma hα_z, mul_div_cancel_right₀ _ hGα_ne]
  have hshort := hasSum_gammaParetoConv_shortSeries ha hb hα hβ ht
  have hasymp := (Real.hasSum_regularizedKummerM a (a - α) (-b * t)).mul_left
    ((-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) * t ^ (a - α - 1))
  have hsub := hshort.sub hasymp
  have hsum_eq :
      gammaParetoConv a b α β t -
          (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t) =
        gammaParetoConv a b α β t +
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t) := by
    ring
  rw [hsum_eq] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
    gamma_add_nat_eq_ascPochhammer_mul ha n
  have hbeta := meromorphicIncompleteBeta_one_sub_div_eq_sub ha hα_z hβ ht n
  have hterm_eq :
      ((-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) * t ^ (a - α - 1)) *
          ((ascPochhammer ℝ n).eval a / ((n ! : ℝ) * Real.Gamma (a - α + n)) * (-b * t) ^ n) =
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          ((-b * t) ^ n / (n ! : ℝ) *
            (Real.Gamma (-α) * Real.Gamma (a + n) / Real.Gamma (a + n - α))) := by
    have hcoeff :
        (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α) =
          α * Real.Gamma (-α) * b ^ a * β ^ α := by
      calc (-Real.pi / Real.sin (Real.pi * α)) * (b ^ a * β ^ α / Real.Gamma α)
          = ((-Real.pi / Real.sin (Real.pi * α)) / Real.Gamma α) * (b ^ a * β ^ α) := by ring
        _ = α * Real.Gamma (-α) * b ^ a * β ^ α := by rw [hrefl]; ring
    have hp_eq : (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) * (Real.Gamma a)⁻¹ := by
      rw [hGan, mul_inv_cancel_right₀ hGa_ne]
    rw [hcoeff, hp_eq, show a - α + (n : ℝ) = a + n - α by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hterm_eq, hbeta]
  ring

/-- Partially accelerated `tsum` identity for `gammaParetoConv a b α β t` on `(β, ∞)` when
`0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem gammaParetoConv_eq_partialLongSeries {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    gammaParetoConv a b α β t =
      -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          (∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
            Real.meromorphicIncompleteBeta (-α) (a + n) (β / t)) -
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t) := by
  have htsum := (hasSum_gammaParetoConv_partialLongSeries ha hb hα hα_int hβ ht).tsum_eq
  rw [tsum_mul_left] at htsum
  linarith

/-! ### 2. Double-Series Absolute Summability -/

/-- Absolute summability over `ℕ × ℕ` of the double series obtained by substituting the power
series of `B_{β / t}(-α, a + n)` into the partially accelerated GPC expansion when `0 < a`,
`α ∉ ℕ`, and `0 < β < t`. -/
theorem summable_norm_gpcDoubleSeries {a : ℝ} (ha : 0 < a) (b : ℝ) {α β t : ℝ}
    (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β < t) :
    Summable fun p : ℕ × ℕ ↦
      ‖(-b * t) ^ p.1 / (p.1 ! : ℝ) *
        ((β / t) ^ p.2 * (ascPochhammer ℝ p.2).eval (1 - a - p.1) /
          ((p.2 ! : ℝ) * ((p.2 : ℝ) - α)))‖ := by
  have ht_pos : 0 < t := hβ.trans ht
  set z := β / t
  have hz_pos : 0 < z := div_pos hβ ht_pos
  have hz_lt : z < 1 := (div_lt_one ht_pos).mpr ht
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz_pos]; exact hz_lt
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_nat_sub hα_int
  let G : ℕ × ℕ → ℝ := fun p ↦
    δ⁻¹ * (|b * t| ^ p.1 / (p.1 ! : ℝ)) *
      ((ascPochhammer ℝ p.2).eval (1 + a + p.1) / (p.2 ! : ℝ) * z ^ p.2)
  have hG_nonneg : ∀ p : ℕ × ℕ, 0 ≤ G p := fun ⟨n, k⟩ ↦ by
    have h1an : 0 ≤ 1 + a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp_nn := ascPochhammer_nonneg_of_nonneg h1an k
    dsimp only [G]
    positivity
  have hG_row : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ G (n, k))
        (δ⁻¹ * (|b * t| ^ n / (n ! : ℝ)) * (1 - z) ^ (-(1 + a + (n : ℝ)))) := fun n ↦
    (hasSum_binomial_rpow_neg (1 + a + n) hz_abs).mul_left (δ⁻¹ * (|b * t| ^ n / (n ! : ℝ)))
  have hG_prod : Summable G := by
    rw [summable_prod_of_nonneg hG_nonneg]
    refine ⟨fun n ↦ (hG_row n).summable, ?_⟩
    have houter : Summable fun n : ℕ ↦
        (δ⁻¹ * (1 - z) ^ (-(1 + a))) * ((|b * t| * (1 - z)⁻¹) ^ n / (n ! : ℝ)) :=
      (Real.summable_pow_div_factorial (|b * t| * (1 - z)⁻¹)).mul_left
        (δ⁻¹ * (1 - z) ^ (-(1 + a)))
    refine houter.congr fun n ↦ ?_
    have hexp_n : (1 - z) ^ (-(1 + a + (n : ℝ))) = (1 - z) ^ (-(1 + a)) * ((1 - z)⁻¹) ^ n := by
      rw [show -(1 + a + (n : ℝ)) = -(1 + a) + -(n : ℝ) by ring, Real.rpow_add h1z_pos,
        Real.rpow_neg h1z_pos.le (n : ℝ), Real.rpow_natCast, inv_pow]
    rw [(hG_row n).tsum_eq, hexp_n, mul_pow]
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨n, k⟩ ↦ ?_) hG_prod
  have hx_le : |1 - a - (n : ℝ)| ≤ 1 + a + (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp_le := abs_ascPochhammer_eval_le hx_le k
  have hkα_pos : 0 < |(k : ℝ) - α| := hδ_pos.trans_le (hδ k)
  have hinv_le : |(k : ℝ) - α|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos (hδ k)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, show |-b * t| = |b * t| by rw [neg_mul, abs_neg],
    abs_of_pos (by positivity : 0 < (n ! : ℝ)), abs_div, abs_mul (z ^ k), abs_mul (k ! : ℝ),
    abs_of_pos (pow_pos hz_pos k), abs_of_pos (by positivity : 0 < (k ! : ℝ))]
  dsimp only [G]
  calc |b * t| ^ n / (n ! : ℝ) *
        (z ^ k * |(ascPochhammer ℝ k).eval (1 - a - n)| / ((k ! : ℝ) * |(k : ℝ) - α|))
      = (|b * t| ^ n / (n ! : ℝ)) * (z ^ k / (k ! : ℝ)) *
          (|(ascPochhammer ℝ k).eval (1 - a - n)| * |(k : ℝ) - α|⁻¹) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ (|b * t| ^ n / (n ! : ℝ)) * (z ^ k / (k ! : ℝ)) *
          ((ascPochhammer ℝ k).eval (1 + a + n) * δ⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hp_le hinv_le (by positivity)
          (ascPochhammer_nonneg_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) k)
    _ = δ⁻¹ * (|b * t| ^ n / (n ! : ℝ)) *
          ((ascPochhammer ℝ k).eval (1 + a + n) / (k ! : ℝ) * z ^ k) := by
        ring

/-! ### 3. Long-Time Accelerated Series Theorem and `a = 1` Boundary Disproof -/

private lemma gammaParetoConv_eq_longSeries_reg_of_gt {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    gammaParetoConv a b α β t =
      (∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) +
        (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  let d : ℕ → ℕ → ℝ := fun n k ↦
    (-b * t) ^ n / (n ! : ℝ) *
      ((β / t) ^ k * (ascPochhammer ℝ k).eval (1 - a - n) / ((k ! : ℝ) * ((k : ℝ) - α)))
  have hd_sum : Summable (Function.uncurry d) :=
    (summable_norm_gpcDoubleSeries ha b hα_int hβ ht).of_norm
  have houter_series :
      (∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (-α) (a + n) (β / t)) =
        (β / t) ^ (-α) * ∑' n : ℕ, ∑' k : ℕ, d n k := by
    calc (∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (-α) (a + n) (β / t))
        = ∑' n : ℕ, (β / t) ^ (-α) * ∑' k : ℕ, d n k := by
          refine tsum_congr fun n ↦ ?_
          rw [meromorphicIncompleteBeta_neg_div_eq_rpow_mul_tsum a hα_int hβ ht n, ← mul_assoc,
            mul_comm ((-b * t) ^ n / (n ! : ℝ)), mul_assoc, ← tsum_mul_left]
      _ = (β / t) ^ (-α) * ∑' n : ℕ, ∑' k : ℕ, d n k := tsum_mul_left
  have hpref :
      -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α - 1) * (β / t) ^ (-α) =
        -(α * b ^ a / Real.Gamma a) * t ^ (a - 1) := by
    have hβt_rpow : (β / t) ^ (-α) = β ^ (-α) * t ^ α := by
      rw [Real.div_rpow hβ.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, neg_neg]
    have hβ_cancel : β ^ α * β ^ (-α) = 1 := by
      rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
    have ht_comb : t ^ (a - α - 1) * t ^ α = t ^ (a - 1) := by
      rw [← Real.rpow_add ht_pos, show a - α - 1 + α = a - 1 by ring]
    rw [hβt_rpow]
    calc -(α * b ^ a * β ^ α / Real.Gamma a) * t ^ (a - α - 1) * (β ^ (-α) * t ^ α)
        = -(α * b ^ a / Real.Gamma a) * (β ^ α * β ^ (-α)) * (t ^ (a - α - 1) * t ^ α) := by ring
      _ = -(α * b ^ a / Real.Gamma a) * t ^ (a - 1) := by rw [hβ_cancel, ht_comb, mul_one]
  have hinner : ∀ k : ℕ,
      (-(α * b ^ a / Real.Gamma a) * t ^ (a - 1)) * (∑' n : ℕ, d n k) =
        gpcLongTermReg a b α β t k := by
    intro k
    have hd_k : (∑' n : ℕ, d n k) =
        ((β / t) ^ k / ((k ! : ℝ) * ((k : ℝ) - α))) *
          ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * (ascPochhammer ℝ k).eval (1 - a - n) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [d]; ring
    rw [hd_k, Real.tsum_pow_div_factorial_mul_ascPochhammer ha k (-b * t), gpcLongTermReg_def]
    field_simp [hGa_ne]
  have hreg_sum : Summable (gpcLongTermReg a b α β t) :=
    (summable_nat_add_iff 1).mp (summable_norm_gpcLongTermReg ha hb.le hα_int hβ ht.le).of_norm
  have hfubini :
      (-(α * b ^ a / Real.Gamma a) * t ^ (a - 1)) * (∑' n : ℕ, ∑' k : ℕ, d n k) =
        ∑' k : ℕ, gpcLongTermReg a b α β t k := by
    rw [← hd_sum.tsum_comm, ← tsum_mul_left]
    exact tsum_congr hinner
  have hk0 : gpcLongTermReg a b α β t 0 =
      b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) := by
    have ha_nat : ∀ m : ℕ, a + m ≠ 0 := fun m ↦ by positivity
    rw [gpcLongTermReg_def, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero, Real.regularizedKummerM_self ha_nat (-b * t)]
    field_simp [hα.ne', hGa_ne]
    ring
  have hsplit := hreg_sum.sum_add_tsum_nat_add 1
  rw [Finset.range_one, sum_singleton, hk0] at hsplit
  rw [gammaParetoConv_eq_partialLongSeries ha hb hα hα_int hβ ht, houter_series, ← mul_assoc,
    hpref, hfubini, ← hsplit]
  ring

private lemma continuousOn_longSeries_asymptote {a : ℝ} (b α β : ℝ) (hβ : 0 < β) :
    ContinuousOn
      (fun u : ℝ ↦
        b ^ a / Real.Gamma a * Real.exp (-b * u) * u ^ (a - 1) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            u ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * u))
      (Ici β) := by
  have hu_ne : ∀ u ∈ Ici β, u ≠ 0 := fun u hu ↦ (hβ.trans_le hu).ne'
  have hc_exp : ContinuousOn (fun u : ℝ ↦ b ^ a / Real.Gamma a * Real.exp (-b * u)) (Ici β) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hc_pow1 : ContinuousOn (fun u : ℝ ↦ u ^ (a - 1)) (Ici β) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hu_ne u hu)
  have hc_pow2 : ContinuousOn (fun u : ℝ ↦
      Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) * u ^ (a - α - 1))
      (Ici β) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hu_ne u hu))
  have hc_kum : ContinuousOn
      (fun u : ℝ ↦ Real.regularizedKummerM a (a - α) (-b * u)) (Ici β) :=
    ((Real.continuous_regularizedKummerM a (a - α)).comp
      (continuous_const.mul continuous_id)).continuousOn
  exact (hc_exp.mul hc_pow1).sub (hc_pow2.mul hc_kum)

private lemma gammaParetoConv_eq_longSeries_reg_of_ge {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β ≤ t) :
    gammaParetoConv a b α β t =
      (∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) +
        (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · let R : ℝ → ℝ := fun u ↦
      (∑' k : ℕ, gpcLongTermReg a b α β u (k + 1)) +
        (b ^ a / Real.Gamma a * Real.exp (-b * u) * u ^ (a - 1) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            u ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * u))
    have hL_cont : ContinuousWithinAt (gammaParetoConv a b α β) (Ioi β) β :=
      (continuous_gammaParetoConv ha hb hα hβ).continuousWithinAt
    have hR_cont : ContinuousWithinAt R (Ioi β) β :=
      (((continuousOn_tsum_gpcLongTermReg ha hb.le hα_int hβ).add
        (continuousOn_longSeries_asymptote b α β hβ)) β le_rfl).mono Ioi_subset_Ici_self
    have heq_Ioi : R =ᶠ[nhdsWithin β (Ioi β)] gammaParetoConv a b α β := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (gammaParetoConv_eq_longSeries_reg_of_gt ha hb hα hα_int hβ hu).symm
    exact tendsto_nhds_unique hL_cont (hR_cont.tendsto.congr' heq_Ioi)
  · exact gammaParetoConv_eq_longSeries_reg_of_gt ha hb hα hα_int hβ ht_gt

/-- **Long-time accelerated series representation of `gammaParetoConv` (regularized form)**:
for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), `0 < β`, and every `t : ℝ`, `gammaParetoConv a b α β t`
equals the regularized Kummer `₁F̃₁` long-time series plus the gamma-density and reflection
asymptote terms, holding unconditionally across positive integer shapes `a ∈ ℕ_{≥ 1}` and at the
threshold `t = β`. -/
theorem gammaParetoConv_eq_longSeries_regularized {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gammaParetoConv a b α β t =
      -unitStep (t - β) * (α * b ^ a) * t ^ (a - 1) *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)) +
        unitStep (t - β) *
          (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  rcases lt_or_ge t β with ht | ht
  · rw [gammaParetoConv_eq_zero_of_le a b α ht.le, unitStep_of_neg (sub_neg.mpr ht)]
    simp
  · rw [gammaParetoConv_eq_longSeries_reg_of_ge ha hb hα hα_int hβ ht,
      unitStep_of_nonneg (sub_nonneg.mpr ht), one_mul]
    have htsum : (∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) =
        -(α * b ^ a) * t ^ (a - 1) *
          ∑' k : ℕ,
            (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ gpcLongTermReg_def a b α β t (k + 1)
    rw [htsum]
    ring

/-- **Long-time accelerated series representation of `gammaParetoConv` (unregularized `₁F₁`
form)**: when `0 < a` is not a positive integer (`∀ m : ℕ, a ≠ m + 1`), `0 < b`, `0 < α` (`α ∉ ℕ`),
and `0 < β`, `gammaParetoConv a b α β t` is given across all `t : ℝ` by the rising-factorial
`Real.kummerM` expansion. -/
theorem gammaParetoConv_eq_longSeries {a b α β : ℝ}
    (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (hb : 0 < b)
    (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gammaParetoConv a b α β t =
      -unitStep (t - β) * (α * b ^ a / Real.Gamma a) * t ^ (a - 1) *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (1 - a) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.kummerM a (a - (k + 1 : ℕ)) (-b * t)) +
        unitStep (t - β) *
          (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [gammaParetoConv_eq_longSeries_regularized ha hb hα hα_int hβ t]
  have htsum :
      (∑' k : ℕ,
          (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)) =
        (Real.Gamma a)⁻¹ *
          ∑' k : ℕ,
            (β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (1 - a) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.kummerM a (a - (k + 1 : ℕ)) (-b * t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hbridge :=
      Real.neg_one_pow_mul_gamma_mul_regularizedKummerM_eq_kummerM ha ha_int (k + 1) (-b * t)
    have hdiv : (-1 : ℝ) ^ (k + 1) * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) =
        (Real.Gamma a)⁻¹ *
          ((ascPochhammer ℝ (k + 1)).eval (1 - a) * Real.kummerM a (a - (k + 1 : ℕ)) (-b * t)) := by
      rw [inv_mul_eq_div, eq_div_iff hGa_ne]
      linear_combination hbridge
    calc (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
          Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)
        = (β / t) ^ (k + 1) / (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            ((-1 : ℝ) ^ (k + 1) * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)) := by ring
      _ = (Real.Gamma a)⁻¹ *
            ((β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (1 - a) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.kummerM a (a - (k + 1 : ℕ)) (-b * t)) := by
          rw [hdiv]; ring
  rw [htsum, div_eq_mul_inv]
  ring

/-- Disproof of the unregularized `(1 - a)_{k + 1}` long-time series at unit shape `a = 1`: for
`0 < b`, `0 < α < 1`, `0 < β < t`, and every real sequence `F : ℕ → ℝ` substituted for the
undefined nonpositive-lower-parameter Kummer factor `₁F₁(1, -k; -b * t)`, the rising factorial
`(1 - 1)_{k + 1} = 0` annihilates every summand while the true analytic-continuation series sum is
strictly negative. -/
theorem gammaParetoConv_one_ne_unregularized_longSeries {b α β t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : β < t) (F : ℕ → ℝ) :
    gammaParetoConv 1 b α β t ≠
      -(α * b ^ (1 : ℝ) / Real.Gamma 1) * t ^ ((1 : ℝ) - 1) *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ)) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) * F k) +
        (b ^ (1 : ℝ) / Real.Gamma 1 * Real.exp (-b * t) * t ^ ((1 : ℝ) - 1) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ (1 : ℝ) * β ^ α / Real.Gamma α) *
            t ^ ((1 : ℝ) - α - 1) * Real.regularizedKummerM 1 ((1 : ℝ) - α) (-b * t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hα_int : ∀ m : ℕ, α ≠ m := ne_natCast_of_mem_Ioo_zero_one hα0 hα1
  have hzero_tsum :
      (∑' k : ℕ,
        (β / t) ^ (k + 1) * (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ)) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) * F k) = 0 := by
    simp [sub_self, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero _)]
  rw [hzero_tsum, mul_zero, zero_add,
    gammaParetoConv_eq_longSeries_reg_of_gt zero_lt_one hb hα0 hα_int hβ ht]
  have hsum_reg : Summable fun k : ℕ ↦ -gpcLongTermReg 1 b α β t (k + 1) :=
    (summable_norm_gpcLongTermReg zero_lt_one hb.le hα_int hβ ht.le).of_norm.neg
  have hterm_pos : ∀ k : ℕ, 0 < -gpcLongTermReg 1 b α β t (k + 1) := by
    intro k
    have h1 := pochhammer_inner_tsum_one_eq (b := b) (t := t) (Nat.le_add_left 1 k)
    have h2 := Real.tsum_pow_div_factorial_mul_ascPochhammer zero_lt_one (k + 1) (-b * t)
    have h12 : (∑' n : ℕ, (-b * t) ^ n * (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ) - n) /
          (n ! : ℝ)) =
        ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) * (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ) - n) :=
      tsum_congr fun n ↦ by ring
    have hkum : (-1 : ℝ) ^ (k + 1) * Real.regularizedKummerM 1 ((1 : ℝ) - (k + 1 : ℕ)) (-b * t) =
        (b * t) ^ (k + 1) * Real.exp (-b * t) := by
      rw [h12, h2, Real.Gamma_one, mul_one] at h1
      exact h1
    have hval : -gpcLongTermReg 1 b α β t (k + 1) =
        (α * b ^ (1 : ℝ)) * t ^ ((1 : ℝ) - 1) *
          ((β / t) ^ (k + 1) / (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            ((b * t) ^ (k + 1) * Real.exp (-b * t))) := by
      rw [gpcLongTermReg_def, ← hkum]
      ring
    have hkα_pos : 0 < ((k + 1 : ℕ) : ℝ) - α := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
      linarith
    rw [hval]
    have hbt_pos : 0 < b * t := mul_pos hb ht_pos
    have hβt_pos : 0 < β / t := div_pos hβ ht_pos
    positivity
  have htsum_pos : 0 < ∑' k : ℕ, -gpcLongTermReg 1 b α β t (k + 1) :=
    hsum_reg.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
  rw [tsum_neg] at htsum_pos
  linarith

/-! ### 4. Combined Short- and Long-Time Series Acceleration Algorithm -/

/-- Piecewise combined short- and long-time GPC evaluation with transition cutoff `c : ℝ`:
returns `0` for `t ≤ β`, the short-time incomplete-Beta series for `β < t < c`, and the
regularized long-time Kummer series plus asymptote for `t ≥ max β c`. -/
def gpcCombinedWithCutoff (c a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < c then
    (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
      ∑' n : ℕ, gpcShortTerm a b α β t n
  else
    (∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) +
      (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t))

/-- Defining formula for `gpcCombinedWithCutoff`. -/
theorem gpcCombinedWithCutoff_def (c a b α β t : ℝ) :
    gpcCombinedWithCutoff c a b α β t =
      if t ≤ β then 0
      else if t < c then
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          ∑' n : ℕ, gpcShortTerm a b α β t n
      else
        (∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) +
          (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  rfl

@[simp, grind =]
theorem gpcCombinedWithCutoff_of_le (c a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcCombinedWithCutoff c a b α β t = 0 := by
  rw [gpcCombinedWithCutoff_def, ite_eq_left ht]

/-- Combined short- and long-time GPC evaluation at the transition cutoff `4 * β`. -/
def gpcCombined (a b α β t : ℝ) : ℝ :=
  gpcCombinedWithCutoff (4 * β) a b α β t

/-- Defining formula for `gpcCombined`. -/
theorem gpcCombined_def (a b α β t : ℝ) :
    gpcCombined a b α β t = gpcCombinedWithCutoff (4 * β) a b α β t := by
  rfl

@[simp, grind =]
theorem gpcCombined_of_le (a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcCombined a b α β t = 0 := by
  rw [gpcCombined_def, gpcCombinedWithCutoff_of_le _ _ _ _ ht]

/-- Unregularized combined short- and long-time GPC evaluation at cutoff `4 * β`, using
`gpcLongTerm` (`Real.kummerM`) in the long-time branch `t ≥ 4 * β`. -/
def gpcCombinedUnreg (a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < 4 * β then
    (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
      ∑' n : ℕ, gpcShortTerm a b α β t n
  else
    (∑' k : ℕ, gpcLongTerm a b α β t (k + 1)) +
      (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t))

/-- Defining formula for `gpcCombinedUnreg`. -/
theorem gpcCombinedUnreg_def (a b α β t : ℝ) :
    gpcCombinedUnreg a b α β t =
      if t ≤ β then 0
      else if t < 4 * β then
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          ∑' n : ℕ, gpcShortTerm a b α β t n
      else
        (∑' k : ℕ, gpcLongTerm a b α β t (k + 1)) +
          (b ^ a / Real.Gamma a * Real.exp (-b * t) * t ^ (a - 1) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * t)) := by
  rfl

@[simp, grind =]
theorem gpcCombinedUnreg_of_le (a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcCombinedUnreg a b α β t = 0 := by
  rw [gpcCombinedUnreg_def, ite_eq_left ht]

/-- Cutoff-invariance and exactness of `gpcCombinedWithCutoff`: for every transition cutoff `c : ℝ`
and all `t : ℝ`, `gpcCombinedWithCutoff c a b α β t` equals `gammaParetoConv a b α β t` whenever
`0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem gpcCombinedWithCutoff_eq_gammaParetoConv (c : ℝ) {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gpcCombinedWithCutoff c a b α β t = gammaParetoConv a b α β t := by
  rw [gpcCombinedWithCutoff_def]
  split_ifs with htβ htc
  · exact (gammaParetoConv_eq_zero_of_le a b α htβ).symm
  · have ht : β < t := lt_of_not_ge htβ
    rw [gammaParetoConv_eq_shortSeries ha hb hα hβ t,
      unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul]
    congr 1
    exact tsum_congr fun n ↦ gpcShortTerm_def a b α β t n
  · have ht : β < t := lt_of_not_ge htβ
    exact (gammaParetoConv_eq_longSeries_reg_of_gt ha hb hα hα_int hβ ht).symm

/-- Exactness of the regularized combined short- and long-time GPC evaluation at cutoff `4 * β`
across all `t : ℝ` for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem gpcCombined_eq_gammaParetoConv {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gpcCombined a b α β t = gammaParetoConv a b α β t := by
  rw [gpcCombined_def]
  exact gpcCombinedWithCutoff_eq_gammaParetoConv (4 * β) ha hb hα hα_int hβ t

/-- Exactness of the unregularized combined short- and long-time GPC evaluation at cutoff `4 * β`
across all `t : ℝ` when `0 < a` (`∀ m : ℕ, a ≠ m + 1`), `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem gpcCombinedUnreg_eq_gammaParetoConv {a b α β : ℝ}
    (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (hb : 0 < b)
    (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gpcCombinedUnreg a b α β t = gammaParetoConv a b α β t := by
  have heq : gpcCombinedUnreg a b α β t = gpcCombined a b α β t := by
    rw [gpcCombinedUnreg_def, gpcCombined_def, gpcCombinedWithCutoff_def]
    split_ifs with htβ htc
    · rfl
    · rfl
    · congr 1
      exact tsum_congr fun k ↦ (gpcLongTermReg_eq_gpcLongTerm ha ha_int b α β t (k + 1)).symm
  rw [heq]
  exact gpcCombined_eq_gammaParetoConv ha hb hα hα_int hβ t

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness (Dog 1 Metformin Parameters) -/

/-- Dog 1 intravenous metformin gamma shape parameter `a = 0.3493` (dimensionless). -/
def dog1ShapeA : ℝ :=
  3493 / 10000

/-- Defining value for `dog1ShapeA`. -/
theorem dog1ShapeA_def : dog1ShapeA = 3493 / 10000 := by
  rfl

/-- Dog 1 intravenous metformin gamma rate parameter `b = 0.7318` (in `h⁻¹`). -/
def dog1RateB : ℝ :=
  7318 / 10000

/-- Defining value for `dog1RateB`. -/
theorem dog1RateB_def : dog1RateB = 7318 / 10000 := by
  rfl

/-- Dog 1 intravenous metformin Pareto tail exponent `α = 0.2644` (dimensionless). -/
def dog1ParetoAlpha : ℝ :=
  2644 / 10000

/-- Defining value for `dog1ParetoAlpha`. -/
theorem dog1ParetoAlpha_def : dog1ParetoAlpha = 2644 / 10000 := by
  rfl

/-- Dog 1 intravenous metformin Pareto circulation-delay scale `β = 25 / 3600` (in hours, i.e.,
`25` seconds). -/
def dog1ParetoBeta : ℝ :=
  25 / 3600

/-- Defining value for `dog1ParetoBeta`. -/
theorem dog1ParetoBeta_def : dog1ParetoBeta = 25 / 3600 := by
  rfl

/-- Joint intended-domain non-vacuity theorem for the Dog 1 metformin GPC parameter vector
`(a, b, α, β) = (3493 / 10000, 7318 / 10000, 2644 / 10000, 25 / 3600)`, simultaneously verifying
all positivity, `(0, 1)` bounds, integer-avoidance hypotheses, transition-cutoff separation,
summand-monotonicity inequality `β / (4 * β) + b * β ≤ 1`, density positivity at `t = 4 * β` and
`t = 12`, unregularized combined-series exactness at `t = 12`, and strict magnitude decrease of
`gpcLongTerm` at `t = 12` for all `k ≥ 1`. -/
theorem dog1_metformin_joint_nonvacuity :
    0 < dog1ShapeA ∧
      dog1ShapeA < 1 ∧
      (∀ m : ℤ, dog1ShapeA ≠ m) ∧
      (∀ m : ℕ, dog1ShapeA ≠ (m + 1 : ℝ)) ∧
      dog1ShapeA ≠ 1 ∧
      0 < dog1RateB ∧
      0 < dog1ParetoAlpha ∧
      dog1ParetoAlpha < 1 ∧
      (∀ m : ℕ, dog1ParetoAlpha ≠ m) ∧
      0 < dog1ParetoBeta ∧
      dog1ParetoBeta < 4 * dog1ParetoBeta ∧
      dog1ParetoBeta / (4 * dog1ParetoBeta) + dog1RateB * dog1ParetoBeta ≤ 1 ∧
      0 < gammaParetoConv dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta
            (4 * dog1ParetoBeta) ∧
      0 < gammaParetoConv dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta 12 ∧
      gpcCombinedUnreg dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta 12 =
        gammaParetoConv dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta 12 ∧
      (∀ k : ℕ, 1 ≤ k →
        |gpcLongTerm dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta 12 (k + 1)| <
          |gpcLongTerm dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta 12 k|) := by
  have ha0 : 0 < dog1ShapeA := by rw [dog1ShapeA_def]; norm_num
  have ha1 : dog1ShapeA < 1 := by rw [dog1ShapeA_def]; norm_num
  have ha_nat : ∀ m : ℕ, dog1ShapeA ≠ m := ne_natCast_of_mem_Ioo_zero_one ha0 ha1
  have ha_int : ∀ m : ℤ, dog1ShapeA ≠ m := ne_intCast_of_pos_of_ne_natCast ha0 ha_nat
  have ha_succ : ∀ m : ℕ, dog1ShapeA ≠ (m + 1 : ℝ) := fun m ↦ by
    simpa [Nat.cast_succ] using ha_nat (m + 1)
  have ha_ne_one : dog1ShapeA ≠ 1 := ha1.ne
  have hb : 0 < dog1RateB := by rw [dog1RateB_def]; norm_num
  have hα0 : 0 < dog1ParetoAlpha := by rw [dog1ParetoAlpha_def]; norm_num
  have hα1 : dog1ParetoAlpha < 1 := by rw [dog1ParetoAlpha_def]; norm_num
  have hα_nat : ∀ m : ℕ, dog1ParetoAlpha ≠ m := ne_natCast_of_mem_Ioo_zero_one hα0 hα1
  have hβ : 0 < dog1ParetoBeta := by rw [dog1ParetoBeta_def]; norm_num
  have hβ4 : dog1ParetoBeta < 4 * dog1ParetoBeta := by linarith
  have hsum4 : dog1ParetoBeta / (4 * dog1ParetoBeta) + dog1RateB * dog1ParetoBeta ≤ 1 := by
    rw [dog1RateB_def, dog1ParetoBeta_def]; norm_num
  have hβ12 : dog1ParetoBeta < 12 := by rw [dog1ParetoBeta_def]; norm_num
  have hsum12 : dog1ParetoBeta / 12 + dog1RateB * dog1ParetoBeta ≤ 1 := by
    rw [dog1RateB_def, dog1ParetoBeta_def]; norm_num
  refine ⟨ha0, ha1, ha_int, ha_succ, ha_ne_one, hb, hα0, hα1, hα_nat, hβ, hβ4, hsum4,
    gammaParetoConv_pos ha0 hb hα0 hβ hβ4,
    gammaParetoConv_pos ha0 hb hα0 hβ hβ12,
    gpcCombinedUnreg_eq_gammaParetoConv ha0 ha_succ hb hα0 hα_nat hβ 12,
    fun k hk ↦ abs_gpcLongTerm_succ_lt_of_add_le_one ha0 ha1 hb hα0 hα1 hβ hβ12 hsum12 hk⟩

end Papers.arxiv_2109_04038

end
