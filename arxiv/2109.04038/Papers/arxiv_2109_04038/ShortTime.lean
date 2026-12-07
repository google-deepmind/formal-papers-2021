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
public import Papers.arxiv_2109_04038.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Short-Time Incomplete-Beta Series for the Gamma–Pareto Type I Convolution

Short-time Maclaurin–incomplete-Beta power-series representations for the gamma–Pareto type I
convolution density, its cumulative and super-cumulative distribution functions, and its time
derivative from Carl A. Wesolowski, Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration
algorithm for the gamma-Pareto (type I) convolution and related functions of interest for
pharmacokinetics* (`arXiv:2109.04038v2`), proved in Lean with standard Lean axioms.

## Main declarations

* `hasSum_gammaParetoConv_shortSeries`, `gammaParetoConv_eq_shortSeries`: short-time
  incomplete-Beta series expansion of `gammaParetoConv a b α β t` on `(β, ∞)` and unit-step
  identity across all `t : ℝ`.
* `hasSum_gammaParetoCDF_shortSeries`, `gammaParetoCDF_eq_shortSeries`: short-time incomplete-Beta
  series expansion of the cumulative distribution `gammaParetoCDF a b α β t`.
* `hasSum_gammaParetoSuperCDF_shortSeries`, `gammaParetoSuperCDF_eq_shortSeries`: short-time
  incomplete-Beta series expansion of the super-cumulative distribution
  `gammaParetoSuperCDF a b α β t`.
* `hasDerivAt_gammaParetoConv_shortSeries_scaled`, `differentiableAt_gammaParetoConv`,
  `deriv_gammaParetoConv_eq_shortSeries_scaled`: pole-free short-time derivative series for
  `gammaParetoConv a b α β` on `(β, ∞)` via `Real.scaledIncompleteBeta`, valid for all `0 < a`
  (including `a = 1`).
* `deriv_gammaParetoConv_eq_shortSeries`: unscaled `(a + n - 1)` incomplete-Beta short-time
  derivative series on `(β, ∞)` for `0 < a` with `a ≠ 1`.
* `deriv_gammaParetoConv_one`, `deriv_gammaParetoConv_one_ne_unregularized_shortSeries`:
  closed-form exponential-case derivative at `a = 1` and disproof showing that no real value `B0`
  assigned to the `n = 0` incomplete-Beta factor reproduces `deriv (gammaParetoConv 1 b α β) t` in
  the unscaled product `(1 + n - 1) * B_{1 - β / t}(1 + n - 1, -α)`.

## Source correspondence

* `arXiv:2109.04038v2` (`New_GPC_algorithm_accepted_pdflatex.tex`):
  * Short-time GPC series (``, ``):
    `hasSum_gammaParetoConv_shortSeries`, `gammaParetoConv_eq_shortSeries`.
  * Short-time CDF series (``):
    `hasSum_gammaParetoCDF_shortSeries`, `gammaParetoCDF_eq_shortSeries`.
  * Short-time super-cumulative series (``):
    `hasSum_gammaParetoSuperCDF_shortSeries`, `gammaParetoSuperCDF_eq_shortSeries`.
  * Short-time derivative series (``):
    `hasDerivAt_gammaParetoConv_shortSeries_scaled`, `differentiableAt_gammaParetoConv`,
    `deriv_gammaParetoConv_eq_shortSeries_scaled`, `deriv_gammaParetoConv_eq_shortSeries`,
    `deriv_gammaParetoConv_one`, `deriv_gammaParetoConv_one_ne_unregularized_shortSeries`.

## Formalization Notes

* Statement discrepancy in `` at unit gamma shape `a = 1`: the `n = 0` summand of
  `\sum_{n=0}^{\infty} \frac{(a + n - 1)(-b t)^n}{n!} B_{1 - \beta / t}(a + n - 1, -\alpha)` writes
  the unregularized product `(a - 1) B_{1 - \beta / t}(a - 1, -\alpha)`, which has a removable
  `0 × ∞` singularity at `a = 1` with analytic limit
  `\widetilde{B}_{1 - \beta / t}(0, -\alpha) = 1`.
  Evaluating the unregularized product `(1 + n - 1) * B0` in `ℝ` forces the `n = 0` summand to
  vanish for every `B0 : ℝ`, omitting the positive boundary contribution
  `b * α * β ^ α * t ^ (-α - 1)` (`deriv_gammaParetoConv_one`,
  `deriv_gammaParetoConv_one_ne_unregularized_shortSeries`). Replacing
  `(a + n - 1) * B_z(a + n - 1, -α)` by `Real.scaledIncompleteBeta (a + n - 1) (-α) z` holds for
  all `0 < a` (`deriv_gammaParetoConv_eq_shortSeries_scaled`), and the literal formula holds
  whenever `a ≠ 1` (`deriv_gammaParetoConv_eq_shortSeries`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### Private Analytic Helpers -/

private lemma continuousOn_meromorphicIncompleteBeta_Ico {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ContinuousOn (Real.meromorphicIncompleteBeta c d) (Ico 0 1) := by
  have hc_nat : ∀ m : ℕ, c + m ≠ 0 := fun m ↦ by positivity
  have hpow : ContinuousOn (fun z : ℝ ↦ z ^ c / c) (Ico 0 1) :=
    ((Real.continuous_rpow_const hc.le).div_const c).continuousOn
  have hhg : ContinuousOn (ordinaryHypergeometric c (1 - d) (c + 1) : ℝ → ℝ) (Ico 0 1) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ c (1 - d) (c + 1)).continuousOn.mono
      fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz.1]
        exact hz.2
  refine (hpow.mul hhg).congr fun z hz ↦ ?_
  have hz_abs : |z| < 1 := by
    rw [abs_of_nonneg hz.1]
    exact hz.2
  exact Real.meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric hc_nat d hz_abs

private lemma continuousOn_rpow_mul_meromorphicIncompleteBeta_one_sub_div {c : ℝ} (hc : 0 < c)
    (p d : ℝ) {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun u : ℝ ↦ u ^ p * Real.meromorphicIncompleteBeta c d (1 - β / u)) (Ici β) := by
  have hu_pow : ContinuousOn (fun u : ℝ ↦ u ^ p) (Ici β) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hβ.trans_le hu).ne'
  have hz_cont : ContinuousOn (fun u : ℝ ↦ 1 - β / u) (Ici β) :=
    continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun u hu ↦ (hβ.trans_le hu).ne')
  have hz_maps : MapsTo (fun u : ℝ ↦ 1 - β / u) (Ici β) (Ico 0 1) := by
    intro u hu
    have hu_pos : 0 < u := hβ.trans_le hu
    exact ⟨sub_nonneg.mpr ((div_le_one hu_pos).mpr hu), by linarith [div_pos hβ hu_pos]⟩
  exact hu_pow.mul ((continuousOn_meromorphicIncompleteBeta_Ico hc d).comp hz_cont hz_maps)

private lemma meromorphicIncompleteBeta_le_of_le {c : ℝ} (hc : 0 < c) (n : ℕ) (d : ℝ) {z Z : ℝ}
    (hz0 : 0 ≤ z) (hzZ : z ≤ Z) (hZ1 : Z < 1) :
    Real.meromorphicIncompleteBeta (c + n) d z ≤ Real.meromorphicIncompleteBeta c d Z := by
  have hZ0 : 0 ≤ Z := hz0.trans hzZ
  have hz1 : z < 1 := hzZ.trans_lt hZ1
  have hcn : 0 < c + n := by positivity
  rw [Real.meromorphicIncompleteBeta_eq_integral hcn d hz0 hz1,
    Real.meromorphicIncompleteBeta_eq_integral hc d hZ0 hZ1]
  have hf_Z := Real.intervalIntegrable_meromorphicIncompleteBeta_integrand hcn d hZ0 hZ1
  have hf_z := Real.intervalIntegrable_meromorphicIncompleteBeta_integrand hcn d hz0 hz1
  have hz_mem : z ∈ uIcc 0 Z := by
    rw [uIcc_of_le hZ0]
    exact ⟨hz0, hzZ⟩
  have hf_zZ : IntervalIntegrable (fun x : ℝ ↦ x ^ (c + n - 1) * (1 - x) ^ (d - 1)) volume z Z :=
    hf_Z.mono_set (uIcc_subset_uIcc hz_mem right_mem_uIcc)
  have hstep1 : (∫ x in (0 : ℝ)..z, x ^ (c + n - 1) * (1 - x) ^ (d - 1)) ≤
      ∫ x in (0 : ℝ)..Z, x ^ (c + n - 1) * (1 - x) ^ (d - 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_z hf_zZ]
    have hnonneg : 0 ≤ ∫ x in z..Z, x ^ (c + n - 1) * (1 - x) ^ (d - 1) :=
      intervalIntegral.integral_nonneg hzZ fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (hz0.trans hx.1) _) (Real.rpow_nonneg (by linarith [hx.2]) _)
    linarith
  have hstep2 : (∫ x in (0 : ℝ)..Z, x ^ (c + n - 1) * (1 - x) ^ (d - 1)) ≤
      ∫ x in (0 : ℝ)..Z, x ^ (c - 1) * (1 - x) ^ (d - 1) := by
    rw [intervalIntegral.integral_of_le hZ0, intervalIntegral.integral_of_le hZ0]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hZ0).mp hf_Z)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hZ0).mp
        (Real.intervalIntegrable_meromorphicIncompleteBeta_integrand hc d hZ0 hZ1))
      measurableSet_Ioc fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.trans hZ1.le) (by linarith))
      (Real.rpow_nonneg (by linarith [hx.2]) _)
  exact hstep1.trans hstep2

private lemma rpow_le_max_of_mem_Icc {r R u : ℝ} (hr : 0 < r) (hu : u ∈ Icc r R) (p : ℝ) :
    u ^ p ≤ max (r ^ p) (R ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow (hr.trans_le hu.1).le hu.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hr hu.1 hp.le).trans (le_max_left _ _)

private lemma rpow_mul_neg_mul_pow {b u : ℝ} (hu : 0 < u) (p : ℝ) (n : ℕ) :
    u ^ p * (-b * u) ^ n = (-b) ^ n * u ^ (p + n) := by
  rw [mul_pow, ← Real.rpow_natCast u n, ← mul_assoc, mul_comm (u ^ p) ((-b) ^ n), mul_assoc,
    ← Real.rpow_add hu]

/-! ### 1. Short-Time GPC Density Series -/

private lemma hasSum_gammaParetoConv_core {a b β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (α : ℝ) (hβ : 0 < β) (ht : β < t) :
    HasSum
      (fun n : ℕ ↦
        (-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t))
      (∫ u in (0 : ℝ)..(1 - β / t),
        Real.exp ((-b * t) * u) * (u ^ (a - 1) * (1 - u) ^ (-α - 1))) := by
  set z := 1 - β / t
  have ht_pos : 0 < t := hβ.trans ht
  have hz0 : 0 < z := sub_pos.mpr ((div_lt_one ht_pos).mpr ht)
  have hz1 : z < 1 := by linarith [div_pos hβ ht_pos]
  let F : ℕ → ℝ → ℝ := fun n u ↦
    ((-b * t) * u) ^ n / (n ! : ℝ) * (u ^ (a - 1) * (1 - u) ^ (-α - 1))
  let bound : ℕ → ℝ → ℝ := fun n u ↦
    ((b * t) ^ n / (n ! : ℝ)) * (u ^ (a - 1) * (1 - u) ^ (-α - 1))
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ u in (0 : ℝ)..z, F n u)
      (∫ u in (0 : ℝ)..z, Real.exp ((-b * t) * u) * (u ^ (a - 1) * (1 - u) ^ (-α - 1))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro n
      have hm : Measurable (F n) := by fun_prop
      exact hm.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun u hu ↦ ?_
      rw [uIoc_of_le hz0.le] at hu
      have hw_nonneg : 0 ≤ u ^ (a - 1) * (1 - u) ^ (-α - 1) :=
        mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hw_nonneg]
      have habs_btu : |(-b * t) * u| ≤ b * t := by
        rw [abs_mul, show |-b * t| = b * t by rw [neg_mul, abs_neg, abs_of_pos (mul_pos hb ht_pos)],
          abs_of_pos hu.1]
        exact mul_le_of_le_one_right (mul_pos hb ht_pos).le (hu.2.trans hz1.le)
      dsimp only [bound]
      gcongr
    · refine Eventually.of_forall fun u _ ↦ ?_
      exact (Real.summable_pow_div_factorial (b * t)).mul_right _
    · have htsum_eq : (fun u : ℝ ↦ ∑' n : ℕ, bound n u) =
          fun u ↦ (∑' n : ℕ, (b * t) ^ n / (n ! : ℝ)) * (u ^ (a - 1) * (1 - u) ^ (-α - 1)) := by
        funext u
        exact tsum_mul_right
      rw [htsum_eq]
      exact (Real.intervalIntegrable_meromorphicIncompleteBeta_integrand
        ha (-α) hz0.le hz1).const_mul _
    · refine Eventually.of_forall fun u _ ↦ ?_
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp ((-b * t) * u)).mul_right _
  refine hsum_int.congr_fun fun n ↦ ?_
  have han : 0 < a + n := by positivity
  rw [Real.meromorphicIncompleteBeta_eq_integral han (-α) hz0.le hz1,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hz0.le, intervalIntegral.integral_of_le hz0.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  dsimp only [F]
  have hbtu_pow : ((-b * t) * u) ^ n = (-b * t) ^ n * u ^ (n : ℝ) := by
    rw [mul_pow, Real.rpow_natCast]
  have hu_pow : u ^ (n : ℝ) * u ^ (a - 1) = u ^ (a + n - 1) := by
    rw [← Real.rpow_add hu.1]
    congr 1
    ring
  rw [hbtu_pow]
  calc
    (-b * t) ^ n / (n ! : ℝ) * (u ^ (a + n - 1) * (1 - u) ^ (-α - 1))
      = (-b * t) ^ n / (n ! : ℝ) * ((u ^ (n : ℝ) * u ^ (a - 1)) * (1 - u) ^ (-α - 1)) := by
        rw [hu_pow]
    _ = (-b * t) ^ n * u ^ (n : ℝ) / (n ! : ℝ) * (u ^ (a - 1) * (1 - u) ^ (-α - 1)) := by ring

private lemma gammaParetoConv_eq_mul_integral_unit {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    gammaParetoConv a b α β t =
      (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
        ∫ u in (0 : ℝ)..(1 - β / t),
          Real.exp ((-b * t) * u) * (u ^ (a - 1) * (1 - u) ^ (-α - 1)) := by
  have ht_pos : 0 < t := hβ.trans ht
  set z := 1 - β / t
  have hz0 : 0 < z := sub_pos.mpr ((div_lt_one ht_pos).mpr ht)
  have hz1 : z < 1 := by linarith [div_pos hβ ht_pos]
  have htz : t * z = t - β := by
    dsimp only [z]
    field_simp [ht_pos.ne']
  rw [gammaParetoConv_eq_integral ha hb hα hβ ht]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
      (α * β ^ α * (t - x) ^ (-(α + 1)))) ht_pos.ne' (a := (0 : ℝ)) (b := z)
  simp only [mul_zero, htz, smul_eq_mul] at hcomp
  have hinv : ∫ x in (0 : ℝ)..(t - β),
      b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
        (α * β ^ α * (t - x) ^ (-(α + 1))) =
      t * ∫ u in (0 : ℝ)..z,
        b ^ a / Real.Gamma a * (t * u) ^ (a - 1) * Real.exp (-(b * (t * u))) *
          (α * β ^ α * (t - t * u) ^ (-(α + 1))) := by
    rw [hcomp, mul_inv_cancel_left₀ ht_pos.ne']
  rw [hinv, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hz0.le, intervalIntegral.integral_of_le hz0.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have htu_pow : (t * u) ^ (a - 1) = t ^ (a - 1) * u ^ (a - 1) :=
    Real.mul_rpow ht_pos.le hu.1.le
  have hsub_pow : (t - t * u) ^ (-(α + 1)) = t ^ (-α - 1) * (1 - u) ^ (-α - 1) := by
    rw [show t - t * u = t * (1 - u) by ring, show -(α + 1) = -α - 1 by ring,
      Real.mul_rpow ht_pos.le h1u.le]
  have ht_comb : t * t ^ (a - 1) * t ^ (-α - 1) = t ^ (a - α - 1) := by
    have hta : t * t ^ (a - 1) = t ^ a := by
      rw [mul_comm, ← Real.rpow_add_one ht_pos.ne' (a - 1), sub_add_cancel]
    rw [hta, ← Real.rpow_add ht_pos]
    congr 1
    ring
  rw [htu_pow, hsub_pow, show -(b * (t * u)) = (-b * t) * u by ring]
  calc
    t * (b ^ a / Real.Gamma a * (t ^ (a - 1) * u ^ (a - 1)) * Real.exp ((-b * t) * u) *
        (α * β ^ α * (t ^ (-α - 1) * (1 - u) ^ (-α - 1))))
      = (b ^ a * α * β ^ α / Real.Gamma a) * (t * t ^ (a - 1) * t ^ (-α - 1)) *
          (Real.exp ((-b * t) * u) * (u ^ (a - 1) * (1 - u) ^ (-α - 1))) := by ring
    _ = (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          (Real.exp ((-b * t) * u) * (u ^ (a - 1) * (1 - u) ^ (-α - 1))) := by rw [ht_comb]

/-- Short-time Maclaurin–incomplete-Beta series convergence for the gamma–Pareto type I convolution
density `gammaParetoConv a b α β t` when `0 < a`, `0 < b`, `0 < α`, and `0 < β < t`. -/
theorem hasSum_gammaParetoConv_shortSeries {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    HasSum
      (fun n : ℕ ↦
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
          ((-b * t) ^ n / (n ! : ℝ) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t)))
      (gammaParetoConv a b α β t) := by
  rw [gammaParetoConv_eq_mul_integral_unit ha hb hα hβ ht]
  exact (hasSum_gammaParetoConv_core ha hb α hβ ht).mul_left
    ((b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1))

/-- Global short-time incomplete-Beta series representation of `gammaParetoConv a b α β t` across
all real times `t` for positive parameters `a`, `b`, `α`, and `β`. -/
theorem gammaParetoConv_eq_shortSeries {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    gammaParetoConv a b α β t =
      unitStep (t - β) * (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 1) *
        ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
          Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) := by
  rcases lt_trichotomy t β with ht | rfl | ht
  · rw [gammaParetoConv_eq_zero_of_le a b α ht.le, unitStep_of_neg (sub_neg.mpr ht)]
    simp
  · rw [gammaParetoConv_eq_zero_of_le a b α le_rfl, div_self hβ.ne', sub_self]
    have hzero : ∀ n : ℕ, Real.meromorphicIncompleteBeta (a + n) (-α) 0 = 0 := fun n ↦
      Real.meromorphicIncompleteBeta_zero_right (by positivity) (-α)
    simp [hzero]
  · rw [unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul,
      gammaParetoConv_eq_mul_integral_unit ha hb hα hβ ht,
      (hasSum_gammaParetoConv_core ha hb α hβ ht).tsum_eq]

/-! ### 2 & 3. Short-Time CDF and Super-CDF Series via Termwise Antidifferentiation -/

private lemma norm_weighted_shortSeries_term_le {c b α β T K : ℝ} {v : ℕ → ℝ}
    (hc : 0 < c) (hb : 0 < b) (hβ : 0 < β) (hβT : β < T) (hK : 0 ≤ K)
    (hv : ∀ n : ℕ, |v n| ≤ K / (n ! : ℝ)) (p : ℝ) (n : ℕ) {u : ℝ} (hu : u ∈ Icc β T) :
    ‖u ^ p * ((-b * u) ^ n * v n * Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u))‖ ≤
      (max (β ^ p) (T ^ p) * K * Real.meromorphicIncompleteBeta c (-α) (1 - β / T)) *
        ((b * T) ^ n / (n ! : ℝ)) := by
  have hT_pos : 0 < T := hβ.trans hβT
  have hu_pos : 0 < u := hβ.trans_le hu.1
  have hZT1 : 1 - β / T < 1 := by linarith [div_pos hβ hT_pos]
  have hzu0 : 0 ≤ 1 - β / u := sub_nonneg.mpr ((div_le_one hu_pos).mpr hu.1)
  have hzuZ : 1 - β / u ≤ 1 - β / T :=
    sub_le_sub_left (div_le_div_of_nonneg_left hβ.le hu_pos hu.2) 1
  have hib_nonneg : 0 ≤ Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u) :=
    Real.meromorphicIncompleteBeta_nonneg (by positivity) (-α) hzu0 (hzuZ.trans_lt hZT1)
  have hib_le : Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u) ≤
      Real.meromorphicIncompleteBeta c (-α) (1 - β / T) :=
    meromorphicIncompleteBeta_le_of_le hc n (-α) hzu0 hzuZ hZT1
  have hu_le : u ^ p ≤ max (β ^ p) (T ^ p) := rpow_le_max_of_mem_Icc hβ hu p
  have hpow_le : |-b * u| ^ n ≤ (b * T) ^ n := by
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos hb hu_pos)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu.2 hb.le) n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos hu_pos _), abs_of_nonneg hib_nonneg]
  calc
    u ^ p * (|-b * u| ^ n * |v n| * Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u))
      ≤ max (β ^ p) (T ^ p) *
          ((b * T) ^ n * (K / (n ! : ℝ)) * Real.meromorphicIncompleteBeta c (-α) (1 - β / T)) := by
        have hmax_pos : 0 ≤ max (β ^ p) (T ^ p) :=
          (Real.rpow_nonneg hβ.le _).trans (le_max_left _ _)
        exact mul_le_mul hu_le
          (mul_le_mul (mul_le_mul hpow_le (hv n) (by positivity) (by positivity))
            hib_le hib_nonneg (by positivity))
          (by positivity) hmax_pos
    _ = (max (β ^ p) (T ^ p) * K * Real.meromorphicIncompleteBeta c (-α) (1 - β / T)) *
          ((b * T) ^ n / (n ! : ℝ)) := by ring

private lemma hasSum_antideriv_shortSeries {F_anti f_deriv : ℝ → ℝ} {c b α β P K : ℝ}
    {w : ℕ → ℝ} (hc : 0 < c) (hb : 0 < b) (hβ : 0 < β) (hK : 0 ≤ K)
    (hw : ∀ n : ℕ, |w n| ≤ K / (n ! : ℝ)) (hF_β : F_anti β = 0)
    (hF_deriv : ∀ u : ℝ, HasDerivAt F_anti (f_deriv u) u)
    (hf_series : ∀ u > β, HasSum
      (fun n : ℕ ↦ P * u ^ (c - α - 1) *
        ((-b * u) ^ n * w n * Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u)))
      (f_deriv u))
    {t : ℝ} (ht : β < t) :
    HasSum
      (fun n : ℕ ↦ P * t ^ (c - α) *
        ((-b * t) ^ n * (w n / (c + n)) *
          Real.meromorphicIncompleteBeta (c + 1 + n) (-α) (1 - β / t)))
      (F_anti t) := by
  set T := t + 1
  have htT : t < T := lt_add_one t
  have hβT : β < T := ht.trans htT
  let G : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (c - α) * ((-b * u) ^ n * (w n / (c + n)) *
      Real.meromorphicIncompleteBeta (c + 1 + n) (-α) (1 - β / u))
  let g : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (c - α - 1) * ((-b * u) ^ n * w n * Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u))
  let CG : ℝ := max (β ^ (c - α)) (T ^ (c - α)) * (K / c) *
    Real.meromorphicIncompleteBeta (c + 1) (-α) (1 - β / T)
  let Cg : ℝ := max (β ^ (c - α - 1)) (T ^ (c - α - 1)) * K *
    Real.meromorphicIncompleteBeta c (-α) (1 - β / T)
  have hw_div : ∀ n : ℕ, |w n / (c + n)| ≤ (K / c) / (n ! : ℝ) := by
    intro n
    have hcn_pos : 0 < c + n := by positivity
    rw [abs_div, abs_of_pos hcn_pos]
    calc
      |w n| / (c + n) ≤ (K / (n ! : ℝ)) / (c + n) := by gcongr; exact hw n
      _ ≤ (K / (n ! : ℝ)) / c :=
        div_le_div_of_nonneg_left (by positivity) hc (by linarith [n.cast_nonneg (α := ℝ)])
      _ = (K / c) / (n ! : ℝ) := by ring
  have hG_bound : ∀ n : ℕ, ∀ u ∈ Icc β T, ‖G n u‖ ≤ CG * ((b * T) ^ n / (n ! : ℝ)) :=
    fun n u hu ↦ norm_weighted_shortSeries_term_le (by positivity : 0 < c + 1) hb hβ hβT
      (div_nonneg hK hc.le) hw_div (c - α) n hu
  have hg_bound : ∀ n : ℕ, ∀ u ∈ Ioo β T, ‖g n u‖ ≤ Cg * ((b * T) ^ n / (n ! : ℝ)) :=
    fun n u hu ↦ norm_weighted_shortSeries_term_le hc hb hβ hβT hK hw (c - α - 1) n
      ⟨hu.1.le, hu.2.le⟩
  have hsum_MG : Summable fun n : ℕ ↦ CG * ((b * T) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (b * T)).mul_left CG
  have hsum_Mg : Summable fun n : ℕ ↦ Cg * ((b * T) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (b * T)).mul_left Cg
  have hG_summable : ∀ u ∈ Icc β T, Summable fun n : ℕ ↦ G n u := fun u hu ↦
    .of_norm_bounded hsum_MG fun n ↦ hG_bound n u hu
  have hg_summable : ∀ u ∈ Ioo β T, Summable fun n : ℕ ↦ g n u := fun u hu ↦
    .of_norm_bounded hsum_Mg fun n ↦ hg_bound n u hu
  have hG_cont : ∀ n : ℕ, ContinuousOn (G n) (Icc β T) := by
    intro n
    have h1 := (continuousOn_rpow_mul_meromorphicIncompleteBeta_one_sub_div
      (by positivity : 0 < c + 1 + n)
      (c - α) (-α) hβ).mono (Icc_subset_Ici_self : Icc β T ⊆ Ici β)
    have h2 : ContinuousOn (fun u : ℝ ↦ (-b * u) ^ n * (w n / (c + n))) (Icc β T) := by fun_prop
    refine (h2.mul h1).congr fun u _ ↦ ?_
    dsimp only [G, Pi.mul_apply]
    ring
  have htsum_cont : ContinuousOn (fun u : ℝ ↦ P * ∑' n : ℕ, G n u) (Icc β t) :=
    (continuousOn_const.mul (continuousOn_tsum hG_cont hsum_MG hG_bound)).mono
      (Icc_subset_Icc_right htT.le)
  have hG_deriv : ∀ n : ℕ, ∀ u ∈ Ioo β T, HasDerivAt (G n) (g n u) u := by
    intro n u hu
    have hu_pos : 0 < u := hβ.trans hu.1
    have hcn_pos : 0 < c + n := by positivity
    have hcn_nat : ∀ m : ℕ, (c + n) + m ≠ 0 := fun m ↦ by positivity
    have hev : G n =ᶠ[𝓝 u] fun y : ℝ ↦ ((-b) ^ n * (w n / (c + n))) *
        (y ^ ((c + n) - α) * Real.meromorphicIncompleteBeta ((c + n) + 1) (-α) (1 - β / y)) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with y hy
      dsimp only [G]
      have hy_pow := rpow_mul_neg_mul_pow (b := b) hy (c - α) n
      calc
        y ^ (c - α) * ((-b * y) ^ n * (w n / (c + n)) *
            Real.meromorphicIncompleteBeta (c + 1 + n) (-α) (1 - β / y))
          = (y ^ (c - α) * (-b * y) ^ n) * (w n / (c + n)) *
              Real.meromorphicIncompleteBeta (c + 1 + n) (-α) (1 - β / y) := by ring
        _ = ((-b) ^ n * (w n / (c + n))) *
              (y ^ ((c + n) - α) *
                Real.meromorphicIncompleteBeta ((c + n) + 1) (-α) (1 - β / y)) := by
            rw [hy_pow, show c - α + (n : ℝ) = c + n - α by ring,
              show c + 1 + (n : ℝ) = c + n + 1 by ring]
            ring
    have hd := ((Real.hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div_eq_mul hcn_nat α hβ
      hu.1).const_mul ((-b) ^ n * (w n / (c + n)))).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    dsimp only [g]
    have hu_pow := rpow_mul_neg_mul_pow (b := b) hu_pos (c - α - 1) n
    calc
      (-b) ^ n * (w n / (c + n)) *
          ((c + n) * u ^ (c + n - α - 1) * Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u))
        = ((-b) ^ n * u ^ (c - α - 1 + n)) * w n *
            Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u) := by
          rw [show c + (n : ℝ) - α - 1 = c - α - 1 + n by ring]
          field_simp [hcn_pos.ne']
      _ = u ^ (c - α - 1) * ((-b * u) ^ n * w n *
            Real.meromorphicIncompleteBeta (c + n) (-α) (1 - β / u)) := by
          rw [← hu_pow]
          ring
  have htsum_deriv : ∀ u ∈ Ioo β t, HasDerivAt (fun z : ℝ ↦ P * ∑' n : ℕ, G n z) (f_deriv u) u := by
    intro u hu
    have huT : u ∈ Ioo β T := ⟨hu.1, hu.2.trans htT⟩
    have hd := (hasDerivAt_tsum_of_isPreconnected hsum_Mg isOpen_Ioo isPreconnected_Ioo hG_deriv
      hg_bound (y₀ := t) ⟨ht, htT⟩ (hG_summable t ⟨ht.le, htT.le⟩) huT).const_mul P
    refine hd.congr_deriv ?_
    have hPg : HasSum (fun n : ℕ ↦ P * g n u) (P * ∑' n : ℕ, g n u) :=
      (hg_summable u huT).hasSum.mul_left P
    exact hPg.unique ((hf_series u hu.1).congr_fun fun n ↦ by dsimp only [g]; ring)
  have hF_cont : ContinuousOn F_anti (Icc β t) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt).continuousOn
  have hdiff_zero : F_anti t - P * ∑' n : ℕ, G n t = 0 := by
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun u ↦ F_anti u - P * ∑' n : ℕ, G n u)
      (fun _ ↦ 0) ht (hF_cont.sub htsum_cont) fun u hu ↦ by
        simpa only [sub_self] using (hF_deriv u).fun_sub (htsum_deriv u hu)
    have hGβ : ∀ n : ℕ, G n β = 0 := fun n ↦ by
      dsimp only [G]
      rw [div_self hβ.ne', sub_self,
        Real.meromorphicIncompleteBeta_zero_right (by positivity : c + 1 + (n : ℝ) ≠ 0) (-α),
        mul_zero, mul_zero]
    have hRβ : P * ∑' n : ℕ, G n β = 0 := by simp [hGβ]
    rw [hF_β, hRβ, sub_self, sub_zero, eq_div_iff (sub_ne_zero.mpr ht.ne'), zero_mul] at hξ
    exact hξ.symm
  have hFt : F_anti t = P * ∑' n : ℕ, G n t := sub_eq_zero.mp hdiff_zero
  rw [hFt]
  exact ((hG_summable t ⟨ht.le, htT.le⟩).hasSum.mul_left P).congr_fun fun n ↦ by
    dsimp only [G]
    ring

/-- Short-time incomplete-Beta series convergence for the gamma–Pareto type I cumulative
distribution `gammaParetoCDF a b α β t` when `0 < a`, `0 < b`, `0 < α`, and `0 < β < t`. -/
theorem hasSum_gammaParetoCDF_shortSeries {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    HasSum
      (fun n : ℕ ↦
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α) *
          ((-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (1 + a + n) (-α) (1 - β / t)))
      (gammaParetoCDF a b α β t) := by
  have h := hasSum_antideriv_shortSeries (F_anti := gammaParetoCDF a b α β)
    (f_deriv := gammaParetoConv a b α β) (c := a) (P := b ^ a * α * β ^ α / Real.Gamma a)
    (K := 1) (w := fun n ↦ 1 / (n ! : ℝ)) ha hb hβ zero_le_one
    (fun n ↦ by rw [abs_of_nonneg (by positivity)])
    (gammaParetoCDF_eq_zero_of_le a b α hβ.le le_rfl)
    (hasDerivAt_gammaParetoCDF ha hb hα hβ)
    (fun u hu ↦ (hasSum_gammaParetoConv_shortSeries ha hb hα hβ hu).congr_fun fun n ↦ by ring)
    ht
  refine h.congr_fun fun n ↦ ?_
  have han_ne : a + (n : ℝ) ≠ 0 := by positivity
  have hn_fact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show a + 1 + (n : ℝ) = 1 + a + n by ring]
  field_simp [han_ne, hn_fact]

/-- Global short-time incomplete-Beta series representation of `gammaParetoCDF a b α β t` across
all real times `t` for positive parameters `a`, `b`, `α`, and `β`. -/
theorem gammaParetoCDF_eq_shortSeries {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    gammaParetoCDF a b α β t =
      unitStep (t - β) * (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α) *
        ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
          Real.meromorphicIncompleteBeta (1 + a + n) (-α) (1 - β / t) := by
  rcases lt_trichotomy t β with ht | rfl | ht
  · rw [gammaParetoCDF_eq_zero_of_le a b α hβ.le ht.le, unitStep_of_neg (sub_neg.mpr ht)]
    simp
  · rw [gammaParetoCDF_eq_zero_of_le a b α hβ.le le_rfl, div_self hβ.ne', sub_self]
    have hzero : ∀ n : ℕ, Real.meromorphicIncompleteBeta (1 + a + n) (-α) 0 = 0 := fun n ↦
      Real.meromorphicIncompleteBeta_zero_right (by positivity) (-α)
    simp [hzero]
  · have ht_pos : 0 < t := hβ.trans ht
    have hP_pos : 0 < (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α) := by
      have hGa := Real.Gamma_pos_of_pos ha
      positivity
    rw [unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul]
    have hsum := ((hasSum_gammaParetoCDF_shortSeries ha hb hα hβ ht).mul_left
      (((b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α))⁻¹)).congr_fun fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul]
    rw [hsum.tsum_eq, mul_inv_cancel_left₀ hP_pos.ne']

/-- Short-time incomplete-Beta series convergence for the gamma–Pareto type I super-cumulative
distribution `gammaParetoSuperCDF a b α β t` when `0 < a`, `0 < b`, `0 < α`, and `0 < β < t`. -/
theorem hasSum_gammaParetoSuperCDF_shortSeries {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    HasSum
      (fun n : ℕ ↦
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α + 1) *
          ((-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (2 + a + n) (-α) (1 - β / t)))
      (gammaParetoSuperCDF a b α β t) := by
  have ha1 : 0 < 1 + a := by linarith
  have hw_bound : ∀ n : ℕ, |1 / ((a + (n : ℝ)) * (n ! : ℝ))| ≤ a⁻¹ / (n ! : ℝ) := by
    intro n
    rw [abs_of_nonneg (by positivity), one_div, mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (inv_anti₀ ha (by linarith [n.cast_nonneg (α := ℝ)])) (by positivity)
  have h := hasSum_antideriv_shortSeries (F_anti := gammaParetoSuperCDF a b α β)
    (f_deriv := gammaParetoCDF a b α β) (c := 1 + a) (P := b ^ a * α * β ^ α / Real.Gamma a)
    (K := a⁻¹) (w := fun n ↦ 1 / ((a + n) * (n ! : ℝ))) ha1 hb hβ (by positivity) hw_bound
    (gammaParetoSuperCDF_eq_zero_of_le a b α hβ.le le_rfl)
    (hasDerivAt_gammaParetoSuperCDF ha hb hα hβ)
    (fun u hu ↦ (hasSum_gammaParetoCDF_shortSeries ha hb hα hβ hu).congr_fun fun n ↦ by
      have han_ne : a + (n : ℝ) ≠ 0 := by positivity
      have hn_fact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [show 1 + a - α - 1 = a - α by ring, show (1 + a) + (n : ℝ) = 1 + a + n by ring]
      field_simp [han_ne, hn_fact])
    ht
  refine h.congr_fun fun n ↦ ?_
  have han_ne : a + (n : ℝ) ≠ 0 := by positivity
  have ha1n_ne : 1 + a + (n : ℝ) ≠ 0 := by positivity
  have hn_fact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show 1 + a - α = a - α + 1 by ring, show 1 + a + 1 + (n : ℝ) = 2 + a + n by ring,
    show 1 + a + (n : ℝ) = 1 + a + n by ring]
  field_simp [han_ne, ha1n_ne, hn_fact]

/-- Global short-time incomplete-Beta series representation of `gammaParetoSuperCDF a b α β t`
across all real times `t` for positive parameters `a`, `b`, `α`, and `β`. -/
theorem gammaParetoSuperCDF_eq_shortSeries {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    gammaParetoSuperCDF a b α β t =
      unitStep (t - β) * (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α + 1) *
        ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
          Real.meromorphicIncompleteBeta (2 + a + n) (-α) (1 - β / t) := by
  rcases lt_trichotomy t β with ht | rfl | ht
  · rw [gammaParetoSuperCDF_eq_zero_of_le a b α hβ.le ht.le, unitStep_of_neg (sub_neg.mpr ht)]
    simp
  · rw [gammaParetoSuperCDF_eq_zero_of_le a b α hβ.le le_rfl, div_self hβ.ne', sub_self]
    have hzero : ∀ n : ℕ, Real.meromorphicIncompleteBeta (2 + a + n) (-α) 0 = 0 := fun n ↦
      Real.meromorphicIncompleteBeta_zero_right (by positivity) (-α)
    simp [hzero]
  · have ht_pos : 0 < t := hβ.trans ht
    have hP_pos : 0 < (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α + 1) := by
      have hGa := Real.Gamma_pos_of_pos ha
      positivity
    rw [unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul]
    have hsum := ((hasSum_gammaParetoSuperCDF_shortSeries ha hb hα hβ ht).mul_left
      (((b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α + 1))⁻¹)).congr_fun fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul]
    rw [hsum.tsum_eq, mul_inv_cancel_left₀ hP_pos.ne']

/-! ### 4. Short-Time Derivative Series & Unit-Shape Analysis -/

private lemma norm_deriv_shortSeries_term_le {a b α β r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hβr : β < r) (hrR : r < R)
    (n : ℕ) {u : ℝ} (hu : u ∈ Ioo r R) :
    ‖u ^ (a - α - 2) * ((-b * u) ^ n / (n ! : ℝ) *
      Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u))‖ ≤
      (max (r ^ (a - α - 2)) (R ^ (a - α - 2)) *
        ((a + 2 + α) * Real.meromorphicIncompleteBeta a (-α) (1 - β / R) +
          max ((1 - β / r) ^ (a - 1)) ((1 - β / R) ^ (a - 1)) * (β / R) ^ (-α))) *
        ((2 * b * R) ^ n / (n ! : ℝ)) := by
  have hr_pos : 0 < r := hβ.trans hβr
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hZR1 : 1 - β / R < 1 := by linarith [div_pos hβ hR_pos]
  have hu_cc : u ∈ Icc r R := ⟨hu.1.le, hu.2.le⟩
  have hu_pos : 0 < u := hr_pos.trans hu.1
  have hβu : β < u := hβr.trans hu.1
  have hzr_pos : 0 < 1 - β / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hβr)
  have hzu_pos : 0 < 1 - β / u := sub_pos.mpr ((div_lt_one hu_pos).mpr hβu)
  have hzu1 : 1 - β / u < 1 := by linarith [div_pos hβ hu_pos]
  have hzu_cc : 1 - β / u ∈ Icc (1 - β / r) (1 - β / R) :=
    ⟨sub_le_sub_left (div_le_div_of_nonneg_left hβ.le hr_pos hu.1.le) 1,
     sub_le_sub_left (div_le_div_of_nonneg_left hβ.le hu_pos hu.2.le) 1⟩
  let Mu : ℝ := max (r ^ (a - α - 2)) (R ^ (a - α - 2))
  let Bmax : ℝ := Real.meromorphicIncompleteBeta a (-α) (1 - β / R)
  let Zpow : ℝ := max ((1 - β / r) ^ (a - 1)) ((1 - β / R) ^ (a - 1)) * (β / R) ^ (-α)
  have hMu_nonneg : 0 ≤ Mu := (Real.rpow_nonneg hr_pos.le _).trans (le_max_left _ _)
  have hZpow_nonneg : 0 ≤ Zpow :=
    mul_nonneg ((Real.rpow_nonneg hzr_pos.le _).trans (le_max_left _ _))
      (Real.rpow_nonneg (div_pos hβ hR_pos).le _)
  have han_nat : ∀ m : ℕ, (a + (n : ℝ) - 1 + 1) + m ≠ 0 := fun m ↦ by
    rw [sub_add_cancel]
    positivity
  have hscaled_eq : Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u) =
      (a + n - 1 - α) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u) +
        (1 - β / u) ^ (a + n - 1) * (β / u) ^ (-α) := by
    have hrec := (Real.add_mul_meromorphicIncompleteBeta_add_one han_nat (-α) ⟨hzu_pos, hzu1⟩).symm
    simpa only [sub_add_cancel, show a + (n : ℝ) - 1 + -α = a + n - 1 - α by ring,
      show 1 - (1 - β / u) = β / u by ring] using hrec
  have hib_nonneg : 0 ≤ Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u) :=
    Real.meromorphicIncompleteBeta_nonneg (by positivity) (-α) hzu_pos.le hzu1
  have hib_le : Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u) ≤ Bmax :=
    meromorphicIncompleteBeta_le_of_le ha n (-α) hzu_pos.le hzu_cc.2 hZR1
  have hzpow_le : (1 - β / u) ^ (a + n - 1) * (β / u) ^ (-α) ≤ Zpow := by
    have hzn : (1 - β / u) ^ (a + (n : ℝ) - 1) =
        (1 - β / u) ^ (a - 1) * (1 - β / u) ^ (n : ℝ) := by
      rw [show a + (n : ℝ) - 1 = (a - 1) + n by ring, Real.rpow_add hzu_pos]
    have hzn_le : (1 - β / u) ^ (n : ℝ) ≤ 1 :=
      Real.rpow_le_one hzu_pos.le hzu1.le (n.cast_nonneg)
    have hza_le : (1 - β / u) ^ (a - 1) ≤ max ((1 - β / r) ^ (a - 1)) ((1 - β / R) ^ (a - 1)) :=
      rpow_le_max_of_mem_Icc hzr_pos hzu_cc (a - 1)
    have hβu_le : (β / u) ^ (-α) ≤ (β / R) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hβ hR_pos)
        (div_le_div_of_nonneg_left hβ.le hu_pos hu.2.le) (by linarith)
    rw [hzn]
    calc
      (1 - β / u) ^ (a - 1) * (1 - β / u) ^ (n : ℝ) * (β / u) ^ (-α)
        ≤ (max ((1 - β / r) ^ (a - 1)) ((1 - β / R) ^ (a - 1)) * 1) * (β / R) ^ (-α) := by
          refine mul_le_mul (mul_le_mul hza_le hzn_le (by positivity)
            ((Real.rpow_nonneg hzr_pos.le _).trans (le_max_left _ _)))
            hβu_le (by positivity) (by positivity)
      _ = Zpow := by dsimp only [Zpow]; ring
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have h1_2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hcoeff_abs : |a + (n : ℝ) - 1 - α| ≤ (a + 2 + α) * (2 : ℝ) ^ n := by
    have h1 : |a + (n : ℝ) - 1 - α| ≤ (a + 1 + α) + (n : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [n.cast_nonneg (α := ℝ)]
    have h2 : (a + 1 + α) + (n : ℝ) ≤ (a + 1 + α) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by nlinarith
    linarith
  have hsc_abs : |Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u)| ≤
      ((a + 2 + α) * Bmax + Zpow) * (2 : ℝ) ^ n := by
    rw [hscaled_eq]
    calc
      |(a + n - 1 - α) * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u) +
          (1 - β / u) ^ (a + n - 1) * (β / u) ^ (-α)|
        ≤ |a + n - 1 - α| * Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u) +
            (1 - β / u) ^ (a + n - 1) * (β / u) ^ (-α) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hib_nonneg,
            abs_of_pos (mul_pos (Real.rpow_pos_of_pos hzu_pos _)
              (Real.rpow_pos_of_pos (div_pos hβ hu_pos) _))]
      _ ≤ ((a + 2 + α) * (2 : ℝ) ^ n) * Bmax + Zpow * (2 : ℝ) ^ n := by
          have hZ2 : Zpow ≤ Zpow * (2 : ℝ) ^ n := le_mul_of_one_le_right hZpow_nonneg h1_2
          exact add_le_add (mul_le_mul hcoeff_abs hib_le hib_nonneg (by positivity))
            (hzpow_le.trans hZ2)
      _ = ((a + 2 + α) * Bmax + Zpow) * (2 : ℝ) ^ n := by ring
  have hu_le : u ^ (a - α - 2) ≤ Mu := rpow_le_max_of_mem_Icc hr_pos hu_cc (a - α - 2)
  have hpow_le : |-b * u| ^ n ≤ (b * R) ^ n := by
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos hb hu_pos)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu.2.le hb.le) n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast,
    abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
  calc
    u ^ (a - α - 2) * (|-b * u| ^ n / (n ! : ℝ) *
        |Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u)|)
      ≤ Mu * ((b * R) ^ n / (n ! : ℝ) * (((a + 2 + α) * Bmax + Zpow) * (2 : ℝ) ^ n)) := by
        refine mul_le_mul hu_le
          (mul_le_mul (div_le_div_of_nonneg_right hpow_le (by positivity))
            hsc_abs (abs_nonneg _) (by positivity))
          (by positivity) hMu_nonneg
    _ = (Mu * ((a + 2 + α) * Bmax + Zpow)) * (((b * R) ^ n * (2 : ℝ) ^ n) / (n ! : ℝ)) := by ring
    _ = (Mu * ((a + 2 + α) * Bmax + Zpow)) * ((2 * b * R) ^ n / (n ! : ℝ)) := by
        rw [← mul_pow, show b * R * 2 = 2 * b * R by ring]

private lemma summable_gammaParetoConv_deriv_scaled_core {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    (Summable fun n : ℕ ↦
      (-b * t) ^ n / (n ! : ℝ) * Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t)) ∧
    HasDerivAt (gammaParetoConv a b α β)
      ((b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 2) *
        ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
          Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t)) t := by
  set r := (β + t) / 2
  set R := t + 1
  have hβr : β < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have htR : t < R := lt_add_one t
  have hr_pos : 0 < r := hβ.trans hβr
  let g : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (a - α - 1) * ((-b * u) ^ n / (n ! : ℝ) *
      Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u))
  let g' : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (a - α - 2) * ((-b * u) ^ n / (n ! : ℝ) *
      Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u))
  let K : ℝ := max (r ^ (a - α - 2)) (R ^ (a - α - 2)) *
    ((a + 2 + α) * Real.meromorphicIncompleteBeta a (-α) (1 - β / R) +
      max ((1 - β / r) ^ (a - 1)) ((1 - β / R) ^ (a - 1)) * (β / R) ^ (-α))
  have hg'_bound : ∀ n : ℕ, ∀ u ∈ Ioo r R, ‖g' n u‖ ≤ K * ((2 * b * R) ^ n / (n ! : ℝ)) :=
    fun n u hu ↦ norm_deriv_shortSeries_term_le ha hb hα hβ hβr (hrt.trans htR) n hu
  have hsum_M : Summable fun n : ℕ ↦ K * ((2 * b * R) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * b * R)).mul_left K
  have hg_deriv : ∀ n : ℕ, ∀ u ∈ Ioo r R, HasDerivAt (g n) (g' n u) u := by
    intro n u hu
    have hu_pos : 0 < u := hr_pos.trans hu.1
    have hβu : β < u := hβr.trans hu.1
    have han_nat : ∀ m : ℕ, (a + (n : ℝ) - 1 + 1) + m ≠ 0 := fun m ↦ by
      rw [sub_add_cancel]
      positivity
    have hev : g n =ᶠ[𝓝 u] fun y : ℝ ↦ ((-b) ^ n / (n ! : ℝ)) *
        (y ^ ((a + n - 1) - α) *
          Real.meromorphicIncompleteBeta ((a + n - 1) + 1) (-α) (1 - β / y)) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with y hy
      dsimp only [g]
      have hy_pow := rpow_mul_neg_mul_pow (b := b) hy (a - α - 1) n
      calc
        y ^ (a - α - 1) * ((-b * y) ^ n / (n ! : ℝ) *
            Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / y))
          = (y ^ (a - α - 1) * (-b * y) ^ n) / (n ! : ℝ) *
              Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / y) := by ring
        _ = ((-b) ^ n / (n ! : ℝ)) *
              (y ^ ((a + n - 1) - α) *
                Real.meromorphicIncompleteBeta ((a + n - 1) + 1) (-α) (1 - β / y)) := by
            rw [hy_pow, show a - α - 1 + (n : ℝ) = a + n - 1 - α by ring, sub_add_cancel]
            ring
    have hd := ((Real.hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div han_nat α hβ
      hβu).const_mul ((-b) ^ n / (n ! : ℝ))).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    dsimp only [g']
    have hu_pow := rpow_mul_neg_mul_pow (b := b) hu_pos (a - α - 2) n
    rw [show a + (n : ℝ) - 1 - α - 1 = a - α - 2 + n by ring]
    calc
      (-b) ^ n / (n ! : ℝ) *
          (u ^ (a - α - 2 + n) * Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u))
        = ((-b) ^ n * u ^ (a - α - 2 + n)) / (n ! : ℝ) *
            Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u) := by ring
      _ = u ^ (a - α - 2) * ((-b * u) ^ n / (n ! : ℝ) *
            Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / u)) := by
          rw [← hu_pow]
          ring
  have ht_mem : t ∈ Ioo r R := ⟨hrt, htR⟩
  have ht_pos : 0 < t := hβ.trans ht
  have hg0_summable : Summable fun n : ℕ ↦ g n t := by
    exact ((hasSum_gammaParetoConv_core ha hb α hβ ht).summable.mul_left (t ^ (a - α - 1)))
  have hg'_summable_t : Summable fun n : ℕ ↦
      (-b * t) ^ n / (n ! : ℝ) * Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t) := by
    have hgt : Summable fun n : ℕ ↦ g' n t :=
      .of_norm_bounded hsum_M fun n ↦ hg'_bound n t ht_mem
    have ht_ne : t ^ (a - α - 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    refine (hgt.mul_left (t ^ (a - α - 2))⁻¹).congr fun n ↦ ?_
    dsimp only [g']
    rw [inv_mul_cancel_left₀ ht_ne]
  refine ⟨hg'_summable_t, ?_⟩
  have hd_tsum := (hasDerivAt_tsum_of_isPreconnected hsum_M isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound ht_mem hg0_summable ht_mem).const_mul (b ^ a * α * β ^ α / Real.Gamma a)
  have hev_gpc : (fun z : ℝ ↦ (b ^ a * α * β ^ α / Real.Gamma a) * ∑' n : ℕ, g n z) =ᶠ[𝓝 t]
      gammaParetoConv a b α β := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with u hu
    have hβu : β < u := hβr.trans hu.1
    have htsum_u : ∑' n : ℕ, g n u = u ^ (a - α - 1) *
        ∑' n : ℕ, (-b * u) ^ n / (n ! : ℝ) *
          Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / u) :=
      tsum_mul_left
    rw [htsum_u, gammaParetoConv_eq_shortSeries ha hb hα hβ u,
      unitStep_of_nonneg (sub_nonneg.mpr hβu.le), one_mul]
    ring
  refine (hd_tsum.congr_of_eventuallyEq hev_gpc.symm).congr_deriv ?_
  change (b ^ a * α * β ^ α / Real.Gamma a) *
      ∑' n : ℕ, t ^ (a - α - 2) *
        ((-b * t) ^ n / (n ! : ℝ) * Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t)) = _
  rw [tsum_mul_left, ← mul_assoc]

/-- Short-time derivative series for `gammaParetoConv a b α β` at `t > β` via
`Real.scaledIncompleteBeta`, valid unconditionally for all `0 < a` (including `a = 1`), `0 < b`,
`0 < α`, and `0 < β`. -/
theorem hasDerivAt_gammaParetoConv_shortSeries_scaled {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    HasDerivAt (gammaParetoConv a b α β)
      ((b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 2) *
        ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
          Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t)) t :=
  (summable_gammaParetoConv_deriv_scaled_core ha hb hα hβ ht).2

/-- For positive parameters `a`, `b`, `α`, and `β`, `gammaParetoConv a b α β` is differentiable at
every `t > β`. -/
theorem differentiableAt_gammaParetoConv {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    DifferentiableAt ℝ (gammaParetoConv a b α β) t :=
  (hasDerivAt_gammaParetoConv_shortSeries_scaled ha hb hα hβ ht).differentiableAt

/-- Pole-free short-time derivative formula for `deriv (gammaParetoConv a b α β) t` on `(β, ∞)`
using `Real.scaledIncompleteBeta`, valid for all `0 < a` (including `a = 1`). -/
theorem deriv_gammaParetoConv_eq_shortSeries_scaled {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    deriv (gammaParetoConv a b α β) t =
      (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 2) *
        ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
          Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t) :=
  (hasDerivAt_gammaParetoConv_shortSeries_scaled ha hb hα hβ ht).deriv

/-- Unscaled short-time incomplete-Beta derivative formula for `deriv (gammaParetoConv a b α β) t`
on `(β, ∞)` whenever `0 < a` and `a ≠ 1`. -/
theorem deriv_gammaParetoConv_eq_shortSeries {a b α β t : ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    deriv (gammaParetoConv a b α β) t =
      (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 2) *
        ∑' n : ℕ, (a + (n : ℝ) - 1) * (-b * t) ^ n / (n ! : ℝ) *
          Real.meromorphicIncompleteBeta (a + n - 1) (-α) (1 - β / t) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hz_pos : 0 < 1 - β / t := sub_pos.mpr ((div_lt_one ht_pos).mpr ht)
  have hz_abs : |1 - β / t| < 1 := by
    rw [abs_of_pos hz_pos]
    linarith [div_pos hβ ht_pos]
  rw [deriv_gammaParetoConv_eq_shortSeries_scaled ha hb hα hβ ht]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have han : ∀ m : ℕ, (a + (n : ℝ) - 1) + m ≠ 0 := by
    intro m hm
    rcases eq_or_ne (n + m) 0 with hnm | hnm
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hnm
      simp only [Nat.cast_zero, add_zero] at hm
      exact ha1 (by linarith)
    · have h1 : (1 : ℝ) ≤ (n : ℝ) + (m : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnm
      linarith
  rw [← Real.mul_meromorphicIncompleteBeta_eq_scaledIncompleteBeta han (-α) hz_abs]
  ring

private lemma deriv_scaled_tail_eq_one_shape {b α β t : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    (b * α * β ^ α * t ^ (-α - 1)) *
      ((-b * t) * ∑' k : ℕ, (-b * t) ^ k / (k ! : ℝ) *
        Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t)) =
      -b * gammaParetoConv 1 b α β t := by
  have ht_pos : 0 < t := hβ.trans ht
  rw [gammaParetoConv_eq_shortSeries zero_lt_one hb hα hβ t,
    unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul, Real.rpow_one, Real.Gamma_one, div_one,
    show (1 : ℝ) - α - 1 = -α by ring]
  have ht_pow : t ^ (-α - 1) * t = t ^ (-α) := by
    rw [← Real.rpow_add_one ht_pos.ne' (-α - 1), sub_add_cancel]
  calc
    (b * α * β ^ α * t ^ (-α - 1)) *
        ((-b * t) * ∑' k : ℕ, (-b * t) ^ k / (k ! : ℝ) *
          Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t))
      = -b * ((b * α * β ^ α) * (t ^ (-α - 1) * t) *
          ∑' k : ℕ, (-b * t) ^ k / (k ! : ℝ) *
            Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t)) := by
        ring
    _ = -b * (b * α * β ^ α * t ^ (-α) *
          ∑' k : ℕ, (-b * t) ^ k / (k ! : ℝ) *
            Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t)) := by
        rw [ht_pow]

/-- Closed-form differential identity for the exponential–Pareto convolution density
`gammaParetoConv 1 b α β` at unit gamma shape `a = 1` and `0 < β < t`:
`deriv (gammaParetoConv 1 b α β) t = -b * gammaParetoConv 1 b α β t + b * α * β ^ α * t ^ (-α - 1)`.
-/
theorem deriv_gammaParetoConv_one {b α β t : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    deriv (gammaParetoConv 1 b α β) t =
      -b * gammaParetoConv 1 b α β t + b * α * β ^ α * t ^ (-α - 1) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hz_pos : 0 < 1 - β / t := sub_pos.mpr ((div_lt_one ht_pos).mpr ht)
  have hz_abs : |1 - β / t| < 1 := by
    rw [abs_of_pos hz_pos]
    linarith [div_pos hβ ht_pos]
  obtain ⟨hsum_sc, hd_sc⟩ :=
    summable_gammaParetoConv_deriv_scaled_core zero_lt_one hb hα hβ ht
  rw [hd_sc.deriv, Real.rpow_one, Real.Gamma_one, div_one, show (1 : ℝ) - α - 2 = -α - 1 by ring]
  have hsplit := hsum_sc.hasSum
  rw [← hasSum_nat_add_iff' 1] at hsplit
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, Nat.cast_zero, add_zero, sub_self, Real.scaledIncompleteBeta_zero_left] at hsplit
  have hshift : HasSum
      (fun k : ℕ ↦ (-b * t) * ((-b * t) ^ k / (k ! : ℝ) *
        Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t)))
      ((∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
        Real.scaledIncompleteBeta ((1 : ℝ) + n - 1) (-α) (1 - β / t)) - 1) := by
    refine hsplit.congr_fun fun k ↦ ?_
    have hk_nat : ∀ m : ℕ, ((1 : ℝ) + (k : ℝ)) + m ≠ 0 := fun m ↦ by positivity
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk_fact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [Nat.cast_add, Nat.cast_one, show (1 : ℝ) + ((k : ℝ) + 1) - 1 = 1 + k by ring,
      ← Real.mul_meromorphicIncompleteBeta_eq_scaledIncompleteBeta hk_nat (-α) hz_abs,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne, hk_fact]
    ring
  have htsum_eq : ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
      Real.scaledIncompleteBeta ((1 : ℝ) + n - 1) (-α) (1 - β / t) =
      1 + (-b * t) * ∑' k : ℕ, (-b * t) ^ k / (k ! : ℝ) *
        Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t) := by
    have h := hshift.tsum_eq
    rw [tsum_mul_left] at h
    linarith
  rw [htsum_eq, mul_add, mul_one, deriv_scaled_tail_eq_one_shape hb hα hβ ht, add_comm]

/-- Disproof of the unregularized `(a + n - 1)` short-time derivative series at `a = 1`: for
positive parameters `b`, `α`, `β` and `β < t`, no real assignment `B0` to the `n = 0` incomplete
Beta factor makes the unscaled product `(1 + n - 1) * ...` sum to
`deriv (gammaParetoConv 1 b α β) t`, since `1 + 0 - 1 = 0` annihilates `B0` and drops the positive
boundary term `b * α * β ^ α * t ^ (-α - 1)`. -/
theorem deriv_gammaParetoConv_one_ne_unregularized_shortSeries {b α β t : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (B0 : ℝ) :
    deriv (gammaParetoConv 1 b α β) t ≠
      (b ^ (1 : ℝ) * α * β ^ α / Real.Gamma 1) * t ^ ((1 : ℝ) - α - 2) *
        ∑' n : ℕ, ((1 : ℝ) + (n : ℝ) - 1) * (-b * t) ^ n / (n ! : ℝ) *
          (if n = 0 then B0
            else Real.meromorphicIncompleteBeta ((1 : ℝ) + n - 1) (-α) (1 - β / t)) := by
  have ht_pos : 0 < t := hβ.trans ht
  let f : ℕ → ℝ := fun n ↦
    ((1 : ℝ) + (n : ℝ) - 1) * (-b * t) ^ n / (n ! : ℝ) *
      (if n = 0 then B0 else Real.meromorphicIncompleteBeta ((1 : ℝ) + n - 1) (-α) (1 - β / t))
  have hf_sum : HasSum f
      ((-b * t) * ∑' k : ℕ, (-b * t) ^ k / (k ! : ℝ) *
        Real.meromorphicIncompleteBeta (1 + k) (-α) (1 - β / t)) := by
    rw [← hasSum_nat_add_iff' 1]
    have hf0 : ∑ i ∈ range 1, f i = 0 := by simp [f]
    rw [hf0, sub_zero]
    refine ((hasSum_gammaParetoConv_core zero_lt_one hb α hβ ht).summable.hasSum.mul_left
      (-b * t)).congr_fun fun k ↦ ?_
    dsimp only [f]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk_fact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [Nat.cast_add, Nat.cast_one, show (1 : ℝ) + ((k : ℝ) + 1) - 1 = 1 + k by ring,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne, hk_fact]
    ring
  rw [deriv_gammaParetoConv_one hb hα hβ ht, Real.rpow_one, Real.Gamma_one, div_one,
    show (1 : ℝ) - α - 2 = -α - 1 by ring]
  change -b * gammaParetoConv 1 b α β t + b * α * β ^ α * t ^ (-α - 1) ≠
    b * α * β ^ α * t ^ (-α - 1) * ∑' n : ℕ, f n
  rw [hf_sum.tsum_eq, deriv_scaled_tail_eq_one_shape hb hα hβ ht]
  have hpos : 0 < b * α * β ^ α * t ^ (-α - 1) := by positivity
  linarith

end Papers.arxiv_2109_04038

end
