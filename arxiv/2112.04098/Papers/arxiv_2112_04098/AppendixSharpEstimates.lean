module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell,
   Sebastian Walcher, "On the anti-quasi-steady-state conditions of enzyme kinetics",
   arXiv:2112.04098 (v3), https://arxiv.org/abs/2112.04098, DOI:
   https://doi.org/10.1016/j.mbs.2022.108870. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04098.LocalTangency

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix Sharp Estimates and Discrepancy Counterexamples

Formalizes Section 7 (Appendix) of Eilertsen, Schnell, and Walcher
(`arXiv:2112.04098v3`):

1. Exact rational-radical representation of the sQSSA/tQSSA tangency violation
   `μ = 2 k_{-1} k₁ e₀ / ((k_{-1} + k₂) (√Δ + k_{-1} + k₂ - k₁ e₀))`.
2. Exact second-order Lagrange Taylor identity `q(x) = (1 / 2) q''(ξ) x²` for some `ξ ∈ (0, x)`
   (repairing the missing `1 / 2` factor in Appendix eq. (26)).
3. Case analysis for the extrema of `η(ξ) = (ξ + k_{-1} + k₂)² - 4 k₂ ξ` and `q''(ξ)` on
   `[0, x]` across `k_{-1} ≥ k₂`, `k_{-1} < k₂` with `x ≤ 2(k₂ - k_{-1})`, and `k_{-1} < k₂` with
   `x > 2(k₂ - k_{-1})`.
4. Sharp upper and lower estimates on `λ₁ - h'(0)` and `μ` in all parameter regimes (repairing
   the missing `1 / 2` factor and reversed intermediate step in Appendix eqs. (28)–(32) and the
   preceding display for `λ₁ - h'(0)`).
5. Compiling counterexamples on the genuine model carriers for the discrepancies in
   eqs. (19), (26), (28), (29), (31), (32), and the domain of the minimum in `k_{-1} < k₂`.

## Main declarations

- `Papers.arxiv_2112_04098.sqssTangencyViolation_eq_radical`: exact formula for `μ`.
- `Papers.arxiv_2112_04098.tangencyAuxQ_eq_half_deriv2_mul_sq`: exact Taylor remainder
  `q(x) = (1 / 2) q''(ξ) x²`.
- `Papers.arxiv_2112_04098.sqssTangencyViolation_upper_of_ge`,
  `Papers.arxiv_2112_04098.sqssTangencyViolation_lower_of_ge`: sharp and repaired bounds for
  `k_{-1} ≥ k₂`.
- `Papers.arxiv_2112_04098.sqssTangencyViolation_upper_of_lt`,
  `Papers.arxiv_2112_04098.sqssTangencyViolation_lower_of_lt_le`,
  `Papers.arxiv_2112_04098.sqssTangencyViolation_lower_of_lt_gt`: sharp and repaired bounds for
  `k_{-1} < k₂`.
- `Papers.arxiv_2112_04098.erratum_calderSiegelReducedDrift_counterexample`,
  `Papers.arxiv_2112_04098.erratum_taylor_half_factor_counterexample`,
  `Papers.arxiv_2112_04098.erratum_eta_minimum_domain_counterexample`,
  `Papers.arxiv_2112_04098.erratum_upper_step_eq34_counterexample`,
  `Papers.arxiv_2112_04098.erratum_lower_bound_eq35_counterexample`,
  `Papers.arxiv_2112_04098.erratum_lower_bound_eq37_counterexample`,
  `Papers.arxiv_2112_04098.erratum_lower_bound_eq38_counterexample`: discrepancy counterexamples.

## Source correspondence

* `main.tex`: Section 7 (Appendix), equations `(25)`–`(32)`,
  and Section 4, equation `(19)`. See `README.md#formalization-notes` for full details on each
  discrepancy and repaired expression.
-/

@[expose] public section

namespace Papers.arxiv_2112_04098

noncomputable section

open Real Set

private lemma sqrt_mmCharDiscriminant_add_sub_pos {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) :
    0 < Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) + km₁ + k₂ - k₁ * e₀ := by
  have hpos4 : 0 < 4 * km₁ * k₁ * e₀ := by positivity
  have hdiff : (k₁ * e₀ - (km₁ + k₂)) ^ 2 < mmCharDiscriminant k₁ km₁ k₂ e₀ := by
    rw [mmCharDiscriminant_def]; linarith
  have habs : |k₁ * e₀ - (km₁ + k₂)| < Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
  have hlt : k₁ * e₀ - (km₁ + k₂) < Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) :=
    (abs_lt.mp habs).2
  linarith

/-- Exact rational-radical formula for the sQSSA/tQSSA tangency violation:
`μ = 2 k_{-1} k₁ e₀ / ((k_{-1} + k₂) (√Δ + k_{-1} + k₂ - k₁ e₀))`. -/
theorem sqssTangencyViolation_eq_radical {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) =
      2 * km₁ * (k₁ * e₀) /
        ((km₁ + k₂) *
          (Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) + km₁ + k₂ - k₁ * e₀)) := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hpos := sqssTangencyViolation_pos hk₁ hkm₁ hk₂ he₀
  have hD : 0 ≤ mmCharDiscriminant k₁ km₁ k₂ e₀ :=
    mmCharDiscriminant_nonneg hk₁.le hkm₁.le hk₂.le he₀.le
  set r := Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)
  have hr2 : r ^ 2 = (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ := by
    dsimp [r]; rw [Real.sq_sqrt hD, mmCharDiscriminant_def]
  have hlam_neg : mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 :=
    (mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁.le hk₂ he₀).2
  have hden1 : km₁ + k₂ + k₁ * e₀ - r ≠ 0 := by
    intro h0
    have : mmSlowEigenvalue k₁ km₁ k₂ e₀ = 0 := by
      rw [mmSlowEigenvalue_def]; change (-(km₁ + k₂ + k₁ * e₀) + r) / 2 = 0; linarith
    exact hlam_neg.ne this
  have hden2 : 0 < r + km₁ + k₂ - k₁ * e₀ :=
    sqrt_mmCharDiscriminant_add_sub_pos hk₁ hkm₁ he₀
  rw [hpos.2.1, sqssLinearSlope_def, michaelisConst_def, mmSlowEigenvalue_def]
  change -(k₂ * e₀ / ((km₁ + k₂) / k₁)) / ((-(km₁ + k₂ + k₁ * e₀) + r) / 2) - 1 =
    2 * km₁ * (k₁ * e₀) / ((km₁ + k₂) * (r + km₁ + k₂ - k₁ * e₀))
  have h1 : (-(km₁ + k₂ + k₁ * e₀) + r) / 2 = -(km₁ + k₂ + k₁ * e₀ - r) / 2 := by ring
  rw [h1]
  have hlhs : -(k₂ * e₀ / ((km₁ + k₂) / k₁)) / (-(km₁ + k₂ + k₁ * e₀ - r) / 2) - 1 =
      (2 * k₁ * k₂ * e₀ - (km₁ + k₂) * (km₁ + k₂ + k₁ * e₀ - r)) /
        ((km₁ + k₂) * (km₁ + k₂ + k₁ * e₀ - r)) := by
    have hnum : -(k₂ * e₀ / ((km₁ + k₂) / k₁)) = -(k₁ * k₂ * e₀) / (km₁ + k₂) := by
      rw [div_div_eq_mul_div, neg_div]; ring
    rw [hnum, div_div_div_eq, neg_mul, mul_neg, neg_div_neg_eq,
      div_sub_one (mul_ne_zero hkm₂.ne' hden1)]
    ring
  rw [hlhs, div_eq_div_iff (by positivity) (by positivity)]
  have hid : (2 * k₁ * k₂ * e₀ - (km₁ + k₂) * (km₁ + k₂ + k₁ * e₀ - r)) *
      ((km₁ + k₂) * (r + km₁ + k₂ - k₁ * e₀)) -
      2 * km₁ * (k₁ * e₀) * ((km₁ + k₂) * (km₁ + k₂ + k₁ * e₀ - r)) =
      (km₁ + k₂) ^ 2 * (r ^ 2 - ((km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀)) := by ring
  have hzero : (km₁ + k₂) ^ 2 * (r ^ 2 - ((km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀)) = 0 := by
    rw [hr2]; ring
  linarith

/-- **Exact second-order Lagrange Taylor identity** (repairing Appendix eq. (26)):
for `k₁ ≠ 0`, `k_{-1}, k₂, x > 0`, there exists `ξ ∈ (0, x)` such that
`q(x) = (1 / 2) q''(ξ) x²`. -/
theorem tangencyAuxQ_eq_half_deriv2_mul_sq {k₁ km₁ k₂ x : ℝ}
    (hk₁ : k₁ ≠ 0) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (hx : 0 < x) :
    ∃ ξ ∈ Ioo 0 x,
      tangencyAuxQ k₁ km₁ k₂ x = (1 / 2) * tangencyAuxQDeriv2 km₁ k₂ ξ * x ^ 2 := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hq_diff : ∀ t ∈ Icc 0 x,
      HasDerivAt (tangencyAuxQ k₁ km₁ k₂) (tangencyAuxQDeriv km₁ k₂ t) t :=
    fun t _ ↦ hasDerivAt_tangencyAuxQ hk₁ hkm₁ hk₂ t
  have hq_cont : ContinuousOn (tangencyAuxQ k₁ km₁ k₂) (Icc 0 x) :=
    fun t ht ↦ (hq_diff t ht).continuousAt.continuousWithinAt
  have hg_diff : ∀ t ∈ Icc 0 x, HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
    intro t _
    simpa using ((hasDerivAt_id t).pow 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp)
  have hg_cont : ContinuousOn (fun τ : ℝ ↦ τ ^ 2) (Icc 0 x) :=
    (continuous_pow 2).continuousOn
  obtain ⟨c, hc, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (tangencyAuxQ k₁ km₁ k₂) (tangencyAuxQDeriv km₁ k₂) hx hq_cont
    (fun t ht ↦ hq_diff t (Ioo_subset_Icc_self ht))
    (fun τ : ℝ ↦ τ ^ 2) (fun t : ℝ ↦ 2 * t) hg_cont
    (fun t ht ↦ hg_diff t (Ioo_subset_Icc_self ht))
  have hqp_diff : ∀ t ∈ Icc 0 c,
      HasDerivAt (tangencyAuxQDeriv km₁ k₂) (tangencyAuxQDeriv2 km₁ k₂ t) t :=
    fun t _ ↦ hasDerivAt_tangencyAuxQDeriv hkm₁ hk₂ t
  have hqp_cont : ContinuousOn (tangencyAuxQDeriv km₁ k₂) (Icc 0 c) :=
    fun t ht ↦ (hqp_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hlag⟩ := exists_hasDerivAt_eq_slope (tangencyAuxQDeriv km₁ k₂)
    (tangencyAuxQDeriv2 km₁ k₂) hc.1 hqp_cont (fun t ht ↦ hqp_diff t (Ioo_subset_Icc_self ht))
  refine ⟨ξ, ⟨hξ.1, hξ.2.trans hc.2⟩, ?_⟩
  rw [tangencyAuxQ_zero hkm₂.le, sub_zero, zero_pow two_ne_zero, sub_zero] at hcauchy
  rw [tangencyAuxQDeriv_zero hkm₂, sub_zero, sub_zero] at hlag
  have hqp_eq : tangencyAuxQDeriv km₁ k₂ c = tangencyAuxQDeriv2 km₁ k₂ ξ * c :=
    (div_eq_iff hc.1.ne').mp hlag.symm
  have hc_ne : c ≠ 0 := hc.1.ne'
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hq_ratio : tangencyAuxQ k₁ km₁ k₂ x / x ^ 2 =
      tangencyAuxQDeriv km₁ k₂ c / (2 * c) :=
    (div_eq_div_iff hx2_ne (by positivity)).mpr (hcauchy.symm.trans (mul_comm _ _))
  rw [hqp_eq] at hq_ratio
  have hhalf : tangencyAuxQDeriv2 km₁ k₂ ξ * c / (2 * c) =
      (1 / 2) * tangencyAuxQDeriv2 km₁ k₂ ξ := by
    field_simp [hc_ne]
  rw [hhalf] at hq_ratio
  exact (div_eq_iff hx2_ne).mp hq_ratio

/-- Case 1 (`k_{-1} ≥ k₂`) extrema of `η(ξ)` on `[0, x]`:
minimum `(k_{-1} + k₂)²` at `ξ = 0` and maximum `η(x)` at `ξ = x`. -/
theorem tangencyAuxEta_bounds_of_ge {km₁ k₂ x ξ : ℝ}
    (hge : k₂ ≤ km₁) (hξ0 : 0 ≤ ξ) (hξx : ξ ≤ x) :
    (km₁ + k₂) ^ 2 ≤ tangencyAuxEta km₁ k₂ ξ ∧
      tangencyAuxEta km₁ k₂ ξ ≤ tangencyAuxEta km₁ k₂ x := by
  rw [tangencyAuxEta_eq_sum_sq, tangencyAuxEta_eq_sum_sq]
  have h1 : 0 ≤ km₁ - k₂ := sub_nonneg.mpr hge
  have h2 : km₁ - k₂ ≤ ξ + km₁ - k₂ := by linarith
  have h3 : ξ + km₁ - k₂ ≤ x + km₁ - k₂ := by linarith
  constructor
  · have hsq : (km₁ - k₂) ^ 2 ≤ (ξ + km₁ - k₂) ^ 2 := by nlinarith
    have hid : (km₁ + k₂) ^ 2 = (km₁ - k₂) ^ 2 + 4 * km₁ * k₂ := by ring
    linarith
  · have hsq : (ξ + km₁ - k₂) ^ 2 ≤ (x + km₁ - k₂) ^ 2 := by nlinarith
    linarith

/-- Case 2 (`k_{-1} < k₂` and `x ≤ 2(k₂ - k_{-1})`) bounds on `η(ξ)` for `ξ ∈ [0, x]`:
`4 k_{-1} k₂ ≤ η(ξ) ≤ (k_{-1} + k₂)² = η(0)`. -/
theorem tangencyAuxEta_bounds_of_lt_le {km₁ k₂ x ξ : ℝ}
    (hx_le : x ≤ 2 * (k₂ - km₁)) (hξ0 : 0 ≤ ξ) (hξx : ξ ≤ x) :
    4 * km₁ * k₂ ≤ tangencyAuxEta km₁ k₂ ξ ∧
      tangencyAuxEta km₁ k₂ ξ ≤ (km₁ + k₂) ^ 2 := by
  refine ⟨four_mul_le_tangencyAuxEta km₁ k₂ ξ, ?_⟩
  rw [tangencyAuxEta_eq_sum_sq]
  have hlo : -(k₂ - km₁) ≤ ξ + km₁ - k₂ := by linarith
  have hhi : ξ + km₁ - k₂ ≤ k₂ - km₁ := by linarith
  have hsq : (ξ + km₁ - k₂) ^ 2 ≤ (k₂ - km₁) ^ 2 := by nlinarith
  have hid : (km₁ + k₂) ^ 2 = (k₂ - km₁) ^ 2 + 4 * km₁ * k₂ := by ring
  linarith

/-- Case 3 (`k_{-1} < k₂` and `x > 2(k₂ - k_{-1})`) extrema of `η(ξ)` on `[0, x]`:
minimum `4 k_{-1} k₂` at `ξ = k₂ - k_{-1} ∈ (0, x)` and maximum `η(x)` at `ξ = x`. -/
theorem tangencyAuxEta_bounds_of_lt_gt {km₁ k₂ x ξ : ℝ}
    (hgt : 2 * (k₂ - km₁) < x) (hξ0 : 0 ≤ ξ) (hξx : ξ ≤ x) :
    4 * km₁ * k₂ ≤ tangencyAuxEta km₁ k₂ ξ ∧
      tangencyAuxEta km₁ k₂ ξ ≤ tangencyAuxEta km₁ k₂ x := by
  refine ⟨four_mul_le_tangencyAuxEta km₁ k₂ ξ, ?_⟩
  rw [tangencyAuxEta_eq_sum_sq, tangencyAuxEta_eq_sum_sq]
  have hlo : -(x + km₁ - k₂) ≤ ξ + km₁ - k₂ := by linarith
  have hhi : ξ + km₁ - k₂ ≤ x + km₁ - k₂ := by linarith
  have hsq : (ξ + km₁ - k₂) ^ 2 ≤ (x + km₁ - k₂) ^ 2 := by nlinarith
  linarith

private lemma eta_pow_three_halves_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * Real.sqrt a ≤ b * Real.sqrt b :=
  mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a) (ha.trans_le hab).le

/-- Sharp upper bound on `λ₁ - h'(0)` for `k_{-1} ≥ k₂` (repairing the unnumbered display before
Appendix eq. (28)):
`λ₁ - h'(0) ≤ k_{-1} k₂ (k₁ e₀)² / (k_{-1} + k₂)³ ≤ 2 k_{-1} k₂ (k₁ e₀)² / (k_{-1} + k₂)³`. -/
theorem sqssSlopeDiff_le_of_ge {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hge : k₂ ≤ km₁) :
    mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ ≤
      km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3 ∧
    mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ ≤
      2 * km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3 := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  obtain ⟨ξ, hξ, hq⟩ := tangencyAuxQ_eq_half_deriv2_mul_sq hk₁.ne' hkm₁ hk₂ (mul_pos hk₁ he₀)
  have heta := (tangencyAuxEta_bounds_of_ge hge hξ.1.le hξ.2.le).1
  have hden_le : (km₁ + k₂) ^ 3 ≤
      tangencyAuxEta km₁ k₂ ξ * Real.sqrt (tangencyAuxEta km₁ k₂ ξ) := by
    have hpow := eta_pow_three_halves_mono (sq_pos_of_pos hkm₂) heta
    rw [Real.sqrt_sq hkm₂.le] at hpow
    calc (km₁ + k₂) ^ 3 = (km₁ + k₂) ^ 2 * (km₁ + k₂) := by ring
      _ ≤ tangencyAuxEta km₁ k₂ ξ * Real.sqrt (tangencyAuxEta km₁ k₂ ξ) := hpow
  have hq2_le : tangencyAuxQDeriv2 km₁ k₂ ξ ≤ 2 * km₁ * k₂ / (km₁ + k₂) ^ 3 := by
    rw [tangencyAuxQDeriv2_def]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hsharp : mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ ≤
      km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3 := by
    rw [← tangencyAuxQ_at_k₁e₀ hk₁.ne' hkm₂.ne', hq]
    calc (1 / 2) * tangencyAuxQDeriv2 km₁ k₂ ξ * (k₁ * e₀) ^ 2
        ≤ (1 / 2) * (2 * km₁ * k₂ / (km₁ + k₂) ^ 3) * (k₁ * e₀) ^ 2 := by
          gcongr
      _ = km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3 := by ring
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hpos : 0 ≤ km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3 := by positivity
  have htwice : 2 * km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3 =
      2 * (km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3) := by ring
  linarith

/-- Sharp and paper-form upper bounds on `μ` for `k_{-1} ≥ k₂` (repairing Appendix eq. (28)):
`μ ≤ k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (k_{-1} + k₂)³`, hence also
`μ ≤ 2 k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (k_{-1} + k₂)³` and
`μ ≤ 2 k_{-1}(k₁ e₀) / (k_{-1} + k₂)²`. -/
theorem sqssTangencyViolation_upper_of_ge {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hge : k₂ ≤ km₁) :
    let mu := tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀)
    mu ≤ km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 ∧
      mu ≤ 2 * km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 ∧
      mu ≤ 2 * km₁ * (k₁ * e₀) / (km₁ + k₂) ^ 2 := by
  intro mu
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁.le hk₂
  have hpos := sqssTangencyViolation_pos hk₁ hkm₁ hk₂ he₀
  have hlam_neg : mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 :=
    (mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁.le hk₂ he₀).2
  have hdiff_nonneg : 0 ≤ mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ := by
    have : 0 < mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ := by
      rw [← tangencyAuxQ_at_k₁e₀ hk₁.ne' hkm₂.ne']
      exact tangencyAuxQ_pos hk₁ hkm₁ hk₂ (mul_pos hk₁ he₀)
    exact this.le
  have hinv := (inv_mmSlowEigenvalue_bounds hk₁ hkm₁.le hk₂ he₀).1
  have hmu_eq : mu = (mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀) *
      -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ := by
    dsimp [mu]; rw [hpos.2.1]; field_simp [hlam_neg.ne]; ring
  have hsharp_diff := (sqssSlopeDiff_le_of_ge hk₁ hkm₁ hk₂ he₀ hge).1
  have hsharp : mu ≤ km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 := by
    rw [hmu_eq]
    have hinv_nonneg : 0 ≤ -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ :=
      neg_nonneg.mpr (inv_nonpos.mpr hlam_neg.le)
    calc (mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀) *
          -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹
        ≤ (km₁ * k₂ * (k₁ * e₀) ^ 2 / (km₁ + k₂) ^ 3) *
            ((michaelisConst k₁ km₁ k₂ + e₀) / (k₂ * e₀)) :=
          mul_le_mul hsharp_diff (by linarith) hinv_nonneg (by positivity)
      _ = km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 := by
          rw [michaelisConst_def]; field_simp [hk₁.ne', hk₂.ne', he₀.ne', hkm₂.ne']
  have hpaper1 : mu ≤ 2 * km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 := by
    have hnonneg : 0 ≤ km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 := by positivity
    have h2 : 2 * km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 =
        2 * (km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3) := by ring
    linarith
  have hpaper2 : mu ≤ 2 * km₁ * (k₁ * e₀) / (km₁ + k₂) ^ 2 := by
    have heps := (sqssTangencyViolation_bounds hk₁ hkm₁ hk₂ he₀).2
    have hstep : epsRS k₁ km₁ k₂ e₀ ≤ 2 * km₁ * (k₁ * e₀) / (km₁ + k₂) ^ 2 := by
      rw [epsRS_def, michaelisConst_def]
      have hnum : k₁ * e₀ * (km₁ + k₂) ≤ 2 * km₁ * (k₁ * e₀) := by nlinarith [mul_pos hk₁ he₀]
      calc e₀ / ((km₁ + k₂) / k₁) = k₁ * e₀ * (km₁ + k₂) / (km₁ + k₂) ^ 2 := by
            field_simp [hk₁.ne', hkm₂.ne']
        _ ≤ 2 * km₁ * (k₁ * e₀) / (km₁ + k₂) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
    exact heps.trans hstep
  exact ⟨hsharp, hpaper1, hpaper2⟩

private lemma sqssTangencyViolation_lower_of_eta_bound {k₁ km₁ k₂ e₀ B : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hB : 0 < B)
    (heta_bound : ∀ ξ ∈ Icc (0 : ℝ) (k₁ * e₀), tangencyAuxEta km₁ k₂ ξ ≤ B) :
    km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (2 * (B * Real.sqrt B)) ≤
      tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁.le hk₂
  obtain ⟨ξ, hξ, hq⟩ := tangencyAuxQ_eq_half_deriv2_mul_sq hk₁.ne' hkm₁ hk₂ (mul_pos hk₁ he₀)
  have heta_le : tangencyAuxEta km₁ k₂ ξ ≤ B := heta_bound ξ ⟨hξ.1.le, hξ.2.le⟩
  have heta_pos : 0 < tangencyAuxEta km₁ k₂ ξ := tangencyAuxEta_pos hkm₁ hk₂ ξ
  have hden_le : tangencyAuxEta km₁ k₂ ξ * Real.sqrt (tangencyAuxEta km₁ k₂ ξ) ≤ B * Real.sqrt B :=
    eta_pow_three_halves_mono heta_pos heta_le
  have hq2_ge : 2 * km₁ * k₂ / (B * Real.sqrt B) ≤ tangencyAuxQDeriv2 km₁ k₂ ξ := by
    rw [tangencyAuxQDeriv2_def]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hpos := sqssTangencyViolation_pos hk₁ hkm₁ hk₂ he₀
  have hlam_neg : mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 :=
    (mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁.le hk₂ he₀).2
  have hinv := (inv_mmSlowEigenvalue_bounds hk₁ hkm₁.le hk₂ he₀).2
  have hinv_nonneg : 0 ≤ -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ :=
    neg_nonneg.mpr (inv_nonpos.mpr hlam_neg.le)
  have hmu_eq : tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) =
      (mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀) *
        -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ := by
    rw [hpos.2.1]; field_simp [hlam_neg.ne]; ring
  have hq_ge : km₁ * k₂ * (k₁ * e₀) ^ 2 / (B * Real.sqrt B) ≤
      mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ := by
    rw [← tangencyAuxQ_at_k₁e₀ hk₁.ne' hkm₂.ne', hq]
    calc km₁ * k₂ * (k₁ * e₀) ^ 2 / (B * Real.sqrt B)
        = (1 / 2) * (2 * km₁ * k₂ / (B * Real.sqrt B)) * (k₁ * e₀) ^ 2 := by ring
      _ ≤ (1 / 2) * tangencyAuxQDeriv2 km₁ k₂ ξ * (k₁ * e₀) ^ 2 := by gcongr
  rw [hmu_eq]
  calc km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (2 * (B * Real.sqrt B))
      = (km₁ * k₂ * (k₁ * e₀) ^ 2 / (B * Real.sqrt B)) *
          ((michaelisConst k₁ km₁ k₂ + e₀) / (2 * k₂ * e₀)) := by
        rw [michaelisConst_def]; field_simp [hk₁.ne', hk₂.ne', he₀.ne', hB.ne']
    _ ≤ (mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀) *
          -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ := by
        have hq_nonneg : 0 ≤ mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ :=
          le_trans (by positivity) hq_ge
        exact mul_le_mul hq_ge (by linarith) (by positivity) hq_nonneg

private lemma sqssTangencyViolation_lower_of_rad_le {k₁ km₁ k₂ e₀ M : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hrad_le : (km₁ + k₂) *
      (Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) + km₁ + k₂ - k₁ * e₀) ≤ 2 * M ^ 2) :
    km₁ * (k₁ * e₀) / M ^ 2 ≤ tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀) := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hden_pos : 0 < (km₁ + k₂) *
      (Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) + km₁ + k₂ - k₁ * e₀) :=
    mul_pos hkm₂ (sqrt_mmCharDiscriminant_add_sub_pos hk₁ hkm₁ he₀)
  rw [sqssTangencyViolation_eq_radical hk₁ hkm₁ hk₂ he₀]
  calc km₁ * (k₁ * e₀) / M ^ 2
      = 2 * km₁ * (k₁ * e₀) / (2 * M ^ 2) := by ring
    _ ≤ 2 * km₁ * (k₁ * e₀) /
          ((km₁ + k₂) *
            (Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) + km₁ + k₂ - k₁ * e₀)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hrad_le

private lemma sqrt_mmCharDiscriminant_le_sum {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) ≤ km₁ + k₂ + k₁ * e₀ := by
  have hA : 0 ≤ km₁ + k₂ + k₁ * e₀ := by positivity
  rw [← Real.sqrt_sq hA]
  apply Real.sqrt_le_sqrt
  rw [mmCharDiscriminant_def]
  have : 0 < 4 * k₁ * k₂ * e₀ := by positivity
  linarith

/-- Sharp first lower bound (with the repaired factor `1 / 2`) and second lower bound on `μ`
for `k_{-1} ≥ k₂` (repairing Appendix eq. (29)):
`k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (2 Δ^{3/2}) ≤ μ` and
`k_{-1}(k₁ e₀) / (k_{-1} + k₂ + k₁ e₀)² ≤ μ`. -/
theorem sqssTangencyViolation_lower_of_ge {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hge : k₂ ≤ km₁) :
    let mu := tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀)
    let D := mmCharDiscriminant k₁ km₁ k₂ e₀
    km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (2 * (D * Real.sqrt D)) ≤ mu ∧
      km₁ * (k₁ * e₀) / (km₁ + k₂ + k₁ * e₀) ^ 2 ≤ mu := by
  intro mu D
  have hD_pos : 0 < D := by dsimp [D]; rw [mmCharDiscriminant_eq_sum_sq]; positivity
  refine ⟨sqssTangencyViolation_lower_of_eta_bound hk₁ hkm₁ hk₂ he₀ hD_pos fun ξ hξ ↦ ?_,
    sqssTangencyViolation_lower_of_rad_le hk₁ hkm₁ hk₂ he₀ ?_⟩
  · calc tangencyAuxEta km₁ k₂ ξ
        ≤ tangencyAuxEta km₁ k₂ (k₁ * e₀) :=
          (tangencyAuxEta_bounds_of_ge hge hξ.1 hξ.2).2
      _ = D := by
          dsimp [D]; rw [tangencyAuxEta_def, mmCharDiscriminant_def]; ring
  · have hr_le := sqrt_mmCharDiscriminant_le_sum hk₁ hkm₁.le hk₂ he₀
    nlinarith [mul_pos hk₁ he₀]

/-- Sharp and paper-form upper bounds on `μ` for `k_{-1} < k₂` (repairing Appendix eq. (30)):
`μ ≤ (k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (8 k_{-1}^{1/2} k₂^{3/2})`, hence also
`μ ≤ (k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (4 k_{-1}^{1/2} k₂^{3/2})` and
`μ ≤ (k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (4 k_{-1}²)`. -/
theorem sqssTangencyViolation_upper_of_lt {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hlt : km₁ < k₂) :
    let mu := tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀)
    mu ≤ (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) /
        (8 * Real.sqrt km₁ * (k₂ * Real.sqrt k₂)) ∧
      mu ≤ (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) /
        (4 * Real.sqrt km₁ * (k₂ * Real.sqrt k₂)) ∧
      mu ≤ (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (4 * km₁ ^ 2) := by
  intro mu
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁.le hk₂
  obtain ⟨ξ, hξ, hq⟩ := tangencyAuxQ_eq_half_deriv2_mul_sq hk₁.ne' hkm₁ hk₂ (mul_pos hk₁ he₀)
  have heta := four_mul_le_tangencyAuxEta km₁ k₂ ξ
  have hden_le : 8 * (km₁ * Real.sqrt km₁) * (k₂ * Real.sqrt k₂) ≤
      tangencyAuxEta km₁ k₂ ξ * Real.sqrt (tangencyAuxEta km₁ k₂ ξ) := by
    have hpow := eta_pow_three_halves_mono (by positivity : 0 < 4 * km₁ * k₂) heta
    have hsqrt4 : Real.sqrt (4 * km₁ * k₂) = 2 * Real.sqrt km₁ * Real.sqrt k₂ := by
      have h1 : 4 * km₁ * k₂ = (2 : ℝ) ^ 2 * (km₁ * k₂) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two,
        Real.sqrt_mul hkm₁.le k₂]
      ring
    rw [hsqrt4] at hpow
    calc 8 * (km₁ * Real.sqrt km₁) * (k₂ * Real.sqrt k₂)
        = (4 * km₁ * k₂) * (2 * Real.sqrt km₁ * Real.sqrt k₂) := by ring
      _ ≤ tangencyAuxEta km₁ k₂ ξ * Real.sqrt (tangencyAuxEta km₁ k₂ ξ) := hpow
  have hq2_le : tangencyAuxQDeriv2 km₁ k₂ ξ ≤
      1 / (4 * Real.sqrt km₁ * Real.sqrt k₂) := by
    rw [tangencyAuxQDeriv2_def]
    have hsq1 : Real.sqrt km₁ ^ 2 = km₁ := Real.sq_sqrt hkm₁.le
    have hsq2 : Real.sqrt k₂ ^ 2 = k₂ := Real.sq_sqrt hk₂.le
    calc 2 * km₁ * k₂ / (tangencyAuxEta km₁ k₂ ξ * Real.sqrt (tangencyAuxEta km₁ k₂ ξ))
        ≤ 2 * km₁ * k₂ / (8 * (km₁ * Real.sqrt km₁) * (k₂ * Real.sqrt k₂)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = 1 / (4 * Real.sqrt km₁ * Real.sqrt k₂) := by
          field_simp [hkm₁.ne', hk₂.ne', (Real.sqrt_pos.mpr hkm₁).ne',
            (Real.sqrt_pos.mpr hk₂).ne']
          ring
  have hpos := sqssTangencyViolation_pos hk₁ hkm₁ hk₂ he₀
  have hlam_neg : mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 :=
    (mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁.le hk₂ he₀).2
  have hinv := (inv_mmSlowEigenvalue_bounds hk₁ hkm₁.le hk₂ he₀).1
  have hinv_nonneg : 0 ≤ -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ :=
    neg_nonneg.mpr (inv_nonpos.mpr hlam_neg.le)
  have hmu_eq : mu = (mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀) *
      -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹ := by
    dsimp [mu]; rw [hpos.2.1]; field_simp [hlam_neg.ne]; ring
  have hdiff_le : mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀ ≤
      (k₁ * e₀) ^ 2 / (8 * Real.sqrt km₁ * Real.sqrt k₂) := by
    rw [← tangencyAuxQ_at_k₁e₀ hk₁.ne' hkm₂.ne', hq]
    calc (1 / 2) * tangencyAuxQDeriv2 km₁ k₂ ξ * (k₁ * e₀) ^ 2
        ≤ (1 / 2) * (1 / (4 * Real.sqrt km₁ * Real.sqrt k₂)) * (k₁ * e₀) ^ 2 := by gcongr
      _ = (k₁ * e₀) ^ 2 / (8 * Real.sqrt km₁ * Real.sqrt k₂) := by ring
  have hsharp : mu ≤ (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) /
      (8 * Real.sqrt km₁ * (k₂ * Real.sqrt k₂)) := by
    rw [hmu_eq]
    calc (mmSlowEigenvalue k₁ km₁ k₂ e₀ - sqssLinearSlope k₁ km₁ k₂ e₀) *
          -(mmSlowEigenvalue k₁ km₁ k₂ e₀)⁻¹
        ≤ ((k₁ * e₀) ^ 2 / (8 * Real.sqrt km₁ * Real.sqrt k₂)) *
            ((michaelisConst k₁ km₁ k₂ + e₀) / (k₂ * e₀)) :=
          mul_le_mul hdiff_le (by linarith) hinv_nonneg (by positivity)
      _ = (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (8 * Real.sqrt km₁ * (k₂ * Real.sqrt k₂)) := by
          rw [michaelisConst_def]
          field_simp [hk₁.ne', hk₂.ne', he₀.ne', (Real.sqrt_pos.mpr hkm₁).ne',
            (Real.sqrt_pos.mpr hk₂).ne']
  have hpaper1 : mu ≤ (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) /
      (4 * Real.sqrt km₁ * (k₂ * Real.sqrt k₂)) := by
    refine hsharp.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have : 0 ≤ Real.sqrt km₁ * (k₂ * Real.sqrt k₂) := by positivity
    linarith
  have hpaper2 : mu ≤ (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (4 * km₁ ^ 2) := by
    refine hpaper1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have hsqrt_le : Real.sqrt km₁ ≤ Real.sqrt k₂ := Real.sqrt_le_sqrt hlt.le
    have hsq_km : Real.sqrt km₁ ^ 2 = km₁ := Real.sq_sqrt hkm₁.le
    have h1 : km₁ * Real.sqrt km₁ ≤ k₂ * Real.sqrt k₂ :=
      mul_le_mul hlt.le hsqrt_le (Real.sqrt_nonneg _) hk₂.le
    calc 4 * km₁ ^ 2 = 4 * Real.sqrt km₁ * (km₁ * Real.sqrt km₁) := by
          nlinarith [hsq_km]
      _ ≤ 4 * Real.sqrt km₁ * (k₂ * Real.sqrt k₂) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ⟨hsharp, hpaper1, hpaper2⟩

/-- Sharp first lower bound (with the repaired factor `1 / 2`) and second lower bound on `μ`
for `k_{-1} < k₂` and `k₁ e₀ ≤ 2(k₂ - k_{-1})` (repairing Appendix eq. (31)):
`k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (2 (k_{-1} + k₂)³) ≤ μ` and
`k_{-1}(k₁ e₀) / (k_{-1} + k₂)² ≤ μ`. -/
theorem sqssTangencyViolation_lower_of_lt_le {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hx_le : k₁ * e₀ ≤ 2 * (k₂ - km₁)) :
    let mu := tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀)
    km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (2 * (km₁ + k₂) ^ 3) ≤ mu ∧
      km₁ * (k₁ * e₀) / (km₁ + k₂) ^ 2 ≤ mu := by
  intro mu
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  have hfirst : km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (2 * (km₁ + k₂) ^ 3) ≤ mu := by
    have h := sqssTangencyViolation_lower_of_eta_bound hk₁ hkm₁ hk₂ he₀ (sq_pos_of_pos hkm₂)
      fun ξ hξ ↦ (tangencyAuxEta_bounds_of_lt_le hx_le hξ.1 hξ.2).2
    rw [Real.sqrt_sq hkm₂.le] at h
    convert h using 2
    ring
  refine ⟨hfirst, sqssTangencyViolation_lower_of_rad_le hk₁ hkm₁ hk₂ he₀ ?_⟩
  have hD_le : mmCharDiscriminant k₁ km₁ k₂ e₀ ≤ (km₁ + k₂) ^ 2 := by
    rw [mmCharDiscriminant_def]; nlinarith [mul_pos hk₁ he₀]
  have hr_le : Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) ≤ km₁ + k₂ := by
    rw [← Real.sqrt_sq hkm₂.le]; exact Real.sqrt_le_sqrt hD_le
  nlinarith [mul_pos hk₁ he₀]

/-- Sharp first lower bound (with the repaired factor `1 / 2`) and second lower bound on `μ`
for `k_{-1} < k₂` and `k₁ e₀ > 2(k₂ - k_{-1})` (repairing Appendix eq. (32)):
`k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (2 Δ^{3/2}) ≤ μ` and
`k_{-1}(k₁ e₀) / (k_{-1} + k₂ + k₁ e₀)² ≤ μ`. -/
theorem sqssTangencyViolation_lower_of_lt_gt {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hx_gt : 2 * (k₂ - km₁) < k₁ * e₀) :
    let mu := tangencyViolation k₁ km₁ k₂ e₀ (epsRS k₁ km₁ k₂ e₀)
    let D := mmCharDiscriminant k₁ km₁ k₂ e₀
    km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (2 * (D * Real.sqrt D)) ≤ mu ∧
      km₁ * (k₁ * e₀) / (km₁ + k₂ + k₁ * e₀) ^ 2 ≤ mu := by
  intro mu D
  have hD_pos : 0 < D := by dsimp [D]; rw [mmCharDiscriminant_eq_sum_sq]; positivity
  refine ⟨sqssTangencyViolation_lower_of_eta_bound hk₁ hkm₁ hk₂ he₀ hD_pos fun ξ hξ ↦ ?_,
    sqssTangencyViolation_lower_of_rad_le hk₁ hkm₁ hk₂ he₀ ?_⟩
  · calc tangencyAuxEta km₁ k₂ ξ
        ≤ tangencyAuxEta km₁ k₂ (k₁ * e₀) :=
          (tangencyAuxEta_bounds_of_lt_gt hx_gt hξ.1 hξ.2).2
      _ = D := by
          dsimp [D]; rw [tangencyAuxEta_def, mmCharDiscriminant_def]; ring
  · have hr_le := sqrt_mmCharDiscriminant_le_sum hk₁ hkm₁.le hk₂ he₀
    nlinarith [mul_pos hk₁ he₀]

/-! ### Discrepancy Counterexamples -/

/-- Counterexample for Section 4, eq. (19): the printed formula
`-(e₀ s / (e₀ + α s)) (k₁ e₀ + k_{-1} α)` has `+ k_{-1} α` instead of `- k_{-1} α` and disagrees
with `(mmDrift (s, σ(s))).1` at `(k₁, k_{-1}, k₂, e₀, s) = (1, 1, 1, 1, 1)`. -/
theorem erratum_calderSiegelReducedDrift_counterexample :
    (mmDrift 1 1 1 1 (1, calderSiegelSigma 1 1 1 1 1)).1 ≠
      -(1 * 1 / (1 + slowEigenvectorSlope 1 1 1 1 * 1)) *
        (1 * 1 + 1 * slowEigenvectorSlope 1 1 1 1) := by
  have hα := slowEigenvectorSlope_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  have hden : 1 + slowEigenvectorSlope 1 1 1 1 * 1 ≠ 0 := by linarith
  rw [(mmDrift_fst_calderSiegelSigma one_ne_zero hden).1, calderSiegelReducedDrift_def]
  intro h
  have hcancel : 1 * 1 - 1 * slowEigenvectorSlope 1 1 1 1 =
      1 * 1 + 1 * slowEigenvectorSlope 1 1 1 1 := by
    have hmul : -(1 * 1 / (1 + slowEigenvectorSlope 1 1 1 1 * 1)) ≠ 0 := by
      have : 0 < 1 * 1 / (1 + slowEigenvectorSlope 1 1 1 1 * 1) := by positivity
      linarith
    exact mul_left_cancel₀ hmul h
  linarith

/-- Counterexample for Appendix eq. (26): at `(k₁, k_{-1}, k₂, x) = (1, 1, 1, 1 / 10)`,
`q(x) ≠ q''(ξ) x²` for every `ξ ∈ [0, x]` due to the omitted `1 / 2` Taylor factor. -/
theorem erratum_taylor_half_factor_counterexample :
    ∀ ξ ∈ Icc (0 : ℝ) (1 / 10),
      tangencyAuxQ 1 1 1 (1 / 10) ≠ tangencyAuxQDeriv2 1 1 ξ * (1 / 10) ^ 2 := by
  intro ξ hξ
  obtain ⟨ξ₀, hξ₀, hq⟩ := tangencyAuxQ_eq_half_deriv2_mul_sq
    (k₁ := 1) (km₁ := 1) (k₂ := 1) (x := 1 / 10)
    one_ne_zero zero_lt_one zero_lt_one (by norm_num)
  have hq0_upper : tangencyAuxQDeriv2 1 1 ξ₀ ≤ 1 / 4 := by
    have heta0 : 4 ≤ tangencyAuxEta 1 1 ξ₀ := by
      have := (tangencyAuxEta_bounds_of_ge (km₁ := 1) (k₂ := 1) (x := 1 / 10)
        le_rfl hξ₀.1.le hξ₀.2.le).1
      linarith
    have hden0 : 8 ≤ tangencyAuxEta 1 1 ξ₀ * Real.sqrt (tangencyAuxEta 1 1 ξ₀) := by
      have hpow := eta_pow_three_halves_mono (by norm_num : (0 : ℝ) < 4) heta0
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hsqrt4] at hpow; linarith
    rw [tangencyAuxQDeriv2_def]
    calc 2 * 1 * 1 / (tangencyAuxEta 1 1 ξ₀ * Real.sqrt (tangencyAuxEta 1 1 ξ₀))
        ≤ 2 * 1 * 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden0
      _ = 1 / 4 := by norm_num
  have hq_upper : tangencyAuxQ 1 1 1 (1 / 10) ≤ (1 / 8) * (1 / 10) ^ 2 := by
    rw [hq]; nlinarith
  have heta_le : tangencyAuxEta 1 1 ξ ≤ 401 / 100 := by
    have h1 := (tangencyAuxEta_bounds_of_ge (km₁ := 1) (k₂ := 1) (x := 1 / 10)
      le_rfl hξ.1 hξ.2).2
    simp only [tangencyAuxEta_def] at h1 ⊢; linarith
  have hsqrt_le : Real.sqrt (tangencyAuxEta 1 1 ξ) ≤ 21 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 10)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_le : tangencyAuxEta 1 1 ξ * Real.sqrt (tangencyAuxEta 1 1 ξ) ≤ 9 := by
    have heta_pos : 0 < tangencyAuxEta 1 1 ξ := tangencyAuxEta_pos zero_lt_one zero_lt_one ξ
    nlinarith [Real.sqrt_nonneg (tangencyAuxEta 1 1 ξ)]
  have hq2_lower : 2 / 9 ≤ tangencyAuxQDeriv2 1 1 ξ := by
    rw [tangencyAuxQDeriv2_def]
    calc (2 : ℝ) / 9 = 2 * 1 * 1 / 9 := by norm_num
      _ ≤ 2 * 1 * 1 / (tangencyAuxEta 1 1 ξ * Real.sqrt (tangencyAuxEta 1 1 ξ)) :=
          div_le_div_of_nonneg_left (by norm_num) (tangencyAuxEta_pos zero_lt_one zero_lt_one ξ |>
            fun h ↦ mul_pos h (Real.sqrt_pos.mpr h)) hden_le
  nlinarith

/-- Counterexample for the minimum location in Appendix `k_{-1} < k₂`, `x ≤ 2(k₂ - k_{-1})`:
at `(k_{-1}, k₂, x) = (1, 3, 1)`, `k₂ - k_{-1} = 2 ∉ [0, 1]` and `η(ξ) > 4 k_{-1} k₂` throughout
`[0, 1]`. -/
theorem erratum_eta_minimum_domain_counterexample :
    (1 : ℝ) < 3 ∧ (1 : ℝ) ≤ 2 * (3 - 1) ∧ (3 - 1 : ℝ) ∉ Icc (0 : ℝ) 1 ∧
      ∀ ξ ∈ Icc (0 : ℝ) 1, 4 * 1 * 3 < tangencyAuxEta 1 3 ξ := by
  refine ⟨by norm_num, by norm_num, ?_, fun ξ hξ ↦ ?_⟩
  · simp only [mem_Icc, not_and_or, not_le]
    right
    norm_num
  · rw [tangencyAuxEta_eq_sum_sq]
    have h1 : ξ + 1 - 3 ≤ -1 := by linarith [hξ.2]
    nlinarith

/-- Counterexample for the second inequality in Appendix eq. (28): for all `k₁, k_{-1}, k₂, e₀ > 0`,
`2 k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (k_{-1} + k₂)³ > 2 k_{-1}(k₁ e₀) / (k_{-1} + k₂)²`. -/
theorem erratum_upper_step_eq34_counterexample {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    2 * km₁ * (k₁ * e₀) / (km₁ + k₂) ^ 2 <
      2 * km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) / (km₁ + k₂) ^ 3 := by
  have hkm₂ : 0 < km₁ + k₂ := by linarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos hkm₂) (pow_pos hkm₂ 3)]
  have hpos : 0 < 2 * km₁ * (k₁ * e₀) * (km₁ + k₂) ^ 2 * (k₁ * e₀) := by positivity
  linarith [show 2 * km₁ * (k₁ * e₀) * (km₁ + k₂) ^ 3 +
      2 * km₁ * (k₁ * e₀) * (km₁ + k₂) ^ 2 * (k₁ * e₀) =
      2 * km₁ * (km₁ + k₂ + k₁ * e₀) * (k₁ * e₀) * (km₁ + k₂) ^ 2 by ring]

/-- Counterexample for the first lower bound in Appendix eq. (29): at `(k₁, k_{-1}, k₂, e₀) =
(1, 1, 1, 1 / 10)` (`k_{-1} ≥ k₂`), `μ < k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / Δ^{3/2}`. -/
theorem erratum_lower_bound_eq35_counterexample :
    (1 : ℝ) ≤ 1 ∧
      tangencyViolation 1 1 1 (1 / 10) (epsRS 1 1 1 (1 / 10)) <
        1 * (1 + 1 + 1 * (1 / 10)) * (1 * (1 / 10)) /
          (mmCharDiscriminant 1 1 1 (1 / 10) *
            Real.sqrt (mmCharDiscriminant 1 1 1 (1 / 10))) := by
  refine ⟨le_rfl, ?_⟩
  have hrew := sqssTangencyViolation_eq_radical (k₁ := 1) (km₁ := 1) (k₂ := 1) (e₀ := 1 / 10)
    zero_lt_one zero_lt_one zero_lt_one (by positivity)
  rw [hrew]
  have hD : mmCharDiscriminant 1 1 1 (1 / 10) = 401 / 100 := by
    rw [mmCharDiscriminant_def]; norm_num
  set r := Real.sqrt (mmCharDiscriminant 1 1 1 (1 / 10))
  have hr_gt : 2 < r := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_lt : r < 201 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 201 / 100)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [hD]
  have hden1 : 0 < (1 + 1) * (r + 1 + 1 - 1 * (1 / 10)) := by linarith
  have hden2 : 0 < (401 / 100 : ℝ) * r := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- Counterexample for the first lower bound in Appendix eq. (31): at `(k₁, k_{-1}, k₂, e₀) =
(1, 1, 2, 1)` (`k_{-1} < k₂` and `k₁ e₀ ≤ 2(k₂ - k_{-1})`),
`μ < k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / (k_{-1} + k₂)³`. -/
theorem erratum_lower_bound_eq37_counterexample :
    (1 : ℝ) < 2 ∧ (1 : ℝ) * 1 ≤ 2 * (2 - 1) ∧
      tangencyViolation 1 1 2 1 (epsRS 1 1 2 1) <
        1 * (1 + 2 + 1 * 1) * (1 * 1) / (1 + 2) ^ 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hrew := sqssTangencyViolation_eq_radical (k₁ := 1) (km₁ := 1) (k₂ := 2) (e₀ := 1)
    zero_lt_one zero_lt_one zero_lt_two zero_lt_one
  rw [hrew]
  have hD : mmCharDiscriminant 1 1 2 1 = 8 := by
    rw [mmCharDiscriminant_def]; norm_num
  set r := Real.sqrt (mmCharDiscriminant 1 1 2 1)
  have hr_gt : 28 / 10 < r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hden1 : 0 < (1 + 2) * (r + 1 + 2 - 1 * 1) := by linarith
  rw [div_lt_div_iff₀ hden1 (by norm_num : (0 : ℝ) < (1 + 2) ^ 3)]
  linarith

/-- Counterexample for the first lower bound in Appendix eq. (32): at `(k₁, k_{-1}, k₂, e₀) =
(1, 99 / 100, 1, 1 / 10)` (`k_{-1} < k₂` and `k₁ e₀ > 2(k₂ - k_{-1})`),
`μ < k_{-1}(k_{-1} + k₂ + k₁ e₀)(k₁ e₀) / Δ^{3/2}`. -/
theorem erratum_lower_bound_eq38_counterexample :
    (99 / 100 : ℝ) < 1 ∧ 2 * (1 - 99 / 100 : ℝ) < 1 * (1 / 10) ∧
      tangencyViolation 1 (99 / 100) 1 (1 / 10) (epsRS 1 (99 / 100) 1 (1 / 10)) <
        (99 / 100) * (99 / 100 + 1 + 1 * (1 / 10)) * (1 * (1 / 10)) /
          (mmCharDiscriminant 1 (99 / 100) 1 (1 / 10) *
            Real.sqrt (mmCharDiscriminant 1 (99 / 100) 1 (1 / 10))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hrew := sqssTangencyViolation_eq_radical (k₁ := 1) (km₁ := 99 / 100) (k₂ := 1) (e₀ := 1 / 10)
    zero_lt_one (by positivity) zero_lt_one (by positivity)
  rw [hrew]
  have hD : mmCharDiscriminant 1 (99 / 100) 1 (1 / 10) = 39681 / 10000 := by
    rw [mmCharDiscriminant_def]; norm_num
  set r := Real.sqrt (mmCharDiscriminant 1 (99 / 100) 1 (1 / 10))
  have hr_gt : 198 / 100 < r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 198 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_lt : r < 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [hD]
  have hden1 : 0 < (99 / 100 + 1) * (r + 99 / 100 + 1 - 1 * (1 / 10)) := by linarith
  have hden2 : 0 < (39681 / 10000 : ℝ) * r := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

end

end Papers.arxiv_2112_04098
