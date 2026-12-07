module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Maclaurin Coefficients $A_k(\lambda)$ and Hyperbolic Hurwitz-Zeta Integrals

This module develops in Lean with standard axioms the Maclaurin coefficients $A_k(\lambda)$ of
$\frac{\pi}{\lambda}\frac{\sin \lambda x}{\sinh \pi x}$ and the complex Hurwitz zeta and
polygamma integral machinery used for the asymptotic moment coefficients of $S_\mu^\pm(a;\lambda)$.

## Main declarations

* `Papers.arxiv_2111_09623.sinSinhCoeff`: Maclaurin coefficients $A_k(\lambda)$ of
  $\frac{\pi}{\lambda}\frac{\sin \lambda x}{\sinh \pi x}$, together with `sinSinhCoeff_def`,
  `hasSum_complex_sin_div_sinh`, `hasSum_sin_div_sinh`, closed forms `sinSinhCoeff_zero` through
  `sinSinhCoeff_four`, `tendsto_sinSinhCoeff_atTop`, and counterexamples
  `sinSinhCoeff_three_ne_sub` and `not_summable_sinSinhCoeff_of_one_le_abs`.
* `Papers.arxiv_2111_09623.hurwitzZetaComplex`: Dirichlet series
  $\zeta(s,z) = \sum_{n=0}^\infty (n + z)^{-s}$, bridge `hurwitzZetaComplex_ofReal_eq_hurwitzZeta`,
  odd-integer polygamma formula `hurwitzZetaComplex_odd_eq_polygamma`, even-order polygamma
  reflection `polygamma_even_one_sub_sub`, and hyperbolic Laplace-Hurwitz integral
  `integral_rpow_mul_cexp_div_sinh_Ioi`.


## Source correspondence

* `main.tex` (Section 2.1, lines 209-240; Section 3, lines 313-329):
  - Lines 209-215: `sinSinhCoeff`, `hasSum_complex_sin_div_sinh`, `hasSum_sin_div_sinh`,
    `sinSinhCoeff_zero` through `sinSinhCoeff_four`.
  - Section 2.1, lines 226-235 (``): `polygamma_one_sub_reflection`,
    `polygamma_even_one_sub_sub`, `hurwitzZetaComplex_odd_eq_polygamma`.
  - Section 3, lines 313-323: `integral_rpow_mul_cexp_div_sinh_Ioi`,
    `integral_cexp_div_sinh_mul_pow_Ioi`.

## Formalization Notes

* Section 2.1, line 209 (`arXiv:2111.09623v2`): the Maclaurin expansion of
  $\sin(\lambda x) / \sinh(\pi x)$ is stated for $|x| < \infty$, whereas for $\lambda > 0$
  simple poles at $x = \pm i$ restrict convergence to $|x| < 1$;
  in fact $A_k(\lambda) \to \frac{2\sinh\lambda}{\lambda} > 0$ as $k \to \infty$ for $\lambda > 0$,
  so the series diverges whenever $|x| \ge 1$ (`not_summable_sinSinhCoeff_of_one_le_abs`).
* Section 2.1, line 213 (`arXiv:2111.09623v2`): the coefficient $A_3$ prints $-31\pi^6$ in place
  of $+31\pi^6$ (`sinSinhCoeff_three`, `sinSinhCoeff_three_ne_sub`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

namespace Papers.arxiv_2111_09623

/-! ### Maclaurin Coefficients $A_k(\lambda)$ -/

private def signedSinSinhCoeff (lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else
    (-1 : ℝ) ^ k * lam ^ (2 * k) / ((2 * k + 1).factorial : ℝ) -
      ∑ m ∈ Finset.attach (Finset.range k),
        signedSinSinhCoeff lam m.1 *
          (Real.pi ^ (2 * (k - m.1)) / ((2 * (k - m.1) + 1).factorial : ℝ))
termination_by k
decreasing_by exact Finset.mem_range.mp m.2

private lemma signedSinSinhCoeff_zero (lam : ℝ) : signedSinSinhCoeff lam 0 = 1 := by
  rw [signedSinSinhCoeff]; simp

private lemma signedSinSinhCoeff_succ (lam : ℝ) (k : ℕ) :
    signedSinSinhCoeff lam (k + 1) =
      (-1 : ℝ) ^ (k + 1) * lam ^ (2 * (k + 1)) / ((2 * (k + 1) + 1).factorial : ℝ) -
        ∑ m ∈ Finset.range (k + 1),
          signedSinSinhCoeff lam m *
            (Real.pi ^ (2 * (k + 1 - m)) / ((2 * (k + 1 - m) + 1).factorial : ℝ)) := by
  rw [signedSinSinhCoeff]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Finset.range (k + 1)) fun m ↦
    signedSinSinhCoeff lam m *
      (Real.pi ^ (2 * (k + 1 - m)) / ((2 * (k + 1 - m) + 1).factorial : ℝ))

private lemma signedSinSinhCoeff_cauchy (lam : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1),
        signedSinSinhCoeff lam m *
          (Real.pi ^ (2 * (k - m)) / ((2 * (k - m) + 1).factorial : ℝ)) =
      (-1 : ℝ) ^ k * lam ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
  cases k with
  | zero =>
    simp [signedSinSinhCoeff_zero]
  | succ k =>
    rw [Finset.sum_range_succ, signedSinSinhCoeff_succ]
    simp only [Nat.sub_self, mul_zero, pow_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      div_one, mul_one]
    ring

/-- The Maclaurin coefficient $A_k(\lambda)$ in the power-series expansion of
$\frac{\pi}{\lambda}\frac{\sin \lambda x}{\sinh \pi x}$ around $x = 0$. -/
def sinSinhCoeff (lam : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * signedSinSinhCoeff lam k

/-- Recursive Cauchy-quotient relation defining `sinSinhCoeff`: for every $k \in \mathbb{N}$,
$\sum_{m=0}^k (-1)^m A_m(\lambda) \frac{\pi^{2(k-m)}}{(2(k-m)+1)!}$ equals
$\frac{(-1)^k \lambda^{2k}}{(2k+1)!}$. -/
theorem sinSinhCoeff_def (lam : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ m * sinSinhCoeff lam m) *
          (Real.pi ^ (2 * (k - m)) / ((2 * (k - m) + 1).factorial : ℝ)) =
      (-1 : ℝ) ^ k * lam ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
  have h (m : ℕ) : (-1 : ℝ) ^ m * sinSinhCoeff lam m = signedSinSinhCoeff lam m := by
    rw [sinSinhCoeff, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp_rw [h]
  exact signedSinSinhCoeff_cauchy lam k

/-- Explicit value $A_0(\lambda) = 1$. -/
@[simp, grind =]
theorem sinSinhCoeff_zero (lam : ℝ) : sinSinhCoeff lam 0 = 1 := by
  simp [sinSinhCoeff, signedSinSinhCoeff_zero]

/-- Explicit polynomial formula $A_1(\lambda) = \frac{1}{6}(\lambda^2 + \pi^2)$. -/
theorem sinSinhCoeff_one (lam : ℝ) :
    sinSinhCoeff lam 1 = (lam ^ 2 + Real.pi ^ 2) / 6 := by
  rw [sinSinhCoeff, signedSinSinhCoeff_succ (lam := lam) 0]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, signedSinSinhCoeff_zero]
  norm_num [Nat.factorial]
  ring

/-- Explicit polynomial formula
$A_2(\lambda) = \frac{1}{360}(3\lambda^4 + 10\lambda^2\pi^2 + 7\pi^4)$. -/
theorem sinSinhCoeff_two (lam : ℝ) :
    sinSinhCoeff lam 2 =
      (3 * lam ^ 4 + 10 * lam ^ 2 * Real.pi ^ 2 + 7 * Real.pi ^ 4) / 360 := by
  have h1 : signedSinSinhCoeff lam 1 = -(lam ^ 2 + Real.pi ^ 2) / 6 := by
    have := sinSinhCoeff_one lam; rw [sinSinhCoeff] at this; linarith
  rw [sinSinhCoeff, signedSinSinhCoeff_succ (lam := lam) 1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, signedSinSinhCoeff_zero,
    h1]
  norm_num [Nat.factorial]
  ring

/-- Explicit polynomial formula
$A_3(\lambda) = \frac{1}{15120}(3\lambda^6 + 21\lambda^4\pi^2 + 49\lambda^2\pi^4 + 31\pi^6)$. -/
theorem sinSinhCoeff_three (lam : ℝ) :
    sinSinhCoeff lam 3 =
      (3 * lam ^ 6 + 21 * lam ^ 4 * Real.pi ^ 2 + 49 * lam ^ 2 * Real.pi ^ 4 +
        31 * Real.pi ^ 6) / 15120 := by
  have h1 : signedSinSinhCoeff lam 1 = -(lam ^ 2 + Real.pi ^ 2) / 6 := by
    have := sinSinhCoeff_one lam; rw [sinSinhCoeff] at this; linarith
  have h2 : signedSinSinhCoeff lam 2 =
      (3 * lam ^ 4 + 10 * lam ^ 2 * Real.pi ^ 2 + 7 * Real.pi ^ 4) / 360 := by
    have := sinSinhCoeff_two lam; rw [sinSinhCoeff] at this; linarith
  rw [sinSinhCoeff, signedSinSinhCoeff_succ (lam := lam) 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, signedSinSinhCoeff_zero,
    h1, h2]
  norm_num [Nat.factorial]
  ring

/-- Explicit polynomial formula
$A_4(\lambda) = \frac{1}{1814400}(5\lambda^8 + 60\lambda^6\pi^2 + 294\lambda^4\pi^4
+ 620\lambda^2\pi^6 + 381\pi^8)$. -/
theorem sinSinhCoeff_four (lam : ℝ) :
    sinSinhCoeff lam 4 =
      (5 * lam ^ 8 + 60 * lam ^ 6 * Real.pi ^ 2 + 294 * lam ^ 4 * Real.pi ^ 4 +
        620 * lam ^ 2 * Real.pi ^ 6 + 381 * Real.pi ^ 8) / 1814400 := by
  have h1 : signedSinSinhCoeff lam 1 = -(lam ^ 2 + Real.pi ^ 2) / 6 := by
    have := sinSinhCoeff_one lam; rw [sinSinhCoeff] at this; linarith
  have h2 : signedSinSinhCoeff lam 2 =
      (3 * lam ^ 4 + 10 * lam ^ 2 * Real.pi ^ 2 + 7 * Real.pi ^ 4) / 360 := by
    have := sinSinhCoeff_two lam; rw [sinSinhCoeff] at this; linarith
  have h3 : signedSinSinhCoeff lam 3 =
      -(3 * lam ^ 6 + 21 * lam ^ 4 * Real.pi ^ 2 + 49 * lam ^ 2 * Real.pi ^ 4 +
        31 * Real.pi ^ 6) / 15120 := by
    have := sinSinhCoeff_three lam; rw [sinSinhCoeff] at this; linarith
  rw [sinSinhCoeff, signedSinSinhCoeff_succ (lam := lam) 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, signedSinSinhCoeff_zero,
    h1, h2, h3]
  norm_num [Nat.factorial]
  ring

/-- Sign-discrepancy witness for $A_3(\lambda)$: for every $\lambda \in \mathbb{R}$,
$A_3(\lambda) \ne \frac{1}{15120}(3\lambda^6 + 21\lambda^4\pi^2 + 49\lambda^2\pi^4 - 31\pi^6)$. -/
theorem sinSinhCoeff_three_ne_sub (lam : ℝ) :
    sinSinhCoeff lam 3 ≠
      (3 * lam ^ 6 + 21 * lam ^ 4 * Real.pi ^ 2 + 49 * lam ^ 2 * Real.pi ^ 4 -
        31 * Real.pi ^ 6) / 15120 := by
  rw [sinSinhCoeff_three]
  intro h
  have hpi6 : 0 < Real.pi ^ 6 := pow_pos Real.pi_pos 6
  linarith

private def sinDivSeries (lam : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k ↦
    (-1 : ℂ) ^ k * (lam : ℂ) ^ (2 * k) / ((2 * k + 1).factorial : ℂ)

private def sinhDivSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k ↦
    (Real.pi : ℂ) ^ (2 * k) / ((2 * k + 1).factorial : ℂ)

private lemma summable_norm_even_factorial (c : ℝ) (r : ℝ≥0) :
    Summable fun k : ℕ ↦ (|c| ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) * (r : ℝ) ^ k := by
  let R : ℝ := |c| * Real.sqrt (r : ℝ) + 1
  have hodd : Summable fun k : ℕ ↦ R ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
    (Real.summable_pow_div_factorial R).comp_injective fun i j hij ↦ by omega
  refine hodd.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have h1 : |c| ^ (2 * k) * (r : ℝ) ^ k = (|c| * Real.sqrt (r : ℝ)) ^ (2 * k) := by
    rw [mul_pow]; congr 1
    rw [pow_mul, Real.sq_sqrt (NNReal.coe_nonneg r)]
  have hle : |c| * Real.sqrt (r : ℝ) ≤ R := by
    dsimp [R]; linarith [mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg (r : ℝ))]
  have hR1 : 1 ≤ R := by
    dsimp [R]; linarith [mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg (r : ℝ))]
  rw [div_mul_eq_mul_div, h1]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) hle (2 * k)).trans
      (pow_le_pow_right₀ hR1 (Nat.le_succ _))) (Nat.cast_nonneg _)

private lemma radius_sinDivSeries_eq_top (lam : ℝ) : (sinDivSeries lam).radius = ⊤ :=
  (sinDivSeries lam).radius_eq_top_of_summable_norm fun r ↦
    (summable_norm_even_factorial lam r).congr fun k ↦ by
      rw [sinDivSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]

private lemma radius_sinhDivSeries_eq_top : sinhDivSeries.radius = ⊤ :=
  sinhDivSeries.radius_eq_top_of_summable_norm fun r ↦
    (summable_norm_even_factorial Real.pi r).congr fun k ↦ by
      rw [sinhDivSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]

private lemma sinDivSeries_sum_mul_self (lam : ℝ) (z : ℂ) :
    (sinDivSeries lam).sum (z ^ 2) * ((lam : ℂ) * z) = Complex.sin ((lam : ℂ) * z) := by
  have hs := (((sinDivSeries lam).hasFPowerSeriesOnBall
    (by simp [radius_sinDivSeries_eq_top])).hasSum
    (by simp [radius_sinDivSeries_eq_top] : z ^ 2 ∈ _)).mul_right ((lam : ℂ) * z)
  rw [zero_add] at hs
  refine (hs.congr_fun fun k ↦ ?_).unique (Complex.hasSum_sin _)
  rw [sinDivSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul, mul_pow]
  ring

private lemma sinhDivSeries_sum_mul_self (z : ℂ) :
    sinhDivSeries.sum (z ^ 2) * ((Real.pi : ℂ) * z) = Complex.sinh ((Real.pi : ℂ) * z) := by
  have hs := ((sinhDivSeries.hasFPowerSeriesOnBall
    (by simp [radius_sinhDivSeries_eq_top])).hasSum
    (by simp [radius_sinhDivSeries_eq_top] : z ^ 2 ∈ _)).mul_right ((Real.pi : ℂ) * z)
  rw [zero_add] at hs
  refine (hs.congr_fun fun k ↦ ?_).unique (Complex.hasSum_sinh _)
  rw [sinhDivSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul, mul_pow]
  ring

private lemma sinh_pi_mul_eq_zero_iff (z : ℂ) :
    Complex.sinh ((Real.pi : ℂ) * z) = 0 ↔ ∃ m : ℤ, z = (m : ℂ) * Complex.I := by
  have hsin : Complex.sinh ((Real.pi : ℂ) * z) =
      -Complex.I * Complex.sin ((Real.pi : ℂ) * (z * Complex.I)) := by
    have h1 := Complex.sin_mul_I ((Real.pi : ℂ) * z)
    rw [mul_assoc] at h1
    calc
      Complex.sinh ((Real.pi : ℂ) * z)
        = (Complex.sinh ((Real.pi : ℂ) * z) * Complex.I) * (-Complex.I) := by
            rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
      _ = -Complex.I * Complex.sin ((Real.pi : ℂ) * (z * Complex.I)) := by rw [← h1]; ring
  rw [hsin, mul_eq_zero, neg_eq_zero, or_iff_right Complex.I_ne_zero, Complex.sin_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hzi : z * Complex.I = m :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination hm)
    refine ⟨-m, ?_⟩
    calc
      z = (z * Complex.I) * (-Complex.I) := by
        rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
      _ = (-m : ℤ) * Complex.I := by rw [hzi]; push_cast; ring
  · rintro ⟨m, rfl⟩
    refine ⟨-m, ?_⟩; push_cast
    rw [show (Real.pi : ℂ) * ((m : ℂ) * Complex.I * Complex.I) =
      (Real.pi : ℂ) * (m : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring

private lemma sinhDivSeries_sum_ne_zero {w : ℂ} (hw : ‖w‖ < 4) (hw1 : w ≠ -1) :
    sinhDivSeries.sum w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : sinhDivSeries.sum 0 = 1 := by
      change FormalMultilinearSeries.ofScalarsSum _ (0 : ℂ) = 1; simp
    rw [h0]; exact one_ne_zero
  · let z : ℂ := Complex.exp (Complex.log w / 2)
    have hsq : z ^ 2 = w := by
      dsimp [z]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw0]
    intro hsum0
    obtain ⟨m, hm⟩ := (sinh_pi_mul_eq_zero_iff z).mp
      (by rw [← sinhDivSeries_sum_mul_self z, hsq, hsum0, zero_mul])
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ Complex.exp_ne_zero _ (by simp [hm, hm0] : z = 0)
    have hzm_sq : w = -((m : ℂ) ^ 2) := by rw [← hsq, hm, mul_pow, Complex.I_sq]; ring
    have hm_ne1 : m ≠ 1 ∧ m ≠ -1 :=
      ⟨fun h ↦ hw1 (by simp [hzm_sq, h]), fun h ↦ hw1 (by simp [hzm_sq, h])⟩
    have hm_ge2 : (2 : ℝ) ≤ |(m : ℝ)| := by
      have habs : (2 : ℤ) ≤ |m| := by
        rcases lt_or_ge m 0 with hlt | hge
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_nonneg hge]; omega
      exact_mod_cast habs
    have hnorm_w : (4 : ℝ) ≤ ‖w‖ := by
      rw [hzm_sq, norm_neg, norm_pow, Complex.norm_intCast]; nlinarith
    linarith

private lemma analyticOnNhd_sinDivSeries (lam : ℝ) :
    AnalyticOnNhd ℂ (sinDivSeries lam).sum Set.univ := fun w _ ↦
  ((sinDivSeries lam).hasFPowerSeriesOnBall (by simp [radius_sinDivSeries_eq_top])).analyticOnNhd w
    (by simp [radius_sinDivSeries_eq_top])

private lemma analyticOnNhd_sinhDivSeries : AnalyticOnNhd ℂ sinhDivSeries.sum Set.univ := fun w _ ↦
  (sinhDivSeries.hasFPowerSeriesOnBall (by simp [radius_sinhDivSeries_eq_top])).analyticOnNhd w
    (by simp [radius_sinhDivSeries_eq_top])

private lemma analyticOnNhd_sinSinhQuot (lam : ℝ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (sinDivSeries lam).sum w / sinhDivSeries.sum w)
      (Metric.ball 0 1) := by
  refine ((analyticOnNhd_sinDivSeries lam).mono (Set.subset_univ _)).div
    (analyticOnNhd_sinhDivSeries.mono (Set.subset_univ _)) fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact sinhDivSeries_sum_ne_zero (by linarith) fun hw1 ↦ by
    rw [hw1, norm_neg, norm_one] at hw; linarith

private lemma hasFPowerSeriesOnBall_sinSinhQuot (lam : ℝ) :
    HasFPowerSeriesOnBall
      (fun w : ℂ ↦ (sinDivSeries lam).sum w / sinhDivSeries.sum w)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (signedSinSinhCoeff lam k : ℂ)) 0 1 := by
  have hdiff := (analyticOnNhd_sinSinhQuot lam).differentiableOn
  have hexists (r : ℝ≥0) (hr0 : 0 < r) (hr1 : (r : ℝ) < 1) :
      ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall
        (fun w : ℂ ↦ (sinDivSeries lam).sum w / sinhDivSeries.sum w) p 0 r := by
    refine ⟨_, DifferentiableOn.hasFPowerSeriesOnBall (hdiff.mono fun w hw ↦ ?_) hr0⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]; linarith
  obtain ⟨p, hp_half⟩ := hexists (1 / 2) (by norm_num) (by norm_num)
  have hp_ball1 : HasFPowerSeriesOnBall
      (fun w : ℂ ↦ (sinDivSeries lam).sum w / sinhDivSeries.sum w) p 0 1 :=
    { r_le := ENNReal.le_of_forall_pos_nnreal_lt fun r hr0 hr ↦ by
        obtain ⟨q, hq⟩ := hexists r hr0 (by exact_mod_cast hr)
        exact (hp_half.exchange_radius hq).r_le
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [Metric.mem_eball, edist_zero_right] at hy
        have hy1 : ‖y‖ < 1 := by
          have : (‖y‖₊ : ℝ≥0∞) < 1 := by simpa [eNorm_eq_nnNorm] using hy
          exact_mod_cast this
        let r : ℝ≥0 := ⟨(‖y‖ + 1) / 2, by positivity⟩
        have hr0 : 0 < r := NNReal.coe_pos.mp (by change (0 : ℝ) < (‖y‖ + 1) / 2; positivity)
        obtain ⟨q, hq⟩ := hexists r hr0 (by change (‖y‖ + 1) / 2 < 1; linarith)
        refine (hp_half.exchange_radius hq).hasSum ?_
        rw [Metric.mem_eball, edist_zero_right]
        simpa [eNorm_eq_nnNorm] using
          ENNReal.coe_lt_coe.mpr (by change ‖y‖ < (‖y‖ + 1) / 2; linarith : ‖y‖₊ < r) }
  suffices hp_eq : p = FormalMultilinearSeries.ofScalars ℂ
      (fun k ↦ (signedSinSinhCoeff lam k : ℂ)) by rwa [← hp_eq]
  have hp_scalars : p = FormalMultilinearSeries.ofScalars ℂ p.coeff := by
    ext n; simp [FormalMultilinearSeries.ofScalars, ← p.mkPiRing_coeff_eq n]
  rw [hp_scalars, FormalMultilinearSeries.ofScalars_series_eq_iff]; ext k
  have hcauchy (n : ℕ) :
      ∑ m ∈ Finset.range (n + 1),
        p.coeff m * ((Real.pi : ℂ) ^ (2 * (n - m)) / ((2 * (n - m) + 1).factorial : ℂ)) =
      (-1 : ℂ) ^ n * (lam : ℂ) ^ (2 * n) / ((2 * n + 1).factorial : ℂ) := by
    let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦
      ∑ m ∈ Finset.range (n + 1),
        p.coeff m * ((Real.pi : ℂ) ^ (2 * (n - m)) / ((2 * (n - m) + 1).factorial : ℂ))
    have hq_rad : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ q.radius := by
      refine q.le_radius_of_summable_norm (r := (1 / 2 : ℝ≥0)) ?_
      have hp_sum := p.summable_norm_mul_pow
        (lt_of_lt_of_le (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1) hp_ball1.r_le)
      have hs_sum := sinhDivSeries.summable_norm_mul_pow
        (by simp [radius_sinhDivSeries_eq_top] : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < sinhDivSeries.radius)
      refine (summable_norm_sum_mul_range_of_summable_norm
        (f := fun m : ℕ ↦ p.coeff m * ((1 / 2 : ℝ) ^ m : ℂ))
        (g := fun m : ℕ ↦ ((Real.pi : ℂ) ^ (2 * m) / ((2 * m + 1).factorial : ℂ)) *
          ((1 / 2 : ℝ) ^ m : ℂ))
        (hp_sum.congr fun m ↦ by rw [norm_mul, p.norm_apply_eq_norm_coef, norm_pow]; norm_num)
        (hs_sum.congr fun m ↦ by
          rw [norm_mul, sinhDivSeries, FormalMultilinearSeries.ofScalars_norm, norm_pow]
          norm_num)).congr fun j ↦ ?_
      dsimp only [q]; rw [FormalMultilinearSeries.ofScalars_norm]
      have hrewrite :
          (∑ m ∈ Finset.range (j + 1),
            p.coeff m * ((Real.pi : ℂ) ^ (2 * (j - m)) / ((2 * (j - m) + 1).factorial : ℂ))) *
            ((1 / 2 : ℝ) ^ j : ℂ) =
          ∑ m ∈ Finset.range (j + 1), (p.coeff m * ((1 / 2 : ℝ) ^ m : ℂ)) *
            (((Real.pi : ℂ) ^ (2 * (j - m)) / ((2 * (j - m) + 1).factorial : ℂ)) *
              ((1 / 2 : ℝ) ^ (j - m) : ℂ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hm)
        calc
          p.coeff m * ((Real.pi : ℂ) ^ (2 * (j - m)) / ((2 * (j - m) + 1).factorial : ℂ)) *
              ((1 / 2 : ℝ) ^ j : ℂ)
            = p.coeff m * ((Real.pi : ℂ) ^ (2 * (j - m)) / ((2 * (j - m) + 1).factorial : ℂ)) *
                (((1 / 2 : ℝ) ^ m : ℂ) * ((1 / 2 : ℝ) ^ (j - m) : ℂ)) := by rw [← pow_add, hmn]
          _ = _ := by ring
      rw [← hrewrite, norm_mul, show ‖((1 / 2 : ℝ) ^ j : ℂ)‖ = ((1 / 2 : ℝ≥0) : ℝ) ^ j by
        rw [norm_pow]; norm_num]
    have hq_ball : HasFPowerSeriesOnBall (sinDivSeries lam).sum q 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
      { r_le := hq_rad
        r_pos := by norm_num
        hasSum := fun {w} hw ↦ by
          rw [Metric.mem_eball, edist_zero_right] at hw
          have hw_norm : ‖w‖ < 1 / 2 := by
            have : (‖w‖₊ : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simpa [eNorm_eq_nnNorm] using hw
            exact_mod_cast this
          have hp_w := hp_ball1.hasSum
            (by rw [Metric.mem_eball, edist_zero_right]; exact hw.trans (by norm_num))
          have hs_w := (sinhDivSeries.hasFPowerSeriesOnBall
            (by simp [radius_sinhDivSeries_eq_top])).hasSum
            (by simp [radius_sinhDivSeries_eq_top] : w ∈ Metric.eball 0 sinhDivSeries.radius)
          rw [zero_add] at hp_w hs_w
          let r : ℝ≥0 := ⟨‖w‖, norm_nonneg w⟩
          have hr1 : (r : ℝ≥0∞) < 1 := by
            have : (r : ℝ) < 1 := by change ‖w‖ < 1; linarith
            exact_mod_cast this
          have hp_abs : Summable fun m : ℕ ↦ ‖p.coeff m * w ^ m‖ :=
            (p.summable_norm_mul_pow (hr1.trans_le hp_ball1.r_le)).congr fun m ↦ by
              rw [norm_mul, p.norm_apply_eq_norm_coef, norm_pow]; rfl
          have hs_abs : Summable fun m : ℕ ↦
              ‖((Real.pi : ℂ) ^ (2 * m) / ((2 * m + 1).factorial : ℂ)) * w ^ m‖ :=
            (sinhDivSeries.summable_norm_mul_pow
              (by simp [radius_sinhDivSeries_eq_top] : (r : ℝ≥0∞) < sinhDivSeries.radius)).congr
              fun m ↦ by
                rw [norm_mul, sinhDivSeries, FormalMultilinearSeries.ofScalars_norm, norm_pow]; rfl
          have hprod_sum : HasSum (fun j : ℕ ↦ q j fun _ ↦ w)
              ((∑' m : ℕ, p.coeff m * w ^ m) *
                (∑' m : ℕ, ((Real.pi : ℂ) ^ (2 * m) / ((2 * m + 1).factorial : ℂ)) * w ^ m)) := by
            refine (hasSum_sum_range_mul_of_summable_norm hp_abs hs_abs).congr_fun fun j ↦ ?_
            dsimp only [q]
            rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmn := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hm)
            exact (calc
              (p.coeff m * w ^ m) *
                  (((Real.pi : ℂ) ^ (2 * (j - m)) / ((2 * (j - m) + 1).factorial : ℂ)) *
                    w ^ (j - m))
                = p.coeff m *
                    ((Real.pi : ℂ) ^ (2 * (j - m)) / ((2 * (j - m) + 1).factorial : ℂ)) *
                    (w ^ m * w ^ (j - m)) := by ring
              _ = _ := by rw [← pow_add, hmn]).symm
          have hp_tsum : ∑' m : ℕ, p.coeff m * w ^ m =
              (sinDivSeries lam).sum w / sinhDivSeries.sum w :=
            (hp_w.congr_fun fun m ↦ by
              rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]).tsum_eq
          have hs_tsum : ∑' m : ℕ,
              ((Real.pi : ℂ) ^ (2 * m) / ((2 * m + 1).factorial : ℂ)) * w ^ m =
              sinhDivSeries.sum w :=
            (hs_w.congr_fun fun m ↦ by
              rw [sinhDivSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).tsum_eq
          have hden_ne := sinhDivSeries_sum_ne_zero (w := w) (by linarith) fun hw1 ↦ by
            rw [hw1, norm_neg, norm_one] at hw_norm; linarith
          simpa [zero_add, hp_tsum, hs_tsum, div_mul_cancel₀ _ hden_ne] using hprod_sum }
    have heq_series : q = sinDivSeries lam :=
      HasFPowerSeriesAt.eq_formalMultilinearSeries hq_ball.hasFPowerSeriesAt
        ((sinDivSeries lam).hasFPowerSeriesOnBall
          (by simp [radius_sinDivSeries_eq_top])).hasFPowerSeriesAt
    simpa [q, sinDivSeries] using
      congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff n) heq_series
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have h1 := hcauchy k
    have h2 : ((-1 : ℂ) ^ k * (lam : ℂ) ^ (2 * k) / ((2 * k + 1).factorial : ℂ)) =
        ∑ m ∈ Finset.range (k + 1), (signedSinSinhCoeff lam m : ℂ) *
          ((Real.pi : ℂ) ^ (2 * (k - m)) / ((2 * (k - m) + 1).factorial : ℂ)) := by
      exact_mod_cast (signedSinSinhCoeff_cauchy lam k).symm
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ] at h1
    simp only [Nat.sub_self, mul_zero, pow_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      div_one, mul_one] at h1
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm)]] at h1
    exact add_left_cancel h1

/-- Complex Maclaurin expansion on the punctured open unit disk: for all $\lambda \in \mathbb{R}$
and $z \in \mathbb{C}$ with $\|z\| < 1$ and $z \ne 0$,
$\sum_{k=0}^\infty \frac{\lambda}{\pi} (-1)^k A_k(\lambda) z^{2k} =
\frac{\sin(\lambda z)}{\sinh(\pi z)}$. -/
theorem hasSum_complex_sin_div_sinh (lam : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ ↦
        ((lam / Real.pi : ℝ) : ℂ) * ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * z ^ (2 * k)))
      (Complex.sin ((lam : ℂ) * z) / Complex.sinh ((Real.pi : ℂ) * z)) := by
  have hz2_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hz2_eball : z ^ 2 ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.mpr (by exact_mod_cast hz2_lt : ‖z ^ 2‖₊ < 1)
  have hs := ((hasFPowerSeriesOnBall_sinSinhQuot lam).hasSum hz2_eball).mul_left
    ((lam / Real.pi : ℝ) : ℂ)
  have hval : ((lam / Real.pi : ℝ) : ℂ) *
      ((sinDivSeries lam).sum (z ^ 2) / sinhDivSeries.sum (z ^ 2)) =
      Complex.sin ((lam : ℂ) * z) / Complex.sinh ((Real.pi : ℂ) * z) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hden_ne := sinhDivSeries_sum_ne_zero (w := z ^ 2) (by linarith) fun h1 ↦ by
      rw [h1, norm_neg, norm_one] at hz2_lt; linarith
    rw [← sinDivSeries_sum_mul_self lam z, ← sinhDivSeries_sum_mul_self z, Complex.ofReal_div]
    field_simp [hpi_ne, hz0, hden_ne]
  rw [zero_add, hval] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul]
  have hr : (-1 : ℝ) ^ k * sinSinhCoeff lam k = signedSinSinhCoeff lam k := by
    rw [sinSinhCoeff, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [show (-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) = (signedSinSinhCoeff lam k : ℂ) by
    exact_mod_cast hr]

/-- Real Maclaurin expansion on the punctured open interval $(-1, 1) \setminus \{0\}$: for all
$\lambda, x \in \mathbb{R}$ with $|x| < 1$ and $x \ne 0$,
$\sum_{k=0}^\infty \frac{\lambda}{\pi} (-1)^k A_k(\lambda) x^{2k} =
\frac{\sin(\lambda x)}{\sinh(\pi x)}$. -/
theorem hasSum_sin_div_sinh (lam : ℝ) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦ (lam / Real.pi) * ((-1 : ℝ) ^ k * sinSinhCoeff lam k * x ^ (2 * k)))
      (Real.sin (lam * x) / Real.sinh (Real.pi * x)) := by
  have hre := Complex.hasSum_re (hasSum_complex_sin_div_sinh lam
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx) (Complex.ofReal_ne_zero.mpr hx0))
  rw [show (Complex.sin ((lam : ℂ) * (x : ℂ)) / Complex.sinh ((Real.pi : ℂ) * (x : ℂ))).re =
    Real.sin (lam * x) / Real.sinh (Real.pi * x) by
    rw [show Complex.sin ((lam : ℂ) * (x : ℂ)) / Complex.sinh ((Real.pi : ℂ) * (x : ℂ)) =
      ((Real.sin (lam * x) / Real.sinh (Real.pi * x) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]] at hre
  refine hre.congr_fun fun k ↦ ?_
  rw [show ((lam / Real.pi : ℝ) : ℂ) * ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * (x : ℂ) ^ (2 * k))
    = (((lam / Real.pi) * ((-1 : ℝ) ^ k * sinSinhCoeff lam k * x ^ (2 * k)) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]

private lemma sinhDivSeries_sum_neg_one : sinhDivSeries.sum (-1 : ℂ) = 0 := by
  have h1 := sinhDivSeries_sum_mul_self Complex.I
  rw [Complex.I_sq, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi,
    Complex.ofReal_zero, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_right
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)

private lemma hasDerivAt_sinhDivSeries_neg_one :
    HasDerivAt sinhDivSeries.sum (1 / 2 : ℂ) (-1 : ℂ) := by
  have hd_s := (analyticOnNhd_sinhDivSeries (-1 : ℂ) (Set.mem_univ _)).differentiableAt
  let sqf : ℂ → ℂ := fun z ↦ z ^ 2
  have hd_at_sq : HasDerivAt sinhDivSeries.sum
      (deriv sinhDivSeries.sum (-1 : ℂ)) (sqf Complex.I) := by
    dsimp [sqf]; rw [Complex.I_sq]; exact hd_s.hasDerivAt
  have hsq : HasDerivAt sqf (2 * Complex.I) Complex.I := by
    simpa [sqf] using hasDerivAt_pow 2 Complex.I
  have hcomp := HasDerivAt.comp Complex.I hd_at_sq hsq
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) (Real.pi : ℂ) Complex.I := by
    simpa using (hasDerivAt_id' Complex.I).const_mul (Real.pi : ℂ)
  have hd_lhs : HasDerivAt
      (fun z : ℂ ↦ sinhDivSeries.sum (z ^ 2) * ((Real.pi : ℂ) * z))
      (deriv sinhDivSeries.sum (-1 : ℂ) * (2 * Complex.I) * ((Real.pi : ℂ) * Complex.I) +
        sinhDivSeries.sum (-1 : ℂ) * (Real.pi : ℂ)) Complex.I :=
    ((hcomp.mul hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp [sqf]; rw [Complex.I_sq])
  have hd_rhs : HasDerivAt (fun z : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * z))
      (-(Real.pi : ℂ)) Complex.I :=
    ((Complex.hasDerivAt_sinh ((Real.pi : ℂ) * Complex.I)).comp Complex.I hlin).congr_deriv
      (by rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg,
        Complex.ofReal_one]; ring)
  have heq_d := (hd_lhs.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (sinhDivSeries_sum_mul_self z).symm)).unique hd_rhs
  rw [sinhDivSeries_sum_neg_one, zero_mul, add_zero,
    show deriv sinhDivSeries.sum (-1 : ℂ) * (2 * Complex.I) * ((Real.pi : ℂ) * Complex.I) =
      -2 * (Real.pi : ℂ) * deriv sinhDivSeries.sum (-1 : ℂ) by
      rw [show deriv sinhDivSeries.sum (-1 : ℂ) * (2 * Complex.I) * ((Real.pi : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * deriv sinhDivSeries.sum (-1 : ℂ) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]; ring] at heq_d
  have hderiv_val : deriv sinhDivSeries.sum (-1 : ℂ) = 1 / 2 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by rw [heq_d]; ring)
  exact hderiv_val ▸ hd_s.hasDerivAt

private def desingSinSinh (lam : ℝ) (w : ℂ) : ℂ :=
  if w = -1 then ((2 * Real.sinh lam / lam : ℝ) : ℂ)
  else (1 + w) * ((sinDivSeries lam).sum w / sinhDivSeries.sum w)

private lemma continuousAt_desingSinSinh_neg_one {lam : ℝ} (hlam : lam ≠ 0) :
    ContinuousAt (desingSinSinh lam) (-1 : ℂ) := by
  have hnum_at_neg1 : (sinDivSeries lam).sum (-1 : ℂ) = ((Real.sinh lam / lam : ℝ) : ℂ) := by
    have h1 := sinDivSeries_sum_mul_self lam Complex.I
    rw [Complex.I_sq, Complex.sin_mul_I] at h1
    apply mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) Complex.I_ne_zero)
    rw [h1, Complex.ofReal_div, Complex.ofReal_sinh]
    field_simp [Complex.ofReal_ne_zero.mpr hlam]
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  simp only [desingSinSinh, ↓reduceIte]
  have hslope : Tendsto (fun w : ℂ ↦ (w + 1)⁻¹ * sinhDivSeries.sum w)
      (𝓝[≠] (-1 : ℂ)) (𝓝 (1 / 2 : ℂ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_sinhDivSeries_neg_one).congr fun w ↦ by
      rw [slope_def_field, sinhDivSeries_sum_neg_one, sub_zero, sub_neg_eq_add, div_eq_inv_mul]
  have hinv : Tendsto (fun w : ℂ ↦ ((w + 1)⁻¹ * sinhDivSeries.sum w)⁻¹)
      (𝓝[≠] (-1 : ℂ)) (𝓝 (2 : ℂ)) := by simpa using hslope.inv₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
  have hnum_cont : Tendsto (sinDivSeries lam).sum (𝓝[≠] (-1 : ℂ))
      (𝓝 (((Real.sinh lam / lam : ℝ) : ℂ))) := by
    rw [← hnum_at_neg1]
    exact (analyticOnNhd_sinDivSeries lam (-1 : ℂ) (Set.mem_univ _)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod := hnum_cont.mul hinv
  rw [show ((Real.sinh lam / lam : ℝ) : ℂ) * (2 : ℂ) = ((2 * Real.sinh lam / lam : ℝ) : ℂ) by
    push_cast; ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
    (by simp [Metric.mem_ball, dist_zero_right] : (-1 : ℂ) ∈ Metric.ball 0 4))] with w hw hw4
  rw [Set.mem_compl_singleton_iff] at hw
  have hw_add : w + 1 ≠ 0 := fun h0 ↦ hw (by linear_combination h0)
  have hden_ne := sinhDivSeries_sum_ne_zero
    (by simpa [Metric.mem_ball, dist_zero_right] using hw4) hw
  simp only [desingSinSinh, hw, ↓reduceIte]; field_simp [hw_add, hden_ne]; ring

private def threeHalvesNNReal : ℝ≥0 := ⟨3 / 2, by norm_num⟩

private lemma hasFPowerSeriesOnBall_desingSinSinh_three_halves {lam : ℝ} (hlam : lam ≠ 0) :
    HasFPowerSeriesOnBall (desingSinSinh lam)
      (cauchyPowerSeries (desingSinSinh lam) 0 threeHalvesNNReal) 0 threeHalvesNNReal := by
  have hr_val : (threeHalvesNNReal : ℝ) = 3 / 2 := rfl
  have hg_diff_off : ∀ w ∈ Metric.ball (0 : ℂ) 2 \ {(-1 : ℂ)},
      DifferentiableAt ℂ (desingSinSinh lam) w := by
    intro w ⟨hw_ball, hw_ne⟩
    rw [Set.mem_singleton_iff] at hw_ne; rw [Metric.mem_ball, dist_zero_right] at hw_ball
    refine (((differentiableAt_id.const_add 1).mul
      ((analyticOnNhd_sinDivSeries lam w (Set.mem_univ _)).differentiableAt.div
        (analyticOnNhd_sinhDivSeries w (Set.mem_univ _)).differentiableAt
        (sinhDivSeries_sum_ne_zero (by linarith) hw_ne)))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw_ne] with u hu; simp [desingSinSinh, hu]
  have hg_cont_closed :
      ContinuousOn (desingSinSinh lam) (Metric.closedBall (0 : ℂ) threeHalvesNNReal) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, hr_val] at hw
    by_cases hw_neg1 : w = -1
    · subst hw_neg1; exact (continuousAt_desingSinSinh_neg_one hlam).continuousWithinAt
    · exact (hg_diff_off w ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith,
        hw_neg1⟩).continuousAt.continuousWithinAt
  exact Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (Set.countable_singleton (-1 : ℂ)) hg_cont_closed
    (fun w ⟨hw1, hw2⟩ ↦ hg_diff_off w ⟨Metric.ball_subset_ball (by rw [hr_val]; norm_num) hw1, hw2⟩)
    (by change (0 : ℝ) < 3 / 2; norm_num)

private def desingSinSinhSeries (lam : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n ↦
    if n = 0 then 1 else ((signedSinSinhCoeff lam n + signedSinSinhCoeff lam (n - 1) : ℝ) : ℂ)

private lemma hasFPowerSeriesOnBall_desingSinSinh_half (lam : ℝ) :
    HasFPowerSeriesOnBall (desingSinSinh lam) (desingSinSinhSeries lam) 0
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hpb_rad : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (desingSinSinhSeries lam).radius := by
    refine (desingSinSinhSeries lam).le_radius_of_summable_norm (r := (1 / 2 : ℝ≥0)) ?_
    let ps := FormalMultilinearSeries.ofScalars ℂ fun k ↦ (signedSinSinhCoeff lam k : ℂ)
    have hps_sum := ps.summable_norm_mul_pow
      (lt_of_lt_of_le (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1)
        (hasFPowerSeriesOnBall_sinSinhQuot lam).r_le)
    have hshift : Summable fun n : ℕ ↦
        (if n = 0 then (1 : ℝ) else ‖ps n‖ + ‖ps (n - 1)‖ * 2) * ((1 / 2 : ℝ≥0) : ℝ) ^ n := by
      have ha : Summable fun n : ℕ ↦ ‖ps (n + 1)‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ (n + 1) :=
        (summable_nat_add_iff 1).mpr hps_sum
      have hb : Summable fun n : ℕ ↦ (‖ps n‖ * 2) * ((1 / 2 : ℝ≥0) : ℝ) ^ (n + 1) :=
        hps_sum.congr fun n ↦ by
          rw [pow_succ ((1 / 2 : ℝ≥0) : ℝ) n]; norm_num; ring
      rw [← summable_nat_add_iff 1]
      exact (ha.add hb).congr fun n ↦ by simp; ring
    refine hshift.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    rw [desingSinSinhSeries, FormalMultilinearSeries.ofScalars_norm]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ps,
        FormalMultilinearSeries.ofScalars_norm]
      have h1 := norm_add_le (signedSinSinhCoeff lam (m + 1) : ℂ) (signedSinSinhCoeff lam m : ℂ)
      have h2 : 0 ≤ ‖(signedSinSinhCoeff lam m : ℂ)‖ := norm_nonneg _
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
  refine { r_le := hpb_rad, r_pos := by norm_num, hasSum := fun {w} hw ↦ ?_ }
  rw [Metric.mem_eball, edist_zero_right] at hw
  have hw_norm : ‖w‖ < 1 / 2 := by
    have : (‖w‖₊ : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simpa [eNorm_eq_nnNorm] using hw
    exact_mod_cast this
  have hs1 := (hasFPowerSeriesOnBall_sinSinhQuot lam).hasSum
    (by rw [Metric.mem_eball, edist_zero_right]; exact hw.trans (by norm_num))
  rw [zero_add] at hs1
  have hs2_shift : HasSum (fun n : ℕ ↦
      if n = 0 then (0 : ℂ) else (signedSinSinhCoeff lam (n - 1) : ℂ) * w ^ n)
      (w * ((sinDivSeries lam).sum w / sinhDivSeries.sum w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.add_sub_cancel]
    exact (hs1.mul_left w).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_succ]; ring
  have hw_ne : w ≠ -1 := fun h1 ↦ by rw [h1, norm_neg, norm_one] at hw_norm; linarith
  rw [show desingSinSinh lam (0 + w) =
    (1 + w) * ((sinDivSeries lam).sum w / sinhDivSeries.sum w) by simp [desingSinSinh, hw_ne],
    add_mul, one_mul]
  refine (hs1.add hs2_shift).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [desingSinSinhSeries, signedSinSinhCoeff_zero]
  | succ m =>
    simp only [desingSinSinhSeries, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.ofReal_add]; ring

/-- Exact asymptotic limit of the Maclaurin coefficients $A_k(\lambda)$ due to the nearest simple
poles at $z = \pm i$: for every $\lambda \ne 0$,
$A_k(\lambda) \to \frac{2\sinh\lambda}{\lambda}$ as $k \to \infty$. -/
theorem tendsto_sinSinhCoeff_atTop {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (sinSinhCoeff lam) atTop (𝓝 (2 * Real.sinh lam / lam)) := by
  have hpb_32 := (hasFPowerSeriesOnBall_desingSinSinh_half lam).exchange_radius
    (hasFPowerSeriesOnBall_desingSinSinh_three_halves hlam)
  have hs_neg1 := hpb_32.hasSum (by
    rw [Metric.mem_eball, edist_zero_right]
    simp only [eNorm_eq_nnNorm, nnNorm_neg, nnNorm_one]
    exact ENNReal.coe_lt_coe.mpr (by change (1 : ℝ) < 3 / 2; norm_num) : (-1 : ℂ) ∈ _)
  simp only [zero_add, desingSinSinh, ↓reduceIte] at hs_neg1
  have hre := Complex.hasSum_re hs_neg1
  rw [Complex.ofReal_re] at hre
  have htel (k : ℕ) :
      ∑ n ∈ Finset.range (k + 1), (desingSinSinhSeries lam n fun _ ↦ (-1 : ℂ)).re =
        sinSinhCoeff lam k := by
    induction k with
    | zero => simp [desingSinSinhSeries, sinSinhCoeff_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [desingSinSinhSeries, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      have hterm : (((signedSinSinhCoeff lam (k + 1) + signedSinSinhCoeff lam k : ℝ) : ℂ) *
          (-1 : ℂ) ^ (k + 1)).re = sinSinhCoeff lam (k + 1) - sinSinhCoeff lam k := by
        rw [show ((signedSinSinhCoeff lam (k + 1) + signedSinSinhCoeff lam k : ℝ) : ℂ) *
          (-1 : ℂ) ^ (k + 1) = ((((signedSinSinhCoeff lam (k + 1) + signedSinSinhCoeff lam k) *
            (-1 : ℝ) ^ (k + 1)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re, sinSinhCoeff, sinSinhCoeff, pow_succ (-1 : ℝ)]
        ring
      linarith
  exact ((tendsto_add_atTop_iff_nat 1).mpr hre.tendsto_sum_nat).congr htel

/-- Divergence of the Maclaurin series of $\frac{\pi}{\lambda}\frac{\sin \lambda x}{\sinh \pi x}$
outside the open interval $(-1, 1)$: for every $\lambda > 0$ and $x \in \mathbb{R}$ with
$1 \le |x|$, the series $\sum_{k=0}^\infty (-1)^k A_k(\lambda) x^{2k}$ is not summable. -/
theorem not_summable_sinSinhCoeff_of_one_le_abs {lam x : ℝ} (hlam : 0 < lam) (hx : 1 ≤ |x|) :
    ¬ Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * sinSinhCoeff lam k * x ^ (2 * k)) := by
  intro hsum
  have hlim_pos : 0 < 2 * Real.sinh lam / lam :=
    div_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr hlam)) hlam
  have hlim_abs : Tendsto (fun k : ℕ ↦ |sinSinhCoeff lam k|) atTop
      (𝓝 (2 * Real.sinh lam / lam)) := by
    simpa [abs_of_pos hlim_pos] using (tendsto_sinSinhCoeff_atTop hlam.ne').abs
  have hle_lim := le_of_tendsto_of_tendsto hlim_abs hsum.abs.tendsto_atTop_zero
    (Eventually.of_forall fun k ↦ by
      change |sinSinhCoeff lam k| ≤ |(-1 : ℝ) ^ k * sinSinhCoeff lam k * x ^ (2 * k)|
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hx))
  linarith

/-- Explicit counterexample at $\lambda = 1$ and $x = 2$ showing that the Maclaurin series of
$\frac{\sin(\lambda x)}{\sinh(\pi x)}$ diverges outside $|x| < 1$. -/
theorem not_summable_sinSinhCoeff_one_two :
    ¬ Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * sinSinhCoeff 1 k * (2 : ℝ) ^ (2 * k)) :=
  not_summable_sinSinhCoeff_of_one_le_abs zero_lt_one (by norm_num)

/-! ### Hurwitz Zeta Dirichlet Series, Polygamma Reflection, and Laplace-Hurwitz Integrals -/

/-- Complex Hurwitz zeta Dirichlet series $\zeta(s, z) = \sum_{n=0}^\infty (n + z)^{-s}$ for
$\mathrm{Re}(s) > 1$ and $z \in \mathbb{C} \setminus \{0, -1, -2, \ldots\}$. -/
def hurwitzZetaComplex (s z : ℂ) : ℂ :=
  ∑' n : ℕ, (z + (n : ℂ)) ^ (-s)

/-- Definitional unfolding of `hurwitzZetaComplex` as $\sum_{n=0}^\infty (z + n)^{-s}$. -/
theorem hurwitzZetaComplex_def (s z : ℂ) :
    hurwitzZetaComplex s z = ∑' n : ℕ, (z + (n : ℂ)) ^ (-s) := by
  rfl

/-- Absolute convergence of the complex Hurwitz zeta Dirichlet series for $\mathrm{Re}(s) > 1$ and
$\mathrm{Re}(z) > 0$. -/
theorem summable_hurwitzZetaComplex {s z : ℂ} (hs : 1 < s.re) (hz : 0 < z.re) :
    Summable fun n : ℕ ↦ (z + (n : ℂ)) ^ (-s) := by
  have hp : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  let C : ℝ := Real.exp (Real.pi * |s.im|)
  have hmaj : Summable fun n : ℕ ↦ C * (1 / ((n : ℝ) ^ s.re)) := hp.mul_left C
  rw [← summable_nat_add_iff 1] at hmaj ⊢
  refine Summable.of_norm_bounded (E := ℂ) (g := fun n : ℕ ↦ C * (1 / (((n + 1 : ℕ) : ℝ) ^ s.re)))
    hmaj fun n ↦ ?_
  have hre_pos : 0 < (z + ((n + 1 : ℕ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm_ge : ((n + 1 : ℕ) : ℝ) ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ := by
    have h1 : (z + ((n + 1 : ℕ) : ℂ)).re ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.add_re, Complex.natCast_re] at h1
    linarith
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcpow := Complex.norm_cpow_le (z + ((n + 1 : ℕ) : ℂ)) (-s)
  simp only [Complex.neg_re, Complex.neg_im, div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg]
    at hcpow
  have hexp_le : Real.exp (Complex.arg (z + ((n + 1 : ℕ) : ℂ)) * s.im) ≤ C := by
    dsimp only [C]
    apply Real.exp_le_exp.mpr
    calc
      Complex.arg (z + ((n + 1 : ℕ) : ℂ)) * s.im
        ≤ |Complex.arg (z + ((n + 1 : ℕ) : ℂ)) * s.im| := le_abs_self _
      _ = |Complex.arg (z + ((n + 1 : ℕ) : ℂ))| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * |s.im| :=
          mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hrpow_le : ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ (-s.re) ≤ 1 / (((n + 1 : ℕ) : ℝ) ^ s.re) := by
    rw [Real.rpow_neg (norm_nonneg _), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow hn_pos.le hnorm_ge (by linarith))
  calc
    ‖(z + ((n + 1 : ℕ) : ℂ)) ^ (-s)‖
      ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ (-s.re) *
          Real.exp (Complex.arg (z + ((n + 1 : ℕ) : ℂ)) * s.im) := hcpow
    _ ≤ (1 / (((n + 1 : ℕ) : ℝ) ^ s.re)) * C :=
        mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _) (by positivity)
    _ = C * (1 / (((n + 1 : ℕ) : ℝ) ^ s.re)) := mul_comm _ _

/-- Agreement of `hurwitzZetaComplex` with Mathlib's `HurwitzZeta.hurwitzZeta` on $(0, 1]$ for
$\mathrm{Re}(s) > 1$. -/
theorem hurwitzZetaComplex_ofReal_eq_hurwitzZeta {a : ℝ} (ha : a ∈ Ioc 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZetaComplex s (a : ℂ) = HurwitzZeta.hurwitzZeta a s := by
  have hsum := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2⟩ hs
  rw [hurwitzZetaComplex_def]
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq
  rw [add_comm (a : ℂ) (n : ℂ), Complex.cpow_neg, one_div]

/-- Integer-order Hurwitz zeta identity via `Complex.polygamma`: for every integer $m \ge 1$ and
$z \in \mathbb{C}$ avoiding $\{0, -1, -2, \ldots\}$,
$\zeta(m + 1, z) = \frac{(-1)^{m + 1}}{m!} \psi^{(m)}(z)$. -/
theorem hurwitzZetaComplex_nat_add_one_eq_polygamma {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, z + (n : ℂ) ≠ 0) :
    hurwitzZetaComplex ((m : ℂ) + 1) z =
      (-1 : ℂ) ^ (m + 1) / (m.factorial : ℂ) * Complex.polygamma m z := by
  have hp := Complex.hasSum_polygamma hm hz
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hmul := hp.mul_left ((-1 : ℂ) ^ (m + 1) / (m.factorial : ℂ))
  rw [hurwitzZetaComplex_def]
  refine (hmul.congr_fun fun n ↦ ?_).tsum_eq
  have hpow : (z + (n : ℂ)) ^ (-((m : ℂ) + 1)) = ((z + (n : ℂ)) ^ (m + 1))⁻¹ := by
    rw [show -((m : ℂ) + 1) = -(((m + 1 : ℕ) : ℂ)) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  rw [hpow]
  have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact (calc
    (-1 : ℂ) ^ (m + 1) / (m.factorial : ℂ) *
        ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / (z + (n : ℂ)) ^ (m + 1))
      = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) *
          ((m.factorial : ℂ) / (m.factorial : ℂ)) / (z + (n : ℂ)) ^ (m + 1) := by ring
    _ = ((z + (n : ℂ)) ^ (m + 1))⁻¹ := by rw [hsign, div_self hfac_ne, one_mul, one_div]).symm

/-- Odd-integer Hurwitz zeta identity via `Complex.polygamma`: for $k \ge 1$ and $z \in \mathbb{C}$
avoiding $\{0, -1, -2, \ldots\}$,
$\zeta(2k + 1, z) = -\frac{\psi^{(2k)}(z)}{(2k)!}$. -/
theorem hurwitzZetaComplex_odd_eq_polygamma {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ∀ n : ℕ, z + (n : ℂ) ≠ 0) :
    hurwitzZetaComplex (2 * (k : ℂ) + 1) z =
      -Complex.polygamma (2 * k) z / ((2 * k).factorial : ℂ) := by
  have hm : 1 ≤ 2 * k := by omega
  have h := hurwitzZetaComplex_nat_add_one_eq_polygamma hm hz
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h, pow_succ (-1 : ℂ), Even.neg_one_pow ⟨k, by ring⟩]
  ring

private lemma isOpen_compl_intCast : IsOpen {w : ℂ | ∀ n : ℤ, w ≠ (n : ℂ)} := by
  have heq : {w : ℂ | ∀ n : ℤ, w ≠ (n : ℂ)} =
      (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) ⁻¹' {0}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      Complex.sin_eq_zero_iff, not_exists]
    refine ⟨fun hw n hn ↦ hw n (mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination hn)),
      fun hw n hwn ↦ hw n (by rw [hwn]; ring)⟩
  rw [heq]
  exact isOpen_compl_singleton.preimage (by fun_prop)

/-- Polygamma reflection formula of arbitrary order $m \in \mathbb{N}$: for every
$z \in \mathbb{C} \setminus \mathbb{Z}$,
$(-1)^m \psi^{(m)}(1 - z) - \psi^{(m)}(z) =
\pi \frac{\mathrm{d}^m}{\mathrm{d}z^m} \cot(\pi z)$. -/
theorem polygamma_one_sub_reflection (m : ℕ) {z : ℂ} (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    (-1 : ℂ) ^ m * Complex.polygamma m (1 - z) - Complex.polygamma m z =
      (Real.pi : ℂ) * iteratedDeriv m (fun w : ℂ ↦ Complex.cot ((Real.pi : ℂ) * w)) z := by
  have hz_nonneg : ∀ k : ℕ, z + (k : ℂ) ≠ 0 := fun k hk ↦
    hz (-k) (by push_cast; linear_combination hk)
  have h1z_nonneg : ∀ k : ℕ, (1 - z) + (k : ℂ) ≠ 0 := fun k hk ↦
    hz (1 + k) (by push_cast; linear_combination -hk)
  have heq_nhd :
      (fun w : ℂ ↦ Complex.digamma (1 - w) - Complex.digamma w) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)) := by
    filter_upwards [isOpen_compl_intCast.mem_nhds hz] with w hw
    rw [Complex.digamma_one_sub hw]
    ring
  have hd_eq := heq_nhd.iteratedDeriv_eq m
  rw [iteratedDeriv_const_mul_field] at hd_eq
  have hd_digamma_z : ContDiffAt ℂ m Complex.digamma z := by
    simpa [funext Complex.polygamma_zero] using
      (Complex.analyticAt_polygamma 0 hz_nonneg).contDiffAt (n := m)
  have hd_digamma_1z : ContDiffAt ℂ m (fun w : ℂ ↦ Complex.digamma (1 - w)) z := by
    have hc : ContDiffAt ℂ m Complex.digamma (1 - z) := by
      simpa [funext Complex.polygamma_zero] using
        (Complex.analyticAt_polygamma 0 h1z_nonneg).contDiffAt (n := m)
    exact hc.comp z (contDiffAt_const.sub contDiffAt_id)
  rw [iteratedDeriv_fun_sub hd_digamma_1z hd_digamma_z] at hd_eq
  have hcomp_1z :
      iteratedDeriv m (fun w : ℂ ↦ Complex.digamma (1 - w)) z =
        (-1 : ℂ) ^ m * Complex.polygamma m (1 - z) := by
    have hc := congrFun (iteratedDeriv_comp_const_sub m Complex.digamma (1 : ℂ)) z
    simpa [smul_eq_mul, Complex.polygamma_def] using hc
  rw [hcomp_1z, ← Complex.polygamma_def] at hd_eq
  exact hd_eq

/-- Even-order polygamma reflection formula (`[DLMF (5.15.6)]`): for every $k \in \mathbb{N}$ and
$z \in \mathbb{C} \setminus \mathbb{Z}$,
$\psi^{(2k)}(1 - z) - \psi^{(2k)}(z) =
\pi \frac{\mathrm{d}^{2k}}{\mathrm{d}z^{2k}} \cot(\pi z)$. -/
theorem polygamma_even_one_sub_sub (k : ℕ) {z : ℂ} (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    Complex.polygamma (2 * k) (1 - z) - Complex.polygamma (2 * k) z =
      (Real.pi : ℂ) * iteratedDeriv (2 * k) (fun w : ℂ ↦ Complex.cot ((Real.pi : ℂ) * w)) z := by
  have hev : Even (2 * k) := ⟨k, by ring⟩
  simpa [hev.neg_one_pow] using polygamma_one_sub_reflection (2 * k) hz

/-- Complex hyperbolic Laplace-Hurwitz integral (`[GR (3.552.1)]`): for real $\alpha > 1$ and
complex $\beta$ with $\mathrm{Re}(\beta) > -1$,
$\int_0^\infty \frac{x^{\alpha - 1} e^{-\beta x}}{\sinh x}\,\mathrm{d}x =
2^{1 - \alpha} \Gamma(\alpha) \zeta\bigl(\alpha, \frac{1 + \beta}{2}\bigr)$
(note: `main.tex` line 318 misprints $\zeta(2k + 1, \cdot)$ instead of $\zeta(\alpha, \cdot)$). -/
theorem integral_rpow_mul_cexp_div_sinh_Ioi {α : ℝ} (hα : 1 < α) {β : ℂ} (hβ : -1 < β.re) :
    ∫ x in Ioi (0 : ℝ),
        ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β * (x : ℂ)) / Complex.sinh (x : ℂ) =
      (2 : ℂ) ^ (1 - (α : ℂ)) * Complex.Gamma (α : ℂ) *
        hurwitzZetaComplex (α : ℂ) ((1 + β) / 2) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℂ := fun n x ↦
    2 * ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-((β + 1 + 2 * (n : ℂ)) * (x : ℂ)))
  have hα0 : 0 < α := by linarith
  have hβ_re (n : ℕ) : 0 < (β + 1 + 2 * (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm_F (n : ℕ) {x : ℝ} (hx : 0 < x) :
      ‖F n x‖ = 2 * x ^ (α - 1) * Real.exp (-((β.re + 1 + 2 * (n : ℝ)) * x)) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Complex.norm_exp]
    congr 2
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.add_re, Complex.one_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im]
  have hF_int (n : ℕ) : Integrable (F n) μ := by
    have hr : 0 < β.re + 1 + 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hreal_int : IntegrableOn
        (fun x : ℝ ↦ 2 * (x ^ (α - 1) * Real.exp (-((β.re + 1 + 2 * (n : ℝ)) * x)))) (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent hα0
      have hcomp : IntegrableOn
          (fun x : ℝ ↦ Real.exp (-((β.re + 1 + 2 * (n : ℝ)) * x)) *
            ((β.re + 1 + 2 * (n : ℝ)) * x) ^ (α - 1)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff
          (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (α - 1)) (c := 0) hr).mpr (by simpa using hg)
      exact IntegrableOn.congr_fun
        (hcomp.const_mul (2 * (β.re + 1 + 2 * (n : ℝ)) ^ (-(α - 1))))
        (fun x hx ↦ by
          rw [Real.mul_rpow hr.le (mem_Ioi.mp hx).le]
          have hp : (β.re + 1 + 2 * (n : ℝ)) ^ (-(α - 1)) *
              (β.re + 1 + 2 * (n : ℝ)) ^ (α - 1) = 1 := by
            rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
          linear_combination 2 * x ^ (α - 1) * Real.exp (-((β.re + 1 + 2 * (n : ℝ)) * x)) * hp)
        measurableSet_Ioi
    refine hreal_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hnorm_F n hx, mul_assoc]
  have hnorm_integral (n : ℕ) :
      ∫ x, ‖F n x‖ ∂μ = 2 * Real.Gamma α / (β.re + 1 + 2 * (n : ℝ)) ^ α := by
    have hr : 0 < β.re + 1 + 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : ∫ x, ‖F n x‖ ∂μ =
        2 * ∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-((β.re + 1 + 2 * (n : ℝ)) * x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [hnorm_F n hx, mul_assoc]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 hr, one_div, Real.inv_rpow hr.le]
    ring
  have hsum_norm : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ := by
    simp_rw [hnorm_integral]
    have hp : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ α) :=
      Real.summable_one_div_nat_rpow.mpr hα
    let C : ℝ := 2 * Real.Gamma α / (2 ^ α)
    have hmaj : Summable fun n : ℕ ↦ C * (1 / ((n : ℝ) ^ α)) := hp.mul_left C
    rw [← summable_nat_add_iff 1] at hmaj ⊢
    refine hmaj.of_nonneg_of_le (fun n ↦ by
      have : 0 < β.re + 1 + 2 * ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity) fun n ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbase : 2 * ((n + 1 : ℕ) : ℝ) ≤ β.re + 1 + 2 * ((n + 1 : ℕ) : ℝ) := by linarith
    have hrpow : (2 * ((n + 1 : ℕ) : ℝ)) ^ α ≤ (β.re + 1 + 2 * ((n + 1 : ℕ) : ℝ)) ^ α :=
      Real.rpow_le_rpow (by positivity) hbase hα0.le
    rw [Real.mul_rpow two_pos.le hn_pos.le] at hrpow
    have hG_pos : 0 ≤ 2 * Real.Gamma α := mul_nonneg zero_le_two (Real.Gamma_pos_of_pos hα0).le
    calc
      2 * Real.Gamma α / (β.re + 1 + 2 * ((n + 1 : ℕ) : ℝ)) ^ α
        ≤ 2 * Real.Gamma α / (2 ^ α * ((n + 1 : ℕ) : ℝ) ^ α) :=
          div_le_div_of_nonneg_left hG_pos (by positivity) hrpow
      _ = C * (1 / (((n + 1 : ℕ) : ℝ) ^ α)) := by dsimp [C]; ring
  have hdom := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hpoint : ∀ᵐ x ∂μ,
      ∑' n : ℕ, F n x =
        ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β * (x : ℂ)) / Complex.sinh (x : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hnorm_lt : ‖Complex.exp (-2 * (x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re,
        Complex.neg_im, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
        Real.exp_lt_one_iff]
      linarith
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left
      (2 * ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-((β + 1) * (x : ℂ))))
    have hF_sum : HasSum (fun n : ℕ ↦ F n x)
        (2 * ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-((β + 1) * (x : ℂ))) *
          (1 - Complex.exp (-2 * (x : ℂ)))⁻¹) := by
      refine hgeom.congr_fun fun n ↦ ?_
      dsimp only [F]
      rw [← Complex.exp_nat_mul, mul_assoc (2 * ((x ^ (α - 1) : ℝ) : ℂ)), ← Complex.exp_add,
        ← mul_assoc]
      congr 2; ring
    rw [hF_sum.tsum_eq]
    have h1_ne : 1 - Complex.exp (-2 * (x : ℂ)) ≠ 0 := by
      intro h0
      have : ‖Complex.exp (-2 * (x : ℂ))‖ = 1 := by
        rw [show Complex.exp (-2 * (x : ℂ)) = 1 by linear_combination -h0, norm_one]
      linarith
    have hexp_split : Complex.exp (-((β + 1) * (x : ℂ))) =
        Complex.exp (-β * (x : ℂ)) * (Complex.exp (x : ℂ))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    rw [hexp_split]
    have hsh_eq : Complex.sinh (x : ℂ) =
        (Complex.exp (x : ℂ) - (Complex.exp (x : ℂ))⁻¹) / 2 := by
      rw [Complex.sinh, Complex.exp_neg]
    have hsh_ne : Complex.exp (x : ℂ) - (Complex.exp (x : ℂ))⁻¹ ≠ 0 := by
      have hsinh_ne : Complex.sinh (x : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sinh]
        exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hx).ne'
      intro h0; apply hsinh_ne; rw [hsh_eq, h0, zero_div]
    have hexp2 : Complex.exp (-2 * (x : ℂ)) = (Complex.exp (x : ℂ))⁻¹ ^ 2 := by
      rw [sq, show -2 * (x : ℂ) = -(x : ℂ) + -(x : ℂ) by ring, Complex.exp_add, Complex.exp_neg]
    have hexp_ne : Complex.exp (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
    rw [hsh_eq, hexp2]
    field_simp [hexp_ne, h1_ne, hsh_ne]
  rw [← integral_congr_ae hpoint]
  have hterm (n : ℕ) : ∫ x, F n x ∂μ =
      (2 : ℂ) ^ (1 - (α : ℂ)) * Complex.Gamma (α : ℂ) *
        (((1 + β) / 2 + (n : ℂ)) ^ (-(α : ℂ))) := by
    have heval := Complex.integral_cexp_neg_mul_rpow_Ioi hα0 (hβ_re n)
    have hcongr : ∫ x, F n x ∂μ =
        2 * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(β + 1 + 2 * (n : ℂ)) * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]; ring_nf
    rw [hcongr, heval]
    have hw_eq : β + 1 + 2 * (n : ℂ) = (2 : ℂ) * ((1 + β) / 2 + (n : ℂ)) := by ring
    have hw_half_re : 0 < ((1 + β) / 2 + (n : ℂ)).re := by
      have := hβ_re n; rw [hw_eq] at this
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at this
      linarith
    have hw_half_ne : (1 + β) / 2 + (n : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hw_half_re; exact lt_irrefl 0 hw_half_re
    have hcpow_mul : ((2 : ℂ) * ((1 + β) / 2 + (n : ℂ))) ^ (α : ℂ) =
        (2 : ℂ) ^ (α : ℂ) * ((1 + β) / 2 + (n : ℂ)) ^ (α : ℂ) := by
      have h2_ne : (((2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr two_ne_zero
      have hprod_eq : (2 : ℂ) * ((1 + β) / 2 + (n : ℂ)) =
          ((2 : ℝ) : ℂ) * ((1 + β) / 2 + (n : ℂ)) := by norm_num
      rw [hprod_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero h2_ne hw_half_ne),
        Complex.log_ofReal_mul two_pos hw_half_ne, Complex.ofReal_log two_pos.le,
        add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero h2_ne,
        ← Complex.cpow_def_of_ne_zero hw_half_ne]
      norm_num
    have h2_pow : (2 : ℂ) * ((2 : ℂ) ^ (α : ℂ))⁻¹ = (2 : ℂ) ^ (1 - (α : ℂ)) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg]
    rw [hw_eq, hcpow_mul, div_eq_mul_inv, mul_inv]
    have hcpow_neg_inv : (((1 + β) / 2 + (n : ℂ)) ^ (α : ℂ))⁻¹ =
        ((1 + β) / 2 + (n : ℂ)) ^ (-(α : ℂ)) := (Complex.cpow_neg _ _).symm
    rw [hcpow_neg_inv]
    calc
      2 * (Complex.Gamma (α : ℂ) * (((2 : ℂ) ^ (α : ℂ))⁻¹ *
          ((1 + β) / 2 + (n : ℂ)) ^ (-(α : ℂ))))
        = (2 * ((2 : ℂ) ^ (α : ℂ))⁻¹) * Complex.Gamma (α : ℂ) *
            ((1 + β) / 2 + (n : ℂ)) ^ (-(α : ℂ)) := by ring
      _ = (2 : ℂ) ^ (1 - (α : ℂ)) * Complex.Gamma (α : ℂ) *
            ((1 + β) / 2 + (n : ℂ)) ^ (-(α : ℂ)) := by rw [h2_pow]
  have hhz_sum : Summable fun n : ℕ ↦ ((1 + β) / 2 + (n : ℂ)) ^ (-(α : ℂ)) := by
    refine summable_hurwitzZetaComplex (by simpa using hα) ?_
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  have hrhs_sum := hhz_sum.hasSum.mul_left ((2 : ℂ) ^ (1 - (α : ℂ)) * Complex.Gamma (α : ℂ))
  rw [← hurwitzZetaComplex_def] at hrhs_sum
  exact (hdom.congr_fun fun n ↦ (hterm n).symm).unique hrhs_sum

/-- Even-moment specialization of the hyperbolic Laplace-Hurwitz integral (`[GR (3.552.1)]`):
for integer $k \ge 1$ and $\lambda, \sigma \in \mathbb{R}$,
$\frac{1}{2i} \int_0^\infty \frac{e^{-w(1 + i\sigma\lambda/\pi)}}{\sinh w} w^{2k}\,\mathrm{d}w =
\frac{-i(2k)!}{2^{2k+1}} \zeta\bigl(2k + 1, 1 + \frac{i\sigma\lambda}{2\pi}\bigr)$. -/
theorem integral_cexp_div_sinh_mul_pow_Ioi {k : ℕ} (hk : 1 ≤ k) (lam sgn : ℝ) :
    (1 / (2 * Complex.I)) *
        ∫ w in Ioi (0 : ℝ),
          Complex.exp (-(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
            Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k) =
      (-Complex.I * ((2 * k).factorial : ℂ) / (2 : ℂ) ^ (2 * k + 1)) *
        hurwitzZetaComplex (2 * (k : ℂ) + 1)
          (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) := by
  let α : ℝ := (2 * k : ℕ) + 1
  let β : ℂ := 1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)
  have hα : 1 < α := by
    dsimp [α]; exact_mod_cast Nat.succ_lt_succ (by omega : 0 < 2 * k)
  have hβ : -1 < β.re := by
    have him : ((sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)).re = 0 := by
      have h1 : (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ) =
          (((sgn * lam / Real.pi : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    change -1 < (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)).re
    rw [Complex.add_re, Complex.one_re, him]
    norm_num
  have hmain := integral_rpow_mul_cexp_div_sinh_Ioi hα hβ
  have hint_eq :
      ∫ w in Ioi (0 : ℝ),
          Complex.exp (-(w : ℂ) * β) / Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k) =
        ∫ x in Ioi (0 : ℝ),
          ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β * (x : ℂ)) / Complex.sinh (x : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    have hrpow : (w ^ (α - 1) : ℝ) = w ^ (2 * k) := by
      dsimp [α]; rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [hrpow, Complex.ofReal_pow]
    have hexp : -(w : ℂ) * β = -β * (w : ℂ) := by ring
    rw [hexp]; ring
  rw [hint_eq, hmain]
  have hα_cast : (α : ℂ) = 2 * (k : ℂ) + 1 := by dsimp [α]; push_cast; ring
  have hGamma : Complex.Gamma (α : ℂ) = ((2 * k).factorial : ℂ) := by
    rw [Complex.Gamma_ofReal, show α = ((2 * k : ℕ) : ℝ) + 1 by rfl,
      Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
  have h2pow : (2 : ℂ) ^ (1 - (α : ℂ)) = ((2 : ℂ) ^ (2 * k))⁻¹ := by
    rw [hα_cast, show 1 - (2 * (k : ℂ) + 1) = -(((2 * k : ℕ) : ℂ)) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  have harg : (1 + β) / 2 = 1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) := by
    dsimp [β]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [hGamma, h2pow, harg, hα_cast, pow_succ (2 : ℂ)]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2k : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hI, h2k]
  rw [Complex.I_sq]
  ring


end Papers.arxiv_2111_09623

end
