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

public import PaperLib.Analysis.Asymptotics.SectorCauchy
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Definitions and Exact Identities for the Mathieu-Exponential Series

This module defines the Mathieu-exponential functional series $S_\mu^\pm(a; \lambda)$, the
associated generalized hypergeometric combinations ${}_{m+1}F_m$ for positive integer $\mu$, and
the branch-point integrals $H_\mu^\pm(a; \lambda)$ on the right half-plane sector
$|\arg a| < \pi / 2$, establishing convergence, holomorphy, the parameter-shift differentiation
recurrence with respect to $a$, the closed-form evaluations at $\mu = 0, 1, 2, 3, 4, 5$, and
integrability of the branch-point integrals in Lean with standard axioms.

## Main declarations

- **Sector and slit-plane geometry**:
  `sq_mem_slitPlane_of_mem_openSector`, `ofReal_sq_add_sq_mem_slitPlane`,
  `ofReal_sq_add_sq_ne_zero`, `natCast_sq_add_sq_mem_slitPlane`, `natCast_sq_add_sq_ne_zero`,
  `natCast_add_I_mul_ne_zero`, `natCast_sub_I_mul_ne_zero`.
- **Mathieu-exponential series**:
  `mathieuExpTermPlus`, `mathieuExpTermMinus`, `mathieuExpSeriesPlus`, `mathieuExpSeriesMinus`,
  `summable_mathieuExpTermPlus`, `summable_mathieuExpTermMinus`,
  `hasSum_mathieuExpSeriesPlus`, `hasSum_mathieuExpSeriesMinus`,
  `mathieuExpSeriesPlus_ofReal`, `mathieuExpSeriesMinus_ofReal`.
- **Holomorphy and parameter-shift recurrence**:
  `differentiableOn_mathieuExpSeriesPlus`, `differentiableOn_mathieuExpSeriesMinus`,
  `hasDerivAt_mathieuExpSeriesPlus`, `hasDerivAt_mathieuExpSeriesMinus`,
  `mathieuExpSeriesPlus_add_one_eq_neg_deriv`, `mathieuExpSeriesMinus_add_one_eq_neg_deriv`.
- **Closed-form evaluations at $\mu = 0$ and $\mu = 1, 2, 3, 4, 5$**:
  `mathieuExpSeriesPlus_zero`, `mathieuExpSeriesMinus_zero`,
  `mathieuHypergeomUpper`, `mathieuHypergeomLower`, `mathieuHypergeomF`, `mathieuHypergeomSym`,
  `generalizedCoeff_mathieuHypergeom`, `hasSum_mathieuHypergeomF`, `hasSum_mathieuHypergeomSym`,
  `mathieuExpSeriesPlus_one`, `mathieuExpSeriesMinus_one`,
  `mathieuExpSeriesPlus_two`, `mathieuExpSeriesMinus_two`,
  `mathieuExpSeriesPlus_three`, `mathieuExpSeriesMinus_three`,
  `mathieuExpSeriesPlus_four`, `mathieuExpSeriesMinus_four`,
  `mathieuExpSeriesPlus_five`, `mathieuExpSeriesMinus_five`.
- **Branch-point integrals**:
  `branchIntegralMinus`, `branchIntegralPlus`,
  `branchIntegralMinus_zero_right`, `branchIntegralPlus_zero_right`,
  `branchIntegralMinus_ofReal`, `branchIntegralPlus_ofReal`,
  `sinh_pi_mul_ofReal_ne_zero`, `tendsto_sin_div_sinh_nhdsWithin_Ioi`,
  `integrableOn_branchIntegralMinus_integrand`, `integrableOn_branchIntegralPlus_integrand`.

## Source correspondence

- `main.tex` (`arXiv:2111.09623v2`):
  - `` (Section 1): `mathieuExpTermPlus`, `mathieuExpTermMinus`,
    `mathieuExpSeriesPlus`, `mathieuExpSeriesMinus`, `summable_mathieuExpTermPlus`,
    `summable_mathieuExpTermMinus`, `hasSum_mathieuExpSeriesPlus`,
    `hasSum_mathieuExpSeriesMinus`.
  - `` (Section 1): `mathieuExpSeriesPlus_zero`, `mathieuExpSeriesMinus_zero`.
  - `` (Section 1): `mathieuHypergeomUpper`, `mathieuHypergeomLower`,
    `mathieuHypergeomF`, `mathieuHypergeomSym`, `mathieuExpSeriesPlus_one`,
    `mathieuExpSeriesMinus_one`, `mathieuExpSeriesPlus_two`, `mathieuExpSeriesMinus_two`,
    `mathieuExpSeriesPlus_three`, `mathieuExpSeriesMinus_three`,
    `mathieuExpSeriesPlus_four`, `mathieuExpSeriesMinus_four`,
    `mathieuExpSeriesPlus_five`, `mathieuExpSeriesMinus_five`.
  - `` and Section 3: `branchIntegralMinus`, `branchIntegralPlus`,
    `sinh_pi_mul_ofReal_ne_zero`, `tendsto_sin_div_sinh_nhdsWithin_Ioi`,
    `integrableOn_branchIntegralMinus_integrand`, `integrableOn_branchIntegralPlus_integrand`.
  - Section 4 (concluding remarks, differentiation recurrence):
    `differentiableOn_mathieuExpSeriesPlus`, `differentiableOn_mathieuExpSeriesMinus`,
    `mathieuExpSeriesPlus_add_one_eq_neg_deriv`, `mathieuExpSeriesMinus_add_one_eq_neg_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2111_09623

/-! ### 1. Sector and Slit-Plane Geometry Helpers -/

/-- For $a$ in the open right half-plane sector $|\arg a| < \pi / 2$, $a^2$ lies in the complex
slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem sq_mem_slitPlane_of_mem_openSector {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) : a ^ 2 ∈ Complex.slitPlane := by
  have hmul : a * a ∈ Complex.openSector (Real.pi / 2 + Real.pi / 2) :=
    Complex.mul_mem_openSector_add ha ha (by linarith [Real.pi_pos])
  rw [add_halves, ← sq] at hmul
  exact Complex.openSector_subset_slitPlane le_rfl hmul

private lemma ofReal_add_mem_slitPlane {c : ℝ} (hc : 0 ≤ c) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : (c : ℂ) + w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  rcases hw with hre | him
  · left; simp only [Complex.add_re, Complex.ofReal_re]; linarith
  · right; simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using him

/-- For $a \in \Sigma_{\pi / 2}$ and any real $x$, $x^2 + a^2$ lies in `Complex.slitPlane`. -/
theorem ofReal_sq_add_sq_mem_slitPlane {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (x : ℝ) :
    (x : ℂ) ^ 2 + a ^ 2 ∈ Complex.slitPlane := by
  have hcast : (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [hcast]
  exact ofReal_add_mem_slitPlane (sq_nonneg x) (sq_mem_slitPlane_of_mem_openSector ha)

/-- For $a \in \Sigma_{\pi / 2}$ and any real $x$, $x^2 + a^2 \neq 0$. -/
theorem ofReal_sq_add_sq_ne_zero {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (x : ℝ) :
    (x : ℂ) ^ 2 + a ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (ofReal_sq_add_sq_mem_slitPlane ha x)

/-- For $a \in \Sigma_{\pi / 2}$ and any natural number $n$, $n^2 + a^2 \in \mathrm{slitPlane}$. -/
theorem natCast_sq_add_sq_mem_slitPlane {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (n : ℕ) :
    (n : ℂ) ^ 2 + a ^ 2 ∈ Complex.slitPlane := by
  simpa using ofReal_sq_add_sq_mem_slitPlane ha (n : ℝ)

/-- For $a \in \Sigma_{\pi / 2}$ and any natural number $n$, $n^2 + a^2 \neq 0$. -/
theorem natCast_sq_add_sq_ne_zero {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (n : ℕ) :
    (n : ℂ) ^ 2 + a ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (natCast_sq_add_sq_mem_slitPlane ha n)

/-- For $a \in \Sigma_{\pi / 2}$ and any $n \in \mathbb{N}$, $n + i a \neq 0$. -/
theorem natCast_add_I_mul_ne_zero {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (n : ℕ) :
    (n : ℂ) + Complex.I * a ≠ 0 := by
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  intro h0
  have him := congr_arg Complex.im h0
  simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, Complex.zero_im] at him
  linarith

/-- For $a \in \Sigma_{\pi / 2}$ and any $n \in \mathbb{N}$, $n - i a \neq 0$. -/
theorem natCast_sub_I_mul_ne_zero {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (n : ℕ) :
    (n : ℂ) - Complex.I * a ≠ 0 := by
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  intro h0
  have him := congr_arg Complex.im h0
  simp only [Complex.sub_im, Complex.natCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at him
  linarith

/-! ### 2. Mathieu-Exponential Series $S_\mu^\pm(a; \lambda)$ -/

/-- The $n$-th summand $e^{-\lambda n} / (n^2 + a^2)^\mu$ of the non-alternating
Mathieu-exponential series $S_\mu^+(a; \lambda)$. -/
noncomputable def mathieuExpTermPlus (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)

theorem mathieuExpTermPlus_def (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    mathieuExpTermPlus μ a lam n =
      Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) := rfl

/-- The $n$-th summand $(-1)^n e^{-\lambda n} / (n^2 + a^2)^\mu$ of the alternating
Mathieu-exponential series $S_\mu^-(a; \lambda)$. -/
noncomputable def mathieuExpTermMinus (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)

theorem mathieuExpTermMinus_def (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    mathieuExpTermMinus μ a lam n =
      (-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) := rfl

/-- The non-alternating Mathieu-exponential series
$S_\mu^+(a; \lambda) = \sum_{n=0}^\infty e^{-\lambda n} / (n^2 + a^2)^\mu$. -/
noncomputable def mathieuExpSeriesPlus (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  ∑' n : ℕ, mathieuExpTermPlus μ a lam n

theorem mathieuExpSeriesPlus_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    mathieuExpSeriesPlus μ a lam = ∑' n : ℕ, mathieuExpTermPlus μ a lam n := rfl

/-- The alternating Mathieu-exponential series
$S_\mu^-(a; \lambda) = \sum_{n=0}^\infty (-1)^n e^{-\lambda n} / (n^2 + a^2)^\mu$. -/
noncomputable def mathieuExpSeriesMinus (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  ∑' n : ℕ, mathieuExpTermMinus μ a lam n

theorem mathieuExpSeriesMinus_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    mathieuExpSeriesMinus μ a lam = ∑' n : ℕ, mathieuExpTermMinus μ a lam n := rfl

/-- Relation `mathieuExpTermMinus μ a lam n = (-1)^n * mathieuExpTermPlus μ a lam n`. -/
theorem mathieuExpTermMinus_eq_neg_one_pow_mul (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    mathieuExpTermMinus μ a lam n = (-1 : ℂ) ^ n * mathieuExpTermPlus μ a lam n := by
  rw [mathieuExpTermMinus_def, mathieuExpTermPlus_def, mul_div_assoc]

@[simp, grind =]
theorem mathieuExpTermPlus_zero_right (μ : ℝ) (a : ℂ) (lam : ℝ) :
    mathieuExpTermPlus μ a lam 0 = 1 / (a ^ 2) ^ (μ : ℂ) := by
  simp [mathieuExpTermPlus_def]

@[simp, grind =]
theorem mathieuExpTermMinus_zero_right (μ : ℝ) (a : ℂ) (lam : ℝ) :
    mathieuExpTermMinus μ a lam 0 = 1 / (a ^ 2) ^ (μ : ℂ) := by
  simp [mathieuExpTermMinus_def]

/-- Exact norm identity for `mathieuExpTermPlus`. -/
theorem norm_mathieuExpTermPlus (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    ‖mathieuExpTermPlus μ a lam n‖ =
      Real.exp (-lam * (n : ℝ)) / ‖(n : ℂ) ^ 2 + a ^ 2‖ ^ μ := by
  rw [mathieuExpTermPlus_def, norm_div, Complex.norm_exp, Complex.norm_cpow_real]
  congr 2; simp

@[simp, grind =]
theorem norm_mathieuExpTermMinus (μ : ℝ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    ‖mathieuExpTermMinus μ a lam n‖ = ‖mathieuExpTermPlus μ a lam n‖ := by
  rw [mathieuExpTermMinus_eq_neg_one_pow_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]

private lemma re_mul_norm_le_norm_sq_add_sq (z : ℂ) (x : ℝ) :
    z.re * ‖z‖ ≤ ‖(x : ℂ) ^ 2 + z ^ 2‖ := by
  have hsq : (z.re * ‖z‖) ^ 2 ≤ ‖(x : ℂ) ^ 2 + z ^ 2‖ ^ 2 := by
    have hlhs : (z.re * ‖z‖) ^ 2 = z.re ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
      rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]; ring
    have hrhs : ‖(x : ℂ) ^ 2 + z ^ 2‖ ^ 2 =
        (x ^ 2 + z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hlhs, hrhs]
    have hdiff : ((x ^ 2 + z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2) -
        z.re ^ 2 * (z.re ^ 2 + z.im ^ 2) =
        (x ^ 2 - z.im ^ 2) ^ 2 + 2 * x ^ 2 * z.re ^ 2 + z.re ^ 2 * z.im ^ 2 := by ring
    linarith [sq_nonneg (x ^ 2 - z.im ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg z.re),
      mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)]
  nlinarith [norm_nonneg ((x : ℂ) ^ 2 + z ^ 2), norm_nonneg z]

private lemma rpow_neg_norm_natCast_sq_add_sq_le {z : ℂ} (hz : 0 < z.re) (μ : ℝ) (n : ℕ) :
    (‖(n : ℂ) ^ 2 + z ^ 2‖) ^ (-μ) ≤
      max ((z.re * ‖z‖) ^ (-μ)) (((n : ℝ) ^ 2 + ‖z‖ ^ 2) ^ (-μ)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hz
  have hlow_pos : 0 < z.re * ‖z‖ := mul_pos hz hzn
  have hlow : z.re * ‖z‖ ≤ ‖(n : ℂ) ^ 2 + z ^ 2‖ := by
    simpa using re_mul_norm_le_norm_sq_add_sq z (n : ℝ)
  have hupp : ‖(n : ℂ) ^ 2 + z ^ 2‖ ≤ (n : ℝ) ^ 2 + ‖z‖ ^ 2 := by
    calc ‖(n : ℂ) ^ 2 + z ^ 2‖ ≤ ‖(n : ℂ) ^ 2‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = (n : ℝ) ^ 2 + ‖z‖ ^ 2 := by simp [norm_pow]
  rcases le_or_gt 0 μ with hμ | hμ
  · refine le_trans ?_ (le_max_left _ _)
    rw [Real.rpow_neg (hlow_pos.le.trans hlow), Real.rpow_neg hlow_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlow_pos μ) (Real.rpow_le_rpow hlow_pos.le hlow hμ)
  · refine le_trans ?_ (le_max_right _ _)
    exact Real.rpow_le_rpow (hlow_pos.le.trans hlow) hupp (by linarith)

private lemma summable_rpow_natCast_sq_add_mul_exp {C α lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2 + C) ^ α * Real.exp (-lam * (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max α 0)
  have hr_norm : ‖Real.exp (-lam)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hexp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (2 * N) * Real.exp (-lam * (n : ℝ))) := by
    refine (summable_pow_mul_geometric_of_norm_lt_one (2 * N) hr_norm).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-lam)]
  have hconst : Summable (fun n : ℕ ↦ Real.exp (-lam * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-lam)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-lam)]
  set M : ℝ := max ((1 + C) ^ N) ((min 1 C) ^ α)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n : ℕ ↦ ?_) ((hconst.add hexp).mul_left M)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_add, mul_zero, Real.exp_zero, mul_one]
    have h1 : C ^ α ≤ M := by
      rcases le_or_gt 0 α with hα | hα
      · exact ((Real.rpow_le_rpow hC.le (by linarith) hα).trans <|
          (Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left α 0).trans hN.le)).trans_eq
            (Real.rpow_natCast _ N)).trans (le_max_left _ _)
      · have hle : C ^ α ≤ (min 1 C) ^ α := by
          rw [Real.rpow_def_of_pos hC, Real.rpow_def_of_pos (lt_min zero_lt_one hC)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
            (Real.log_le_log (lt_min zero_lt_one hC) (min_le_right 1 C)) hα.le)
        exact hle.trans (le_max_right _ _)
    have h0N : (0 : ℝ) ≤ (0 : ℝ) ^ (2 * N) := by positivity
    nlinarith [Real.rpow_pos_of_pos hC α]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hbase : (1 : ℝ) ≤ (n : ℝ) ^ 2 + C := by linarith
    have hupper : ((n : ℝ) ^ 2 + C) ^ α ≤ M * (1 + (n : ℝ) ^ (2 * N)) := by
      rcases le_or_gt 0 α with hα | hα
      · calc ((n : ℝ) ^ 2 + C) ^ α
            ≤ ((n : ℝ) ^ 2 + C) ^ (N : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase ((le_max_left α 0).trans hN.le)
          _ = ((n : ℝ) ^ 2 + C) ^ N := Real.rpow_natCast _ N
          _ ≤ ((1 + C) * (n : ℝ) ^ 2) ^ N :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) N
          _ = (1 + C) ^ N * (n : ℝ) ^ (2 * N) := by rw [mul_pow, ← pow_mul]
          _ ≤ M * (1 + (n : ℝ) ^ (2 * N)) := by
              have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left ((1 + C) ^ N) _)
              nlinarith [le_max_left ((1 + C) ^ N) ((min 1 C) ^ α),
                pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2 * N)]
      · calc ((n : ℝ) ^ 2 + C) ^ α
            ≤ ((n : ℝ) ^ 2 + C) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hα.le
          _ = (min 1 C) ^ (0 : ℝ) := by rw [Real.rpow_zero, Real.rpow_zero]
          _ ≤ (min 1 C) ^ α :=
              Real.rpow_le_rpow_of_exponent_ge (lt_min zero_lt_one hC) (min_le_left 1 C) hα.le
          _ ≤ M * (1 + (n : ℝ) ^ (2 * N)) := by
              have hM : (min 1 C) ^ α ≤ M := le_max_right _ _
              have hM0 : 0 ≤ M := le_trans (by positivity) hM
              nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2 * N)]
    calc ((n : ℝ) ^ 2 + C) ^ α * Real.exp (-lam * (n : ℝ))
        ≤ (M * (1 + (n : ℝ) ^ (2 * N))) * Real.exp (-lam * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hupper (Real.exp_pos _).le
      _ = M * (Real.exp (-lam * (n : ℝ)) +
            (n : ℝ) ^ (2 * N) * Real.exp (-lam * (n : ℝ))) := by ring

/-- For $\lambda > 0$ and $a \in \Sigma_{\pi / 2}$, the non-alternating Mathieu-exponential
summands are absolutely summable for every $\mu \in \mathbb{R}$. -/
theorem summable_mathieuExpTermPlus {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (mathieuExpTermPlus μ a lam) := by
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have han : 0 < ‖a‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp ha).1
  have h1 : Summable (fun n : ℕ ↦ (a.re * ‖a‖) ^ (-μ) * Real.exp (-lam * (n : ℝ))) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos (-lam)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).congr fun n ↦ ?_).mul_left _
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-lam)]
  have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2 + ‖a‖ ^ 2) ^ (-μ) * Real.exp (-lam * (n : ℝ))) :=
    summable_rpow_natCast_sq_add_mul_exp (sq_pos_of_pos han) hlam
  refine Summable.of_norm_bounded (h1.add h2) fun n ↦ ?_
  rw [norm_mathieuExpTermPlus, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm]
  have hb := rpow_neg_norm_natCast_sq_add_sq_le hre μ n
  have hmax : max ((a.re * ‖a‖) ^ (-μ)) (((n : ℝ) ^ 2 + ‖a‖ ^ 2) ^ (-μ)) ≤
      (a.re * ‖a‖) ^ (-μ) + ((n : ℝ) ^ 2 + ‖a‖ ^ 2) ^ (-μ) :=
    max_le
      (by linarith [Real.rpow_pos_of_pos (show 0 < (n : ℝ) ^ 2 + ‖a‖ ^ 2 by positivity) (-μ)])
      (by linarith [Real.rpow_pos_of_pos (mul_pos hre han) (-μ)])
  calc ‖(n : ℂ) ^ 2 + a ^ 2‖ ^ (-μ) * Real.exp (-lam * (n : ℝ))
      ≤ ((a.re * ‖a‖) ^ (-μ) + ((n : ℝ) ^ 2 + ‖a‖ ^ 2) ^ (-μ)) * Real.exp (-lam * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hb.trans hmax) (Real.exp_pos _).le
    _ = (a.re * ‖a‖) ^ (-μ) * Real.exp (-lam * (n : ℝ)) +
          ((n : ℝ) ^ 2 + ‖a‖ ^ 2) ^ (-μ) * Real.exp (-lam * (n : ℝ)) := add_mul _ _ _

/-- For $\lambda > 0$ and $a \in \Sigma_{\pi / 2}$, the alternating Mathieu-exponential summands
are absolutely summable for every $\mu \in \mathbb{R}$. -/
theorem summable_mathieuExpTermMinus {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (mathieuExpTermMinus μ a lam) :=
  Summable.of_norm <| by
    simp_rw [norm_mathieuExpTermMinus]
    exact (summable_mathieuExpTermPlus hlam ha).norm

/-- `HasSum` representation of $S_\mu^+(a; \lambda)$ for $\lambda > 0$ and
$a \in \Sigma_{\pi / 2}$. -/
theorem hasSum_mathieuExpSeriesPlus {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasSum (mathieuExpTermPlus μ a lam) (mathieuExpSeriesPlus μ a lam) :=
  (summable_mathieuExpTermPlus hlam ha).hasSum

/-- `HasSum` representation of $S_\mu^-(a; \lambda)$ for $\lambda > 0$ and
$a \in \Sigma_{\pi / 2}$. -/
theorem hasSum_mathieuExpSeriesMinus {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasSum (mathieuExpTermMinus μ a lam) (mathieuExpSeriesMinus μ a lam) :=
  (summable_mathieuExpTermMinus hlam ha).hasSum

/-- Real-parameter evaluation of `mathieuExpTermPlus` for $x > 0$. -/
theorem mathieuExpTermPlus_ofReal (μ : ℝ) {x : ℝ} (hx : 0 < x) (lam : ℝ) (n : ℕ) :
    mathieuExpTermPlus μ (x : ℂ) lam n =
      ((Real.exp (-lam * (n : ℝ)) / ((n : ℝ) ^ 2 + x ^ 2) ^ μ : ℝ) : ℂ) := by
  have hpos : 0 < (n : ℝ) ^ 2 + x ^ 2 := by positivity
  rw [mathieuExpTermPlus_def]
  have hbase : (n : ℂ) ^ 2 + (x : ℂ) ^ 2 = (((n : ℝ) ^ 2 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp : -(lam : ℂ) * (n : ℂ) = ((-lam * (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_cpow hpos.le, Complex.ofReal_div]

/-- Real-parameter evaluation of `mathieuExpTermMinus` for $x > 0$. -/
theorem mathieuExpTermMinus_ofReal (μ : ℝ) {x : ℝ} (hx : 0 < x) (lam : ℝ) (n : ℕ) :
    mathieuExpTermMinus μ (x : ℂ) lam n =
      (((-1 : ℝ) ^ n * Real.exp (-lam * (n : ℝ)) / ((n : ℝ) ^ 2 + x ^ 2) ^ μ : ℝ) : ℂ) := by
  rw [mathieuExpTermMinus_eq_neg_one_pow_mul, mathieuExpTermPlus_ofReal μ hx lam n]
  push_cast; ring

/-- Real-parameter bridge for $S_\mu^+(x; \lambda)$ when $x > 0$. -/
theorem mathieuExpSeriesPlus_ofReal (μ : ℝ) {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    mathieuExpSeriesPlus μ (x : ℂ) lam =
      ((∑' n : ℕ, Real.exp (-lam * (n : ℝ)) / ((n : ℝ) ^ 2 + x ^ 2) ^ μ : ℝ) : ℂ) := by
  rw [mathieuExpSeriesPlus_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ mathieuExpTermPlus_ofReal μ hx lam n

/-- Real-parameter bridge for $S_\mu^-(x; \lambda)$ when $x > 0$. -/
theorem mathieuExpSeriesMinus_ofReal (μ : ℝ) {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    mathieuExpSeriesMinus μ (x : ℂ) lam =
      ((∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-lam * (n : ℝ)) /
        ((n : ℝ) ^ 2 + x ^ 2) ^ μ : ℝ) : ℂ) := by
  rw [mathieuExpSeriesMinus_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ mathieuExpTermMinus_ofReal μ hx lam n

/-! ### 3. Holomorphy and Differentiation Recurrence with Respect to $a$ -/

private lemma hasDerivAt_const_div_natCast_sq_add_sq_cpow (c : ℂ) (μ : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt (fun w : ℂ ↦ c / ((n : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))
      (-(2 * (μ : ℂ) * z) * (c / ((n : ℂ) ^ 2 + z ^ 2) ^ (((μ + 1 : ℝ) : ℂ)))) z := by
  have hslit : (n : ℂ) ^ 2 + z ^ 2 ∈ Complex.slitPlane := natCast_sq_add_sq_mem_slitPlane hz n
  have hd_inner : HasDerivAt (fun w : ℂ ↦ (n : ℂ) ^ 2 + w ^ 2) (2 * z) z := by
    refine ((hasDerivAt_const z ((n : ℂ) ^ 2)).add (hasDerivAt_pow 2 z)).congr_deriv ?_
    simp [pow_one]
  have hd_cpow : HasDerivAt (fun w : ℂ ↦ ((n : ℂ) ^ 2 + w ^ 2) ^ (-(μ : ℂ)))
      ((-(μ : ℂ)) * ((n : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ) - 1) * (2 * z)) z :=
    hd_inner.cpow_const hslit
  have hcongr : (fun w : ℂ ↦ c * ((n : ℂ) ^ 2 + w ^ 2) ^ (-(μ : ℂ))) =
      (fun w : ℂ ↦ c / ((n : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ)) := by
    funext w; rw [Complex.cpow_neg, div_eq_mul_inv]
  rw [← hcongr]
  refine (hd_cpow.const_mul c).congr_deriv ?_
  have hexp : -(μ : ℂ) - 1 = -(((μ + 1 : ℝ) : ℂ)) := by push_cast; ring
  rw [hexp, Complex.cpow_neg, div_eq_mul_inv]; ring

/-- Complex derivative of `z ↦ mathieuExpTermPlus μ z lam n` at $z \in \Sigma_{\pi / 2}$. -/
theorem hasDerivAt_mathieuExpTermPlus (μ : ℝ) (lam : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt (fun w : ℂ ↦ mathieuExpTermPlus μ w lam n)
      (-(2 * (μ : ℂ) * z) * mathieuExpTermPlus (μ + 1) z lam n) z :=
  hasDerivAt_const_div_natCast_sq_add_sq_cpow (Complex.exp (-(lam : ℂ) * (n : ℂ))) μ n hz

/-- Complex derivative of `z ↦ mathieuExpTermMinus μ z lam n` at $z \in \Sigma_{\pi / 2}$. -/
theorem hasDerivAt_mathieuExpTermMinus (μ : ℝ) (lam : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt (fun w : ℂ ↦ mathieuExpTermMinus μ w lam n)
      (-(2 * (μ : ℂ) * z) * mathieuExpTermMinus (μ + 1) z lam n) z :=
  hasDerivAt_const_div_natCast_sq_add_sq_cpow
    ((-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ))) μ n hz

private lemma exists_summable_norm_bound_ball_mathieuExpTermPlus (μ : ℝ) {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    ∃ u : ℕ → ℝ, Summable u ∧
      (∀ w ∈ Metric.ball a (a.re / 2), w ∈ Complex.openSector (Real.pi / 2)) ∧
      ∀ n : ℕ, ∀ w ∈ Metric.ball a (a.re / 2), ‖mathieuExpTermPlus μ w lam n‖ ≤ u n := by
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  let r : ℝ := a.re / 2
  have hr_def : r = a.re / 2 := rfl
  have hr : 0 < r := half_pos hre
  let R : ℝ := ‖a‖ + r
  have hR : 0 < R := by positivity
  have hball_sec : ∀ w ∈ Metric.ball a r, w ∈ Complex.openSector (Real.pi / 2) := by
    intro w hw
    rw [Complex.mem_openSector_pi_div_two_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdre : |w.re - a.re| < r :=
      (Complex.abs_re_le_norm (w - a)).trans_lt (by simpa using hw)
    linarith [(abs_lt.mp hdre).1, hr_def]
  let u : ℕ → ℝ := fun n ↦
    ((r ^ 2) ^ (-μ) + ((n : ℝ) ^ 2 + R ^ 2) ^ (-μ)) * Real.exp (-lam * (n : ℝ))
  have hu1 : Summable (fun n : ℕ ↦ (r ^ 2) ^ (-μ) * Real.exp (-lam * (n : ℝ))) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos (-lam)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).congr fun n ↦ ?_).mul_left _
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-lam)]
  have hu2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2 + R ^ 2) ^ (-μ) * Real.exp (-lam * (n : ℝ))) :=
    summable_rpow_natCast_sq_add_mul_exp (sq_pos_of_pos hR) hlam
  refine ⟨u, (hu1.add hu2).congr (fun n ↦ (add_mul _ _ _).symm), hball_sec, fun n w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hdre : |w.re - a.re| < r := (Complex.abs_re_le_norm (w - a)).trans_lt (by simpa using hw)
  have hw_re : r < w.re := by linarith [(abs_lt.mp hdre).1, hr_def]
  have hw_norm_low : r < ‖w‖ := hw_re.trans_le (Complex.re_le_norm w)
  have hw_norm_upp : ‖w‖ ≤ R := by
    calc ‖w‖ = ‖(w - a) + a‖ := by ring_nf
      _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ R := by linarith [show R = ‖a‖ + r from rfl]
  have hlow_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hlow : r ^ 2 ≤ ‖(n : ℂ) ^ 2 + w ^ 2‖ := by
    calc r ^ 2 = r * r := sq r
      _ ≤ w.re * ‖w‖ := by nlinarith
      _ ≤ ‖(n : ℂ) ^ 2 + w ^ 2‖ := by simpa using re_mul_norm_le_norm_sq_add_sq w (n : ℝ)
  have hupp : ‖(n : ℂ) ^ 2 + w ^ 2‖ ≤ (n : ℝ) ^ 2 + R ^ 2 := by
    calc ‖(n : ℂ) ^ 2 + w ^ 2‖ ≤ ‖(n : ℂ) ^ 2‖ + ‖w ^ 2‖ := norm_add_le _ _
      _ = (n : ℝ) ^ 2 + ‖w‖ ^ 2 := by simp [norm_pow]
      _ ≤ (n : ℝ) ^ 2 + R ^ 2 := by gcongr
  have hrpow_le : ‖(n : ℂ) ^ 2 + w ^ 2‖ ^ (-μ) ≤
      (r ^ 2) ^ (-μ) + ((n : ℝ) ^ 2 + R ^ 2) ^ (-μ) := by
    rcases le_or_gt 0 μ with hμ | hμ
    · have h1 : ‖(n : ℂ) ^ 2 + w ^ 2‖ ^ (-μ) ≤ (r ^ 2) ^ (-μ) := by
        rw [Real.rpow_neg (hlow_pos.le.trans hlow), Real.rpow_neg hlow_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlow_pos μ) (Real.rpow_le_rpow hlow_pos.le hlow hμ)
      linarith [Real.rpow_pos_of_pos (show 0 < (n : ℝ) ^ 2 + R ^ 2 by positivity) (-μ)]
    · have h1 : ‖(n : ℂ) ^ 2 + w ^ 2‖ ^ (-μ) ≤ ((n : ℝ) ^ 2 + R ^ 2) ^ (-μ) :=
        Real.rpow_le_rpow (hlow_pos.le.trans hlow) hupp (by linarith)
      linarith [Real.rpow_pos_of_pos hlow_pos (-μ)]
  rw [norm_mathieuExpTermPlus, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le

/-- Holomorphy of $a \mapsto S_\mu^+(a; \lambda)$ on the open sector $\Sigma_{\pi / 2}$ for
$\lambda > 0$ and all $\mu \in \mathbb{R}$. -/
theorem differentiableOn_mathieuExpSeriesPlus {μ : ℝ} {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableOn ℂ (fun a ↦ mathieuExpSeriesPlus μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  intro a ha
  obtain ⟨u, hu, hball_sec, hbound⟩ := exists_summable_norm_bound_ball_mathieuExpTermPlus μ hlam ha
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hdiff_ball : DifferentiableOn ℂ (fun w ↦ mathieuExpSeriesPlus μ w lam)
      (Metric.ball a (a.re / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n w hw ↦ (hasDerivAt_mathieuExpTermPlus μ lam n (hball_sec w hw)).differentiableAt
        |>.differentiableWithinAt)
      Metric.isOpen_ball hbound
  exact (hdiff_ball.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hre)))).differentiableWithinAt

/-- Holomorphy of $a \mapsto S_\mu^-(a; \lambda)$ on the open sector $\Sigma_{\pi / 2}$ for
$\lambda > 0$ and all $\mu \in \mathbb{R}$. -/
theorem differentiableOn_mathieuExpSeriesMinus {μ : ℝ} {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableOn ℂ (fun a ↦ mathieuExpSeriesMinus μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  intro a ha
  obtain ⟨u, hu, hball_sec, hbound⟩ := exists_summable_norm_bound_ball_mathieuExpTermPlus μ hlam ha
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hbound_minus : ∀ n : ℕ, ∀ w ∈ Metric.ball a (a.re / 2),
      ‖mathieuExpTermMinus μ w lam n‖ ≤ u n := fun n w hw ↦ by
    rw [norm_mathieuExpTermMinus]; exact hbound n w hw
  have hdiff_ball : DifferentiableOn ℂ (fun w ↦ mathieuExpSeriesMinus μ w lam)
      (Metric.ball a (a.re / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n w hw ↦ (hasDerivAt_mathieuExpTermMinus μ lam n (hball_sec w hw)).differentiableAt
        |>.differentiableWithinAt)
      Metric.isOpen_ball hbound_minus
  exact (hdiff_ball.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hre)))).differentiableWithinAt

/-- Termwise complex derivative formula for $a \mapsto S_\mu^+(a; \lambda)$ at any
$a \in \Sigma_{\pi / 2}$ for $\lambda > 0$ and $\mu \in \mathbb{R}$. -/
theorem hasDerivAt_mathieuExpSeriesPlus {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt (fun z ↦ mathieuExpSeriesPlus μ z lam)
      (-(2 * (μ : ℂ) * a) * mathieuExpSeriesPlus (μ + 1) a lam) a := by
  obtain ⟨u, hu, hball_sec, hbound⟩ := exists_summable_norm_bound_ball_mathieuExpTermPlus μ hlam ha
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_ball : a ∈ Metric.ball a (a.re / 2) := Metric.mem_ball_self (half_pos hre)
  have hdiff_a : DifferentiableAt ℂ (fun z ↦ mathieuExpSeriesPlus μ z lam) a :=
    (differentiableOn_mathieuExpSeriesPlus hlam).differentiableAt
      ((Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha)
  have hsum_deriv : HasSum (fun n : ℕ ↦ deriv (fun z ↦ mathieuExpTermPlus μ z lam n) a)
      (deriv (fun z ↦ mathieuExpSeriesPlus μ z lam) a) :=
    Complex.hasSum_deriv_of_summable_norm hu
      (fun n w hw ↦ (hasDerivAt_mathieuExpTermPlus μ lam n (hball_sec w hw)).differentiableAt
        |>.differentiableWithinAt)
      Metric.isOpen_ball hbound ha_ball
  have hsum_rhs : HasSum (fun n : ℕ ↦ deriv (fun z ↦ mathieuExpTermPlus μ z lam n) a)
      (-(2 * (μ : ℂ) * a) * mathieuExpSeriesPlus (μ + 1) a lam) :=
    ((hasSum_mathieuExpSeriesPlus (μ := μ + 1) hlam ha).mul_left
      (-(2 * (μ : ℂ) * a))).congr_fun fun n ↦ (hasDerivAt_mathieuExpTermPlus μ lam n ha).deriv
  rw [← hsum_deriv.unique hsum_rhs]
  exact hdiff_a.hasDerivAt

/-- Termwise complex derivative formula for $a \mapsto S_\mu^-(a; \lambda)$ at any
$a \in \Sigma_{\pi / 2}$ for $\lambda > 0$ and $\mu \in \mathbb{R}$. -/
theorem hasDerivAt_mathieuExpSeriesMinus {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt (fun z ↦ mathieuExpSeriesMinus μ z lam)
      (-(2 * (μ : ℂ) * a) * mathieuExpSeriesMinus (μ + 1) a lam) a := by
  obtain ⟨u, hu, hball_sec, hbound⟩ := exists_summable_norm_bound_ball_mathieuExpTermPlus μ hlam ha
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_ball : a ∈ Metric.ball a (a.re / 2) := Metric.mem_ball_self (half_pos hre)
  have hbound_minus : ∀ n : ℕ, ∀ w ∈ Metric.ball a (a.re / 2),
      ‖mathieuExpTermMinus μ w lam n‖ ≤ u n := fun n w hw ↦ by
    rw [norm_mathieuExpTermMinus]; exact hbound n w hw
  have hdiff_a : DifferentiableAt ℂ (fun z ↦ mathieuExpSeriesMinus μ z lam) a :=
    (differentiableOn_mathieuExpSeriesMinus hlam).differentiableAt
      ((Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha)
  have hsum_deriv : HasSum (fun n : ℕ ↦ deriv (fun z ↦ mathieuExpTermMinus μ z lam n) a)
      (deriv (fun z ↦ mathieuExpSeriesMinus μ z lam) a) :=
    Complex.hasSum_deriv_of_summable_norm hu
      (fun n w hw ↦ (hasDerivAt_mathieuExpTermMinus μ lam n (hball_sec w hw)).differentiableAt
        |>.differentiableWithinAt)
      Metric.isOpen_ball hbound_minus ha_ball
  have hsum_rhs : HasSum (fun n : ℕ ↦ deriv (fun z ↦ mathieuExpTermMinus μ z lam n) a)
      (-(2 * (μ : ℂ) * a) * mathieuExpSeriesMinus (μ + 1) a lam) :=
    ((hasSum_mathieuExpSeriesMinus (μ := μ + 1) hlam ha).mul_left
      (-(2 * (μ : ℂ) * a))).congr_fun fun n ↦ (hasDerivAt_mathieuExpTermMinus μ lam n ha).deriv
  rw [← hsum_deriv.unique hsum_rhs]
  exact hdiff_a.hasDerivAt

/-- Parameter-shift differentiation recurrence
$S_{\mu + 1}^+(a; \lambda) = -(2 \mu a)^{-1} \frac{\partial}{\partial a} S_\mu^+(a; \lambda)$
for $\lambda > 0$, $\mu \neq 0$, and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesPlus_add_one_eq_neg_deriv {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (hμ : μ ≠ 0) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z ↦ mathieuExpSeriesPlus μ z lam) a := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [(hasDerivAt_mathieuExpSeriesPlus hlam ha).deriv]
  field_simp [ha0, hμ0]

/-- Parameter-shift differentiation recurrence
$S_{\mu + 1}^-(a; \lambda) = -(2 \mu a)^{-1} \frac{\partial}{\partial a} S_\mu^-(a; \lambda)$
for $\lambda > 0$, $\mu \neq 0$, and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesMinus_add_one_eq_neg_deriv {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (hμ : μ ≠ 0) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z ↦ mathieuExpSeriesMinus μ z lam) a := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [(hasDerivAt_mathieuExpSeriesMinus hlam ha).deriv]
  field_simp [ha0, hμ0]

/-! ### 4. Special Evaluation at $\mu = 0$ -/

private lemma norm_exp_neg_ofReal_lt_one {lam : ℝ} (hlam : 0 < lam) :
    ‖Complex.exp (-(lam : ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Closed-form evaluation $S_0^+(a; \lambda) = e^\lambda / (e^\lambda - 1)$ for $\lambda > 0$
and every $a \in \mathbb{C}$. -/
theorem mathieuExpSeriesPlus_zero {lam : ℝ} (hlam : 0 < lam) (a : ℂ) :
    mathieuExpSeriesPlus 0 a lam = Complex.exp (lam : ℂ) / (Complex.exp (lam : ℂ) - 1) := by
  have hterm : ∀ n : ℕ, mathieuExpTermPlus 0 a lam n = (Complex.exp (-(lam : ℂ))) ^ n := fun n ↦ by
    rw [mathieuExpTermPlus_def, Complex.ofReal_zero, Complex.cpow_zero, div_one,
      ← Complex.exp_nat_mul]; ring_nf
  have hnorm : ‖Complex.exp (-(lam : ℂ))‖ < 1 := norm_exp_neg_ofReal_lt_one hlam
  have hsub_ne : (1 : ℂ) - Complex.exp (-(lam : ℂ)) ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hnorm; exact lt_irrefl _ hnorm
  have hexp_ne : Complex.exp (lam : ℂ) - 1 ≠ 0 := fun h0 ↦
    hsub_ne (by rw [Complex.exp_neg, sub_eq_zero.mp h0, inv_one, sub_self])
  rw [mathieuExpSeriesPlus_def, tsum_congr hterm, tsum_geometric_of_norm_lt_one hnorm,
    Complex.exp_neg]
  have he0 : Complex.exp (lam : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hsub_ne, hexp_ne, he0]

/-- Closed-form evaluation $S_0^-(a; \lambda) = e^\lambda / (e^\lambda + 1)$ for $\lambda > 0$
and every $a \in \mathbb{C}$. -/
theorem mathieuExpSeriesMinus_zero {lam : ℝ} (hlam : 0 < lam) (a : ℂ) :
    mathieuExpSeriesMinus 0 a lam = Complex.exp (lam : ℂ) / (Complex.exp (lam : ℂ) + 1) := by
  have hterm : ∀ n : ℕ, mathieuExpTermMinus 0 a lam n = (-Complex.exp (-(lam : ℂ))) ^ n :=
    fun n ↦ by
      rw [mathieuExpTermMinus_def, Complex.ofReal_zero, Complex.cpow_zero, div_one,
        mul_comm (-(lam : ℂ)) (n : ℂ), Complex.exp_nat_mul, ← mul_pow, neg_one_mul]
  have hnorm : ‖-Complex.exp (-(lam : ℂ))‖ < 1 := by
    rw [norm_neg]; exact norm_exp_neg_ofReal_lt_one hlam
  have hsub_ne : (1 : ℂ) + Complex.exp (-(lam : ℂ)) ≠ 0 := fun h0 ↦ by
    have hn := norm_exp_neg_ofReal_lt_one hlam
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hn; exact lt_irrefl _ hn
  have hexp_ne : Complex.exp (lam : ℂ) + 1 ≠ 0 := fun h0 ↦
    hsub_ne (by rw [Complex.exp_neg, eq_neg_of_add_eq_zero_left h0, inv_neg, inv_one,
      add_neg_cancel])
  rw [mathieuExpSeriesMinus_def, tsum_congr hterm, tsum_geometric_of_norm_lt_one hnorm,
    sub_neg_eq_add, Complex.exp_neg]
  have he0 : Complex.exp (lam : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hsub_ne, hexp_ne, he0]

/-! ### 5. Generalized Hypergeometric Evaluations for $\mu = 1, 2, 3, 4, 5$ -/

/-- Upper parameter tuple $(1, i a, \dots, i a) \in \mathbb{C}^{m + 1}$ of the Mathieu
generalized hypergeometric function $F_m(a; z)$. -/
noncomputable def mathieuHypergeomUpper (m : ℕ) (a : ℂ) : Fin (m + 1) → ℂ :=
  Fin.cases 1 (fun _ ↦ Complex.I * a)

theorem mathieuHypergeomUpper_def (m : ℕ) (a : ℂ) :
    mathieuHypergeomUpper m a = Fin.cases 1 (fun _ ↦ Complex.I * a) := rfl

/-- Lower parameter tuple $(1 + i a, \dots, 1 + i a) \in \mathbb{C}^m$ of the Mathieu
generalized hypergeometric function $F_m(a; z)$. -/
noncomputable def mathieuHypergeomLower (m : ℕ) (a : ℂ) : Fin m → ℂ :=
  fun _ ↦ 1 + Complex.I * a

theorem mathieuHypergeomLower_def (m : ℕ) (a : ℂ) :
    mathieuHypergeomLower m a = fun _ ↦ 1 + Complex.I * a := rfl

/-- The generalized hypergeometric function
$F_m(a; z) = {}_{m+1}F_m(1, i a, \dots, i a; 1 + i a, \dots, 1 + i a; z)$. -/
noncomputable def mathieuHypergeomF (m : ℕ) (a z : ℂ) : ℂ :=
  Hypergeometric.generalized (mathieuHypergeomUpper m a) (mathieuHypergeomLower m a) z

theorem mathieuHypergeomF_def (m : ℕ) (a z : ℂ) :
    mathieuHypergeomF m a z =
      Hypergeometric.generalized (mathieuHypergeomUpper m a) (mathieuHypergeomLower m a) z := rfl

/-- The symmetrized generalized hypergeometric combination
$\mathcal{F}_m(a; z) = F_m(a; z) + F_m(-a; z)$. -/
noncomputable def mathieuHypergeomSym (m : ℕ) (a z : ℂ) : ℂ :=
  mathieuHypergeomF m a z + mathieuHypergeomF m (-a) z

theorem mathieuHypergeomSym_def (m : ℕ) (a z : ℂ) :
    mathieuHypergeomSym m a z = mathieuHypergeomF m a z + mathieuHypergeomF m (-a) z := rfl

private lemma mul_ascPochhammer_eval_one_add {R : Type*} [CommRing R] (w : R) (n : ℕ) :
    w * (ascPochhammer R n).eval (1 + w) = (n + w) * (ascPochhammer R n).eval w := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]; push_cast; ring

private lemma ascPochhammer_div_one_add_eq {w : ℂ} (hw : ∀ k : ℕ, (k : ℂ) + w ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval w / (ascPochhammer ℂ n).eval (1 + w) = w / ((n : ℂ) + w) := by
  have hden : (ascPochhammer ℂ n).eval (1 + w) ≠ 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero ih fun h0 ↦ ?_
      have hk1 := hw (k + 1); push_cast at hk1; exact hk1 (by linear_combination h0)
  rw [div_eq_div_iff hden (hw n)]
  linear_combination -(mul_ascPochhammer_eval_one_add w n)

/-- Explicit power-series coefficient of `mathieuHypergeomF m a z`: whenever $n + i a \neq 0$ for
all $n \in \mathbb{N}$, the $n$-th generalized hypergeometric term equals
$(i a / (n + i a))^m z^n$. -/
theorem generalizedCoeff_mathieuHypergeom (m : ℕ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + Complex.I * a ≠ 0) (z : ℂ) (n : ℕ) :
    Hypergeometric.generalizedCoeff (mathieuHypergeomUpper m a) (mathieuHypergeomLower m a) z n =
      (Complex.I * a / ((n : ℂ) + Complex.I * a)) ^ m * z ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, mathieuHypergeomUpper_def, mathieuHypergeomLower_def,
    Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, ascPochhammer_eval_one, prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_assoc, mul_div_mul_left _ _ hfac, mul_div_right_comm, ← div_pow,
    ascPochhammer_div_one_add_eq ha n]

private lemma nonResonantLower_mathieuHypergeomLower (m : ℕ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + Complex.I * a ≠ 0) :
    Hypergeometric.NonResonantLower (mathieuHypergeomLower m a) := by
  rw [Hypergeometric.nonResonantLower_iff]
  intro j k h0; apply ha (k + 1)
  rw [mathieuHypergeomLower_def] at h0; push_cast; linear_combination h0

/-- Unit-disk `HasSum` expansion of `mathieuHypergeomF m a z` for $\|z\| < 1$ and non-resonant
$a$. -/
theorem hasSum_mathieuHypergeomF (m : ℕ) {a z : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + Complex.I * a ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Complex.I * a / ((n : ℂ) + Complex.I * a)) ^ m * z ^ n)
      (mathieuHypergeomF m a z) := by
  rw [mathieuHypergeomF_def]
  refine (Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl (m + 1))
    (mathieuHypergeomUpper m a) (nonResonantLower_mathieuHypergeomLower m ha) hz).congr_fun
    fun n ↦ ?_
  rw [← Hypergeometric.generalizedCoeff_eq_mul_pow, generalizedCoeff_mathieuHypergeom m ha z n]

/-- Unit-disk `HasSum` expansion of the symmetrized combination `mathieuHypergeomSym m a z` for
$\|z\| < 1$ and $a$ avoiding $\pm i \mathbb{N}$. -/
theorem hasSum_mathieuHypergeomSym (m : ℕ) {a z : ℂ}
    (ha_pos : ∀ n : ℕ, (n : ℂ) + Complex.I * a ≠ 0)
    (ha_neg : ∀ n : ℕ, (n : ℂ) - Complex.I * a ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦
        ((Complex.I * a / ((n : ℂ) + Complex.I * a)) ^ m +
          (-Complex.I * a / ((n : ℂ) - Complex.I * a)) ^ m) * z ^ n)
      (mathieuHypergeomSym m a z) := by
  have ha_neg' : ∀ n : ℕ, (n : ℂ) + Complex.I * (-a) ≠ 0 := fun n ↦ by
    simpa [sub_eq_add_neg, mul_neg] using ha_neg n
  rw [mathieuHypergeomSym_def]
  refine ((hasSum_mathieuHypergeomF m ha_pos hz).add
    (hasSum_mathieuHypergeomF m ha_neg' hz)).congr_fun fun n ↦ ?_
  have hrew : Complex.I * (-a) / ((n : ℂ) + Complex.I * (-a)) =
      -Complex.I * a / ((n : ℂ) - Complex.I * a) := by congr 1 <;> ring
  rw [hrew, add_mul]

private lemma partial_fraction_uv {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) (n : ℕ) :
    let u : ℂ := Complex.I * a / ((n : ℂ) + Complex.I * a)
    let v : ℂ := -Complex.I * a / ((n : ℂ) - Complex.I * a)
    u + v = 2 * a ^ 2 / ((n : ℂ) ^ 2 + a ^ 2) ∧
      u * v = a ^ 2 / ((n : ℂ) ^ 2 + a ^ 2) := by
  intro u v
  have hp : (n : ℂ) + Complex.I * a ≠ 0 := natCast_add_I_mul_ne_zero ha n
  have hm : (n : ℂ) - Complex.I * a ≠ 0 := natCast_sub_I_mul_ne_zero ha n
  have hsq : ((n : ℂ) + Complex.I * a) * ((n : ℂ) - Complex.I * a) = (n : ℂ) ^ 2 + a ^ 2 := by
    calc ((n : ℂ) + Complex.I * a) * ((n : ℂ) - Complex.I * a)
        = (n : ℂ) ^ 2 - Complex.I ^ 2 * a ^ 2 := by ring
      _ = (n : ℂ) ^ 2 + a ^ 2 := by rw [Complex.I_sq]; ring
  have hden : (n : ℂ) ^ 2 + a ^ 2 ≠ 0 := natCast_sq_add_sq_ne_zero ha n
  constructor
  · dsimp only [u, v]
    rw [div_add_div _ _ hp hm, hsq, div_eq_div_iff hden hden]
    calc (Complex.I * a * ((n : ℂ) - Complex.I * a) +
          ((n : ℂ) + Complex.I * a) * (-Complex.I * a)) * ((n : ℂ) ^ 2 + a ^ 2)
        = (-2 * Complex.I ^ 2 * a ^ 2) * ((n : ℂ) ^ 2 + a ^ 2) := by ring
      _ = 2 * a ^ 2 * ((n : ℂ) ^ 2 + a ^ 2) := by rw [Complex.I_sq]; ring
  · dsimp only [u, v]
    rw [div_mul_div_comm, hsq, div_eq_div_iff hden hden]
    calc (Complex.I * a * (-Complex.I * a)) * ((n : ℂ) ^ 2 + a ^ 2)
        = (-Complex.I ^ 2 * a ^ 2) * ((n : ℂ) ^ 2 + a ^ 2) := by ring
      _ = a ^ 2 * ((n : ℂ) ^ 2 + a ^ 2) := by rw [Complex.I_sq]; ring

private lemma mathieuExpTermPlus_natCast (k : ℕ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    mathieuExpTermPlus (k : ℝ) a lam n =
      (Complex.exp (-(lam : ℂ))) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ k := by
  rw [mathieuExpTermPlus_def, Complex.ofReal_natCast, Complex.cpow_natCast, ← Complex.exp_nat_mul]
  congr 2; ring

private lemma mathieuExpTermMinus_natCast (k : ℕ) (a : ℂ) (lam : ℝ) (n : ℕ) :
    mathieuExpTermMinus (k : ℝ) a lam n =
      (-Complex.exp (-(lam : ℂ))) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ k := by
  rw [mathieuExpTermMinus_eq_neg_one_pow_mul, mathieuExpTermPlus_natCast k a lam n,
    ← mul_div_assoc, ← mul_pow, neg_one_mul]

private lemma mathieuExpSeries_eq_hypergeom_linear_comb (k : ℕ) (c : Fin k → ℂ) (D : ℂ)
    (hD : D ≠ 0) {a z : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) (hz : ‖z‖ < 1)
    (hpoly : ∀ u v p : ℂ, u + v = 2 * p → u * v = p →
      ∑ j : Fin k, c j * (u ^ (j.val + 1) + v ^ (j.val + 1)) = D * p ^ k) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ k)
      ((∑ j : Fin k, c j * mathieuHypergeomSym (j.val + 1) a z) / (D * a ^ (2 * k))) := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hsum_comb : HasSum
      (fun n : ℕ ↦ ∑ j : Fin k, c j *
        (((Complex.I * a / ((n : ℂ) + Complex.I * a)) ^ (j.val + 1) +
          (-Complex.I * a / ((n : ℂ) - Complex.I * a)) ^ (j.val + 1)) * z ^ n))
      (∑ j : Fin k, c j * mathieuHypergeomSym (j.val + 1) a z) :=
    hasSum_sum fun j _ ↦
      (hasSum_mathieuHypergeomSym (j.val + 1) (natCast_add_I_mul_ne_zero ha)
        (natCast_sub_I_mul_ne_zero ha) hz).mul_left (c j)
  have hden_ne : D * a ^ (2 * k) ≠ 0 := mul_ne_zero hD (pow_ne_zero _ ha0)
  refine (hsum_comb.div_const (D * a ^ (2 * k))).congr_fun fun n ↦ ?_
  obtain ⟨huv_add, huv_mul⟩ := partial_fraction_uv ha n
  set u : ℂ := Complex.I * a / ((n : ℂ) + Complex.I * a)
  set v : ℂ := -Complex.I * a / ((n : ℂ) - Complex.I * a)
  set p : ℂ := a ^ 2 / ((n : ℂ) ^ 2 + a ^ 2)
  have hp_id := hpoly u v p (by simpa [u, v, p, mul_div_assoc] using huv_add) huv_mul
  have hfactor : (∑ j : Fin k, c j * ((u ^ (j.val + 1) + v ^ (j.val + 1)) * z ^ n)) =
      (∑ j : Fin k, c j * (u ^ (j.val + 1) + v ^ (j.val + 1))) * z ^ n := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  rw [hfactor, hp_id]; dsimp only [p]; rw [div_pow, ← pow_mul]
  have hsq_ne : ((n : ℂ) ^ 2 + a ^ 2) ^ k ≠ 0 := pow_ne_zero k (natCast_sq_add_sq_ne_zero ha n)
  field_simp [hD, ha0, hden_ne, hsq_ne]

private lemma mathieuExpSeriesPlus_natCast_eq (k : ℕ) (c : Fin k → ℂ) (D : ℂ) (hD : D ≠ 0)
    {a : ℂ} {lam : ℝ} (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2))
    (hpoly : ∀ u v p : ℂ, u + v = 2 * p → u * v = p →
      ∑ j : Fin k, c j * (u ^ (j.val + 1) + v ^ (j.val + 1)) = D * p ^ k) :
    mathieuExpSeriesPlus (k : ℝ) a lam =
      (∑ j : Fin k, c j * mathieuHypergeomSym (j.val + 1) a (Complex.exp (-(lam : ℂ)))) /
        (D * a ^ (2 * k)) :=
  (hasSum_mathieuExpSeriesPlus hlam ha).unique <|
    (mathieuExpSeries_eq_hypergeom_linear_comb k c D hD ha (norm_exp_neg_ofReal_lt_one hlam)
      hpoly).congr_fun fun n ↦ mathieuExpTermPlus_natCast k a lam n

private lemma mathieuExpSeriesMinus_natCast_eq (k : ℕ) (c : Fin k → ℂ) (D : ℂ) (hD : D ≠ 0)
    {a : ℂ} {lam : ℝ} (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2))
    (hpoly : ∀ u v p : ℂ, u + v = 2 * p → u * v = p →
      ∑ j : Fin k, c j * (u ^ (j.val + 1) + v ^ (j.val + 1)) = D * p ^ k) :
    mathieuExpSeriesMinus (k : ℝ) a lam =
      (∑ j : Fin k, c j * mathieuHypergeomSym (j.val + 1) a (-Complex.exp (-(lam : ℂ)))) /
        (D * a ^ (2 * k)) :=
  (hasSum_mathieuExpSeriesMinus hlam ha).unique <|
    (mathieuExpSeries_eq_hypergeom_linear_comb k c D hD ha
      (by rw [norm_neg]; exact norm_exp_neg_ofReal_lt_one hlam) hpoly).congr_fun
      fun n ↦ mathieuExpTermMinus_natCast k a lam n

private lemma sym_poly_one {u v p : ℂ} (h1 : u + v = 2 * p) (_ : u * v = p) :
    ∑ j : Fin 1, (![1] : Fin 1 → ℂ) j * (u ^ (j.val + 1) + v ^ (j.val + 1)) = 2 * p ^ 1 := by
  rw [Fin.sum_univ_one]; simp [h1]

private lemma sym_poly_two {u v p : ℂ} (h1 : u + v = 2 * p) (h2 : u * v = p) :
    ∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j * (u ^ (j.val + 1) + v ^ (j.val + 1)) = 4 * p ^ 2 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc 1 * (u ^ (0 + 1) + v ^ (0 + 1)) + 1 * (u ^ (1 + 1) + v ^ (1 + 1))
      = (u + v) + ((u + v) ^ 2 - 2 * (u * v)) := by ring
    _ = 4 * p ^ 2 := by rw [h1, h2]; ring

private lemma sym_poly_three {u v p : ℂ} (h1 : u + v = 2 * p) (h2 : u * v = p) :
    ∑ j : Fin 3, (![3, 3, 2] : Fin 3 → ℂ) j * (u ^ (j.val + 1) + v ^ (j.val + 1)) =
      16 * p ^ 3 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  calc 3 * (u ^ (0 + 1) + v ^ (0 + 1)) + 3 * (u ^ (1 + 1) + v ^ (1 + 1)) +
          2 * (u ^ (2 + 1) + v ^ (2 + 1))
      = 3 * (u + v) + 3 * ((u + v) ^ 2 - 2 * (u * v)) +
          2 * ((u + v) ^ 3 - 3 * (u * v) * (u + v)) := by ring
    _ = 16 * p ^ 3 := by rw [h1, h2]; ring

private lemma sym_poly_four {u v p : ℂ} (h1 : u + v = 2 * p) (h2 : u * v = p) :
    ∑ j : Fin 4, (![5, 5, 4, 2] : Fin 4 → ℂ) j * (u ^ (j.val + 1) + v ^ (j.val + 1)) =
      32 * p ^ 4 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  calc 5 * (u ^ (0 + 1) + v ^ (0 + 1)) + 5 * (u ^ (1 + 1) + v ^ (1 + 1)) +
          4 * (u ^ (2 + 1) + v ^ (2 + 1)) + 2 * (u ^ (3 + 1) + v ^ (3 + 1))
      = 5 * (u + v) + 5 * ((u + v) ^ 2 - 2 * (u * v)) +
          4 * ((u + v) ^ 3 - 3 * (u * v) * (u + v)) +
          2 * ((u + v) ^ 4 - 4 * (u * v) * (u + v) ^ 2 + 2 * (u * v) ^ 2) := by ring
    _ = 32 * p ^ 4 := by rw [h1, h2]; ring

private lemma sym_poly_five {u v p : ℂ} (h1 : u + v = 2 * p) (h2 : u * v = p) :
    ∑ j : Fin 5, (![35, 35, 30, 20, 8] : Fin 5 → ℂ) j * (u ^ (j.val + 1) + v ^ (j.val + 1)) =
      256 * p ^ 5 := by
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  calc 35 * (u ^ (0 + 1) + v ^ (0 + 1)) + 35 * (u ^ (1 + 1) + v ^ (1 + 1)) +
          30 * (u ^ (2 + 1) + v ^ (2 + 1)) + 20 * (u ^ (3 + 1) + v ^ (3 + 1)) +
          8 * (u ^ (4 + 1) + v ^ (4 + 1))
      = 35 * (u + v) + 35 * ((u + v) ^ 2 - 2 * (u * v)) +
          30 * ((u + v) ^ 3 - 3 * (u * v) * (u + v)) +
          20 * ((u + v) ^ 4 - 4 * (u * v) * (u + v) ^ 2 + 2 * (u * v) ^ 2) +
          8 * ((u + v) ^ 5 - 5 * (u * v) * (u + v) ^ 3 + 5 * (u * v) ^ 2 * (u + v)) := by ring
    _ = 256 * p ^ 5 := by rw [h1, h2]; ring

/-- Closed-form generalized hypergeometric evaluation of $S_1^+(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesPlus_one {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus 1 a lam =
      mathieuHypergeomSym 1 a (Complex.exp (-(lam : ℂ))) / (2 * a ^ 2) := by
  simpa [Fin.sum_univ_one] using
    mathieuExpSeriesPlus_natCast_eq 1 ![1] 2 two_ne_zero hlam ha fun _ _ _ ↦ sym_poly_one

/-- Closed-form generalized hypergeometric evaluation of $S_1^-(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesMinus_one {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus 1 a lam =
      mathieuHypergeomSym 1 a (-Complex.exp (-(lam : ℂ))) / (2 * a ^ 2) := by
  simpa [Fin.sum_univ_one] using
    mathieuExpSeriesMinus_natCast_eq 1 ![1] 2 two_ne_zero hlam ha fun _ _ _ ↦ sym_poly_one

/-- Closed-form generalized hypergeometric evaluation of $S_2^+(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesPlus_two {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus 2 a lam =
      (mathieuHypergeomSym 1 a (Complex.exp (-(lam : ℂ))) +
        mathieuHypergeomSym 2 a (Complex.exp (-(lam : ℂ)))) / (4 * a ^ 4) := by
  simpa [Fin.sum_univ_two] using
    mathieuExpSeriesPlus_natCast_eq 2 ![1, 1] 4 (by norm_num) hlam ha fun _ _ _ ↦ sym_poly_two

/-- Closed-form generalized hypergeometric evaluation of $S_2^-(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesMinus_two {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus 2 a lam =
      (mathieuHypergeomSym 1 a (-Complex.exp (-(lam : ℂ))) +
        mathieuHypergeomSym 2 a (-Complex.exp (-(lam : ℂ)))) / (4 * a ^ 4) := by
  simpa [Fin.sum_univ_two] using
    mathieuExpSeriesMinus_natCast_eq 2 ![1, 1] 4 (by norm_num) hlam ha fun _ _ _ ↦ sym_poly_two

/-- Closed-form generalized hypergeometric evaluation of $S_3^+(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesPlus_three {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus 3 a lam =
      (3 * mathieuHypergeomSym 1 a (Complex.exp (-(lam : ℂ))) +
        3 * mathieuHypergeomSym 2 a (Complex.exp (-(lam : ℂ))) +
        2 * mathieuHypergeomSym 3 a (Complex.exp (-(lam : ℂ)))) / (16 * a ^ 6) := by
  simpa [Fin.sum_univ_three] using
    mathieuExpSeriesPlus_natCast_eq 3 ![3, 3, 2] 16 (by norm_num) hlam ha fun _ _ _ ↦
      sym_poly_three

/-- Closed-form generalized hypergeometric evaluation of $S_3^-(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesMinus_three {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus 3 a lam =
      (3 * mathieuHypergeomSym 1 a (-Complex.exp (-(lam : ℂ))) +
        3 * mathieuHypergeomSym 2 a (-Complex.exp (-(lam : ℂ))) +
        2 * mathieuHypergeomSym 3 a (-Complex.exp (-(lam : ℂ)))) / (16 * a ^ 6) := by
  simpa [Fin.sum_univ_three] using
    mathieuExpSeriesMinus_natCast_eq 3 ![3, 3, 2] 16 (by norm_num) hlam ha fun _ _ _ ↦
      sym_poly_three

/-- Closed-form generalized hypergeometric evaluation of $S_4^+(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesPlus_four {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus 4 a lam =
      (5 * mathieuHypergeomSym 1 a (Complex.exp (-(lam : ℂ))) +
        5 * mathieuHypergeomSym 2 a (Complex.exp (-(lam : ℂ))) +
        4 * mathieuHypergeomSym 3 a (Complex.exp (-(lam : ℂ))) +
        2 * mathieuHypergeomSym 4 a (Complex.exp (-(lam : ℂ)))) / (32 * a ^ 8) := by
  have h := mathieuExpSeriesPlus_natCast_eq 4 ![5, 5, 4, 2] 32 (by norm_num) hlam ha
    fun _ _ _ ↦ sym_poly_four
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, h, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, add_assoc]

/-- Closed-form generalized hypergeometric evaluation of $S_4^-(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesMinus_four {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus 4 a lam =
      (5 * mathieuHypergeomSym 1 a (-Complex.exp (-(lam : ℂ))) +
        5 * mathieuHypergeomSym 2 a (-Complex.exp (-(lam : ℂ))) +
        4 * mathieuHypergeomSym 3 a (-Complex.exp (-(lam : ℂ))) +
        2 * mathieuHypergeomSym 4 a (-Complex.exp (-(lam : ℂ)))) / (32 * a ^ 8) := by
  have h := mathieuExpSeriesMinus_natCast_eq 4 ![5, 5, 4, 2] 32 (by norm_num) hlam ha
    fun _ _ _ ↦ sym_poly_four
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, h, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, add_assoc]

/-- Closed-form generalized hypergeometric evaluation of $S_5^+(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesPlus_five {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus 5 a lam =
      (35 * mathieuHypergeomSym 1 a (Complex.exp (-(lam : ℂ))) +
        35 * mathieuHypergeomSym 2 a (Complex.exp (-(lam : ℂ))) +
        30 * mathieuHypergeomSym 3 a (Complex.exp (-(lam : ℂ))) +
        20 * mathieuHypergeomSym 4 a (Complex.exp (-(lam : ℂ))) +
        8 * mathieuHypergeomSym 5 a (Complex.exp (-(lam : ℂ)))) / (256 * a ^ 10) := by
  have h := mathieuExpSeriesPlus_natCast_eq 5 ![35, 35, 30, 20, 8] 256 (by norm_num) hlam ha
    fun _ _ _ ↦ sym_poly_five
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, h, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, add_assoc]

/-- Closed-form generalized hypergeometric evaluation of $S_5^-(a; \lambda)$ for $\lambda > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem mathieuExpSeriesMinus_five {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus 5 a lam =
      (35 * mathieuHypergeomSym 1 a (-Complex.exp (-(lam : ℂ))) +
        35 * mathieuHypergeomSym 2 a (-Complex.exp (-(lam : ℂ))) +
        30 * mathieuHypergeomSym 3 a (-Complex.exp (-(lam : ℂ))) +
        20 * mathieuHypergeomSym 4 a (-Complex.exp (-(lam : ℂ))) +
        8 * mathieuHypergeomSym 5 a (-Complex.exp (-(lam : ℂ)))) / (256 * a ^ 10) := by
  have h := mathieuExpSeriesMinus_natCast_eq 5 ![35, 35, 30, 20, 8] 256 (by norm_num) hlam ha
    fun _ _ _ ↦ sym_poly_five
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, h, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, add_assoc]

/-! ### 6. Branch-Point Integrals $H_\mu^\pm(a; \lambda)$ -/

/-- The alternating branch-point integral
$H_\mu^-(a; \lambda) = a^{1 - 2\mu} \int_0^1 \frac{\sin(\lambda a t)}{\sinh(\pi a t)}
\frac{dt}{(1 - t^2)^\mu}$. -/
noncomputable def branchIntegralMinus (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  a ^ ((1 - 2 * μ : ℝ) : ℂ) *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
        Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
        (((1 - t ^ 2) ^ μ : ℝ) : ℂ)

theorem branchIntegralMinus_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    branchIntegralMinus μ a lam =
      a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
            (((1 - t ^ 2) ^ μ : ℝ) : ℂ) := rfl

/-- The non-alternating branch-point integral
$H_\mu^+(a; \lambda) = a^{1 - 2\mu} \int_0^1 e^{-\pi a t}
\frac{\sin(\lambda a t)}{\sinh(\pi a t)} \frac{dt}{(1 - t^2)^\mu}$. -/
noncomputable def branchIntegralPlus (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  a ^ ((1 - 2 * μ : ℝ) : ℂ) *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
        (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
        (((1 - t ^ 2) ^ μ : ℝ) : ℂ)

theorem branchIntegralPlus_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    branchIntegralPlus μ a lam =
      a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
            (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
            (((1 - t ^ 2) ^ μ : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem branchIntegralMinus_zero_right (μ : ℝ) (a : ℂ) :
    branchIntegralMinus μ a 0 = 0 := by
  simp [branchIntegralMinus_def]

@[simp, grind =]
theorem branchIntegralPlus_zero_right (μ : ℝ) (a : ℂ) :
    branchIntegralPlus μ a 0 = 0 := by
  simp [branchIntegralPlus_def]

/-- Real-parameter bridge for $H_\mu^-(a; \lambda)$ when $a > 0$. -/
theorem branchIntegralMinus_ofReal (μ : ℝ) {a : ℝ} (ha : 0 < a) (lam : ℝ) :
    branchIntegralMinus μ (a : ℂ) lam =
      ((a ^ (1 - 2 * μ) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (Real.sin (lam * a * t) / Real.sinh (Real.pi * a * t)) /
            (1 - t ^ 2) ^ μ : ℝ) : ℂ) := by
  rw [branchIntegralMinus_def, ← Complex.ofReal_cpow ha.le, Complex.ofReal_mul,
    ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  push_cast; rfl

/-- Real-parameter bridge for $H_\mu^+(a; \lambda)$ when $a > 0$. -/
theorem branchIntegralPlus_ofReal (μ : ℝ) {a : ℝ} (ha : 0 < a) (lam : ℝ) :
    branchIntegralPlus μ (a : ℂ) lam =
      ((a ^ (1 - 2 * μ) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          Real.exp (-Real.pi * a * t) *
            (Real.sin (lam * a * t) / Real.sinh (Real.pi * a * t)) /
            (1 - t ^ 2) ^ μ : ℝ) : ℂ) := by
  rw [branchIntegralPlus_def, ← Complex.ofReal_cpow ha.le, Complex.ofReal_mul,
    ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  push_cast; rfl

private lemma sinh_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : Complex.sinh w ≠ 0 := by
  intro h0
  rw [Complex.sinh, div_eq_zero_iff] at h0
  rcases h0 with hexp | htwo
  · have hn : ‖Complex.exp w‖ = ‖Complex.exp (-w)‖ := by rw [sub_eq_zero.mp hexp]
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Real.exp_eq_exp] at hn
    linarith
  · exact two_ne_zero htwo

/-- Nonvanishing of $\sinh(\pi a t)$ for $a \in \Sigma_{\pi / 2}$ and $t > 0$. -/
theorem sinh_pi_mul_ofReal_ne_zero {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) {t : ℝ} (ht : 0 < t) :
    Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) ≠ 0 := by
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  refine sinh_ne_zero_of_re_pos ?_
  have hrew : ((Real.pi : ℂ) * a * (t : ℂ)).re = Real.pi * a.re * t := by simp [Complex.mul_re]
  rw [hrew]
  exact mul_pos (mul_pos Real.pi_pos hre) ht

/-- Right-hand limit $\lim_{t \to 0^+} \sin(\lambda a t) / \sinh(\pi a t) = \lambda / \pi$ for
$a \in \Sigma_{\pi / 2}$. -/
theorem tendsto_sin_div_sinh_nhdsWithin_Ioi {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) :
    Tendsto (fun t : ℝ ↦ Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
      Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))
      (𝓝[>] 0) (𝓝 ((lam : ℂ) / (Real.pi : ℂ))) := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_sin_slope : Tendsto (fun z : ℂ ↦ z⁻¹ * Complex.sin z) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field] using (Complex.hasDerivAt_sin 0).tendsto_slope_zero
  have h_sinh_slope : Tendsto (fun z : ℂ ↦ z⁻¹ * Complex.sinh z) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field] using (Complex.hasDerivAt_sinh 0).tendsto_slope_zero
  have h_map_pi : Tendsto (fun t : ℝ ↦ (Real.pi : ℂ) * a * (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ (Real.pi : ℂ) * a * (t : ℂ)) :=
        continuous_const.mul Complex.continuous_ofReal
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_ne_zero (mul_ne_zero hpi0 ha0) (Complex.ofReal_ne_zero.mpr ht.ne')
  have h_den : Tendsto
      (fun t : ℝ ↦ ((Real.pi : ℂ) * a * (t : ℂ))⁻¹ *
        Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) (𝓝[>] 0) (𝓝 1) :=
    h_sinh_slope.comp h_map_pi
  have h_num : Tendsto
      (fun t : ℝ ↦ (t : ℂ)⁻¹ * Complex.sin ((lam : ℂ) * a * (t : ℂ)))
      (𝓝[>] 0) (𝓝 ((lam : ℂ) * a)) := by
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp
    · have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
      have h_map_lam : Tendsto (fun t : ℝ ↦ (lam : ℂ) * a * (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ ↦ (lam : ℂ) * a * (t : ℂ)) :=
            continuous_const.mul Complex.continuous_ofReal
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact mul_ne_zero (mul_ne_zero hlam_c ha0) (Complex.ofReal_ne_zero.mpr ht.ne')
      have h1 := (h_sin_slope.comp h_map_lam).const_mul ((lam : ℂ) * a)
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hne : (lam : ℂ) * a ≠ 0 := mul_ne_zero hlam_c ha0
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      dsimp only [Function.comp_apply]
      field_simp [hne, ht_c]
  have h_den' : Tendsto
      (fun t : ℝ ↦ (t : ℂ)⁻¹ * Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * a)) := by
    have h1 := h_den.const_mul ((Real.pi : ℂ) * a)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hne : (Real.pi : ℂ) * a ≠ 0 := mul_ne_zero hpi0 ha0
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [hne, ht_c]
  have hquot := h_num.div h_den' (mul_ne_zero hpi0 ha0)
  rw [mul_div_mul_right _ _ ha0] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_div_mul_left _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))

private lemma exists_continuous_extension_sin_div_sinh {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        g t = Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦
    if t ≤ 0 then (lam : ℂ) / (Real.pi : ℂ)
    else Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
      Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))
  refine ⟨g, ?_, fun t ht ↦ by simp [g, not_le.mpr ht.1]⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hlim_gt : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
      have h0 : g 0 = (lam : ℂ) / (Real.pi : ℂ) := by simp [g]
      rw [h0]
      refine (tendsto_sin_div_sinh_nhdsWithin_Ioi ha lam).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp [g, not_le.mpr hx]
    have hlim_le : Tendsto g (𝓝[≤] 0) (𝓝 (g 0)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x ≤ 0)
        simp [g, hx]
    have hcont0 : ContinuousAt g 0 := by
      rw [ContinuousAt, ← nhdsWithin_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
      exact hlim_le.sup hlim_gt
    exact hcont0.continuousWithinAt
  · have hcont_pos : ContinuousAt
        (fun x : ℝ ↦ Complex.sin ((lam : ℂ) * a * (x : ℂ)) /
          Complex.sinh ((Real.pi : ℂ) * a * (x : ℂ))) t := by
      refine ContinuousAt.div ?_ ?_ (sinh_pi_mul_ofReal_ne_zero ha ht_pos)
      · exact Complex.continuous_sin.continuousAt.comp
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      · exact Complex.continuous_sinh.continuousAt.comp
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    refine (hcont_pos.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds ht_pos] with x hx
    simp [g, not_le.mpr hx]

private lemma integrableOn_Ioo_one_sub_sq_rpow_neg {μ : ℝ} (hμ : μ < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ)) (Set.Ioo 0 1) := by
  have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-μ)) (Set.Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa using h1.symm.comp_sub_left 1
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦ ?_
    dsimp only [Pi.sub_apply]
    exact Or.inl (by nlinarith [ht.1, ht.2])
  set C : ℝ := max 1 (2 ^ (-μ))
  refine (hint_sub.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hadd_pos : 0 < 1 + t := by linarith [ht.1]
  have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hfac : (1 - t ^ 2) ^ (-μ) = (1 + t) ^ (-μ) * (1 - t) ^ (-μ) := by
    rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow hadd_pos.le hsub_pos.le]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _), hfac]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub_pos.le _)
  rcases le_or_gt 0 (-μ) with hneg | hneg
  · exact (Real.rpow_le_rpow hadd_pos.le (by linarith [ht.2]) hneg).trans (le_max_right _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hneg.le).trans_eq
      (Real.rpow_zero _)).trans (le_max_left _ _)

/-- Integrability of the integrand of $H_\mu^-(a; \lambda)$ on $(0, 1)$ for $\mu < 1$ and
$a \in \Sigma_{\pi / 2}$. -/
theorem integrableOn_branchIntegralMinus_integrand {μ : ℝ} {a : ℂ} (lam : ℝ)
    (hμ : μ < 1) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    IntegrableOn
      (fun t : ℝ ↦
        (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (Set.Ioo 0 1) := by
  obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_extension_sin_div_sinh ha lam
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hmeas_num : ContinuousOn
      (fun t : ℝ ↦ Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
        Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) (Set.Ioo 0 1) :=
    (Complex.continuous_sin.comp_continuousOn
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).div
      (Complex.continuous_sinh.comp_continuousOn
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))
      fun _ ht ↦ sinh_pi_mul_ofReal_ne_zero ha ht.1
  have hmeas_den : ContinuousOn (fun t : ℝ ↦ (((1 - t ^ 2) ^ μ : ℝ) : ℂ)) (Set.Ioo 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦ by
        dsimp only [Pi.sub_apply]
        exact Or.inl (by nlinarith [ht.1, ht.2])
  have hmeas := hmeas_num.div hmeas_den fun t ht ↦
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) μ).ne'
  refine ((integrableOn_Ioo_one_sub_sq_rpow_neg hμ).const_mul (max M 0)).mono'
    (hmeas.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [norm_div, ← hg_eq t ⟨ht.1, ht.2.le⟩, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hsq_pos μ).le, div_eq_mul_inv,
    ← Real.rpow_neg hsq_pos.le]
  exact mul_le_mul_of_nonneg_right
    ((hM t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left M 0)) (Real.rpow_nonneg hsq_pos.le _)

/-- Integrability of the integrand of $H_\mu^+(a; \lambda)$ on $(0, 1)$ for $\mu < 1$ and
$a \in \Sigma_{\pi / 2}$. -/
theorem integrableOn_branchIntegralPlus_integrand {μ : ℝ} {a : ℂ} (lam : ℝ)
    (hμ : μ < 1) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    IntegrableOn
      (fun t : ℝ ↦
        Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (Set.Ioo 0 1) := by
  have hint := integrableOn_branchIntegralMinus_integrand (μ := μ) lam hμ ha
  have hcont_exp : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)))
      (Set.Ioo 0 1) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  refine Integrable.mono' hint.norm ?_ ?_
  · refine ((hcont_exp.aestronglyMeasurable measurableSet_Ioo).mul hint.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun t ↦ (mul_div_assoc _ _ _).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [mul_div_assoc, norm_mul]
    have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
    have hexp_le : ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have hrew : (-(Real.pi : ℂ) * a * (t : ℂ)).re = -(Real.pi * a.re * t) := by
        simp [Complex.mul_re]
      rw [hrew]
      linarith [mul_pos (mul_pos Real.pi_pos hre) ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le

end Papers.arxiv_2111_09623
