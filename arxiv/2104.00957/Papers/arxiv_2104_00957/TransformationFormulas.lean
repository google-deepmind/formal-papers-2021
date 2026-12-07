module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "A note on some infinite sums of
   Hurwitz zeta functions", arXiv:2104.00957, https://arxiv.org/abs/2104.00957. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00957.Asymptotics
public import Papers.arxiv_2104_00957.ClosedFormSums

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Parameter-Inversion Transformation Formulas for Hurwitz Zeta Sums

This module formalizes in Lean with standard Lean axioms the parameter-inversion transformation
formulas Eqs. (4.2) and (4.3) and their $b = a$ corollaries from Section 4 of R. B. Paris,
*"A note on some infinite sums of Hurwitz zeta functions"*, arXiv:2104.00957v2.

## Main declarations

- `Papers.arxiv_2104_00957.kappaParam`, `kappaParam_eq`, `kappaParam_eq_integral`: Eq. (4.2)
  (`main.tex` lines 263–271).
- `Papers.arxiv_2104_00957.kappaParamTilde`, `tendsto_sum_range_kappaParamTilde`,
  `kappaParamTilde_integral_eq`, `summable_kappaParamTilde`, `kappaParamTilde_eq`,
  `kappaParamTilde_eq_of_two_lt_re`: Eq. (4.3) (`main.tex` lines 273–282).
- `Papers.arxiv_2104_00957.tsum_hurwitzZeta_mul_nat_succ`,
  `tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_mul_nat_succ`,
  `tsum_neg_one_pow_mul_hurwitzZeta_mul_nat_succ`: $b = a$ corollaries (`main.tex` lines 285–287).
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2104_00957

private lemma ne_neg_natCast_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) : α ≠ -(n : ℂ) :=
  fun hn ↦ by linarith [show α.re = -(n : ℝ) by simpa using congrArg Complex.re hn,
    Nat.cast_nonneg (α := ℝ) n]

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (z s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne s 0 with rfl | hs <;> simp [zero_cpow, *]
  · have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0,
      cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hr hz,
      Complex.ofReal_log hr.le, add_mul]

private lemma norm_cpow_le_of_re_pos {z : ℂ} (hz : 0 < z.re) (s : ℂ) :
    ‖z ^ s‖ ≤ ‖z‖ ^ s.re * Real.exp (π * |s.im|) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [norm_cpow_of_ne_zero hz0, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg z) _)
  calc -(arg z * s.im) ≤ |-(arg z * s.im)| := le_abs_self _
    _ = |arg z| * |s.im| := by rw [abs_neg, abs_mul]
    _ ≤ π * |s.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)

/-! ### Non-alternating linear-shift sum: Eq. (4.2) -/

/-- The shifted Hurwitz zeta sum $\kappa(s; a, b) = \sum_{k=0}^{\infty} \zeta(s, ka + b)$. -/
noncomputable def kappaParam (s : ℂ) (a b : ℝ) : ℂ :=
  ∑' k : ℕ, hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)

/-- Definitional unfolding of `kappaParam`. -/
theorem kappaParam_def (s : ℂ) (a b : ℝ) :
    kappaParam s a b = ∑' k : ℕ, hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ) := by rfl

private lemma summable_linear_shift_cpow_prod {s : ℂ} (hs : 2 < s.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Summable (fun p : ℕ × ℕ ↦ 1 / (((p.1 : ℝ) + (p.2 : ℝ) * a + b : ℝ) : ℂ) ^ s) := by
  let c : ℝ := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  refine Summable.of_norm_bounded ((summable_shift_rpow_prod (div_pos hb hc) hs).mul_left
      (c ^ (-s.re))) fun p ↦ ?_
  have hpos1 : 0 < (p.1 : ℝ) + (p.2 : ℝ) * a + b := by positivity
  have hle : c * ((p.1 : ℝ) + (p.2 : ℝ) + b / c) ≤ (p.1 : ℝ) + (p.2 : ℝ) * a + b := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 a) (Nat.cast_nonneg (α := ℝ) p.1)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 a) (Nat.cast_nonneg (α := ℝ) p.2)
    linarith [mul_div_cancel₀ b hc.ne']
  rw [one_div, norm_inv, norm_cpow_eq_rpow_re_of_pos hpos1, ← Real.rpow_neg hpos1.le]
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)).trans_eq
    (Real.mul_rpow hc.le (by positivity))

/-- Summability of $\sum_{k=0}^{\infty} \zeta(s, ka + b)$ ($a, b > 0$, $\mathrm{Re}(s) > 2$). -/
theorem summable_hurwitzZeta_mul_add {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun k : ℕ ↦ hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) := by
  simpa using summable_pow_mul_hurwitzZeta_add 0 ha hb (by simpa using hs)

/-- Summability of $\sum_{n=0}^{\infty} \zeta(s, (n + b)/a)$ for $a, b > 0$ and
$\mathrm{Re}(s) > 2$. -/
theorem summable_hurwitzZeta_add_div {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n : ℕ ↦ hurwitzZeta s ((((n : ℝ) + b) / a : ℝ) : ℂ)) :=
  (summable_hurwitzZeta_mul_add hs (one_div_pos.mpr ha) (div_pos hb ha)).congr fun n ↦ by
    congr 2; ring

/-- Transformation formula Eq. (4.2): $\kappa(s; a, b) = \sum_{k=0}^{\infty} \zeta(s, ka + b) =
a^{-s} \sum_{n=0}^{\infty} \zeta\bigl(s, \frac{n + b}{a}\bigr)$ for $a, b > 0$ and
$\mathrm{Re}(s) > 2$. -/
theorem kappaParam_eq {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kappaParam s a b =
      (a : ℂ) ^ (-s) * ∑' n : ℕ, hurwitzZeta s ((((n : ℝ) + b) / a : ℝ) : ℂ) := by
  have hs1 : 1 < s.re := by linarith
  have hprod := summable_linear_shift_cpow_prod hs ha hb
  have hrow : ∀ k : ℕ, hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ) =
      ∑' n : ℕ, 1 / (((n : ℝ) + (k : ℝ) * a + b : ℝ) : ℂ) ^ s := fun k ↦ by
    have hp : 0 < (((k : ℝ) * a + b : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
    rw [hurwitzZeta_eq_tsum hs1 (ne_neg_natCast_of_re_pos hp)]
    exact tsum_congr fun n ↦ by push_cast; ring_nf
  have hcol : ∀ n : ℕ, (a : ℂ) ^ (-s) * hurwitzZeta s ((((n : ℝ) + b) / a : ℝ) : ℂ) =
      ∑' k : ℕ, 1 / (((n : ℝ) + (k : ℝ) * a + b : ℝ) : ℂ) ^ s := fun n ↦ by
    have hp : 0 < ((((n : ℝ) + b) / a : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
    rw [hurwitzZeta_eq_tsum hs1 (ne_neg_natCast_of_re_pos hp), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k : ℂ) + ((((n : ℝ) + b) / a : ℝ) : ℂ)) =
        (((k : ℝ) + ((n : ℝ) + b) / a : ℝ) : ℂ) by push_cast; rfl,
      one_div, ← cpow_neg, cpow_neg, one_div,
      show (((n : ℝ) + (k : ℝ) * a + b : ℝ) : ℂ) =
        ((a : ℝ) : ℂ) * (((k : ℝ) + ((n : ℝ) + b) / a : ℝ) : ℂ) by
          push_cast; field_simp [ha.ne']; ring,
      ofReal_mul_cpow ha, cpow_neg, mul_inv]
  rw [kappaParam_def, tsum_congr hrow,
    (hprod.tsum_comm' (fun n ↦ hprod.prod_factor n) (fun k ↦ hprod.prod_symm.prod_factor k)),
    tsum_congr fun n ↦ (hcol n).symm, tsum_mul_left]

/-- Integral representation $\kappa(s; a, b) = \frac{1}{\Gamma(s)} \int_0^\infty
\frac{x^{s-1} e^{-bx}}{(1 - e^{-x})(1 - e^{-ax})}\,dx$ for $a, b > 0$ and
$\mathrm{Re}(s) > 2$. -/
theorem kappaParam_eq_integral {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 - Complex.exp (-(a : ℂ) * (x : ℂ)))))
      (Ioi (0 : ℝ)) ∧
    kappaParam s a b = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 - Complex.exp (-(a : ℂ) * (x : ℂ)))) := by
  have hs1 : 1 < s.re := by linarith
  have hs0 : 0 < s.re := by linarith
  let F : ℕ → ℝ → ℂ := fun k x ↦ (x : ℂ) ^ (s - 1) *
    Complex.exp (-(((k : ℝ) * a + b : ℝ) : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ)))
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    integrableOn_hurwitzKernel hs1 (by rw [ofReal_re]; positivity)
  let g : ℕ × ℕ → ℝ := fun p ↦ Real.Gamma s.re * ((p.1 : ℝ) + (p.2 : ℝ) * a + b) ^ (-s.re)
  have hg_prod : Summable g := ((summable_linear_shift_cpow_prod hs ha hb).norm.mul_left
      (Real.Gamma s.re)).congr fun p ↦ by
    have hpos : 0 < (p.1 : ℝ) + (p.2 : ℝ) * a + b := by positivity
    dsimp [g]; rw [one_div, norm_inv, norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_neg hpos.le]
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F k x‖) := by
    have hrow : ∀ k : ℕ, (∫ x in Ioi (0 : ℝ), ‖F k x‖) = ∑' n : ℕ, g (n, k) := fun k ↦ by
      have hcongr : EqOn (fun x : ℝ ↦ ‖F k x‖)
          (fun x : ℝ ↦ ∑' n : ℕ, x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) * a + b) * x)))
          (Ioi (0 : ℝ)) := fun x hx ↦ by
        have hxpos : 0 < x := mem_Ioi.mp hx
        have hexp_pos : 0 < 1 - Real.exp (-x) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))
        dsimp [F]
        rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re,
          Complex.norm_exp,
          show (-(((k : ℝ) * a + b : ℝ) : ℂ) * (x : ℂ)).re = -(((k : ℝ) * a + b) * x) by
            simp; ring,
          show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
        have hm := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))).mul_left
          (x ^ (s.re - 1) * Real.exp (-(((k : ℝ) * a + b) * x)))
        rw [← div_eq_mul_inv] at hm
        exact (hm.congr_fun fun n ↦ by
          rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring).tsum_eq.symm
      have hint_eq : ∀ n : ℕ,
          (∫ x in Ioi (0 : ℝ), x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) * a + b) * x))) =
            g (n, k) := fun n ↦ by
        have hpos : 0 < (n : ℝ) + (k : ℝ) * a + b := by positivity
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div, Real.inv_rpow hpos.le,
          ← Real.rpow_neg hpos.le, mul_comm]
      have hG_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
          ‖x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) * a + b) * x))‖) :=
        (hg_prod.prod_symm.prod_factor k).congr fun n ↦ by
          rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ Real.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_nonneg _)),
            hint_eq n]; rfl
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← integral_tsum_of_summable_integral_norm
        (fun n ↦ TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 (by positivity)) hG_sum]
      exact tsum_congr hint_eq
    simp_rw [hrow]; exact hg_prod.prod_symm.prod
  have hpw : EqOn (fun x : ℝ ↦ ∑' k : ℕ, F k x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 - Complex.exp (-(a : ℂ) * (x : ℂ)))))
      (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-(a : ℂ) * (x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, show (-(a : ℂ) * (x : ℂ)).re = -(a * x) by simp]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hx))
    have hm := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
      ((x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ))))
    rw [← div_eq_mul_inv, div_div] at hm
    refine (hm.congr_fun fun k ↦ ?_).tsum_eq; dsimp [F]
    rw [div_mul_eq_mul_div, mul_assoc ((x : ℂ) ^ (s - 1)), ← Complex.exp_nat_mul,
      ← Complex.exp_add]; congr 3; push_cast; ring
  refine ⟨(integrable_tsum_of_summable_integral_norm _ hF_int hF_sum).congr
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpw hx), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpw,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, kappaParam_def,
    show (fun k : ℕ ↦ hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) =
      fun k : ℕ ↦ (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F k x from funext fun k ↦
        hurwitzZeta_eq_integral hs1 (by rw [ofReal_re]; positivity), tsum_mul_left]

/-! ### Alternating linear-shift sum: Eq. (4.3) -/

/-- The alternating shifted Hurwitz zeta sum
$\tilde{\kappa}(s; a, b) = \sum_{k=0}^{\infty} (-1)^k \zeta(s, ka + b)$. -/
noncomputable def kappaParamTilde (s : ℂ) (a b : ℝ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)

/-- Definitional unfolding of `kappaParamTilde`. -/
theorem kappaParamTilde_def (s : ℂ) (a b : ℝ) :
    kappaParamTilde s a b =
      ∑' k : ℕ, (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ) := by rfl

private lemma norm_one_div_add_cpow_sub_step_le {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a)
    {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + (w + (a : ℂ))) ^ s‖ ≤
      (‖s‖ * a * Real.exp (π * |s.im|)) * ((n : ℝ) + w.re) ^ (-(s.re + 1)) := by
  let γ : ℝ → ℂ := fun t ↦ (n : ℂ) + w + (t : ℂ) * (a : ℂ)
  have hγ_ge : ∀ t ∈ Icc (0 : ℝ) 1, (n : ℝ) + w.re ≤ (γ t).re := fun t ht ↦ by
    simp [γ]; linarith [mul_nonneg ht.1 ha.le]
  have hγ_re : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).re := fun t ht ↦
    lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hγ_ge t ht)
  let F' : ℝ → ℂ := fun t ↦ -s * (a : ℂ) * (γ t) ^ (-s - 1)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (γ t) ^ (-s)) (F' t) t := fun t ht ↦
    ((by simpa using ((hasDerivAt_id (t : ℂ)).mul_const (a : ℂ)).const_add ((n : ℂ) + w) :
      HasDerivAt (fun z : ℂ ↦ (n : ℂ) + w + z * (a : ℂ)) (a : ℂ) (t : ℂ)).cpow_const
        (Complex.mem_slitPlane_iff.mpr (.inl (hγ_re t ht))) |>.congr_deriv
          (by dsimp [F', γ]; ring)).comp_ofReal
  have hcontF' : ContinuousOn F' (Icc (0 : ℝ) 1) := fun t ht ↦ continuousWithinAt_const.mul
    ((continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (.inl (hγ_re t ht)))).comp
      (by fun_prop : Continuous γ).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable F' volume 0 1 := hcontF'.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, F' t =
      1 / ((n : ℂ) + (w + (a : ℂ))) ^ s - 1 / ((n : ℂ) + w) ^ s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)) hint]
    simp [γ, one_div, cpow_neg, add_assoc]
  rw [← norm_neg, neg_sub, ← hftc]
  set C := (‖s‖ * a * Real.exp (π * |s.im|)) * ((n : ℝ) + w.re) ^ (-(s.re + 1))
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hint.norm
      (intervalIntegrable_const (μ := volume) (c := C)) fun t ht ↦ ?_).trans_eq (by simp))
  dsimp [F', C]
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le,
    mul_assoc (‖s‖ * a)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg s) ha.le)
  have hcp := norm_cpow_le_of_re_pos (hγ_re t ht) (-s - 1)
  rw [show (-s - 1).re = -(s.re + 1) by simp; ring, show |(-s - 1).im| = |s.im| by simp,
    mul_comm _ (Real.exp _)] at hcp
  exact hcp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) ((hγ_ge t ht).trans (Complex.re_le_norm _))
    (by linarith)) (Real.exp_nonneg _))

private lemma norm_hurwitzZeta_sub_step_le {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a)
    {w : ℂ} (hw : 0 < w.re) :
    ‖hurwitzZeta s w - hurwitzZeta s (w + (a : ℂ))‖ ≤
      (‖s‖ * a * Real.exp (π * |s.im|)) * (w.re ^ (-(s.re + 1)) + w.re ^ (-s.re) / s.re) := by
  have hwa : 0 < (w + (a : ℂ)).re := by simp; linarith
  have hdiff := (hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hw)).sub
    (hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hwa))
  have hsum_bd := (summable_rpow_neg_shift hw (by linarith : 1 < s.re + 1)).mul_left
    (‖s‖ * a * Real.exp (π * |s.im|))
  rw [← hdiff.tsum_eq]
  refine (norm_tsum_le_tsum_norm hdiff.summable.norm).trans
    (((hdiff.summable.norm.tsum_le_tsum (norm_one_div_add_cpow_sub_step_le hs ha hw)
        hsum_bd).trans_eq tsum_mul_left).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  simpa [show 1 - (s.re + 1) = -s.re by ring, add_sub_cancel_right] using
    tsum_rpow_neg_shift_le (by linarith : 1 < s.re + 1) hw

/-- Absolute summability of the inverted-parameter alternating difference series in Eq. (4.3)
for $a, b > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem summable_hurwitzZeta_add_div_sub {s : ℂ} (hs : 1 < s.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n : ℕ ↦
      hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
        hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) := by
  have hr1 : Summable (fun n : ℕ ↦ (((n : ℝ) + b) / (2 * a)) ^ (-(s.re + 1))) :=
    ((summable_rpow_neg_shift hb (by linarith : 1 < s.re + 1)).mul_left
      ((2 * a) ^ (s.re + 1))).congr fun n ↦ by
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
  have hr2 : Summable (fun n : ℕ ↦ (((n : ℝ) + b) / (2 * a)) ^ (-s.re) / s.re) :=
    ((summable_rpow_neg_shift hb hs).mul_left ((2 * a) ^ s.re / s.re)).congr fun n ↦ by
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), div_inv_eq_mul]; ring
  refine Summable.of_norm_bounded
    ((hr1.add hr2).mul_left (‖s‖ * (1 / 2) * Real.exp (π * |s.im|))) fun n ↦ ?_
  have h := norm_hurwitzZeta_sub_step_le hs (by norm_num : (0 : ℝ) < 1 / 2)
    (w := ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ)) (by rw [ofReal_re]; positivity)
  rw [ofReal_re] at h; simpa [ofReal_add] using h

/-- Partial-sum convergence of Eq. (4.3):
$\sum_{k=0}^{N-1} (-1)^k \zeta(s, ka + b) \to
(2a)^{-s} \sum_{n=0}^{\infty} \{\zeta(s, \frac{n + b}{2a}) - \zeta(s, \frac{n + b}{2a} +
\frac{1}{2})\}$ for all $a, b > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem tendsto_sum_range_kappaParamTilde {s : ℂ} (hs : 1 < s.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ))
      atTop (𝓝 ((2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)))) := by
  let T : ℕ → ℕ → ℂ := fun m n ↦
    1 / (((n : ℝ) + (2 * (m : ℝ)) * a + b : ℝ) : ℂ) ^ s -
      1 / (((n : ℝ) + (2 * (m : ℝ) + 1) * a + b : ℝ) : ℂ) ^ s
  have hT_prod : Summable (Function.uncurry T) := by
    let c : ℝ := min 1 (2 * a)
    have hc : 0 < c := lt_min zero_lt_one (by positivity)
    refine Summable.of_norm_bounded
      ((summable_shift_rpow_prod (div_pos hb hc) (by linarith : 2 < s.re + 1)).mul_left
        ((‖s‖ * a * Real.exp (π * |s.im|)) * c ^ (-(s.re + 1)))) fun p ↦ ?_
    let m := p.1; let n := p.2
    have hstep := norm_one_div_add_cpow_sub_step_le hs ha
      (w := ((2 * (m : ℝ) * a + b : ℝ) : ℂ)) (by rw [ofReal_re]; positivity) n
    have heq : 1 / ((n : ℂ) + ((2 * (m : ℝ) * a + b : ℝ) : ℂ)) ^ s -
          1 / ((n : ℂ) + (((2 * (m : ℝ) * a + b : ℝ) : ℂ) + (a : ℂ))) ^ s = T m n := by
      dsimp [T]; congr 3 <;> push_cast <;> ring
    rw [heq, ofReal_re] at hstep
    have hle_c : c * ((m : ℝ) + (n : ℝ) + b / c) ≤ (n : ℝ) + (2 * (m : ℝ) * a + b) := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 (2 * a)) (Nat.cast_nonneg (α := ℝ) n)
      have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (2 * a)) (Nat.cast_nonneg (α := ℝ) m)
      linarith [mul_div_cancel₀ b hc.ne']
    refine hstep.trans ?_; rw [mul_assoc (‖s‖ * a * Real.exp (π * |s.im|))]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by positivity) hle_c
      (by linarith)).trans_eq (Real.mul_rpow hc.le (by positivity))) (by positivity)
  have hrow : ∀ m : ℕ, (-1 : ℂ) ^ (2 * m) * hurwitzZeta s ((((2 * m : ℕ) : ℝ) * a + b : ℝ) : ℂ) +
      (-1 : ℂ) ^ (2 * m + 1) * hurwitzZeta s ((((2 * m + 1 : ℕ) : ℝ) * a + b : ℝ) : ℂ) =
      ∑' n : ℕ, T m n := fun m ↦ by
    have hp1 : 0 < ((((2 * m : ℕ) : ℝ) * a + b : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
    have hp2 : 0 < ((((2 * m + 1 : ℕ) : ℝ) * a + b : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
    rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      pow_one, neg_one_mul, ← sub_eq_add_neg,
      ← ((hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hp1)).sub
        (hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hp2))).tsum_eq]
    exact tsum_congr fun n ↦ by dsimp [T]; push_cast; ring_nf
  have hcol : ∀ n : ℕ, (2 * (a : ℂ)) ^ (-s) *
      (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
        hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) =
      ∑' m : ℕ, T m n := fun n ↦ by
    have hp1 : 0 < ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ).re := by
      rw [ofReal_re]; exact div_pos (by positivity) (by positivity)
    have hp2 : 0 < ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ).re := by
      rw [ofReal_re]; positivity
    rw [← (((hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hp1)).sub
        (hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hp2))).mul_left
      ((2 * (a : ℂ)) ^ (-s))).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hm1 : (((n : ℝ) + (2 * (m : ℝ)) * a + b : ℝ) : ℂ) =
        ((2 * a : ℝ) : ℂ) * (((m : ℂ) + ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ))) := by
      push_cast; field_simp [ha.ne']; ring
    have hm2 : (((n : ℝ) + (2 * (m : ℝ) + 1) * a + b : ℝ) : ℂ) =
        ((2 * a : ℝ) : ℂ) * (((m : ℂ) + ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ))) := by
      push_cast; field_simp [ha.ne']; ring
    dsimp [T]
    rw [hm1, hm2, ofReal_mul_cpow (by positivity), ofReal_mul_cpow (by positivity), ofReal_mul,
      ofReal_ofNat]
    simp only [cpow_neg, div_eq_mul_inv, mul_inv_rev]; ring
  have heven : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M),
      (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ))
      atTop (𝓝 ((2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)))) := by
    have hpair : ∀ M : ℕ, (∑ k ∈ Finset.range (2 * M),
        (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range M, ∑' n : ℕ, T m n := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          add_assoc, ih, hrow M, Finset.sum_range_succ]
    simp_rw [hpair]
    rw [show (2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) =
        ∑' m : ℕ, ∑' n : ℕ, T m n by
      rw [(hT_prod.tsum_comm' (fun m ↦ hT_prod.prod_factor m)
          (fun n ↦ hT_prod.prod_symm.prod_factor n)).symm,
        tsum_congr fun n ↦ (hcol n).symm, tsum_mul_left]]
    exact hT_prod.prod.hasSum.tendsto_sum_nat
  have ht0 : Tendsto (fun M : ℕ ↦ (-1 : ℂ) ^ (2 * M) *
      hurwitzZeta s ((((2 * M : ℕ) : ℝ) * a + b : ℝ) : ℂ)) atTop (𝓝 0) := by
    have harg : Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℝ) * a + b) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
        (fun M ↦ Nat.le_mul_of_pos_left M two_pos) tendsto_id)).atTop_mul_const ha).atTop_add
        tendsto_const_nhds
    simpa [Function.comp_def, pow_mul] using (tendsto_hurwitzZeta_atTop_zero hs).comp harg
  have hodd : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1),
      (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ))
      atTop (𝓝 ((2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)))) := by
    simpa only [← Finset.sum_range_succ, add_zero] using heven.add ht0
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε; obtain ⟨M₁, hM₁⟩ := heven ε hε; obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · exact hM₁ M (by omega)
  · exact hM₂ M (by omega)

/-- Laplace integral representation in Eq. (4.3):
$\frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-bx}}{(1 - e^{-x})(1 + e^{-ax})}\,dx =
(2a)^{-s} \sum_{n=0}^{\infty} \{\zeta(s, \frac{n+b}{2a}) - \zeta(s, \frac{n+b}{2a} +
\frac{1}{2})\}$ for all $a, b > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem kappaParamTilde_integral_eq {s : ℂ} (hs : 1 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(a : ℂ) * (x : ℂ)))))
      (Ioi (0 : ℝ)) ∧
    (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
          ((1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(a : ℂ) * (x : ℂ)))) =
      (2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ)) /
      (1 + Complex.exp (-(a : ℂ) * (x : ℂ)))
  have hF_norm : ∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ),
      ‖F n x‖ ≤ x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + b) * x)) := fun n x hx ↦ by
    have hxpos : 0 < x := mem_Ioi.mp hx; dsimp [F]
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re, Complex.norm_exp,
      show (-(((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ)).re = -(((n : ℝ) + b) * x) by simp; ring,
      show (1 : ℂ) + Complex.exp (-(a : ℂ) * (x : ℂ)) =
        ((1 + Real.exp (-a * x) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.exp_nonneg _))
      (by linarith [Real.exp_pos (-a * x)])
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦ by
    have hcont : ContinuousOn (F n) (Ioi (0 : ℝ)) := fun x hx ↦
      ((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
          continuous_ofReal.continuousAt).continuousWithinAt).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul continuous_ofReal)).continuousWithinAt).div
        (Continuous.continuousWithinAt (by fun_prop))
        (by rw [show (1 : ℂ) + Complex.exp (-(a : ℂ) * (x : ℂ)) =
            ((1 + Real.exp (-a * x) : ℝ) : ℂ) by push_cast; rfl]
            exact ofReal_ne_zero.mpr (by positivity))
    exact Integrable.mono'
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (r := (n : ℝ) + b) hs0 (by positivity))
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hF_norm n x hx)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_rpow_neg_shift hb hs).mul_left (Real.Gamma s.re))
    have hpos : 0 < (n : ℝ) + b := by positivity
    refine (setIntegral_mono_on (hF_int n).norm
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hpos)
      measurableSet_Ioi (hF_norm n)).trans_eq ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div, Real.inv_rpow hpos.le,
      ← Real.rpow_neg hpos.le, mul_comm]
  have hpw : EqOn (fun x : ℝ ↦ ∑' n : ℕ, F n x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(a : ℂ) * (x : ℂ)))))
      (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, neg_re, ofReal_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hm := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
      ((x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        (1 + Complex.exp (-(a : ℂ) * (x : ℂ))))
    rw [← div_eq_mul_inv, div_div, mul_comm (1 + Complex.exp (-(a : ℂ) * (x : ℂ)))] at hm
    refine (hm.congr_fun fun n ↦ ?_).tsum_eq; dsimp [F]
    rw [div_mul_eq_mul_div, mul_assoc ((x : ℂ) ^ (s - 1)), ← Complex.exp_nat_mul,
      ← Complex.exp_add]; congr 3; push_cast; ring
  refine ⟨(integrable_tsum_of_summable_integral_norm _ hF_int hF_sum).congr
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpw hx), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpw,
    (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F n x =
      (2 * (a : ℂ)) ^ (-s) * (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
        hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) := fun n ↦ by
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) *
      Complex.exp (-((((n : ℝ) + b) / a : ℝ) : ℂ) * (t : ℂ)) / (1 + Complex.exp (-(t : ℂ)))
    have hFn_eq : EqOn (F n) (fun x : ℝ ↦ (a : ℂ) ^ (1 - s) * g (a * x)) (Ioi (0 : ℝ)) := by
      intro x _; dsimp [F, g]
      rw [ofReal_mul, ofReal_mul_cpow ha, mul_div_assoc']; simp_rw [← mul_assoc]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'), show 1 - s + (s - 1) = 0 by ring,
        cpow_zero, one_mul]
      congr 2; · congr 2; push_cast; field_simp [ha.ne']
      · congr 2; ring
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 ha
    rw [mul_zero, Complex.real_smul, ofReal_inv] at hcomp
    rw [setIntegral_congr_fun measurableSet_Ioi hFn_eq, integral_const_mul, hcomp,
      ← mul_assoc ((a : ℂ) ^ (1 - s)),
      show (a : ℂ) ^ (1 - s) * (a : ℂ)⁻¹ = (a : ℂ) ^ (-s) by
        rw [← cpow_neg_one, ← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne')]; congr 1; ring,
      mul_left_comm (1 / Complex.Gamma s),
      hurwitzAltIntegral_eq hs0 (by rw [ofReal_re]; positivity), ← mul_assoc,
      mul_comm ((a : ℂ) ^ (-s)), ← ofReal_ofNat, ← ofReal_mul_cpow two_pos, ofReal_ofNat]
    congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
  rw [tsum_congr hterm, tsum_mul_left]

/-- Absolute summability of $\tilde{\kappa}(s; a, b)$ for $a, b > 0$ and $\mathrm{Re}(s) > 2$. -/
theorem summable_kappaParamTilde {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) :=
  (summable_hurwitzZeta_mul_add hs ha hb).norm.of_norm_bounded_eventually (Eventually.of_forall
    fun k ↦ by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])

/-- Topological sum form of Eq. (4.3) when the LHS alternating series is summable (which holds
unconditionally for $\mathrm{Re}(s) > 2$; for $1 < \mathrm{Re}(s) \le 2$ the series converges
conditionally via partial sums in `tendsto_sum_range_kappaParamTilde`). -/
theorem kappaParamTilde_eq {s : ℂ} (hs : 1 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ))) :
    kappaParamTilde s a b = (2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
      (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
        hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) :=
  tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat (tendsto_sum_range_kappaParamTilde hs ha hb)

/-- Unconditional transformation formula Eq. (4.3) for $\mathrm{Re}(s) > 2$ and $a, b > 0$. -/
theorem kappaParamTilde_eq_of_two_lt_re {s : ℂ} (hs : 2 < s.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    kappaParamTilde s a b = (2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
      (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
        hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) :=
  kappaParamTilde_eq (by linarith) ha hb (summable_kappaParamTilde hs ha hb)

/-! ### Section 4 Corollary ($b = a$) -/

/-- Specialization of Eq. (4.2) at $b = a$ (Section 4 Corollary):
$\sum_{k=1}^{\infty} \zeta(s, ka) = a^{-s} \sum_{n=0}^{\infty} \zeta(s, n/a + 1)$ for $a > 0$
and $\mathrm{Re}(s) > 2$. -/
theorem tsum_hurwitzZeta_mul_nat_succ {s : ℂ} (hs : 2 < s.re) {a : ℝ} (ha : 0 < a) :
    ∑' k : ℕ, hurwitzZeta s ((((k + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) =
      (a : ℂ) ^ (-s) * ∑' n : ℕ, hurwitzZeta s (((n : ℝ) / a + 1 : ℝ) : ℂ) := by
  rw [show (fun k : ℕ ↦ hurwitzZeta s ((((k + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)) =
      fun k : ℕ ↦ hurwitzZeta s (((k : ℝ) * a + a : ℝ) : ℂ) from
        funext fun k ↦ by congr 2; push_cast; ring,
    ← kappaParam_def, kappaParam_eq hs ha ha,
    show (fun n : ℕ ↦ hurwitzZeta s ((((n : ℝ) + a) / a : ℝ) : ℂ)) =
      fun n : ℕ ↦ hurwitzZeta s (((n : ℝ) / a + 1 : ℝ) : ℂ) from
        funext fun n ↦ by congr 2; field_simp [ha.ne']]

/-- Specialization of Eq. (4.3) at $b = a$ (Section 4 Corollary):
$\sum_{k=1}^{N} (-1)^{k-1} \zeta(s, ka) \to
(2a)^{-s} \sum_{n=0}^{\infty} \{\zeta(s, \frac{n}{2a} + \frac{1}{2}) - \zeta(s, \frac{n}{2a} +
1)\}$ for $a > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_mul_nat_succ {s : ℂ} (hs : 1 < s.re)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * hurwitzZeta s ((((k + 1 : ℕ) : ℝ) * a : ℝ) : ℂ))
      atTop (𝓝 ((2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s (((n : ℝ) / (2 * a) + 1 / 2 : ℝ) : ℂ) -
          hurwitzZeta s (((n : ℝ) / (2 * a) + 1 : ℝ) : ℂ)))) := by
  have heq : (fun n : ℕ ↦ hurwitzZeta s ((((n : ℝ) + a) / (2 * a) : ℝ) : ℂ) -
        hurwitzZeta s ((((n : ℝ) + a) / (2 * a) + 1 / 2 : ℝ) : ℂ)) =
      fun n : ℕ ↦ hurwitzZeta s (((n : ℝ) / (2 * a) + 1 / 2 : ℝ) : ℂ) -
        hurwitzZeta s (((n : ℝ) / (2 * a) + 1 : ℝ) : ℂ) := by
    ext n; congr 2 <;> [congr 1; congr 1] <;> [field_simp [ha.ne'];
      (field_simp [ha.ne']; ring)]
  simpa only [show (fun k : ℕ ↦ (-1 : ℂ) ^ k * hurwitzZeta s (((k : ℝ) * a + a : ℝ) : ℂ)) =
      fun k : ℕ ↦ (-1 : ℂ) ^ k * hurwitzZeta s ((((k + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) from
        funext fun k ↦ by congr 3; push_cast; ring, heq] using
    tendsto_sum_range_kappaParamTilde hs ha ha

/-- Unconditional `tsum` specialization of Eq. (4.3) at $b = a$ for $\mathrm{Re}(s) > 2$
and $a > 0$. -/
theorem tsum_neg_one_pow_mul_hurwitzZeta_mul_nat_succ {s : ℂ} (hs : 2 < s.re) {a : ℝ}
    (ha : 0 < a) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * hurwitzZeta s ((((k + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) =
      (2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s (((n : ℝ) / (2 * a) + 1 / 2 : ℝ) : ℂ) -
          hurwitzZeta s (((n : ℝ) / (2 * a) + 1 : ℝ) : ℂ)) :=
  tendsto_nhds_unique (summable_kappaParamTilde hs ha ha |>.congr (fun k ↦ by
    congr 3; push_cast; ring)).hasSum.tendsto_sum_nat
    (tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_mul_nat_succ (by linarith) ha)

end Papers.arxiv_2104_00957
