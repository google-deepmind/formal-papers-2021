module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02269.AppendixCBase
public import Papers.arxiv_2101_02269.AppendixCContour

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Appendix C: Oscillatory Integral Decomposition and Asymptotics

Formalizes the rigorous integral identities and asymptotics in Appendix C (`GreenFunction.tex`
L923–996) of Uyen Le and Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation
on the periodic domain via Mittag-Leffler's function* (`arXiv:2101.02269v2`), under standard Lean
axioms, re-exporting `AppendixCBase` and `AppendixCContour`:

- `appendix_c_I1_contour_bound`: exact contour-shift identity across the double pole at
  $z = \pi\mathrm{i}$ giving
  $I_1(a, b) - 4\pi [b\cos(\pi a) + a\sin(\pi a)]\mathrm{e}^{-\pi b} = O(\mathrm{e}^{-2\pi b})$;
- `appendix_c_I1_uniform_bound`: uniform $O(\mathrm{e}^{-2\pi b})$ remainder bound for
  $|a| \le 1/2$ and $b > 0$;
- `not_eq_C5_remainder_as_printed`: statement-discrepancy disproof of the printed
  $O(\mathrm{e}^{-3\pi b})$ remainder in Eq. (C.5) (`GreenFunction.tex` L961) at $a = 1/4$;
- `appendix_c_zero_asymptotic`: existence of a root $a(b) \in (0, 1/2)$ of $I(a, b) = 0$ for
  large $b$ and the asymptotic Eq. (C.7) $a(b) = 4\pi b^3 \mathrm{e}^{-\pi b} +
  O(b\,\mathrm{e}^{-\pi b})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

private lemma ofReal_mul_cplx_re (x y z : ℝ) :
    ((x : ℂ) * ((y : ℂ) + (z : ℂ) * Complex.I)).re = x * y := by
  simp [Complex.add_re, Complex.mul_re]

private lemma ofReal_mul_cplx_im (x y z : ℝ) :
    ((x : ℂ) * ((y : ℂ) + (z : ℂ) * Complex.I)).im = x * z := by
  simp [Complex.add_im, Complex.mul_im]

private lemma ofReal_cplx_prod_re (s g1 g2 e c1 s1 : ℝ) :
    ((s : ℂ) * ((g1 : ℂ) + (g2 : ℂ) * Complex.I) *
      ((e : ℂ) * ((c1 : ℂ) + (s1 : ℂ) * Complex.I))).re =
    e * (g1 * (s * c1) - g2 * (s * s1)) := by
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma ofReal_mul_I_cplx_im (s g2 e c1 s1 : ℝ) :
    ((s : ℂ) * ((g2 : ℂ) * Complex.I) *
      ((e : ℂ) * ((c1 : ℂ) + (s1 : ℂ) * Complex.I))).im =
    e * (s * g2 * c1) := by
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- **Appendix C exponential bound for $I_1(a, b)$ (`GreenFunction.tex` Eq. C.5 L961)**: for every
$a \in (-1, 1)$ and $b > 0$, contour deformation across the double pole at $z = \pi\mathrm{i}$
gives the exact strip-shift identity
$$I_1(a, b) - 4\pi \bigl[b \cos(\pi a) + a \sin(\pi a)\bigr]\mathrm{e}^{-\pi b}
  = \mathrm{e}^{-2\pi b}\left(\cos(2\pi a)\, I_1(a, b) - \sin(2\pi a)
    \int_0^\infty \mathrm{sech}^2(t/2)\sinh(at)\sin(bt)\,\mathrm{d}t\right),$$
and consequently
$$I_1(a, b) - 4\pi \bigl[b \cos(\pi a) + a \sin(\pi a)\bigr]\mathrm{e}^{-\pi b}
  = O\bigl(\mathrm{e}^{-2\pi b}\bigr) \quad \text{as } b \to +\infty.$$ -/
theorem appendix_c_I1_contour_bound {a : ℝ} (ha : |a| < 1) :
    (∀ {b : ℝ}, 0 < b →
      appendixCIntegralOne a b -
        4 * Real.pi * (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) *
          Real.exp (-Real.pi * b) =
      Real.exp (-2 * Real.pi * b) *
        (Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b -
          Real.sin (2 * Real.pi * a) *
            ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t))) ∧
    (fun b : ℝ ↦ appendixCIntegralOne a b -
      4 * Real.pi * (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) *
        Real.exp (-Real.pi * b))
      =O[Filter.atTop] (fun b : ℝ ↦ Real.exp (-2 * Real.pi * b)) := by
  have hch_int : IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t)) (Set.Ioi 0) :=
    by simpa using (integrable_and_tendsto_sech_sq_poly ha (fun _ ↦ 0) (fun _ ↦ 1)
      continuous_const continuous_const).1
  have hsh_int : IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh (a * t)) (Set.Ioi 0) :=
    by simpa using (integrable_and_tendsto_sech_sq_poly ha (fun _ ↦ 1) (fun _ ↦ 0)
      continuous_const continuous_const).1
  have hch_cos_int : ∀ b : ℝ,
      IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t))
        (Set.Ioi 0) := fun b ↦ by
    refine hch_int.norm.mono'
      (hch_int.aestronglyMeasurable.mul (Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hsh_sin_int : ∀ b : ℝ,
      IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t))
        (Set.Ioi 0) := fun b ↦ by
    refine hsh_int.norm.mono'
      (hsh_int.aestronglyMeasurable.mul (Real.continuous_sin.comp (continuous_const.mul
        continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have hexact : ∀ {b : ℝ}, 0 < b →
      appendixCIntegralOne a b -
        4 * Real.pi * (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) *
          Real.exp (-Real.pi * b) =
      Real.exp (-2 * Real.pi * b) *
        (Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b -
          Real.sin (2 * Real.pi * a) *
            ∫ t in Set.Ioi (0 : ℝ),
              Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)) := by
    intro b hb
    set g : ℂ → ℂ := fun z ↦ Complex.cosh ((a : ℂ) * z)
    have hg_diff : Differentiable ℂ g := by dsimp only [g]; fun_prop
    have hg_bd : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (|a| * |z.re|) := by
      intro z
      dsimp only [g]
      rw [Complex.cosh, norm_div, Complex.norm_ofNat]
      have hre1 : ((a : ℂ) * z).re = a * z.re := by simp
      have hre2 : (-((a : ℂ) * z)).re = -(a * z.re) := by simp
      have h1 : ‖Complex.exp ((a : ℂ) * z)‖ ≤ Real.exp (|a| * |z.re|) := by
        rw [Complex.norm_exp, hre1, ← abs_mul]
        exact Real.exp_le_exp.mpr (le_abs_self _)
      have h2 : ‖Complex.exp (-((a : ℂ) * z))‖ ≤ Real.exp (|a| * |z.re|) := by
        rw [Complex.norm_exp, hre2, ← abs_mul]
        exact Real.exp_le_exp.mpr (neg_le_abs _)
      have htri := norm_add_le (Complex.exp ((a : ℂ) * z)) (Complex.exp (-((a : ℂ) * z)))
      linarith
    obtain ⟨hint0, hint2pi, hdiff⟩ := contour_strip_shift_identity ha hb hg_diff hg_bd
    have hre_eq := congrArg Complex.re hdiff
    have hre0 := (Complex.reCLM.integral_comp_comm hint0).symm
    have hre2 := (Complex.reCLM.integral_comp_comm hint2pi).symm
    simp only [Complex.reCLM_apply] at hre0 hre2
    rw [Complex.sub_re, hre0, hre2] at hre_eq
    have hgp : g ((Real.pi : ℂ) * Complex.I) = ((Real.cos (Real.pi * a) : ℝ) : ℂ) := by
      dsimp only [g]
      rw [show (a : ℂ) * ((Real.pi : ℂ) * Complex.I) = ((Real.pi * a : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.cosh_mul_I, Complex.ofReal_cos]
    have hdgp : deriv g ((Real.pi : ℂ) * Complex.I) =
        ((a * Real.sin (Real.pi * a) : ℝ) : ℂ) * Complex.I := by
      have hlin : HasDerivAt (fun z : ℂ ↦ (a : ℂ) * z) (a : ℂ) ((Real.pi : ℂ) * Complex.I) := by
        simpa using (hasDerivAt_id ((Real.pi : ℂ) * Complex.I)).const_mul (a : ℂ)
      have hd : HasDerivAt g
          (Complex.sinh ((a : ℂ) * ((Real.pi : ℂ) * Complex.I)) * (a : ℂ))
          ((Real.pi : ℂ) * Complex.I) :=
        (Complex.hasDerivAt_cosh _).comp ((Real.pi : ℂ) * Complex.I) hlin
      rw [hd.deriv, show (a : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        ((Real.pi * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.ofReal_mul]
      ring
    have hrhs_re :
        (((8 * Real.pi : ℝ) : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) *
          ((b : ℂ) * g ((Real.pi : ℂ) * Complex.I) -
            Complex.I * deriv g ((Real.pi : ℂ) * Complex.I))).re =
        8 * Real.pi * Real.exp (-Real.pi * b) *
          (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) := by
      rw [hgp, hdgp]
      have hinner :
          (b : ℂ) * ((Real.cos (Real.pi * a) : ℝ) : ℂ) -
            Complex.I * (((a * Real.sin (Real.pi * a) : ℝ) : ℂ) * Complex.I) =
          ((b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a) : ℝ) : ℂ) := by
        push_cast
        calc (b : ℂ) * Complex.cos ((Real.pi : ℂ) * (a : ℂ)) -
              Complex.I * ((a : ℂ) * Complex.sin ((Real.pi : ℂ) * (a : ℂ)) * Complex.I)
            = (b : ℂ) * Complex.cos ((Real.pi : ℂ) * (a : ℂ)) -
                (a : ℂ) * Complex.sin ((Real.pi : ℂ) * (a : ℂ)) *
                  (Complex.I * Complex.I) := by ring
          _ = (b : ℂ) * Complex.cos ((Real.pi : ℂ) * (a : ℂ)) +
                (a : ℂ) * Complex.sin ((Real.pi : ℂ) * (a : ℂ)) := by
              rw [Complex.I_mul_I]; ring
      rw [hinner, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hbot_pt : ∀ t : ℝ,
        ((4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2) * g (t : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).re =
        Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t) := by
      intro t
      rw [complex_sech_kernel t]
      have hg_t : g (t : ℂ) = ((Real.cosh (a * t) : ℝ) : ℂ) := by
        dsimp only [g]; rw [← Complex.ofReal_mul, Complex.ofReal_cosh]
      have hexp_t : Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) =
          ((Real.cos (b * t) : ℝ) : ℂ) + ((Real.sin (b * t) : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (b : ℂ) * (t : ℂ) = ((b * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hg_t, hexp_t, ← Complex.ofReal_mul, ofReal_mul_cplx_re]
    have hbot_int :
        (∫ t : ℝ, ((4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2) * g (t : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).re) =
        2 * appendixCIntegralOne a b := by
      have hfeq : (fun t : ℝ ↦ ((4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2) *
          g (t : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).re) =
          fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t) :=
        funext hbot_pt
      have hint_re : Integrable
          (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)) volume := by
        rw [← hfeq]; exact hint0.re
      rw [hfeq, integral_univ_even hint_re, appendixCIntegralOne_def]
      intro t
      have hsech_even : Real.sech (-t / 2) = Real.sech (t / 2) := by
        rw [Real.sech_def, Real.sech_def, neg_div, Real.cosh_neg]
      simp [hsech_even, mul_neg]
    have htop_pt : ∀ t : ℝ,
        ((4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
          (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2) *
          g ((t : ℂ) + 2 * Real.pi * Complex.I) *
          Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I))).re =
        Real.exp (-2 * Real.pi * b) *
          (Real.cos (2 * Real.pi * a) *
              (Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)) -
            Real.sin (2 * Real.pi * a) *
              (Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t))) := by
      intro t
      rw [complex_sech_kernel_shift t, complex_exp_phase_shift b t]
      have hg_shift : g ((t : ℂ) + 2 * Real.pi * Complex.I) =
          ((Real.cosh (a * t) * Real.cos (2 * Real.pi * a) : ℝ) : ℂ) +
            ((Real.sinh (a * t) * Real.sin (2 * Real.pi * a) : ℝ) : ℂ) * Complex.I := by
        dsimp only [g]
        rw [show (a : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I) =
          ((a * t : ℝ) : ℂ) + ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      rw [hg_shift, ofReal_cplx_prod_re]
      ring
    have htop_int :
        (∫ t : ℝ, ((4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
          (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2) *
          g ((t : ℂ) + 2 * Real.pi * Complex.I) *
          Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I))).re) =
        2 * (Real.exp (-2 * Real.pi * b) *
          (Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b -
            Real.sin (2 * Real.pi * a) *
              ∫ t in Set.Ioi (0 : ℝ),
                Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t))) := by
      have hfeq : (fun t : ℝ ↦
          ((4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
            (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2) *
            g ((t : ℂ) + 2 * Real.pi * Complex.I) *
            Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I))).re) =
          fun t : ℝ ↦ Real.exp (-2 * Real.pi * b) *
            (Real.cos (2 * Real.pi * a) *
                (Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)) -
              Real.sin (2 * Real.pi * a) *
                (Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t))) :=
        funext htop_pt
      have hint_re : Integrable (fun t : ℝ ↦ Real.exp (-2 * Real.pi * b) *
          (Real.cos (2 * Real.pi * a) *
              (Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)) -
            Real.sin (2 * Real.pi * a) *
              (Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)))) volume := by
        rw [← hfeq]; exact hint2pi.re
      rw [hfeq, integral_univ_even hint_re]
      · rw [integral_const_mul, integral_sub ((hch_cos_int b).const_mul _)
          ((hsh_sin_int b).const_mul _), integral_const_mul, integral_const_mul,
          appendixCIntegralOne_def]
      · intro t
        have hsech_even : Real.sech (-t / 2) = Real.sech (t / 2) := by
          rw [Real.sech_def, Real.sech_def, neg_div, Real.cosh_neg]
        simp [hsech_even, mul_neg]
    rw [hrhs_re, hbot_int, htop_int] at hre_eq
    linarith
  refine ⟨hexact, ?_⟩
  set C₁ : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖Real.sech (t / 2) ^ 2 * Real.cosh (a * t)‖
  set C₂ : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖Real.sech (t / 2) ^ 2 * Real.sinh (a * t)‖
  refine Asymptotics.IsBigO.of_bound (C₁ + C₂) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [hexact hb, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos (-2 * Real.pi * b)), mul_comm (Real.exp (-2 * Real.pi * b))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hbd1 : |appendixCIntegralOne a b| ≤ C₁ := by
    rw [appendixCIntegralOne_def, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hch_int.norm ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hbd2 :
      |∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)| ≤
        C₂ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hsh_int.norm ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have hC1_nn : 0 ≤ C₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hC2_nn : 0 ≤ C₂ := integral_nonneg fun _ ↦ norm_nonneg _
  calc |Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b -
        Real.sin (2 * Real.pi * a) *
          ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)|
      ≤ |Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b| +
        |Real.sin (2 * Real.pi * a) *
          ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)| :=
        abs_sub _ _
    _ = |Real.cos (2 * Real.pi * a)| * |appendixCIntegralOne a b| +
        |Real.sin (2 * Real.pi * a)| *
          |∫ t in Set.Ioi (0 : ℝ),
            Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * C₁ + 1 * C₂ := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = C₁ + C₂ := by ring

/-- **Uniform exponential bound for $I_1(a, b)$ (`GreenFunction.tex` Eq. C.5)**: there exists an
absolute constant $C > 0$ such that
$$|I_1(a, b) - 4\pi [b\cos(\pi a) + a\sin(\pi a)]\mathrm{e}^{-\pi b}| \le C\mathrm{e}^{-2\pi b}$$
for all $|a| \le 1/2$ and $b > 0$. -/
theorem appendix_c_I1_uniform_bound :
    ∃ C > 0, ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ b : ℝ, 0 < b →
      |appendixCIntegralOne a b -
        4 * Real.pi * (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) *
          Real.exp (-Real.pi * b)| ≤ C * Real.exp (-2 * Real.pi * b) := by
  let dom : ℝ → ℝ := fun t ↦ 4 * Real.exp (-(1 / 2 : ℝ) * t)
  have hdom : IntegrableOn dom (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 4
  set K : ℝ := ∫ t in Set.Ioi (0 : ℝ), dom t
  have hK_nn : 0 ≤ K :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by dsimp only [dom]; positivity
  refine ⟨2 * K + 1, by linarith, fun a ha b hb ↦ ?_⟩
  have ha_lt : |a| < 1 := by linarith
  rw [(appendix_c_I1_contour_bound ha_lt).1 hb, abs_mul,
    abs_of_pos (Real.exp_pos (-2 * Real.pi * b)), mul_comm (Real.exp (-2 * Real.pi * b))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h_dom_ch_sh : ∀ t : ℝ, 0 ≤ t →
      Real.sech (t / 2) ^ 2 * Real.cosh (a * t) ≤ dom t ∧
      Real.sech (t / 2) ^ 2 * |Real.sinh (a * t)| ≤ dom t := by
    intro t ht
    have h_at : |a * t| ≤ t / 2 := by
      rw [abs_mul, abs_of_nonneg ht]; linarith [mul_le_mul_of_nonneg_right ha ht]
    have he1 : Real.exp (a * t) ≤ Real.exp (t / 2) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans h_at)
    have he2 : Real.exp (-(a * t)) ≤ Real.exp (t / 2) :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans h_at)
    have hch : Real.cosh (a * t) ≤ Real.exp (t / 2) := by rw [Real.cosh_eq]; linarith
    have hsh : |Real.sinh (a * t)| ≤ Real.exp (t / 2) := by
      rw [Real.sinh_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos, abs_le]
      exact ⟨by linarith [Real.exp_pos (a * t)], by linarith [Real.exp_pos (-(a * t))]⟩
    have hexp_mul : 4 * Real.exp (-t) * Real.exp (t / 2) = dom t := by
      dsimp only [dom]
      rw [mul_assoc, ← Real.exp_add, show -t + t / 2 = -(1 / 2 : ℝ) * t by ring]
    have hs2 := sech_half_sq_le_four_exp_neg t
    exact ⟨(mul_le_mul hs2 hch (Real.cosh_pos _).le (by positivity)).trans_eq hexp_mul,
      (mul_le_mul hs2 hsh (abs_nonneg _) (by positivity)).trans_eq hexp_mul⟩
  have hbd1 : |appendixCIntegralOne a b| ≤ K := by
    rw [appendixCIntegralOne_def, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.cosh_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (h_dom_ch_sh t (mem_Ioi.mp ht).le).1
  have hbd2 :
      |∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)| ≤
        K := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (h_dom_ch_sh t (mem_Ioi.mp ht).le).2
  have h1 : |Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) hbd1 (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
  have h2 : |Real.sin (2 * Real.pi * a) *
      ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)| ≤
      K := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) hbd2 (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
  linarith [abs_sub (Real.cos (2 * Real.pi * a) * appendixCIntegralOne a b)
    (Real.sin (2 * Real.pi * a) *
      ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.sin (b * t)),
    h1, h2]

/-- **Statement discrepancy in Eq. (C.5) (`GreenFunction.tex` L961)**: the printed remainder bound
$O(\mathrm{e}^{-3\pi b})$ omits both the $\mathrm{Im}\, z = 2\pi$ contour contribution of
order $\mathrm{e}^{-2\pi b}$ and, at $a = 1 / 4$ where $\cos(2\pi a) = 0$, the double-pole residue
$-2\sqrt{2}\pi (b - 1/4)\mathrm{e}^{-3\pi b}$ from shifting the $\sinh(t/4)\sin(bt)$ integral;
hence at $a = 1 / 4$ the remainder is NOT $O(\mathrm{e}^{-3\pi b})$ as $b \to +\infty$. -/
theorem not_eq_C5_remainder_as_printed :
    ¬ ((fun b : ℝ ↦ appendixCIntegralOne (1 / 4) b -
        4 * Real.pi * (b * Real.cos (Real.pi * (1 / 4)) + (1 / 4) * Real.sin (Real.pi * (1 / 4))) *
          Real.exp (-Real.pi * b))
      =O[Filter.atTop] (fun b : ℝ ↦ Real.exp (-3 * Real.pi * b))) := by
  intro hO
  have ha : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hch_int :
      IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh ((1 / 4 : ℝ) * t)) (Set.Ioi 0) :=
    by simpa using (integrable_and_tendsto_sech_sq_poly ha (fun _ ↦ 0) (fun _ ↦ 1)
      continuous_const continuous_const).1
  set M : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖Real.sech (t / 2) ^ 2 * Real.cosh ((1 / 4 : ℝ) * t)‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hI1_bd : ∀ b : ℝ, |appendixCIntegralOne (1 / 4) b| ≤ M := fun b ↦ by
    rw [appendixCIntegralOne_def, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hch_int.norm ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hS_shift : ∀ {b : ℝ}, 0 < b →
      (∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh ((1 / 4) * t) * Real.sin (b * t)) -
        Real.exp (-2 * Real.pi * b) * appendixCIntegralOne (1 / 4) b =
      2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-Real.pi * b) := by
    intro b hb
    set g : ℂ → ℂ := fun z ↦ Complex.sinh (((1 / 4 : ℝ) : ℂ) * z)
    have hg_diff : Differentiable ℂ g := by dsimp only [g]; fun_prop
    have hg_bd : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (|(1 / 4 : ℝ)| * |z.re|) := by
      intro z
      dsimp only [g]
      rw [Complex.sinh, norm_div, Complex.norm_ofNat]
      have hre1 : (((1 / 4 : ℝ) : ℂ) * z).re = (1 / 4 : ℝ) * z.re := by simp
      have hre2 : (-(((1 / 4 : ℝ) : ℂ) * z)).re = -((1 / 4 : ℝ) * z.re) := by simp
      have h1 : ‖Complex.exp (((1 / 4 : ℝ) : ℂ) * z)‖ ≤ Real.exp (|(1 / 4 : ℝ)| * |z.re|) := by
        rw [Complex.norm_exp, hre1, ← abs_mul]
        exact Real.exp_le_exp.mpr (le_abs_self _)
      have h2 :
          ‖Complex.exp (-(((1 / 4 : ℝ) : ℂ) * z))‖ ≤ Real.exp (|(1 / 4 : ℝ)| * |z.re|) := by
        rw [Complex.norm_exp, hre2, ← abs_mul]
        exact Real.exp_le_exp.mpr (neg_le_abs _)
      have htri := norm_sub_le (Complex.exp (((1 / 4 : ℝ) : ℂ) * z))
        (Complex.exp (-(((1 / 4 : ℝ) : ℂ) * z)))
      linarith
    obtain ⟨hint0, hint2pi, hdiff⟩ := contour_strip_shift_identity ha hb hg_diff hg_bd
    have him_eq := congrArg Complex.im hdiff
    have him0 := (Complex.imCLM.integral_comp_comm hint0).symm
    have him2 := (Complex.imCLM.integral_comp_comm hint2pi).symm
    simp only [Complex.imCLM_apply] at him0 him2
    rw [Complex.sub_im, him0, him2] at him_eq
    have hgp : g ((Real.pi : ℂ) * Complex.I) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [g]
      rw [show ((1 / 4 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_four]
    have hdgp : deriv g ((Real.pi : ℂ) * Complex.I) =
        (((1 / 4) * (Real.sqrt 2 / 2) : ℝ) : ℂ) := by
      have hlin : HasDerivAt (fun z : ℂ ↦ ((1 / 4 : ℝ) : ℂ) * z) ((1 / 4 : ℝ) : ℂ)
          ((Real.pi : ℂ) * Complex.I) := by
        simpa using (hasDerivAt_id ((Real.pi : ℂ) * Complex.I)).const_mul ((1 / 4 : ℝ) : ℂ)
      have hd : HasDerivAt g
          (Complex.cosh (((1 / 4 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) * ((1 / 4 : ℝ) : ℂ))
          ((Real.pi : ℂ) * Complex.I) :=
        (Complex.hasDerivAt_sinh _).comp ((Real.pi : ℂ) * Complex.I) hlin
      rw [hd.deriv, show ((1 / 4 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_four, mul_comm,
        ← Complex.ofReal_mul]
    have hrhs_im :
        (((8 * Real.pi : ℝ) : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) *
          ((b : ℂ) * g ((Real.pi : ℂ) * Complex.I) -
            Complex.I * deriv g ((Real.pi : ℂ) * Complex.I))).im =
        4 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-Real.pi * b) := by
      rw [hgp, hdgp]
      have hinner :
          (b : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.I * (((1 / 4) * (Real.sqrt 2 / 2) : ℝ) : ℂ) =
          (((b - 1 / 4) * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hinner, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hbot_pt : ∀ t : ℝ,
        ((4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2) * g (t : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).im =
        Real.sech (t / 2) ^ 2 * Real.sinh ((1 / 4) * t) * Real.sin (b * t) := by
      intro t
      rw [complex_sech_kernel t]
      have hg_t : g (t : ℂ) = ((Real.sinh ((1 / 4) * t) : ℝ) : ℂ) := by
        dsimp only [g]; rw [← Complex.ofReal_mul, Complex.ofReal_sinh]
      have hexp_t : Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) =
          ((Real.cos (b * t) : ℝ) : ℂ) + ((Real.sin (b * t) : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (b : ℂ) * (t : ℂ) = ((b * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hg_t, hexp_t, ← Complex.ofReal_mul, ofReal_mul_cplx_im]
    have hbot_int :
        (∫ t : ℝ, ((4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2) * g (t : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).im) =
        2 * ∫ t in Set.Ioi (0 : ℝ),
          Real.sech (t / 2) ^ 2 * Real.sinh ((1 / 4) * t) * Real.sin (b * t) := by
      have hfeq : (fun t : ℝ ↦ ((4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2) *
          g (t : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).im) =
          fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh ((1 / 4) * t) * Real.sin (b * t) :=
        funext hbot_pt
      have hint_im : Integrable
          (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh ((1 / 4) * t) * Real.sin (b * t))
          volume := by
        rw [← hfeq]; exact hint0.im
      rw [hfeq, integral_univ_even hint_im]
      intro t
      have hsech_even : Real.sech (-t / 2) = Real.sech (t / 2) := by
        rw [Real.sech_def, Real.sech_def, neg_div, Real.cosh_neg]
      simp [hsech_even, mul_neg]
    have htop_pt : ∀ t : ℝ,
        ((4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
          (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2) *
          g ((t : ℂ) + 2 * Real.pi * Complex.I) *
          Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I))).im =
        Real.exp (-2 * Real.pi * b) *
          (Real.sech (t / 2) ^ 2 * Real.cosh ((1 / 4) * t) * Real.cos (b * t)) := by
      intro t
      rw [complex_sech_kernel_shift t, complex_exp_phase_shift b t]
      have hg_shift : g ((t : ℂ) + 2 * Real.pi * Complex.I) =
          ((Real.cosh ((1 / 4) * t) : ℝ) : ℂ) * Complex.I := by
        dsimp only [g]
        rw [show ((1 / 4 : ℝ) : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I) =
          (((1 / 4) * t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [hg_shift, ofReal_mul_I_cplx_im]
    have htop_int :
        (∫ t : ℝ, ((4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
          (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2) *
          g ((t : ℂ) + 2 * Real.pi * Complex.I) *
          Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I))).im) =
        2 * (Real.exp (-2 * Real.pi * b) * appendixCIntegralOne (1 / 4) b) := by
      have hfeq : (fun t : ℝ ↦
          ((4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
            (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2) *
            g ((t : ℂ) + 2 * Real.pi * Complex.I) *
            Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I))).im) =
          fun t : ℝ ↦ Real.exp (-2 * Real.pi * b) *
            (Real.sech (t / 2) ^ 2 * Real.cosh ((1 / 4) * t) * Real.cos (b * t)) :=
        funext htop_pt
      have hint_im : Integrable (fun t : ℝ ↦ Real.exp (-2 * Real.pi * b) *
          (Real.sech (t / 2) ^ 2 * Real.cosh ((1 / 4) * t) * Real.cos (b * t))) volume := by
        rw [← hfeq]; exact hint2pi.im
      rw [hfeq, integral_univ_even hint_im, integral_const_mul, appendixCIntegralOne_def]
      intro t
      have hsech_even : Real.sech (-t / 2) = Real.sech (t / 2) := by
        rw [Real.sech_def, Real.sech_def, neg_div, Real.cosh_neg]
      simp [hsech_even, mul_neg]
    rw [hrhs_im, hbot_int, htop_int] at him_eq
    linarith
  obtain ⟨C, hC_ev⟩ := hO.bound
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hC_ev
  set b : ℝ := max (max B 1) (|C| + M + 1)
  have hb_ge_B : B ≤ b := le_trans (le_max_left B 1) (le_max_left _ _)
  have hb_ge_one : 1 ≤ b := le_trans (le_max_right B 1) (le_max_left _ _)
  have hb_pos : 0 < b := by linarith
  have hb_ge_CM : |C| + M + 1 ≤ b := le_max_right _ _
  have hrem_eq :
      appendixCIntegralOne (1 / 4) b -
        4 * Real.pi *
          (b * Real.cos (Real.pi * (1 / 4)) + (1 / 4) * Real.sin (Real.pi * (1 / 4))) *
          Real.exp (-Real.pi * b) =
      -(2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b) +
        Real.exp (-4 * Real.pi * b) * appendixCIntegralOne (1 / 4) b) := by
    have h1 := (appendix_c_I1_contour_bound ha).1 hb_pos
    have hcos : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hcos, hsin, zero_mul, one_mul, zero_sub] at h1
    have h2 := hS_shift hb_pos
    have hexp3 : Real.exp (-2 * Real.pi * b) * Real.exp (-Real.pi * b) =
        Real.exp (-3 * Real.pi * b) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp4 : Real.exp (-2 * Real.pi * b) * Real.exp (-2 * Real.pi * b) =
        Real.exp (-4 * Real.pi * b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have hS :
        (∫ t in Set.Ioi (0 : ℝ),
          Real.sech (t / 2) ^ 2 * Real.sinh ((1 / 4) * t) * Real.sin (b * t)) =
        2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-Real.pi * b) +
          Real.exp (-2 * Real.pi * b) * appendixCIntegralOne (1 / 4) b := by linarith
    rw [hS]
    calc Real.exp (-2 * Real.pi * b) *
          -(2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-Real.pi * b) +
            Real.exp (-2 * Real.pi * b) * appendixCIntegralOne (1 / 4) b)
        = -(2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) *
            (Real.exp (-2 * Real.pi * b) * Real.exp (-Real.pi * b)) +
            (Real.exp (-2 * Real.pi * b) * Real.exp (-2 * Real.pi * b)) *
              appendixCIntegralOne (1 / 4) b) := by ring
      _ = -(2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b) +
            Real.exp (-4 * Real.pi * b) * appendixCIntegralOne (1 / 4) b) := by
          rw [hexp3, hexp4]
  have hbound_b := hB b hb_ge_B
  rw [hrem_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Real.exp_pos (-3 * Real.pi * b))] at hbound_b
  have htri :
      |2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b)| -
        |Real.exp (-4 * Real.pi * b) * appendixCIntegralOne (1 / 4) b| ≤
      |2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b) +
        Real.exp (-4 * Real.pi * b) * appendixCIntegralOne (1 / 4) b| := by
    simpa [sub_neg_eq_add, abs_neg] using
      abs_sub_abs_le_abs_sub
        (2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b))
        (-(Real.exp (-4 * Real.pi * b) * appendixCIntegralOne (1 / 4) b))
  have hlead_nn : 0 ≤ 2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b) := by
    have : 0 ≤ b - 1 / 4 := by linarith
    positivity
  rw [abs_of_nonneg hlead_nn, abs_mul, abs_of_pos (Real.exp_pos (-4 * Real.pi * b))] at htri
  have hexp4_le : Real.exp (-4 * Real.pi * b) ≤ Real.exp (-3 * Real.pi * b) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have herr_le :
      Real.exp (-4 * Real.pi * b) * |appendixCIntegralOne (1 / 4) b| ≤
        Real.exp (-3 * Real.pi * b) * M :=
    mul_le_mul hexp4_le (hI1_bd b) (abs_nonneg _) (Real.exp_pos _).le
  have hpi_sqrt : (2 : ℝ) * b ≤ 2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) := by
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcoeff : (6 : ℝ) ≤ 2 * Real.pi * Real.sqrt 2 := by nlinarith
    nlinarith
  have hcancel : (2 * b - M) * Real.exp (-3 * Real.pi * b) ≤ C * Real.exp (-3 * Real.pi * b) := by
    have h1 : (2 * b - M) * Real.exp (-3 * Real.pi * b) ≤
        2 * Real.pi * Real.sqrt 2 * (b - 1 / 4) * Real.exp (-3 * Real.pi * b) -
          Real.exp (-3 * Real.pi * b) * M := by
      have := mul_le_mul_of_nonneg_right hpi_sqrt (Real.exp_pos (-3 * Real.pi * b)).le
      linarith
    linarith [hbound_b, htri, herr_le]
  have hfinal : 2 * b - M ≤ C :=
    le_of_mul_le_mul_right hcancel (Real.exp_pos (-3 * Real.pi * b))
  have hC_le : C ≤ |C| := le_abs_self C
  linarith [hM_nn, hb_ge_one, hb_ge_CM, hfinal, hC_le]

private lemma appendixCIntegral_continuousOn_Icc (b : ℝ) :
    ContinuousOn (fun a : ℝ ↦ appendixCIntegral a b) (Set.Icc (0 : ℝ) (1 / 2)) := by
  simp_rw [appendixCIntegral_def]
  let bound : ℝ → ℝ := fun t ↦ 4 * Real.exp (-(1 / 2 : ℝ) * t)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 4
  refine continuousOn_of_dominated
    (bound := bound) (μ := volume.restrict (Set.Ioi (0 : ℝ))) ?_ ?_ hbound_int ?_
  · intro a ha
    have ha_lt : |a| < 1 := by rw [abs_of_nonneg ha.1]; linarith [ha.2]
    exact ((appendix_c_integral_split_and_asymptotic ha_lt).1 b).1.aestronglyMeasurable
  · intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (a * t) ≤ Real.exp ((1 / 2 : ℝ) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.2 ht0)
    have hmul1 : Real.sech (t / 2) ^ 2 * Real.exp (a * t) ≤
        4 * Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) :=
      mul_le_mul (sech_half_sq_le_four_exp_neg t) hexp_le (Real.exp_pos _).le (by positivity)
    have hmul2 : Real.sech (t / 2) ^ 2 * Real.exp (a * t) * |Real.cos (b * t)| ≤
        4 * Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) * 1 :=
      mul_le_mul hmul1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    refine hmul2.trans_eq ?_
    dsimp only [bound]
    rw [mul_one, mul_assoc, ← Real.exp_add, show -t + (1 / 2 : ℝ) * t = -(1 / 2 : ℝ) * t by ring]
  · refine Eventually.of_forall fun t ↦ Continuous.continuousOn ?_
    fun_prop

private lemma pow_three_mul_exp_neg_pi_le_one {b : ℝ} (hb : 0 ≤ b) :
    b ^ 3 * Real.exp (-Real.pi * b) ≤ 1 := by
  have hb_le : b ≤ Real.exp (Real.pi * b / 3) := by
    have h1 : b ≤ Real.pi * b / 3 := by nlinarith [Real.pi_gt_three]
    have h2 : Real.pi * b / 3 + 1 ≤ Real.exp (Real.pi * b / 3) := Real.add_one_le_exp _
    linarith
  have hpow : b ^ 3 ≤ Real.exp (Real.pi * b / 3) ^ 3 := pow_le_pow_left₀ hb hb_le 3
  have hexp3 : Real.exp (Real.pi * b / 3) ^ 3 = Real.exp (Real.pi * b) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp3] at hpow
  rw [show -Real.pi * b = -(Real.pi * b) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hpow

private lemma pow_four_mul_exp_neg_pi_le {b : ℝ} (hb : 0 ≤ b) :
    b ^ 4 * Real.exp (-Real.pi * b) ≤ 16 := by
  have hb_le : b / 2 ≤ Real.exp (Real.pi * b / 4) := by
    have h1 : b / 2 ≤ Real.pi * b / 4 := by nlinarith [Real.pi_gt_three]
    have h2 : Real.pi * b / 4 + 1 ≤ Real.exp (Real.pi * b / 4) := Real.add_one_le_exp _
    linarith
  have hpow : (b / 2) ^ 4 ≤ Real.exp (Real.pi * b / 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hb_le 4
  have hexp4 : Real.exp (Real.pi * b / 4) ^ 4 = Real.exp (Real.pi * b) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp4] at hpow
  rw [show -Real.pi * b = -(Real.pi * b) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (Real.pi * b) := Real.exp_pos _
  rw [div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, div_le_iff₀ (by positivity),
    mul_comm (Real.exp (Real.pi * b)) 16] at hpow
  calc b ^ 4 * (Real.exp (Real.pi * b))⁻¹
      ≤ (16 * Real.exp (Real.pi * b)) * (Real.exp (Real.pi * b))⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hpos.le)
    _ = 16 := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

private lemma abs_one_sub_cos_le_sq_half (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hid : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  rw [hid, abs_of_nonneg (by positivity)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := Real.sin_sq_le_sq
  nlinarith

private lemma appendixCIntegral_exists_root :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ b : ℝ, B₀ ≤ b →
      ∃ a ∈ Set.Ioo (0 : ℝ) (1 / 2), appendixCIntegral a b = 0 := by
  obtain ⟨C₁, hC₁_pos, hI₁⟩ := appendix_c_I1_uniform_bound
  obtain ⟨C₂, hC₂_pos, hI₂⟩ := appendix_c_I2_uniform_bound
  set B₀ : ℝ := max 1 (max (C₁ + 1) (max (2 * C₂ + 1) (4 * (2 * Real.pi + C₁) + 1)))
  refine ⟨B₀, le_max_left _ _, fun b hb ↦ ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hbC₁ : C₁ + 1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hbC₂ : 2 * C₂ + 1 ≤ b :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hbC₃ : 4 * (2 * Real.pi + C₁) + 1 ≤ b :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hb_pos : 0 < b := by linarith
  have hexp_le1 : Real.exp (-Real.pi * b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hexp2_eq : Real.exp (-2 * Real.pi * b) =
      Real.exp (-Real.pi * b) * Real.exp (-Real.pi * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hI0_pos : 0 < appendixCIntegral 0 b := by
    have hsplit :=
      ((appendix_c_integral_split_and_asymptotic (by norm_num : |(0 : ℝ)| < 1)).1 b).2.2.2
    have hI2_0 : appendixCIntegralTwo 0 b = 0 := by simp [appendixCIntegralTwo_def]
    have h1 := hI₁ 0 (by norm_num) b hb_pos
    rw [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h1
    have hlo : 4 * Real.pi * b * Real.exp (-Real.pi * b) - C₁ * Real.exp (-2 * Real.pi * b) ≤
        appendixCIntegralOne 0 b := (abs_sub_le_iff.mp h1).2 |> fun h ↦ by linarith
    have hpos_diff : 0 < (4 * Real.pi * b - C₁ * Real.exp (-Real.pi * b)) *
        Real.exp (-Real.pi * b) := by
      refine mul_pos ?_ (Real.exp_pos _)
      have h4pi : 12 * b ≤ 4 * Real.pi * b := by nlinarith [Real.pi_gt_three]
      have hC1e : C₁ * Real.exp (-Real.pi * b) ≤ C₁ := by
        nlinarith [hC₁_pos, hexp_le1]
      linarith
    rw [hsplit, hI2_0, add_zero]
    rw [hexp2_eq] at hlo
    linarith
  have hIhalf_neg : appendixCIntegral (1 / 2) b < 0 := by
    have hsplit :=
      ((appendix_c_integral_split_and_asymptotic (by norm_num : |(1 / 2 : ℝ)| < 1)).1 b).2.2.2
    have h1 := hI₁ (1 / 2) (by norm_num) b hb_pos
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at h1
    have h1_hi : appendixCIntegralOne (1 / 2) b ≤
        (2 * Real.pi + C₁) * Real.exp (-Real.pi * b) := by
      have h1a := (abs_sub_le_iff.mp h1).1
      have hC1e : C₁ * Real.exp (-2 * Real.pi * b) ≤ C₁ * Real.exp (-Real.pi * b) := by
        rw [hexp2_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1) hC₁_pos.le
      linarith
    have h2 := hI₂ (1 / 2) (by norm_num) b hb1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
    have h2_hi : appendixCIntegralTwo (1 / 2) b ≤ -1 / (2 * b ^ 2) + C₂ * (1 / 2) / b ^ 4 := by
      have h2a := (abs_sub_le_iff.mp h2).1
      rw [show -(1 / 2 : ℝ) / b ^ 2 = -1 / (2 * b ^ 2) by ring] at h2a
      linarith
    have hb2_ge : 2 * C₂ ≤ b ^ 2 := by nlinarith
    have hb4_pos : 0 < b ^ 4 := by positivity
    have hC2_bd : C₂ * (1 / 2) / b ^ 4 ≤ 1 / (4 * b ^ 2) := by
      rw [div_le_div_iff₀ hb4_pos (by positivity)]
      nlinarith
    have hpow3 := pow_three_mul_exp_neg_pi_le_one hb_pos.le
    have hexp_inv : Real.exp (-Real.pi * b) ≤ 1 / b ^ 3 :=
      (le_div_iff₀ (by positivity : 0 < b ^ 3)).mpr (by linarith)
    have h1_bd : (2 * Real.pi + C₁) * Real.exp (-Real.pi * b) ≤
        (2 * Real.pi + C₁) / b ^ 3 := by
      rw [← mul_one_div (2 * Real.pi + C₁) (b ^ 3)]
      exact mul_le_mul_of_nonneg_left hexp_inv (by positivity : 0 ≤ 2 * Real.pi + C₁)
    have hcmp : (2 * Real.pi + C₁) / b ^ 3 < 1 / (4 * b ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hhalves : -1 / (2 * b ^ 2) + 1 / (4 * b ^ 2) = -(1 / (4 * b ^ 2)) := by ring
    rw [hsplit]
    linarith
  have hcont := appendixCIntegral_continuousOn_Icc b
  have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
  obtain ⟨a, ha_mem, ha_eq⟩ := hivt ⟨hIhalf_neg.le, hI0_pos.le⟩
  refine ⟨a, ⟨lt_of_le_of_ne ha_mem.1 ?_, lt_of_le_of_ne ha_mem.2 ?_⟩, ha_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma appendixCIntegral_root_asymptotic (a : ℝ → ℝ)
    (ha_ev : ∀ᶠ b in Filter.atTop,
      a b ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ appendixCIntegral (a b) b = 0) :
    (fun b : ℝ ↦ a b - 4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b))
      =O[Filter.atTop] (fun b : ℝ ↦ b * Real.exp (-Real.pi * b)) := by
  obtain ⟨C₁, hC₁_pos, hI₁⟩ := appendix_c_I1_uniform_bound
  obtain ⟨C₂, hC₂_pos, hI₂⟩ := appendix_c_I2_uniform_bound
  set K : ℝ := 2 * (8 * Real.pi + C₁)
  have hK_pos : 0 < K := by positivity
  set C : ℝ := C₁ + C₂ * K + 2 * Real.pi ^ 3 * (16 * K) ^ 2 + 4 * Real.pi ^ 2 * (16 * K) ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [ha_ev, Filter.eventually_ge_atTop (max 1 (2 * C₂ + 1))] with b ⟨ha_mem, ha_root⟩
    hb_ge
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  have hbC₂ : 2 * C₂ + 1 ≤ b := le_trans (le_max_right _ _) hb_ge
  have hb_pos : 0 < b := by linarith
  have hb2_pos : 0 < b ^ 2 := by positivity
  have ha_abs : |a b| ≤ 1 / 2 := by rw [abs_of_nonneg ha_mem.1]; exact ha_mem.2
  have ha_lt1 : |a b| < 1 := by linarith
  have hsplit := ((appendix_c_integral_split_and_asymptotic ha_lt1).1 b).2.2.2
  have hI_sum : appendixCIntegralOne (a b) b + appendixCIntegralTwo (a b) b = 0 := by
    linarith
  have h1 := hI₁ (a b) ha_abs b hb_pos
  have h2 := hI₂ (a b) ha_abs b hb1
  rw [abs_of_nonneg ha_mem.1] at h2
  set L : ℝ := 4 * Real.pi * (b * Real.cos (Real.pi * a b) + a b * Real.sin (Real.pi * a b)) *
    Real.exp (-Real.pi * b)
  have hdiff_bd : |a b / b ^ 2 - L| ≤
      C₁ * Real.exp (-2 * Real.pi * b) + C₂ * a b / b ^ 4 := by
    have heq : a b / b ^ 2 - L =
        (appendixCIntegralOne (a b) b - L) + (appendixCIntegralTwo (a b) b - (-a b / b ^ 2)) := by
      rw [show -a b / b ^ 2 = -(a b / b ^ 2) by ring]
      linarith
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hL_bd : |L| ≤ 8 * Real.pi * b * Real.exp (-Real.pi * b) := by
    dsimp only [L]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos (Real.exp_pos (-Real.pi * b))]
    have htrig : |b * Real.cos (Real.pi * a b) + a b * Real.sin (Real.pi * a b)| ≤ 2 * b := by
      calc |b * Real.cos (Real.pi * a b) + a b * Real.sin (Real.pi * a b)|
          ≤ |b * Real.cos (Real.pi * a b)| + |a b * Real.sin (Real.pi * a b)| := abs_add_le _ _
        _ = b * |Real.cos (Real.pi * a b)| + a b * |Real.sin (Real.pi * a b)| := by
            rw [abs_mul, abs_mul, abs_of_pos hb_pos, abs_of_nonneg ha_mem.1]
        _ ≤ b * 1 + (1 / 2) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hb_pos.le)
              (mul_le_mul ha_mem.2 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
        _ ≤ 2 * b := by linarith
    calc 4 * Real.pi * |b * Real.cos (Real.pi * a b) + a b * Real.sin (Real.pi * a b)| *
          Real.exp (-Real.pi * b)
        ≤ 4 * Real.pi * (2 * b) * Real.exp (-Real.pi * b) := by
          gcongr
      _ = 8 * Real.pi * b * Real.exp (-Real.pi * b) := by ring
  have hexp_le1 : Real.exp (-Real.pi * b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hexp2_eq : Real.exp (-2 * Real.pi * b) =
      Real.exp (-Real.pi * b) * Real.exp (-Real.pi * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hC1_exp2 : C₁ * Real.exp (-2 * Real.pi * b) ≤ C₁ * b * Real.exp (-Real.pi * b) := by
    rw [hexp2_eq, mul_assoc]
    have hle : Real.exp (-Real.pi * b) ≤ b := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) hC₁_pos.le
  have hb2_ge : 2 * C₂ ≤ b ^ 2 := by nlinarith
  have hC2_bd : C₂ * a b / b ^ 4 ≤ (1 / 2) * (a b / b ^ 2) := by
    rw [show C₂ * a b / b ^ 4 = (C₂ / b ^ 2) * (a b / b ^ 2) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ha_mem.1 hb2_pos.le)
    rw [div_le_div_iff₀ hb2_pos two_pos]
    linarith
  have ha_div_b2 : (1 / 2) * (a b / b ^ 2) ≤ (8 * Real.pi + C₁) * b * Real.exp (-Real.pi * b) := by
    have hsub : a b / b ^ 2 - L ≤ C₁ * Real.exp (-2 * Real.pi * b) + C₂ * a b / b ^ 4 :=
      (abs_le.mp hdiff_bd).2
    have hL_le : L ≤ 8 * Real.pi * b * Real.exp (-Real.pi * b) :=
      (le_abs_self L).trans hL_bd
    have hhalf : a b / b ^ 2 - (1 / 2) * (a b / b ^ 2) = (1 / 2) * (a b / b ^ 2) := by ring
    linarith
  have ha_bd : a b ≤ K * b ^ 3 * Real.exp (-Real.pi * b) := by
    have hmul := mul_le_mul_of_nonneg_left ha_div_b2 (by positivity : 0 ≤ 2 * b ^ 2)
    have hlhs : 2 * b ^ 2 * ((1 / 2) * (a b / b ^ 2)) = a b := by
      field_simp [hb_pos.ne']
    have hrhs : 2 * b ^ 2 * ((8 * Real.pi + C₁) * b * Real.exp (-Real.pi * b)) =
        K * b ^ 3 * Real.exp (-Real.pi * b) := by
      dsimp only [K]; ring
    linarith
  have hba_bd : b * a b ≤ 16 * K := by
    have h4 := pow_four_mul_exp_neg_pi_le hb_pos.le
    calc b * a b ≤ b * (K * b ^ 3 * Real.exp (-Real.pi * b)) :=
          mul_le_mul_of_nonneg_left ha_bd hb_pos.le
      _ = K * (b ^ 4 * Real.exp (-Real.pi * b)) := by ring
      _ ≤ K * 16 := mul_le_mul_of_nonneg_left h4 hK_pos.le
      _ = 16 * K := by ring
  have hba_sq : (b * a b) ^ 2 ≤ (16 * K) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hb_pos.le ha_mem.1) hba_bd 2
  have hdiff_mul : |a b - b ^ 2 * L| ≤
      C₁ * b ^ 2 * Real.exp (-2 * Real.pi * b) + C₂ * a b / b ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_bd hb2_pos.le
    rw [← abs_of_pos hb2_pos, ← abs_mul, abs_of_pos hb2_pos] at hmul
    have hlhs : b ^ 2 * (a b / b ^ 2 - L) = a b - b ^ 2 * L := by
      field_simp [hb_pos.ne']
    have hrhs : b ^ 2 * (C₁ * Real.exp (-2 * Real.pi * b) + C₂ * a b / b ^ 4) =
        C₁ * b ^ 2 * Real.exp (-2 * Real.pi * b) + C₂ * a b / b ^ 2 := by
      field_simp [hb_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hterm1 : C₁ * b ^ 2 * Real.exp (-2 * Real.pi * b) ≤
      C₁ * b * Real.exp (-Real.pi * b) := by
    have hpow3 := pow_three_mul_exp_neg_pi_le_one hb_pos.le
    have hpow2 : b ^ 2 * Real.exp (-Real.pi * b) ≤ b := by
      have : b ^ 2 * Real.exp (-Real.pi * b) ≤ b ^ 3 * Real.exp (-Real.pi * b) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      linarith
    rw [hexp2_eq]
    calc C₁ * b ^ 2 * (Real.exp (-Real.pi * b) * Real.exp (-Real.pi * b))
        = C₁ * (b ^ 2 * Real.exp (-Real.pi * b)) * Real.exp (-Real.pi * b) := by ring
      _ ≤ C₁ * b * Real.exp (-Real.pi * b) := by
          gcongr
  have hterm2 : C₂ * a b / b ^ 2 ≤ C₂ * K * b * Real.exp (-Real.pi * b) := by
    calc C₂ * a b / b ^ 2 ≤ C₂ * (K * b ^ 3 * Real.exp (-Real.pi * b)) / b ^ 2 := by
          gcongr
      _ = C₂ * K * b * Real.exp (-Real.pi * b) := by
          field_simp [hb_pos.ne']
  have hterm3 : |4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b)| ≤
      2 * Real.pi ^ 3 * (16 * K) ^ 2 * b * Real.exp (-Real.pi * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos (by positivity : 0 < b ^ 3), abs_of_pos (Real.exp_pos (-Real.pi * b))]
    have hcos := abs_one_sub_cos_le_sq_half (Real.pi * a b)
    calc 4 * Real.pi * b ^ 3 * |1 - Real.cos (Real.pi * a b)| * Real.exp (-Real.pi * b)
        ≤ 4 * Real.pi * b ^ 3 * ((Real.pi * a b) ^ 2 / 2) * Real.exp (-Real.pi * b) := by
          gcongr
      _ = 2 * Real.pi ^ 3 * (b * a b) ^ 2 * b * Real.exp (-Real.pi * b) := by ring
      _ ≤ 2 * Real.pi ^ 3 * (16 * K) ^ 2 * b * Real.exp (-Real.pi * b) := by
          gcongr
  have hterm4 : |4 * Real.pi * b ^ 2 * a b * Real.sin (Real.pi * a b) * Real.exp (-Real.pi * b)| ≤
      4 * Real.pi ^ 2 * (16 * K) ^ 2 * b * Real.exp (-Real.pi * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos hb2_pos, abs_of_nonneg ha_mem.1, abs_of_pos (Real.exp_pos (-Real.pi * b))]
    have hsin : |Real.sin (Real.pi * a b)| ≤ Real.pi * a b := by
      have h := Real.abs_sin_le_abs (x := Real.pi * a b)
      rwa [abs_of_nonneg (mul_nonneg Real.pi_pos.le ha_mem.1)] at h
    have ha_nn : 0 ≤ a b := ha_mem.1
    calc 4 * Real.pi * b ^ 2 * a b * |Real.sin (Real.pi * a b)| * Real.exp (-Real.pi * b)
        ≤ 4 * Real.pi * b ^ 2 * a b * (Real.pi * a b) * Real.exp (-Real.pi * b) := by
          gcongr
      _ = 4 * Real.pi ^ 2 * (b * a b) ^ 2 * Real.exp (-Real.pi * b) := by ring
      _ ≤ 4 * Real.pi ^ 2 * (16 * K) ^ 2 * b * Real.exp (-Real.pi * b) := by
          have h1 : 4 * Real.pi ^ 2 * (b * a b) ^ 2 ≤ 4 * Real.pi ^ 2 * (16 * K) ^ 2 * b := by
            have hle : (b * a b) ^ 2 ≤ (16 * K) ^ 2 * b :=
              hba_sq.trans (le_mul_of_one_le_right (sq_nonneg _) hb1)
            nlinarith [sq_nonneg Real.pi]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hsplit_eq : a b - 4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b) =
      (a b - b ^ 2 * L) -
        4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b) +
        4 * Real.pi * b ^ 2 * a b * Real.sin (Real.pi * a b) * Real.exp (-Real.pi * b) := by
    dsimp only [L]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos hb_pos (Real.exp_pos (-Real.pi * b)))]
  rw [hsplit_eq]
  have htri1 : |(a b - b ^ 2 * L) -
      4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b) +
      4 * Real.pi * b ^ 2 * a b * Real.sin (Real.pi * a b) * Real.exp (-Real.pi * b)| ≤
      |a b - b ^ 2 * L| +
      |4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b)| +
      |4 * Real.pi * b ^ 2 * a b * Real.sin (Real.pi * a b) * Real.exp (-Real.pi * b)| := by
    linarith [abs_add_le
      ((a b - b ^ 2 * L) -
        4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b))
      (4 * Real.pi * b ^ 2 * a b * Real.sin (Real.pi * a b) * Real.exp (-Real.pi * b)),
      abs_sub (a b - b ^ 2 * L)
        (4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b))]
  have hsum_le : |a b - b ^ 2 * L| +
      |4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a b)) * Real.exp (-Real.pi * b)| +
      |4 * Real.pi * b ^ 2 * a b * Real.sin (Real.pi * a b) * Real.exp (-Real.pi * b)| ≤
      C * (b * Real.exp (-Real.pi * b)) := by
    dsimp only [C]
    linarith [hdiff_mul, hterm1, hterm2, hterm3, hterm4]
  exact htri1.trans hsum_le

/-- **Existence and asymptotic of zeros of $I(a, b)$ (`GreenFunction.tex` Eq. C.7
`\label{ab-asympt}`)**: for all sufficiently large $b$, the integral $I(a, b)$ has a zero
$a \in (0, 1/2)$, and any root family $a(b) \in [0, 1/2]$ satisfies
$$a(b) = 4\pi b^3 \mathrm{e}^{-\pi b} + O\bigl(b\,\mathrm{e}^{-\pi b}\bigr)
  \quad \text{as } b \to +\infty.$$ -/
theorem appendix_c_zero_asymptotic :
    (∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ b : ℝ, B₀ ≤ b →
      ∃ a ∈ Set.Ioo (0 : ℝ) (1 / 2), appendixCIntegral a b = 0) ∧
    (∀ a : ℝ → ℝ,
      (∀ᶠ b in Filter.atTop, a b ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ appendixCIntegral (a b) b = 0) →
      (fun b : ℝ ↦ a b - 4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b))
        =O[Filter.atTop] (fun b : ℝ ↦ b * Real.exp (-Real.pi * b))) :=
  ⟨appendixCIntegral_exists_root, appendixCIntegral_root_asymptotic⟩

end Papers.arxiv_2101_02269
