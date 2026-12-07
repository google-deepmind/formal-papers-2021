module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Shiva Sheybani, Hamid
   Reza Moradi, "Matrix Fej\'{e}r and Levin-Ste\v{c}kin Inequalities", arXiv:2102.07335v2,
   https://arxiv.org/abs/2102.07335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07335.Defs

import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Synchronous Functions, Chebyshev Refinements, and Reverse Levin–Stečkin Inequalities

This module formalizes Section 5 of Sababheh–Sheybani–Moradi (`arXiv:2102.07335v2`):

1. **Synchronous and opposite-monotonicity functions and the Chebyshev inequality** (Section 5,
   lines 285–292): `IsSynchronousOn`, `IsAsynchronousOn`, monotonicity sufficient conditions,
   the Korkine double-integral identity, and the classical Chebyshev integral inequalities on
   $[a, b]$ and $[0, 1]$.
2. **Average-variance Chebyshev upper bound (Theorem 5.3)** (Section 5, lines 386–409): pointwise
   bound $(f(t) - f(s))(g(t) - g(s)) \le \frac{1}{2}((f(t) - f(s))^2 + (g(t) - g(s))^2)$ and the
   resulting integral upper bound by the arithmetic mean of the variances of $f$ and $g$.
3. **Variance-extremum Chebyshev bounds (Theorem 5.1)** (Section 5, lines 294–344):
   pointwise and double-integral $\min$/$\max$ bounds, unconditional $\max$-variance upper bounds
   in both the synchronous and opposite-monotonicity cases, sharp repaired $\min$-variance lower
   bounds under comparative oscillation dominance (with non-vacuity witness
   `witness_thm5_1_min_variance_le_chebyshev`), and polynomial counterexamples on $[0, 1]$ to the
   unguarded $\min$-variance lower bounds.
4. **Refinement and reverse of the scalar Levin–Stečkin inequality (Theorem 5.2)** (Section 5,
   lines 348–383): antitonicity of the symmetrization $t \mapsto \frac{f(t) + f(1 - t)}{2}$ on
   $[0, \frac{1}{2}]$ for convex $f$ on $[0, 1]$, unconditional $\max$ reverse Levin–Stečkin
   inequalities, sharp repaired $\min$ refinements under comparative oscillation dominance on
   $[0, \frac{1}{2}]$ (with non-vacuity witness `witness_thm5_2_min_le_reverse_levinSteckin`), and
   a polynomial counterexample refuting the unguarded $\min$ bound.

## Main declarations

* `Papers.arxiv_2102_07335.IsSynchronousOn`, `Papers.arxiv_2102_07335.IsAsynchronousOn`
* `Papers.arxiv_2102_07335.isSynchronousOn_of_monotoneOn`,
  `Papers.arxiv_2102_07335.isSynchronousOn_of_antitoneOn`,
  `Papers.arxiv_2102_07335.isAsynchronousOn_of_monotoneOn_antitoneOn`,
  `Papers.arxiv_2102_07335.isAsynchronousOn_of_antitoneOn_monotoneOn`
* `Papers.arxiv_2102_07335.korkine_inner_integral_eq`,
  `Papers.arxiv_2102_07335.korkine_double_integral_eq`,
  `Papers.arxiv_2102_07335.korkine_double_integral_sq_eq`
* `Papers.arxiv_2102_07335.chebyshev_integral_le_of_isSynchronousOn`,
  `Papers.arxiv_2102_07335.chebyshev_integral_le_of_isAsynchronousOn`
* `Papers.arxiv_2102_07335.synchronous_chebyshev_le_avg_variance`,
  `Papers.arxiv_2102_07335.chebyshev_scaled_le_avg_variance`
* `Papers.arxiv_2102_07335.synchronous_chebyshev_le_max_variance`,
  `Papers.arxiv_2102_07335.asynchronous_chebyshev_le_max_variance`,
  `Papers.arxiv_2102_07335.synchronous_min_variance_le_chebyshev_of_oscillation_le`,
  `Papers.arxiv_2102_07335.asynchronous_min_variance_le_chebyshev_of_oscillation_le`,
  `Papers.arxiv_2102_07335.witness_thm5_1_min_variance_le_chebyshev`,
  `Papers.arxiv_2102_07335.counterexample_thm5_1_synchronous_min_bound`,
  `Papers.arxiv_2102_07335.counterexample_thm5_1_asynchronous_min_bound`
* `Papers.arxiv_2102_07335.antitoneOn_half_of_convexOn_of_isSymmetricOnUnit`,
  `Papers.arxiv_2102_07335.reverse_levinSteckin_half_le_max`,
  `Papers.arxiv_2102_07335.reverse_levinSteckin_unit_le_max`,
  `Papers.arxiv_2102_07335.reverse_levinSteckin_le_max`,
  `Papers.arxiv_2102_07335.min_le_reverse_levinSteckin_half_of_oscillation_le`,
  `Papers.arxiv_2102_07335.min_le_reverse_levinSteckin_of_oscillation_le`,
  `Papers.arxiv_2102_07335.witness_thm5_2_min_le_reverse_levinSteckin`,
  `Papers.arxiv_2102_07335.counterexample_thm5_2_min_bound`

## Source correspondence

Read against `main.tex` (`arXiv:2102.07335v2`):

* Section 5, lines 285–292: `IsSynchronousOn`, `IsAsynchronousOn`, monotonicity sufficient
  conditions, `chebyshev_integral_le_of_isSynchronousOn`,
  `chebyshev_integral_le_of_isAsynchronousOn`.
* Section 5, Theorem 5.1 (lines 294–344): `korkine_inner_integral_eq`,
  `korkine_double_integral_eq`, `korkine_double_integral_sq_eq`,
  `synchronous_double_integral_min_max_bounds`, `synchronous_chebyshev_le_max_variance`,
  `asynchronous_chebyshev_le_max_variance`,
  `synchronous_min_variance_le_chebyshev_of_oscillation_le`,
  `asynchronous_min_variance_le_chebyshev_of_oscillation_le`,
  `witness_thm5_1_min_variance_le_chebyshev`,
  `counterexample_thm5_1_synchronous_min_bound`,
  `counterexample_thm5_1_asynchronous_min_bound`.
* Section 5, Theorem 5.2 (lines 348–383): `antitoneOn_half_of_convexOn_of_isSymmetricOnUnit`,
  `reverse_levinSteckin_symmetric_le_max`, `reverse_levinSteckin_half_le_max`,
  `reverse_levinSteckin_unit_le_max`, `reverse_levinSteckin_le_max`,
  `min_le_reverse_levinSteckin_half_of_oscillation_le`,
  `min_le_reverse_levinSteckin_of_oscillation_le`,
  `witness_thm5_2_min_le_reverse_levinSteckin`, `counterexample_thm5_2_min_bound`.
* Section 5, Theorem 5.3 (lines 386–409): `mul_sub_le_avg_sq_sub`,
  `chebyshev_scaled_le_avg_variance`, `synchronous_chebyshev_le_avg_variance`.

## Formalization Notes

In the proof of Theorem 5.1 (lines 323–332), integrating the pointwise lower bound
$\min((f(t) - f(s))^2, (g(t) - g(s))^2) \le (f(t) - f(s))(g(t) - g(s))$ over $(s, t) \in [a, b]^2$
yields $\int_a^b \int_a^b \min((f(t) - f(s))^2, (g(t) - g(s))^2) \, ds \, dt$, which in general is
strictly smaller than $\min(\int_a^b \int_a^b (f(t) - f(s))^2 \, ds \, dt,
\int_a^b \int_a^b (g(t) - g(s))^2 \, ds \, dt)$ by concavity of $\min$. The same exchange is
invoked in Theorem 5.2 (lines 361–363 and 376–380). Both $\max$ upper bounds hold unconditionally;
the $\min$ lower bounds hold under comparative oscillation dominance and fail without it, as shown
by `counterexample_thm5_1_synchronous_min_bound`,
`counterexample_thm5_1_asynchronous_min_bound`, and `counterexample_thm5_2_min_bound`. See
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2102_07335

open MeasureTheory Set

/-! ### Synchronous and Opposite-Monotonicity Functions -/

/-- Two functions $f, g : \mathbb{R} \to \mathbb{R}$ are synchronous on a set
$s \subseteq \mathbb{R}$ (Section 5, lines 285–286) if
$(f(x) - f(y))(g(x) - g(y)) \ge 0$ for all $x, y \in s$. -/
def IsSynchronousOn (s : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f x - f y) * (g x - g y)

/-- Characterizes `IsSynchronousOn s f g` by pairwise nonnegative increment products. -/
theorem isSynchronousOn_iff {s : Set ℝ} {f g : ℝ → ℝ} :
    IsSynchronousOn s f g ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f x - f y) * (g x - g y) := by rfl

/-- Two functions $f, g : \mathbb{R} \to \mathbb{R}$ are asynchronous (have opposite relative
increments) on a set $s \subseteq \mathbb{R}$ (Section 5, lines 285–286) if
$(f(x) - f(y))(g(x) - g(y)) \le 0$ for all $x, y \in s$. -/
def IsAsynchronousOn (s : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (f x - f y) * (g x - g y) ≤ 0

/-- Characterizes `IsAsynchronousOn s f g` by pairwise nonpositive increment products. -/
theorem isAsynchronousOn_iff {s : Set ℝ} {f g : ℝ → ℝ} :
    IsAsynchronousOn s f g ↔ ∀ x ∈ s, ∀ y ∈ s, (f x - f y) * (g x - g y) ≤ 0 := by rfl

/-- Synchronicity on $s$ is symmetric in $f$ and $g$. -/
theorem IsSynchronousOn.symm {s : Set ℝ} {f g : ℝ → ℝ} (h : IsSynchronousOn s f g) :
    IsSynchronousOn s g f := fun x hx y hy ↦ by
  rw [mul_comm]
  exact h x hx y hy

/-- Every function $f : \mathbb{R} \to \mathbb{R}$ is synchronous with itself on any set $s$. -/
theorem isSynchronousOn_self (s : Set ℝ) (f : ℝ → ℝ) : IsSynchronousOn s f f :=
  fun _ _ _ _ ↦ mul_self_nonneg _

/-- Asynchronicity on $s$ is symmetric in $f$ and $g$. -/
theorem IsAsynchronousOn.symm {s : Set ℝ} {f g : ℝ → ℝ} (h : IsAsynchronousOn s f g) :
    IsAsynchronousOn s g f := fun x hx y hy ↦ by
  rw [mul_comm]
  exact h x hx y hy

/-- Negating the second function converts synchronicity into asynchronicity. -/
theorem IsSynchronousOn.neg_right {s : Set ℝ} {f g : ℝ → ℝ} (h : IsSynchronousOn s f g) :
    IsAsynchronousOn s f (fun t ↦ -g t) := fun x hx y hy ↦ by
  have hxy := h x hx y hy
  linarith [show (f x - f y) * (-g x - -g y) = -((f x - f y) * (g x - g y)) by ring]

/-- Negating the second function converts asynchronicity into synchronicity. -/
theorem IsAsynchronousOn.neg_right {s : Set ℝ} {f g : ℝ → ℝ} (h : IsAsynchronousOn s f g) :
    IsSynchronousOn s f (fun t ↦ -g t) := fun x hx y hy ↦ by
  have hxy := h x hx y hy
  linarith [show (f x - f y) * (-g x - -g y) = -((f x - f y) * (g x - g y)) by ring]

/-- Two non-decreasing functions on $s$ are synchronous on $s$ (Section 5, lines 287–288). -/
theorem isSynchronousOn_of_monotoneOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
    IsSynchronousOn s f g := by
  intro x hx y hy
  rcases le_total y x with hyx | hxy
  · exact mul_nonneg (sub_nonneg.mpr (hf hy hx hyx)) (sub_nonneg.mpr (hg hy hx hyx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hx hy hxy))
      (sub_nonpos.mpr (hg hx hy hxy))

/-- Two non-increasing functions on $s$ are synchronous on $s$ (Section 5, lines 287–288). -/
theorem isSynchronousOn_of_antitoneOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : AntitoneOn f s) (hg : AntitoneOn g s) :
    IsSynchronousOn s f g := by
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg (sub_nonneg.mpr (hf hx hy hxy)) (sub_nonneg.mpr (hg hx hy hxy))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hy hx hyx))
      (sub_nonpos.mpr (hg hy hx hyx))

/-- If $f$ is non-decreasing on $s$ and $g$ is non-increasing on $s$, then $f$ and $g$ are
asynchronous on $s$ (Section 5, lines 288–289). -/
theorem isAsynchronousOn_of_monotoneOn_antitoneOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f s) (hg : AntitoneOn g s) :
    IsAsynchronousOn s f g := by
  intro x hx y hy
  rcases le_total y x with hyx | hxy
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hy hx hyx))
      (sub_nonpos.mpr (hg hy hx hyx))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hx hy hxy))
      (sub_nonneg.mpr (hg hx hy hxy))

/-- If $f$ is non-increasing on $s$ and $g$ is non-decreasing on $s$, then $f$ and $g$ are
asynchronous on $s$ (Section 5, lines 288–289). -/
theorem isAsynchronousOn_of_antitoneOn_monotoneOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : AntitoneOn f s) (hg : MonotoneOn g s) :
    IsAsynchronousOn s f g :=
  (isAsynchronousOn_of_monotoneOn_antitoneOn hg hf).symm

/-! ### Korkine Identity and Classical Chebyshev Integral Inequalities -/

/-- Inner integral expansion in the Korkine identity (Section 5, line 326): for continuous
functions $f, g$ on $[a, b]$ ($a \le b$) and any $t \in \mathbb{R}$,
$\int_a^b (f(t) - f(s))(g(t) - g(s)) \, ds =
(b - a) f(t) g(t) + \int_a^b f(s) g(s) \, ds - g(t) \int_a^b f(s) \, ds -
f(t) \int_a^b g(s) \, ds$. -/
theorem korkine_inner_integral_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) (t : ℝ) :
    (∫ s in a..b, (f t - f s) * (g t - g s)) =
      (b - a) * (f t * g t) + (∫ s in a..b, f s * g s) -
        g t * (∫ s in a..b, f s) - f t * (∫ s in a..b, g s) := by
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hfgi : IntervalIntegrable (fun s ↦ f s * g s) volume a b :=
    (hfc.mul hgc).intervalIntegrable_of_Icc hab
  have hrew : (fun s ↦ (f t - f s) * (g t - g s)) =
      fun s ↦ ((f t * g t) + f s * g s) - (g t * f s + f t * g s) := by
    ext s
    ring
  rw [hrew,
    intervalIntegral.integral_sub (intervalIntegrable_const.add hfgi)
      ((hfi.const_mul (g t)).add (hgi.const_mul (f t))),
    intervalIntegral.integral_add intervalIntegrable_const hfgi,
    intervalIntegral.integral_add (hfi.const_mul (g t)) (hgi.const_mul (f t)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- **Korkine's double-integral identity** (Section 5, lines 310–332): for continuous functions
$f, g$ on $[a, b]$ ($a \le b$),
$\int_a^b \int_a^b (f(t) - f(s))(g(t) - g(s)) \, ds \, dt =
2 \left((b - a) \int_a^b f(t) g(t) \, dt -
\left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right)\right)$. -/
theorem korkine_double_integral_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, ∫ s in a..b, (f t - f s) * (g t - g s)) =
      2 * ((b - a) * (∫ t in a..b, f t * g t) -
        (∫ t in a..b, f t) * (∫ t in a..b, g t)) := by
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hfgi : IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
    (hfc.mul hgc).intervalIntegrable_of_Icc hab
  simp_rw [korkine_inner_integral_eq hab hfc hgc]
  set If := ∫ s in a..b, f s
  set Ig := ∫ s in a..b, g s
  set Ifg := ∫ s in a..b, f s * g s
  have h1 : IntervalIntegrable (fun t ↦ (b - a) * (f t * g t) + Ifg) volume a b :=
    (hfgi.const_mul (b - a)).add intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t ↦ g t * If) volume a b := hgi.mul_const If
  have h3 : IntervalIntegrable (fun t ↦ f t * Ig) volume a b := hfi.mul_const Ig
  rw [intervalIntegral.integral_sub (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_add (hfgi.const_mul (b - a)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, smul_eq_mul]
  ring

/-- **Korkine's variance identity** ($g = f$, Section 5, lines 325, 330): for continuous $f$ on
$[a, b]$ ($a \le b$),
$\int_a^b \int_a^b (f(t) - f(s))^2 \, ds \, dt =
2 \left((b - a) \int_a^b f(t)^2 \, dt - \left(\int_a^b f(t) \, dt\right)^2\right)$. -/
theorem korkine_double_integral_sq_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, ∫ s in a..b, (f t - f s) ^ 2) =
      2 * ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2) := by
  simpa only [sq] using korkine_double_integral_eq hab hfc hfc

/-- Scaled Chebyshev integral inequality on $[a, b]$ for synchronous functions: if $f, g$ are
continuous and synchronous on $[a, b]$ ($a \le b$), then
$\left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right) \le
(b - a) \int_a^b f(t) g(t) \, dt$. -/
theorem chebyshev_scaled_integral_le_of_isSynchronousOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hsync : IsSynchronousOn (Icc a b) f g) :
    (∫ t in a..b, f t) * (∫ t in a..b, g t) ≤ (b - a) * ∫ t in a..b, f t * g t := by
  have hnonneg : 0 ≤ ∫ t in a..b, ∫ s in a..b, (f t - f s) * (g t - g s) :=
    intervalIntegral.integral_nonneg hab fun t ht ↦
      intervalIntegral.integral_nonneg hab fun s hs ↦ hsync t ht s hs
  rw [korkine_double_integral_eq hab hfc hgc] at hnonneg
  linarith

/-- Scaled Chebyshev integral inequality on $[a, b]$ for asynchronous functions: if $f, g$ are
continuous and asynchronous on $[a, b]$ ($a \le b$), then
$(b - a) \int_a^b f(t) g(t) \, dt \le
\left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right)$. -/
theorem chebyshev_scaled_integral_le_of_isAsynchronousOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hasync : IsAsynchronousOn (Icc a b) f g) :
    (b - a) * (∫ t in a..b, f t * g t) ≤ (∫ t in a..b, f t) * (∫ t in a..b, g t) := by
  have hgc_neg : ContinuousOn (fun t ↦ -g t) (Icc a b) := hgc.neg
  have h := chebyshev_scaled_integral_le_of_isSynchronousOn hab hfc hgc_neg hasync.neg_right
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  linarith

/-- Normalized Chebyshev integral inequality on $[a, b]$ ($a < b$) for synchronous functions. -/
theorem chebyshev_integral_le_of_isSynchronousOn_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hsync : IsSynchronousOn (Icc a b) f g) :
    ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) ≤
      (b - a)⁻¹ * ∫ t in a..b, f t * g t := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hscaled := chebyshev_scaled_integral_le_of_isSynchronousOn hab.le hfc hgc hsync
  have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg (b - a)⁻¹)
  have h1 : (b - a)⁻¹ ^ 2 * ((∫ t in a..b, f t) * ∫ t in a..b, g t) =
      ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by ring
  have h2 : (b - a)⁻¹ ^ 2 * ((b - a) * ∫ t in a..b, f t * g t) =
      (b - a)⁻¹ * ∫ t in a..b, f t * g t := by
    field_simp [hpos.ne']
  rwa [h1, h2] at hmul

/-- Normalized Chebyshev integral inequality on $[a, b]$ ($a < b$) for asynchronous functions. -/
theorem chebyshev_integral_le_of_isAsynchronousOn_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hasync : IsAsynchronousOn (Icc a b) f g) :
    (b - a)⁻¹ * (∫ t in a..b, f t * g t) ≤
      ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hscaled := chebyshev_scaled_integral_le_of_isAsynchronousOn hab.le hfc hgc hasync
  have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg (b - a)⁻¹)
  have h1 : (b - a)⁻¹ ^ 2 * ((b - a) * ∫ t in a..b, f t * g t) =
      (b - a)⁻¹ * ∫ t in a..b, f t * g t := by
    field_simp [hpos.ne']
  have h2 : (b - a)⁻¹ ^ 2 * ((∫ t in a..b, f t) * ∫ t in a..b, g t) =
      ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by ring
  rwa [h1, h2] at hmul

/-- Classical Chebyshev integral inequality on $[0, 1]$ for synchronous functions (Section 5,
lines 291–292):
$\left(\int_0^1 f(t) \, dt\right)\left(\int_0^1 g(t) \, dt\right) \le
\int_0^1 f(t) g(t) \, dt$. -/
theorem chebyshev_integral_le_of_isSynchronousOn {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (hsync : IsSynchronousOn (Icc 0 1) f g) :
    (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) ≤
      ∫ t in (0 : ℝ)..1, f t * g t := by
  simpa using chebyshev_scaled_integral_le_of_isSynchronousOn zero_le_one hfc hgc hsync

/-- Classical Chebyshev integral inequality on $[0, 1]$ for opposite-monotonicity (asynchronous)
functions (Section 5, lines 288–292):
$\int_0^1 f(t) g(t) \, dt \le
\left(\int_0^1 f(t) \, dt\right)\left(\int_0^1 g(t) \, dt\right)$. -/
theorem chebyshev_integral_le_of_isAsynchronousOn {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (hasync : IsAsynchronousOn (Icc 0 1) f g) :
    (∫ t in (0 : ℝ)..1, f t * g t) ≤
      (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) := by
  simpa using chebyshev_scaled_integral_le_of_isAsynchronousOn zero_le_one hfc hgc hasync

/-- Classical Chebyshev integral inequality on $[0, 1]$ for two non-decreasing functions
(Section 5, lines 291–292). -/
theorem chebyshev_integral_le_of_monotoneOn {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (hf : MonotoneOn f (Icc 0 1)) (hg : MonotoneOn g (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) ≤
      ∫ t in (0 : ℝ)..1, f t * g t :=
  chebyshev_integral_le_of_isSynchronousOn hfc hgc (isSynchronousOn_of_monotoneOn hf hg)

/-- Classical Chebyshev integral inequality on $[0, 1]$ for two non-increasing functions
(Section 5, lines 291–292). -/
theorem chebyshev_integral_le_of_antitoneOn {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (hf : AntitoneOn f (Icc 0 1)) (hg : AntitoneOn g (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) ≤
      ∫ t in (0 : ℝ)..1, f t * g t :=
  chebyshev_integral_le_of_isSynchronousOn hfc hgc (isSynchronousOn_of_antitoneOn hf hg)

/-! ### Theorem 5.3: Average-Variance Upper Bound for the Chebyshev Functional -/

/-- Pointwise arithmetic-geometric mean bound on increments (Section 5, lines 397–400):
$|(f(t) - f(s))(g(t) - g(s))| \le \frac{1}{2}((f(t) - f(s))^2 + (g(t) - g(s))^2)$. -/
theorem abs_mul_sub_le_avg_sq_sub (f g : ℝ → ℝ) (t s : ℝ) :
    |(f t - f s) * (g t - g s)| ≤ ((f t - f s) ^ 2 + (g t - g s) ^ 2) / 2 := by
  rw [abs_mul]
  have hsq : 0 ≤ (|f t - f s| - |g t - g s|) ^ 2 := sq_nonneg _
  have h1 : |f t - f s| ^ 2 = (f t - f s) ^ 2 := sq_abs _
  have h2 : |g t - g s| ^ 2 = (g t - g s) ^ 2 := sq_abs _
  linarith

/-- Pointwise increment inequality used in the proof of Theorem 5.3 (Section 5, lines 396–406):
$(f(t) - f(s))(g(t) - g(s)) \le \frac{1}{2}((f(t) - f(s))^2 + (g(t) - g(s))^2)$. -/
theorem mul_sub_le_avg_sq_sub (f g : ℝ → ℝ) (t s : ℝ) :
    (f t - f s) * (g t - g s) ≤ ((f t - f s) ^ 2 + (g t - g s) ^ 2) / 2 :=
  (le_abs_self _).trans (abs_mul_sub_le_avg_sq_sub f g t s)

/-- Scaled Theorem 5.3 on $[a, b]$ ($a \le b$): for any continuous functions $f, g$ on $[a, b]$,
$(b - a) \int_a^b f(t) g(t) \, dt -
\left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right) \le
\frac{1}{2}\left(\left((b - a)\int_a^b f(t)^2 \, dt - \left(\int_a^b f(t) \, dt\right)^2\right) +
\left((b - a)\int_a^b g(t)^2 \, dt - \left(\int_a^b g(t) \, dt\right)^2\right)\right)$. -/
theorem chebyshev_scaled_le_avg_variance {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    (b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t) ≤
      (((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2) +
        ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2)) / 2 := by
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hfgi : IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
    (hfc.mul hgc).intervalIntegrable_of_Icc hab
  have hffi : IntervalIntegrable (fun t ↦ f t * f t) volume a b :=
    (hfc.mul hfc).intervalIntegrable_of_Icc hab
  have hggi : IntervalIntegrable (fun t ↦ g t * g t) volume a b :=
    (hgc.mul hgc).intervalIntegrable_of_Icc hab
  have hint_inner : ∀ t : ℝ,
      (∫ s in a..b, (f t - f s) * (g t - g s)) ≤
        ((∫ s in a..b, (f t - f s) ^ 2) + ∫ s in a..b, (g t - g s) ^ 2) / 2 := by
    intro t
    have htf : IntervalIntegrable (fun s ↦ (f t - f s) ^ 2) volume a b :=
      ((continuousOn_const.sub hfc).pow 2).intervalIntegrable_of_Icc hab
    have htg : IntervalIntegrable (fun s ↦ (g t - g s) ^ 2) volume a b :=
      ((continuousOn_const.sub hgc).pow 2).intervalIntegrable_of_Icc hab
    have htfg : IntervalIntegrable (fun s ↦ (f t - f s) * (g t - g s)) volume a b :=
      ((continuousOn_const.sub hfc).mul (continuousOn_const.sub hgc)).intervalIntegrable_of_Icc hab
    have hmono := intervalIntegral.integral_mono_on hab htfg ((htf.add htg).div_const 2)
      fun s _ ↦ mul_sub_le_avg_sq_sub f g t s
    rwa [intervalIntegral.integral_div, intervalIntegral.integral_add htf htg] at hmono
  have houter_fg : IntervalIntegrable
      (fun t ↦ ∫ s in a..b, (f t - f s) * (g t - g s)) volume a b := by
    simp_rw [korkine_inner_integral_eq hab hfc hgc]
    exact (((hfgi.const_mul (b - a)).add intervalIntegrable_const).sub
      (hgi.mul_const _)).sub (hfi.mul_const _)
  have houter_ff : IntervalIntegrable (fun t ↦ ∫ s in a..b, (f t - f s) ^ 2) volume a b := by
    simp_rw [sq, korkine_inner_integral_eq hab hfc hfc]
    exact (((hffi.const_mul (b - a)).add intervalIntegrable_const).sub
      (hfi.mul_const _)).sub (hfi.mul_const _)
  have houter_gg : IntervalIntegrable (fun t ↦ ∫ s in a..b, (g t - g s) ^ 2) volume a b := by
    simp_rw [sq, korkine_inner_integral_eq hab hgc hgc]
    exact (((hggi.const_mul (b - a)).add intervalIntegrable_const).sub
      (hgi.mul_const _)).sub (hgi.mul_const _)
  have hmono := intervalIntegral.integral_mono_on hab houter_fg
    ((houter_ff.add houter_gg).div_const 2) fun t _ ↦ hint_inner t
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add houter_ff houter_gg,
    korkine_double_integral_eq hab hfc hgc, korkine_double_integral_sq_eq hab hfc,
    korkine_double_integral_sq_eq hab hgc] at hmono
  linarith

/-- Two-sided scaled average-variance bound on $[a, b]$ ($a \le b$): for any continuous functions
$f, g$ on $[a, b]$, the absolute Chebyshev functional is bounded above by the average of the
scaled variances of $f$ and $g$. -/
theorem abs_chebyshev_scaled_le_avg_variance {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    |(b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t)| ≤
      (((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2) +
        ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2)) / 2 := by
  rw [abs_le]
  have hpos := chebyshev_scaled_le_avg_variance hab hfc hgc
  have hgc_neg : ContinuousOn (fun t ↦ -g t) (Icc a b) := hgc.neg
  have hneg := chebyshev_scaled_le_avg_variance hab hfc hgc_neg
  simp only [mul_neg, neg_sq, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith, hpos⟩

/-- **Theorem 5.3** (Section 5, lines 386–409): for continuous synchronous functions
$f, g : [0, 1] \to \mathbb{R}$,
$\int_0^1 f(t) g(t) \, dt - \left(\int_0^1 f(t) \, dt\right)\left(\int_0^1 g(t) \, dt\right) \le
\frac{1}{2}\left(\int_0^1 f(t)^2 \, dt - \left(\int_0^1 f(t) \, dt\right)^2 +
\int_0^1 g(t)^2 \, dt - \left(\int_0^1 g(t) \, dt\right)^2\right)$. -/
theorem synchronous_chebyshev_le_avg_variance {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (hsync : IsSynchronousOn (Icc 0 1) f g) :
    (∫ t in (0 : ℝ)..1, f t * g t) - (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) ≤
      (((∫ t in (0 : ℝ)..1, f t ^ 2) - (∫ t in (0 : ℝ)..1, f t) ^ 2) +
        ((∫ t in (0 : ℝ)..1, g t ^ 2) - (∫ t in (0 : ℝ)..1, g t) ^ 2)) / 2 := by
  have hcheb := chebyshev_integral_le_of_isSynchronousOn hfc hgc hsync
  have habs := abs_chebyshev_scaled_le_avg_variance zero_le_one hfc hgc
  rw [sub_zero, one_mul, one_mul, one_mul, abs_of_nonneg (sub_nonneg.mpr hcheb)] at habs
  exact habs

/-- Normalized Theorem 5.3 on a general interval $[a, b]$ ($a < b$). -/
theorem synchronous_chebyshev_le_avg_variance_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hsync : IsSynchronousOn (Icc a b) f g) :
    (b - a)⁻¹ * (∫ t in a..b, f t * g t) -
        ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) ≤
      (((b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2) +
        ((b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2)) / 2 := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hcheb := chebyshev_scaled_integral_le_of_isSynchronousOn hab.le hfc hgc hsync
  have hscaled := abs_chebyshev_scaled_le_avg_variance hab.le hfc hgc
  rw [abs_of_nonneg (sub_nonneg.mpr hcheb)] at hscaled
  have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg (b - a)⁻¹)
  have h1 : (b - a)⁻¹ ^ 2 *
      ((b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t)) =
      (b - a)⁻¹ * (∫ t in a..b, f t * g t) -
        ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by
    field_simp [hpos.ne']
  have h2 : (b - a)⁻¹ ^ 2 *
      ((((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2) +
        ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2)) / 2) =
      (((b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2) +
        ((b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2)) / 2 := by
    field_simp [hpos.ne']
  rwa [h1, h2] at hmul

/-! ### Theorem 5.1: Variance-Extremum Bounds, Repair, and Counterexamples -/

private lemma continuousOn_intervalIntegral_of_continuousOn {H : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hH : ContinuousOn H (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..b, H (t, s)) (Icc a b) := by
  intro t₀ ht₀
  have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hunif := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hH)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hba1 : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ, hH_unif⟩ := hunif (ε / (b - a + 1)) (div_pos hε hba1)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hslice : ∀ u ∈ Icc a b, IntervalIntegrable (fun s ↦ H (u, s)) volume a b := fun u hu ↦
    (hH.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hs ↦ ⟨hu, hs⟩)).intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hslice t ht) (hslice t₀ ht₀),
    ← Real.norm_eq_abs]
  have hle : ‖∫ s in a..b, (H (t, s) - H (t₀, s))‖ ≤ (ε / (b - a + 1)) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hs_mem : s ∈ Icc a b := (uIcc_of_le hab ▸ uIoc_subset_uIcc) hs
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hH_unif (t, s) ⟨ht, hs_mem⟩ (t₀, s) ⟨ht₀, hs_mem⟩
        (by simpa [Prod.dist_eq] using hdist)).le
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  calc ‖∫ s in a..b, (H (t, s) - H (t₀, s))‖
      ≤ (ε / (b - a + 1)) * (b - a) := hle
    _ < (ε / (b - a + 1)) * (b - a + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε hba1)
    _ = ε := div_mul_cancel₀ ε hba1.ne'

/-- Pointwise minimum-square lower bound on increment products (Section 5, lines 313–316):
$\min((f(t) - f(s))^2, (g(t) - g(s))^2) \le |(f(t) - f(s))(g(t) - g(s))|$. -/
theorem min_sq_sub_le_abs_mul_sub (f g : ℝ → ℝ) (t s : ℝ) :
    min ((f t - f s) ^ 2) ((g t - g s) ^ 2) ≤ |(f t - f s) * (g t - g s)| := by
  rw [abs_mul, ← sq_abs (f t - f s), ← sq_abs (g t - g s)]
  rcases le_total |f t - f s| |g t - g s| with hle | hle
  · refine (min_le_left _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · refine (min_le_right _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Pointwise maximum-square upper bound on increment products (Section 5, lines 339–342):
$|(f(t) - f(s))(g(t) - g(s))| \le \max((f(t) - f(s))^2, (g(t) - g(s))^2)$. -/
theorem abs_mul_sub_le_max_sq_sub (f g : ℝ → ℝ) (t s : ℝ) :
    |(f t - f s) * (g t - g s)| ≤ max ((f t - f s) ^ 2) ((g t - g s) ^ 2) :=
  (abs_mul_sub_le_avg_sq_sub f g t s).trans (by
    have h1 := le_max_left ((f t - f s) ^ 2) ((g t - g s) ^ 2)
    have h2 := le_max_right ((f t - f s) ^ 2) ((g t - g s) ^ 2)
    linarith)

/-- Pointwise lower and upper increment bounds for synchronous functions (Section 5,
lines 310–321 and 339–342): for $f, g$ synchronous on $s$ and $x, y \in s$,
$\min((f(x) - f(y))^2, (g(x) - g(y))^2) \le (f(x) - f(y))(g(x) - g(y)) \le
\max((f(x) - f(y))^2, (g(x) - g(y))^2)$. -/
theorem synchronous_min_max_sq_sub_bounds {s : Set ℝ} {f g : ℝ → ℝ}
    (hsync : IsSynchronousOn s f g) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    min ((f x - f y) ^ 2) ((g x - g y) ^ 2) ≤ (f x - f y) * (g x - g y) ∧
      (f x - f y) * (g x - g y) ≤ max ((f x - f y) ^ 2) ((g x - g y) ^ 2) := by
  have habs : |(f x - f y) * (g x - g y)| = (f x - f y) * (g x - g y) :=
    abs_of_nonneg (hsync x hx y hy)
  exact ⟨habs ▸ min_sq_sub_le_abs_mul_sub f g x y,
    habs ▸ abs_mul_sub_le_max_sq_sub f g x y⟩

/-- Unconditional double-integral bounds from integrating the pointwise $\min$ and $\max$
inequalities of Theorem 5.1 over $[a, b]^2$ (Section 5, lines 320–322 and 340–342): for
synchronous continuous $f, g$ on $[a, b]$ ($a \le b$),
$\frac{1}{2}\int_a^b \int_a^b \min((f(t) - f(s))^2, (g(t) - g(s))^2) \, ds \, dt \le
(b - a)\int_a^b f(t)g(t) \, dt - \left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right)
\le \frac{1}{2}\int_a^b \int_a^b \max((f(t) - f(s))^2, (g(t) - g(s))^2) \, ds \, dt$. -/
theorem synchronous_double_integral_min_max_bounds {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hsync : IsSynchronousOn (Icc a b) f g) :
    (1 / 2 : ℝ) * (∫ t in a..b, ∫ s in a..b, min ((f t - f s) ^ 2) ((g t - g s) ^ 2)) ≤
        (b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t) ∧
      (b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t) ≤
        (1 / 2 : ℝ) * (∫ t in a..b, ∫ s in a..b, max ((f t - f s) ^ 2) ((g t - g s) ^ 2)) := by
  have hfst : MapsTo Prod.fst (Icc a b ×ˢ Icc a b) (Icc a b) := mapsTo_fst_prod
  have hsnd : MapsTo Prod.snd (Icc a b ×ˢ Icc a b) (Icc a b) := mapsTo_snd_prod
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) ^ 2) (Icc a b ×ˢ Icc a b) :=
    ((hfc.comp continuousOn_fst hfst).sub (hfc.comp continuousOn_snd hsnd)).pow 2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (g p.1 - g p.2) ^ 2) (Icc a b ×ˢ Icc a b) :=
    ((hgc.comp continuousOn_fst hfst).sub (hgc.comp continuousOn_snd hsnd)).pow 2
  have hFG_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) (Icc a b ×ˢ Icc a b) :=
    ((hfc.comp continuousOn_fst hfst).sub (hfc.comp continuousOn_snd hsnd)).mul
      ((hgc.comp continuousOn_fst hfst).sub (hgc.comp continuousOn_snd hsnd))
  have hmin_int : IntervalIntegrable
      (fun t ↦ ∫ s in a..b, min ((f t - f s) ^ 2) ((g t - g s) ^ 2)) volume a b :=
    (continuousOn_intervalIntegral_of_continuousOn hab
      (hF_cont.inf hG_cont)).intervalIntegrable_of_Icc hab
  have hmax_int : IntervalIntegrable
      (fun t ↦ ∫ s in a..b, max ((f t - f s) ^ 2) ((g t - g s) ^ 2)) volume a b :=
    (continuousOn_intervalIntegral_of_continuousOn hab
      (hF_cont.sup hG_cont)).intervalIntegrable_of_Icc hab
  have hfg_int : IntervalIntegrable
      (fun t ↦ ∫ s in a..b, (f t - f s) * (g t - g s)) volume a b :=
    (continuousOn_intervalIntegral_of_continuousOn hab hFG_cont).intervalIntegrable_of_Icc hab
  have hlow : (∫ t in a..b, ∫ s in a..b, min ((f t - f s) ^ 2) ((g t - g s) ^ 2)) ≤
      ∫ t in a..b, ∫ s in a..b, (f t - f s) * (g t - g s) := by
    refine intervalIntegral.integral_mono_on hab hmin_int hfg_int fun t ht ↦ ?_
    have htf : ContinuousOn (fun s ↦ (f t - f s) ^ 2) (Icc a b) :=
      (continuousOn_const.sub hfc).pow 2
    have htg : ContinuousOn (fun s ↦ (g t - g s) ^ 2) (Icc a b) :=
      (continuousOn_const.sub hgc).pow 2
    have htfg : ContinuousOn (fun s ↦ (f t - f s) * (g t - g s)) (Icc a b) :=
      (continuousOn_const.sub hfc).mul (continuousOn_const.sub hgc)
    exact intervalIntegral.integral_mono_on hab ((htf.inf htg).intervalIntegrable_of_Icc hab)
      (htfg.intervalIntegrable_of_Icc hab) fun s hs ↦
        (synchronous_min_max_sq_sub_bounds hsync ht hs).1
  have hupp : (∫ t in a..b, ∫ s in a..b, (f t - f s) * (g t - g s)) ≤
      ∫ t in a..b, ∫ s in a..b, max ((f t - f s) ^ 2) ((g t - g s) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hfg_int hmax_int fun t ht ↦ ?_
    have htf : ContinuousOn (fun s ↦ (f t - f s) ^ 2) (Icc a b) :=
      (continuousOn_const.sub hfc).pow 2
    have htg : ContinuousOn (fun s ↦ (g t - g s) ^ 2) (Icc a b) :=
      (continuousOn_const.sub hgc).pow 2
    have htfg : ContinuousOn (fun s ↦ (f t - f s) * (g t - g s)) (Icc a b) :=
      (continuousOn_const.sub hfc).mul (continuousOn_const.sub hgc)
    exact intervalIntegral.integral_mono_on hab (htfg.intervalIntegrable_of_Icc hab)
      ((htf.sup htg).intervalIntegrable_of_Icc hab) fun s hs ↦
        (synchronous_min_max_sq_sub_bounds hsync ht hs).2
  rw [korkine_double_integral_eq hab hfc hgc] at hlow hupp
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 5.1, unconditional scaled `max` upper bound**: for any continuous
functions $f, g$ on $[a, b]$ ($a \le b$),
$|(b - a) \int_a^b f(t) g(t) \, dt -
\left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right)| \le
\max\left((b - a)\int_a^b f(t)^2 \, dt - \left(\int_a^b f(t) \, dt\right)^2,
(b - a)\int_a^b g(t)^2 \, dt - \left(\int_a^b g(t) \, dt\right)^2\right)$. -/
theorem abs_chebyshev_scaled_le_max_variance {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    |(b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t)| ≤
      max ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2)
        ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2) := by
  refine (abs_chebyshev_scaled_le_avg_variance hab hfc hgc).trans ?_
  have h1 := le_max_left ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2)
    ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2)
  have h2 := le_max_right ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2)
    ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2)
  linarith

/-- **Theorem 5.1, synchronous `max` upper bound** (Section 5, lines 295–300): for
continuous functions $f, g : [a, b] \to \mathbb{R}$ ($a < b$),
$\frac{1}{b - a}\int_a^b f(t) g(t) \, dt -
\left(\frac{1}{b - a}\int_a^b f(t) \, dt\right)\left(\frac{1}{b - a}\int_a^b g(t) \, dt\right) \le
\max\left(\frac{1}{b - a}\int_a^b f(t)^2 \, dt - \left(\frac{1}{b - a}\int_a^b f(t) \, dt\right)^2,
\frac{1}{b - a}\int_a^b g(t)^2 \, dt - \left(\frac{1}{b - a}\int_a^b g(t) \, dt\right)^2\right)$. -/
theorem synchronous_chebyshev_le_max_variance {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    (b - a)⁻¹ * (∫ t in a..b, f t * g t) -
        ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) ≤
      max ((b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2)
        ((b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hscaled := (le_abs_self _).trans (abs_chebyshev_scaled_le_max_variance hab.le hfc hgc)
  have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg (b - a)⁻¹)
  rw [mul_max_of_nonneg _ _ (sq_nonneg (b - a)⁻¹)] at hmul
  have h1 : (b - a)⁻¹ ^ 2 *
      ((b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t)) =
      (b - a)⁻¹ * (∫ t in a..b, f t * g t) -
        ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by
    field_simp [hpos.ne']
  have h2 : (b - a)⁻¹ ^ 2 * ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2) =
      (b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2 := by
    field_simp [hpos.ne']
  have h3 : (b - a)⁻¹ ^ 2 * ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2) =
      (b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2 := by
    field_simp [hpos.ne']
  rwa [h1, h2, h3] at hmul

/-- **Theorem 5.1, opposite-monotonicity `max` upper bound** (Section 5,
lines 301–306): for continuous functions $f, g : [a, b] \to \mathbb{R}$ ($a < b$),
$\left(\frac{1}{b - a}\int_a^b f(t) \, dt\right)\left(\frac{1}{b - a}\int_a^b g(t) \, dt\right) -
\frac{1}{b - a}\int_a^b f(t) g(t) \, dt \le
\max\left(\frac{1}{b - a}\int_a^b f(t)^2 \, dt - \left(\frac{1}{b - a}\int_a^b f(t) \, dt\right)^2,
\frac{1}{b - a}\int_a^b g(t)^2 \, dt - \left(\frac{1}{b - a}\int_a^b g(t) \, dt\right)^2\right)$. -/
theorem asynchronous_chebyshev_le_max_variance {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) -
        (b - a)⁻¹ * (∫ t in a..b, f t * g t) ≤
      max ((b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2)
        ((b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2) := by
  have hgc_neg : ContinuousOn (fun t ↦ -g t) (Icc a b) := hgc.neg
  have h := synchronous_chebyshev_le_max_variance hab hfc hgc_neg
  simp only [mul_neg, neg_sq, intervalIntegral.integral_neg] at h
  linarith

/-- **Sharp repaired scaled `min` lower bound of Theorem 5.1 (synchronous case)**:
if $f, g$ are continuous and synchronous on $[a, b]$ ($a \le b$) and one function has smaller or
equal oscillation than the other across $[a, b]^2$, then
$\min\left((b - a)\int_a^b f(t)^2 \, dt - \left(\int_a^b f(t) \, dt\right)^2,
(b - a)\int_a^b g(t)^2 \, dt - \left(\int_a^b g(t) \, dt\right)^2\right) \le
(b - a)\int_a^b f(t) g(t) \, dt -
\left(\int_a^b f(t) \, dt\right)\left(\int_a^b g(t) \, dt\right)$. -/
theorem synchronous_min_variance_le_chebyshev_scaled_of_oscillation_le {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hsync : IsSynchronousOn (Icc a b) f g)
    (hosc : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ |g t - g s|) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g t - g s| ≤ |f t - f s|)) :
    min ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2)
        ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2) ≤
      (b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t) := by
  have hlow := (synchronous_double_integral_min_max_bounds hab hfc hgc hsync).1
  rcases hosc with hfg | hgf
  · refine (min_le_left _ _).trans (le_trans ?_ hlow)
    have hcongr : (∫ t in a..b, ∫ s in a..b, min ((f t - f s) ^ 2) ((g t - g s) ^ 2)) =
        ∫ t in a..b, ∫ s in a..b, (f t - f s) ^ 2 := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      intro t ht
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      intro s hs
      exact min_eq_left (by
        rw [← sq_abs (f t - f s), ← sq_abs (g t - g s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg s hs t ht) 2)
    rw [hcongr, korkine_double_integral_sq_eq hab hfc]
    linarith
  · refine (min_le_right _ _).trans (le_trans ?_ hlow)
    have hcongr : (∫ t in a..b, ∫ s in a..b, min ((f t - f s) ^ 2) ((g t - g s) ^ 2)) =
        ∫ t in a..b, ∫ s in a..b, (g t - g s) ^ 2 := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      intro t ht
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      intro s hs
      exact min_eq_right (by
        rw [← sq_abs (f t - f s), ← sq_abs (g t - g s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgf s hs t ht) 2)
    rw [hcongr, korkine_double_integral_sq_eq hab hgc]
    linarith

/-- **Sharp repaired normalized `min` lower bound of Theorem 5.1 (synchronous case)**
(Section 5, lines 295–298). -/
theorem synchronous_min_variance_le_chebyshev_of_oscillation_le {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hsync : IsSynchronousOn (Icc a b) f g)
    (hosc : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ |g t - g s|) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g t - g s| ≤ |f t - f s|)) :
    min ((b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2)
        ((b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2) ≤
      (b - a)⁻¹ * (∫ t in a..b, f t * g t) -
        ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hscaled :=
    synchronous_min_variance_le_chebyshev_scaled_of_oscillation_le hab.le hfc hgc hsync hosc
  have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg (b - a)⁻¹)
  rw [mul_min_of_nonneg _ _ (sq_nonneg (b - a)⁻¹)] at hmul
  have h1 : (b - a)⁻¹ ^ 2 * ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2) =
      (b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2 := by
    field_simp [hpos.ne']
  have h2 : (b - a)⁻¹ ^ 2 * ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2) =
      (b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2 := by
    field_simp [hpos.ne']
  have h3 : (b - a)⁻¹ ^ 2 *
      ((b - a) * (∫ t in a..b, f t * g t) - (∫ t in a..b, f t) * (∫ t in a..b, g t)) =
      (b - a)⁻¹ * (∫ t in a..b, f t * g t) -
        ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) := by
    field_simp [hpos.ne']
  rwa [h1, h2, h3] at hmul

/-- **Sharp repaired scaled `min` lower bound of Theorem 5.1 (opposite-monotonicity
case)** under comparative oscillation dominance on $[a, b]$. -/
theorem asynchronous_min_variance_le_chebyshev_scaled_of_oscillation_le {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hasync : IsAsynchronousOn (Icc a b) f g)
    (hosc : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ |g t - g s|) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g t - g s| ≤ |f t - f s|)) :
    min ((b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2)
        ((b - a) * (∫ t in a..b, g t ^ 2) - (∫ t in a..b, g t) ^ 2) ≤
      (∫ t in a..b, f t) * (∫ t in a..b, g t) - (b - a) * (∫ t in a..b, f t * g t) := by
  have hosc_neg : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ |-g t - -g s|) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |-g t - -g s| ≤ |f t - f s|) := by
    have hrew : ∀ s t : ℝ, |-g t - -g s| = |g t - g s| := fun s t ↦ by
      rw [show -g t - -g s = -(g t - g s) by ring, abs_neg]
    simpa only [hrew] using hosc
  have hgc_neg : ContinuousOn (fun t ↦ -g t) (Icc a b) := hgc.neg
  have h := synchronous_min_variance_le_chebyshev_scaled_of_oscillation_le hab hfc hgc_neg
    hasync.neg_right hosc_neg
  simp only [mul_neg, neg_sq, intervalIntegral.integral_neg] at h
  linarith

/-- **Sharp repaired normalized `min` lower bound of Theorem 5.1 (opposite-monotonicity
case)** (Section 5, lines 301–304). -/
theorem asynchronous_min_variance_le_chebyshev_of_oscillation_le {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hasync : IsAsynchronousOn (Icc a b) f g)
    (hosc : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ |g t - g s|) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g t - g s| ≤ |f t - f s|)) :
    min ((b - a)⁻¹ * (∫ t in a..b, f t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, f t) ^ 2)
        ((b - a)⁻¹ * (∫ t in a..b, g t ^ 2) - ((b - a)⁻¹ * ∫ t in a..b, g t) ^ 2) ≤
      ((b - a)⁻¹ * ∫ t in a..b, f t) * ((b - a)⁻¹ * ∫ t in a..b, g t) -
        (b - a)⁻¹ * (∫ t in a..b, f t * g t) := by
  have hosc_neg : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ |-g t - -g s|) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |-g t - -g s| ≤ |f t - f s|) := by
    have hrew : ∀ s t : ℝ, |-g t - -g s| = |g t - g s| := fun s t ↦ by
      rw [show -g t - -g s = -(g t - g s) by ring, abs_neg]
    simpa only [hrew] using hosc
  have hgc_neg : ContinuousOn (fun t ↦ -g t) (Icc a b) := hgc.neg
  have h := synchronous_min_variance_le_chebyshev_of_oscillation_le hab hfc hgc_neg
    hasync.neg_right hosc_neg
  simp only [mul_neg, neg_sq, intervalIntegral.integral_neg] at h
  linarith

/-- **Counterexample to the unguarded `min` lower bound of Theorem 5.1 (synchronous case)**:
on $[0, 1]$, the polynomials $f(t) = t$ and $g(t) = t^3$ are continuous, non-decreasing, and
synchronous on $[0, 1]$, yet
$\int_0^1 f(t) g(t) \, dt - \left(\int_0^1 f(t) \, dt\right)\left(\int_0^1 g(t) \, dt\right) =
\frac{3}{40} < \frac{9}{112} = \min\left(\frac{1}{12}, \frac{9}{112}\right) =
\min\left(\int_0^1 f(t)^2 \, dt - \left(\int_0^1 f(t) \, dt\right)^2,
\int_0^1 g(t)^2 \, dt - \left(\int_0^1 g(t) \, dt\right)^2\right)$. -/
theorem counterexample_thm5_1_synchronous_min_bound :
    let f : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ t ^ 3
    ContinuousOn f (Icc 0 1) ∧
      ContinuousOn g (Icc 0 1) ∧
      MonotoneOn f (Icc 0 1) ∧
      MonotoneOn g (Icc 0 1) ∧
      IsSynchronousOn (Icc 0 1) f g ∧
      (∫ t in (0 : ℝ)..1, f t * g t) -
          (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) <
        min ((∫ t in (0 : ℝ)..1, f t ^ 2) - (∫ t in (0 : ℝ)..1, f t) ^ 2)
          ((∫ t in (0 : ℝ)..1, g t ^ 2) - (∫ t in (0 : ℝ)..1, g t) ^ 2) := by
  dsimp only
  have hf_mono : MonotoneOn (fun t : ℝ ↦ t) (Icc 0 1) := monotone_id.monotoneOn _
  have hg_mono : MonotoneOn (fun t : ℝ ↦ t ^ 3) (Icc 0 1) :=
    (Odd.strictMono_pow (by decide : Odd 3)).monotone.monotoneOn _
  refine ⟨continuousOn_id, continuousOn_id.pow 3, hf_mono, hg_mono,
    isSynchronousOn_of_monotoneOn hf_mono hg_mono, ?_⟩
  have h1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by rw [integral_id]; norm_num
  have h2 : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by rw [integral_pow]; norm_num
  have h3 : (∫ t in (0 : ℝ)..1, t ^ 3) = 1 / 4 := by rw [integral_pow]; norm_num
  have h4 : (∫ t in (0 : ℝ)..1, t * t ^ 3) = 1 / 5 := by
    rw [show (fun t : ℝ ↦ t * t ^ 3) = fun t ↦ t ^ 4 by ext t; ring, integral_pow]; norm_num
  have h6 : (∫ t in (0 : ℝ)..1, (t ^ 3) ^ 2) = 1 / 7 := by
    rw [show (fun t : ℝ ↦ (t ^ 3) ^ 2) = fun t ↦ t ^ 6 by ext t; ring, integral_pow]; norm_num
  rw [h1, h2, h3, h4, h6]; norm_num

/-- **Counterexample to the unguarded `min` lower bound of Theorem 5.1 (opposite-monotonicity
case)**: on $[0, 1]$, the polynomials $f(t) = t$ (non-decreasing) and $g(t) = -t^3$
(non-increasing) have opposite monotonicity on $[0, 1]$, yet
$\left(\int_0^1 f(t) \, dt\right)\left(\int_0^1 g(t) \, dt\right) -
\int_0^1 f(t) g(t) \, dt = \frac{3}{40} < \frac{9}{112} =
\min\left(\int_0^1 f(t)^2 \, dt - \left(\int_0^1 f(t) \, dt\right)^2,
\int_0^1 g(t)^2 \, dt - \left(\int_0^1 g(t) \, dt\right)^2\right)$. -/
theorem counterexample_thm5_1_asynchronous_min_bound :
    let f : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ -(t ^ 3)
    ContinuousOn f (Icc 0 1) ∧
      ContinuousOn g (Icc 0 1) ∧
      MonotoneOn f (Icc 0 1) ∧
      AntitoneOn g (Icc 0 1) ∧
      IsAsynchronousOn (Icc 0 1) f g ∧
      (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) -
          (∫ t in (0 : ℝ)..1, f t * g t) <
        min ((∫ t in (0 : ℝ)..1, f t ^ 2) - (∫ t in (0 : ℝ)..1, f t) ^ 2)
          ((∫ t in (0 : ℝ)..1, g t ^ 2) - (∫ t in (0 : ℝ)..1, g t) ^ 2) := by
  dsimp only
  have hf_mono : MonotoneOn (fun t : ℝ ↦ t) (Icc 0 1) := monotone_id.monotoneOn _
  have hg_anti : AntitoneOn (fun t : ℝ ↦ -(t ^ 3)) (Icc 0 1) :=
    ((Odd.strictMono_pow (by decide : Odd 3)).monotone.monotoneOn _).neg
  refine ⟨continuousOn_id, (continuousOn_id.pow 3).neg, hf_mono, hg_anti,
    isAsynchronousOn_of_monotoneOn_antitoneOn hf_mono hg_anti, ?_⟩
  have h1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by rw [integral_id]; norm_num
  have h2 : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by rw [integral_pow]; norm_num
  have h3 : (∫ t in (0 : ℝ)..1, -(t ^ 3)) = -(1 / 4) := by
    rw [intervalIntegral.integral_neg, integral_pow]; norm_num
  have h4 : (∫ t in (0 : ℝ)..1, t * -(t ^ 3)) = -(1 / 5) := by
    rw [show (fun t : ℝ ↦ t * -(t ^ 3)) = fun t ↦ -(t ^ 4) by ext t; ring,
      intervalIntegral.integral_neg, integral_pow]; norm_num
  have h6 : (∫ t in (0 : ℝ)..1, (-(t ^ 3)) ^ 2) = 1 / 7 := by
    rw [show (fun t : ℝ ↦ (-(t ^ 3)) ^ 2) = fun t ↦ t ^ 6 by ext t; ring, integral_pow]
    norm_num
  rw [h1, h2, h3, h4, h6]; norm_num

/-! ### Theorem 5.2: Refinement and Reverse of the Levin–Stečkin Inequality -/

private lemma mapsTo_one_sub_unit : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
  fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩

/-- If $f : \mathbb{R} \to \mathbb{R}$ is convex on $[0, 1]$, then its symmetrization
$g(t) = \frac{f(t) + f(1 - t)}{2}$ is non-increasing (`AntitoneOn`) on $[0, \frac{1}{2}]$
(Section 5, lines 357, 371). -/
private theorem convexOn_symmetrized_antitoneOn_half {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc 0 1) f) :
    AntitoneOn (fun t ↦ (f t + f (1 - t)) / 2) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  dsimp only
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have hy_eq : y = 1 / 2 := le_antisymm hy.2 hxy
    subst hy_eq
    exact le_rfl
  · have hpos : 0 < 1 - 2 * x := by linarith
    have hne : 1 - 2 * x ≠ 0 := hpos.ne'
    let θ := (y - x) / (1 - 2 * x)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxy) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by
      dsimp only [θ]
      rw [sub_nonneg, div_le_iff₀ hpos]
      linarith [hy.2]
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have h1x_mem : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy_comb : (1 - θ) • x + θ • (1 - x) = y := by
      simp only [smul_eq_mul, θ]
      calc (1 - (y - x) / (1 - 2 * x)) * x + (y - x) / (1 - 2 * x) * (1 - x)
          = ((1 - 2 * x - (y - x)) * x + (y - x) * (1 - x)) / (1 - 2 * x) := by
            rw [one_sub_div hne]; ring
        _ = y * (1 - 2 * x) / (1 - 2 * x) := by ring
        _ = y := mul_div_cancel_right₀ y hne
    have h1y_comb : θ • x + (1 - θ) • (1 - x) = 1 - y := by
      simp only [smul_eq_mul, θ]
      calc (y - x) / (1 - 2 * x) * x + (1 - (y - x) / (1 - 2 * x)) * (1 - x)
          = ((y - x) * x + (1 - 2 * x - (y - x)) * (1 - x)) / (1 - 2 * x) := by
            rw [one_sub_div hne]; ring
        _ = (1 - y) * (1 - 2 * x) / (1 - 2 * x) := by ring
        _ = 1 - y := mul_div_cancel_right₀ (1 - y) hne
    have h1 := @hf.2 _ hx_mem _ h1x_mem (1 - θ) θ hθ1 hθ0 (sub_add_cancel 1 θ)
    have h2 := @hf.2 _ hx_mem _ h1x_mem θ (1 - θ) hθ0 hθ1 (add_sub_cancel θ 1)
    rw [hy_comb, smul_eq_mul, smul_eq_mul] at h1
    rw [h1y_comb, smul_eq_mul, smul_eq_mul] at h2
    linarith

/-- If $f$ is convex and symmetric about $\frac{1}{2}$ on $[0, 1]$, then $f$ is non-increasing on
$[0, \frac{1}{2}]$ (Section 5, line 357). -/
theorem antitoneOn_half_of_convexOn_of_isSymmetricOnUnit {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc 0 1) f) (hfs : IsSymmetricOnUnit f) :
    AntitoneOn f (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h := convexOn_symmetrized_antitoneOn_half hf hx hy hxy
  dsimp only at h
  rw [isSymmetricOnUnit_iff.mp hfs x ⟨hx.1, by linarith [hx.2]⟩,
    isSymmetricOnUnit_iff.mp hfs y ⟨hy.1, by linarith [hy.2]⟩] at h
  linarith

/-- If $p$ is symmetric about $\frac{1}{2}$ on $[0, 1]$, then $p^2$ is also symmetric about
$\frac{1}{2}$ on $[0, 1]$. -/
theorem IsSymmetricOnUnit.sq {p : ℝ → ℝ} (hp : IsSymmetricOnUnit p) :
    IsSymmetricOnUnit (fun t ↦ p t ^ 2) :=
  isSymmetricOnUnit_iff.mpr fun t ht ↦ by
    rw [isSymmetricOnUnit_iff.mp hp t ht]

/-- If $p$ and $f$ are symmetric about $\frac{1}{2}$ on $[0, 1]$, then $p \cdot f$ is also
symmetric about $\frac{1}{2}$ on $[0, 1]$. -/
theorem IsSymmetricOnUnit.mul {p f : ℝ → ℝ} (hp : IsSymmetricOnUnit p)
    (hf : IsSymmetricOnUnit f) :
    IsSymmetricOnUnit (fun t ↦ p t * f t) :=
  isSymmetricOnUnit_iff.mpr fun t ht ↦ by
    rw [isSymmetricOnUnit_iff.mp hp t ht, isSymmetricOnUnit_iff.mp hf t ht]

/-- For any function $f : \mathbb{R} \to \mathbb{R}$, $t \mapsto \frac{f(t) + f(1 - t)}{2}$ is
symmetric about $\frac{1}{2}$ on $[0, 1]$. -/
theorem isSymmetricOnUnit_symmetrized (f : ℝ → ℝ) :
    IsSymmetricOnUnit (fun t ↦ (f t + f (1 - t)) / 2) :=
  isSymmetricOnUnit_iff.mpr fun t _ ↦ by
    rw [sub_sub_cancel, add_comm]

/-- Symmetry identity (Section 5, lines 373–375): if $p$ is symmetric about $\frac{1}{2}$ on
$[0, 1]$ and $p, f$ are continuous on $[0, 1]$, then
$\int_0^1 p(t) \frac{f(t) + f(1 - t)}{2} \, dt = \int_0^1 p(t) f(t) \, dt$. -/
theorem IsSymmetricOnUnit.integral_mul_symmetrized_eq {p f : ℝ → ℝ}
    (hp : IsSymmetricOnUnit p) (hpc : ContinuousOn p (Icc 0 1))
    (hfc : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t * ((f t + f (1 - t)) / 2)) =
      ∫ t in (0 : ℝ)..1, p t * f t := by
  have hfc1 : ContinuousOn (fun t ↦ f (1 - t)) (Icc 0 1) :=
    hfc.comp (Continuous.continuousOn (by fun_prop)) mapsTo_one_sub_unit
  have h1 : IntervalIntegrable (fun t ↦ p t * f t) volume 0 1 :=
    (hpc.mul hfc).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun t ↦ p t * f (1 - t)) volume 0 1 :=
    (hpc.mul hfc1).intervalIntegrable_of_Icc zero_le_one
  have hrew : (fun t ↦ p t * ((f t + f (1 - t)) / 2)) =
      fun t ↦ (p t * f t + p t * f (1 - t)) / 2 := by ext t; ring
  rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
    hp.integral_mul_comp_one_sub f]
  ring

/-- Symmetry identity (Section 5, lines 376–378): for continuous $f$ on $[0, 1]$,
$\frac{1}{2} \int_0^1 (f(t) + f(1 - t)) \, dt = \int_0^1 f(t) \, dt$. -/
theorem half_integral_add_comp_one_sub_eq {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1)) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (f t + f (1 - t))) = ∫ t in (0 : ℝ)..1, f t := by
  have hfc1 : ContinuousOn (fun t ↦ f (1 - t)) (Icc 0 1) :=
    hfc.comp (Continuous.continuousOn (by fun_prop)) mapsTo_one_sub_unit
  have h1 : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun t ↦ f (1 - t)) volume 0 1 :=
    hfc1.intervalIntegrable_of_Icc zero_le_one
  have hsub : (∫ t in (0 : ℝ)..1, f (1 - t)) = ∫ t in (0 : ℝ)..1, f t := by
    have hcomp := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rwa [sub_self, sub_zero] at hcomp
  rw [intervalIntegral.integral_add h1 h2, hsub]
  ring

/-- Symmetry identity for the squared symmetrization on $[0, 1]$ vs $[0, \frac{1}{2}]$:
$\frac{1}{2} \int_0^{1/2} (f(t) + f(1 - t))^2 \, dt =
\frac{1}{4} \int_0^1 (f(t) + f(1 - t))^2 \, dt$. -/
theorem half_integral_half_add_comp_one_sub_sq_eq {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1)) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2) =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2 := by
  have hsymm : IsSymmetricOnUnit (fun t ↦ (f t + f (1 - t)) ^ 2) :=
    isSymmetricOnUnit_iff.mpr fun t _ ↦ by
      rw [sub_sub_cancel, add_comm]
  have hfc1 : ContinuousOn (fun t ↦ f (1 - t)) (Icc 0 1) :=
    hfc.comp (Continuous.continuousOn (by fun_prop)) mapsTo_one_sub_unit
  have hcont : ContinuousOn (fun t ↦ (f t + f (1 - t)) ^ 2) (Icc 0 1) := (hfc.add hfc1).pow 2
  rw [hsymm.integral_unit_eq_two_mul_half (hcont.intervalIntegrable_of_Icc zero_le_one)]
  ring

/-- **Theorem 5.2 (symmetric convex intermediate step, `max` bound)** (Section 5, lines 357–369):
for continuous $p, f : [0, 1] \to \mathbb{R}$ symmetric about $\frac{1}{2}$,
$\left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right) -
\int_0^1 p(t) f(t) \, dt \le
\max\left(2 \int_0^{1/2} p(t)^2 \, dt - \left(\int_0^1 p(t) \, dt\right)^2,
2 \int_0^{1/2} f(t)^2 \, dt - \left(\int_0^1 f(t) \, dt\right)^2\right)$. -/
theorem reverse_levinSteckin_symmetric_le_max {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hpc : ContinuousOn p (Icc 0 1))
    (hf_symm : IsSymmetricOnUnit f) (hfc : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) ≤
      max (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        (2 * (∫ t in (0 : ℝ)..(1 / 2), f t ^ 2) - (∫ t in (0 : ℝ)..1, f t) ^ 2) := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hpf_symm : IsSymmetricOnUnit (fun t ↦ p t * f t) := hp_symm.mul hf_symm
  have hp_eq := hp_symm.integral_unit_eq_two_mul_half (hpc.intervalIntegrable_of_Icc zero_le_one)
  have hf_eq := hf_symm.integral_unit_eq_two_mul_half (hfc.intervalIntegrable_of_Icc zero_le_one)
  have hpf_eq := hpf_symm.integral_unit_eq_two_mul_half
    ((hpc.mul hfc).intervalIntegrable_of_Icc zero_le_one)
  have hmax := asynchronous_chebyshev_le_max_variance (by norm_num : (0 : ℝ) < 1 / 2)
    (hpc.mono hsub) (hfc.mono hsub)
  rw [hp_eq, hf_eq, hpf_eq]
  simpa [show ((1 / 2 : ℝ) - 0)⁻¹ = 2 by norm_num] using hmax

/-- **Theorem 5.2 (unconditional `max` reverse Levin–Stečkin inequality, verbatim `[0, 1/2]`
form)** (Section 5, lines 348–355): for continuous $p, f : [0, 1] \to \mathbb{R}$ with $p$
symmetric about $\frac{1}{2}$,
$\left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right) -
\int_0^1 p(t) f(t) \, dt \le
\max\left(2 \int_0^{1/2} p(t)^2 \, dt - \left(\int_0^1 p(t) \, dt\right)^2,
\frac{1}{2}\int_0^{1/2} (f(t) + f(1 - t))^2 \, dt -
\left(\frac{1}{2}\int_0^1 (f(t) + f(1 - t)) \, dt\right)^2\right)$. -/
theorem reverse_levinSteckin_half_le_max {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hpc : ContinuousOn p (Icc 0 1))
    (hfc : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) ≤
      max (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2) -
          ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t))) ^ 2) := by
  set g : ℝ → ℝ := fun t ↦ (f t + f (1 - t)) / 2
  have hfc1 : ContinuousOn (fun t ↦ f (1 - t)) (Icc 0 1) :=
    hfc.comp (Continuous.continuousOn (by fun_prop)) mapsTo_one_sub_unit
  have hgc : ContinuousOn g (Icc 0 1) := (hfc.add hfc1).div_const 2
  have hsymm := reverse_levinSteckin_symmetric_le_max hp_symm hpc
    (isSymmetricOnUnit_symmetrized f) hgc
  have hpg : (∫ t in (0 : ℝ)..1, p t * g t) = ∫ t in (0 : ℝ)..1, p t * f t :=
    hp_symm.integral_mul_symmetrized_eq hpc hfc
  have hg1 : (∫ t in (0 : ℝ)..1, g t) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t)) := by
    dsimp only [g]
    rw [intervalIntegral.integral_div]
    ring
  have hg2 : 2 * (∫ t in (0 : ℝ)..(1 / 2), g t ^ 2) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2 := by
    have hrew : (fun t ↦ g t ^ 2) = fun t ↦ (f t + f (1 - t)) ^ 2 / 4 := by
      ext t; dsimp only [g]; ring
    rw [hrew, intervalIntegral.integral_div]
    ring
  rw [hpg, hg1, hg2] at hsymm
  rw [← half_integral_add_comp_one_sub_eq hfc]
  exact hsymm

/-- **Theorem 5.2 (unconditional `max` reverse Levin–Stečkin inequality, `[0, 1]` form)**:
for continuous $p, f : [0, 1] \to \mathbb{R}$ with $p$ symmetric about $\frac{1}{2}$,
$\left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right) -
\int_0^1 p(t) f(t) \, dt \le
\max\left(\int_0^1 p(t)^2 \, dt - \left(\int_0^1 p(t) \, dt\right)^2,
\frac{1}{4}\int_0^1 (f(t) + f(1 - t))^2 \, dt - \left(\int_0^1 f(t) \, dt\right)^2\right)$. -/
theorem reverse_levinSteckin_unit_le_max {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hpc : ContinuousOn p (Icc 0 1))
    (hfc : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) ≤
      max ((∫ t in (0 : ℝ)..1, p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        ((1 / 4 : ℝ) * (∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2) -
          (∫ t in (0 : ℝ)..1, f t) ^ 2) := by
  have h := reverse_levinSteckin_half_le_max hp_symm hpc hfc
  have hp2 : 2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) = ∫ t in (0 : ℝ)..1, p t ^ 2 :=
    (hp_symm.sq.integral_unit_eq_two_mul_half
      ((hpc.pow 2).intervalIntegrable_of_Icc zero_le_one)).symm
  rwa [hp2, half_integral_half_add_comp_one_sub_sq_eq hfc,
    half_integral_add_comp_one_sub_eq hfc] at h

/-- **Theorem 5.2 (unconditional `max` reverse Levin–Stečkin inequality with $\frac{1}{2}$
prefactor on $[0, 1]$)**. -/
theorem reverse_levinSteckin_le_max {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hpc : ContinuousOn p (Icc 0 1))
    (hfc : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) ≤
      max ((∫ t in (0 : ℝ)..1, p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        (((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2) -
          (∫ t in (0 : ℝ)..1, f t) ^ 2) := by
  refine (reverse_levinSteckin_unit_le_max hp_symm hpc hfc).trans (max_le_max le_rfl ?_)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  linarith

/-- **Sharp repaired `min` refinement of the Levin–Stečkin inequality (Theorem 5.2, symmetric
convex intermediate step)** (Section 5, lines 357–369): under comparative oscillation dominance
between $p$ and $f$ on $[0, \frac{1}{2}]$. -/
theorem min_le_reverse_levinSteckin_symmetric_of_oscillation_le {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hp_mono : MonotoneOn p (Icc 0 (1 / 2)))
    (hpc : ContinuousOn p (Icc 0 1)) (hf : ConvexOn ℝ (Icc 0 1) f)
    (hf_symm : IsSymmetricOnUnit f) (hfc : ContinuousOn f (Icc 0 1))
    (hosc : (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2), |p t - p s| ≤ |f t - f s|) ∨
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2), |f t - f s| ≤ |p t - p s|)) :
    min (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        (2 * (∫ t in (0 : ℝ)..(1 / 2), f t ^ 2) - (∫ t in (0 : ℝ)..1, f t) ^ 2) ≤
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hf_anti : AntitoneOn f (Icc 0 (1 / 2)) :=
    antitoneOn_half_of_convexOn_of_isSymmetricOnUnit hf hf_symm
  have hasync : IsAsynchronousOn (Icc 0 (1 / 2)) p f :=
    isAsynchronousOn_of_monotoneOn_antitoneOn hp_mono hf_anti
  have hpf_symm : IsSymmetricOnUnit (fun t ↦ p t * f t) := hp_symm.mul hf_symm
  have hp_eq := hp_symm.integral_unit_eq_two_mul_half (hpc.intervalIntegrable_of_Icc zero_le_one)
  have hf_eq := hf_symm.integral_unit_eq_two_mul_half (hfc.intervalIntegrable_of_Icc zero_le_one)
  have hpf_eq := hpf_symm.integral_unit_eq_two_mul_half
    ((hpc.mul hfc).intervalIntegrable_of_Icc zero_le_one)
  have hmin := asynchronous_min_variance_le_chebyshev_of_oscillation_le
    (by norm_num : (0 : ℝ) < 1 / 2) (hpc.mono hsub) (hfc.mono hsub) hasync hosc
  rw [hp_eq, hf_eq, hpf_eq]
  simpa [show ((1 / 2 : ℝ) - 0)⁻¹ = 2 by norm_num] using hmin

/-- **Sharp repaired `min` refinement of the Levin–Stečkin inequality (Theorem 5.2, verbatim
`[0, 1/2]` display form)** (Section 5, lines 349–353): if $p$ is continuous, symmetric about
$\frac{1}{2}$, and non-decreasing on $[0, \frac{1}{2}]$, $f$ is convex and continuous on $[0, 1]$,
and $p$ and $g(t) = \frac{f(t) + f(1 - t)}{2}$ satisfy comparative oscillation dominance on
$[0, \frac{1}{2}]$, then
$\min\left(2 \int_0^{1/2} p(t)^2 \, dt - \left(\int_0^1 p(t) \, dt\right)^2,
\frac{1}{2}\int_0^{1/2} (f(t) + f(1 - t))^2 \, dt -
\left(\frac{1}{2}\int_0^1 (f(t) + f(1 - t)) \, dt\right)^2\right) \le
\left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right) -
\int_0^1 p(t) f(t) \, dt$. -/
theorem min_le_reverse_levinSteckin_half_of_oscillation_le {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hp_mono : MonotoneOn p (Icc 0 (1 / 2)))
    (hpc : ContinuousOn p (Icc 0 1)) (hf : ConvexOn ℝ (Icc 0 1) f)
    (hfc : ContinuousOn f (Icc 0 1))
    (hosc : (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        |p t - p s| ≤ |(f t + f (1 - t)) / 2 - (f s + f (1 - s)) / 2|) ∨
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        |(f t + f (1 - t)) / 2 - (f s + f (1 - s)) / 2| ≤ |p t - p s|)) :
    min (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2) -
          ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t))) ^ 2) ≤
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  set g : ℝ → ℝ := fun t ↦ (f t + f (1 - t)) / 2
  have hfc1 : ContinuousOn (fun t ↦ f (1 - t)) (Icc 0 1) :=
    hfc.comp (Continuous.continuousOn (by fun_prop)) mapsTo_one_sub_unit
  have hgc : ContinuousOn g (Icc 0 1) := (hfc.add hfc1).div_const 2
  have hg_symm : IsSymmetricOnUnit g := isSymmetricOnUnit_symmetrized f
  have hpg_symm : IsSymmetricOnUnit (fun t ↦ p t * g t) := hp_symm.mul hg_symm
  have hasync : IsAsynchronousOn (Icc 0 (1 / 2)) p g :=
    isAsynchronousOn_of_monotoneOn_antitoneOn hp_mono (convexOn_symmetrized_antitoneOn_half hf)
  have hmin := asynchronous_min_variance_le_chebyshev_of_oscillation_le
    (by norm_num : (0 : ℝ) < 1 / 2) (hpc.mono hsub) (hgc.mono hsub) hasync hosc
  have hp_eq := hp_symm.integral_unit_eq_two_mul_half (hpc.intervalIntegrable_of_Icc zero_le_one)
  have hg_eq := hg_symm.integral_unit_eq_two_mul_half (hgc.intervalIntegrable_of_Icc zero_le_one)
  have hpg_eq := hpg_symm.integral_unit_eq_two_mul_half
    ((hpc.mul hgc).intervalIntegrable_of_Icc zero_le_one)
  have hpg : (∫ t in (0 : ℝ)..1, p t * g t) = ∫ t in (0 : ℝ)..1, p t * f t :=
    hp_symm.integral_mul_symmetrized_eq hpc hfc
  have hg1 : (∫ t in (0 : ℝ)..1, g t) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t)) := by
    dsimp only [g]
    rw [intervalIntegral.integral_div]
    ring
  have hg2 : 2 * (∫ t in (0 : ℝ)..(1 / 2), g t ^ 2) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2 := by
    have hrew : (fun t ↦ g t ^ 2) = fun t ↦ (f t + f (1 - t)) ^ 2 / 4 := by
      ext t; dsimp only [g]; ring
    rw [hrew, intervalIntegral.integral_div]
    ring
  have hmin' : min (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
      (2 * (∫ t in (0 : ℝ)..(1 / 2), g t ^ 2) - (∫ t in (0 : ℝ)..1, g t) ^ 2) ≤
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, g t) - (∫ t in (0 : ℝ)..1, p t * g t) := by
    rw [hp_eq, hg_eq, hpg_eq]
    simpa [show ((1 / 2 : ℝ) - 0)⁻¹ = 2 by norm_num] using hmin
  rw [hpg, hg1, hg2] at hmin'
  rw [← half_integral_add_comp_one_sub_eq hfc]
  exact hmin'

/-- **Sharp repaired `min` refinement of the Levin–Stečkin inequality (Theorem 5.2, `[0, 1]`
form)** (Section 5, lines 349–353). -/
theorem min_le_reverse_levinSteckin_of_oscillation_le {p f : ℝ → ℝ}
    (hp_symm : IsSymmetricOnUnit p) (hp_mono : MonotoneOn p (Icc 0 (1 / 2)))
    (hpc : ContinuousOn p (Icc 0 1)) (hf : ConvexOn ℝ (Icc 0 1) f)
    (hfc : ContinuousOn f (Icc 0 1))
    (hosc : (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        |p t - p s| ≤ |(f t + f (1 - t)) / 2 - (f s + f (1 - s)) / 2|) ∨
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        |(f t + f (1 - t)) / 2 - (f s + f (1 - s)) / 2| ≤ |p t - p s|)) :
    min ((∫ t in (0 : ℝ)..1, p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        ((1 / 4 : ℝ) * (∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2) -
          (∫ t in (0 : ℝ)..1, f t) ^ 2) ≤
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, p t * f t) := by
  have h := min_le_reverse_levinSteckin_half_of_oscillation_le hp_symm hp_mono hpc hf hfc hosc
  have hp2 : 2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) = ∫ t in (0 : ℝ)..1, p t ^ 2 :=
    (hp_symm.sq.integral_unit_eq_two_mul_half
      ((hpc.pow 2).intervalIntegrable_of_Icc zero_le_one)).symm
  rwa [hp2, half_integral_half_add_comp_one_sub_sq_eq hfc,
    half_integral_add_comp_one_sub_eq hfc] at h

private lemma integral_two_mul_sub_one_pow_unit (n : ℕ) (hn : Even n) :
    (∫ t in (0 : ℝ)..1, (2 * t - 1) ^ n) = 1 / ((n : ℝ) + 1) := by
  have hcomp := intervalIntegral.integral_comp_mul_sub (fun u : ℝ ↦ u ^ n)
    (by norm_num : (2 : ℝ) ≠ 0) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_sub, mul_one, integral_pow, smul_eq_mul] at hcomp
  have hodd : Odd (n + 1) := hn.add_one
  rw [hcomp, show (2 : ℝ) - 1 = 1 by ring, one_pow, hodd.neg_one_pow]
  ring

private lemma integral_two_mul_sub_one_pow_half (n : ℕ) (hn : Even n) :
    (∫ t in (0 : ℝ)..(1 / 2), (2 * t - 1) ^ n) = 1 / (2 * ((n : ℝ) + 1)) := by
  have hcomp := intervalIntegral.integral_comp_mul_sub (fun u : ℝ ↦ u ^ n)
    (by norm_num : (2 : ℝ) ≠ 0) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
  simp only [mul_zero, zero_sub, integral_pow, smul_eq_mul] at hcomp
  have hodd : Odd (n + 1) := hn.add_one
  rw [hcomp, show (2 : ℝ) * (1 / 2) - 1 = 0 by ring,
    zero_pow (Nat.succ_ne_zero n), hodd.neg_one_pow]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- **Counterexample to the unguarded `min` lower bound of Theorem 5.2**:
on $[0, 1]$, let $p(t) = 16 t (1 - t) = 4(1 - (2t - 1)^2)$ and $f(t) = 5 (2t - 1)^6$. Then $p$
is continuous, nonnegative, symmetric about $\frac{1}{2}$, and non-decreasing on
$[0, \frac{1}{2}]$, and $f$ is continuous, convex, and symmetric about $\frac{1}{2}$ on $[0, 1]$,
yet
$\left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right) -
\int_0^1 p(t) f(t) \, dt = \frac{80}{63} < \frac{900}{637} = \min\left(\frac{64}{45},
\frac{900}{637}\right) =
\min\left(2 \int_0^{1/2} p(t)^2 \, dt - \left(\int_0^1 p(t) \, dt\right)^2,
\frac{1}{2}\int_0^{1/2} (f(t) + f(1 - t))^2 \, dt -
\left(\frac{1}{2}\int_0^1 (f(t) + f(1 - t)) \, dt\right)^2\right)$. -/
theorem counterexample_thm5_2_min_bound :
    let p : ℝ → ℝ := fun t ↦ 16 * t * (1 - t)
    let f : ℝ → ℝ := fun t ↦ 5 * (2 * t - 1) ^ 6
    ContinuousOn p (Icc 0 1) ∧
      IsSymmetricOnUnit p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) ∧
      MonotoneOn p (Icc 0 (1 / 2)) ∧
      ContinuousOn f (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) f ∧
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
          (∫ t in (0 : ℝ)..1, p t * f t) <
        min (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
          ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2) -
            ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t))) ^ 2) ∧
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
          (∫ t in (0 : ℝ)..1, p t * f t) <
        min ((∫ t in (0 : ℝ)..1, p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
          (((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2) -
            (∫ t in (0 : ℝ)..1, f t) ^ 2) := by
  dsimp only
  have hpc : ContinuousOn (fun t : ℝ ↦ 16 * t * (1 - t)) (Icc 0 1) := by fun_prop
  have hp_symm : IsSymmetricOnUnit (fun t : ℝ ↦ 16 * t * (1 - t)) :=
    isSymmetricOnUnit_iff.mpr fun t _ ↦ by ring
  have hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 16 * t * (1 - t) :=
    fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hp_mono : MonotoneOn (fun t : ℝ ↦ 16 * t * (1 - t)) (Icc 0 (1 / 2)) :=
    fun x hx y hy hxy ↦ by
      dsimp only
      have hdiff : 16 * y * (1 - y) - 16 * x * (1 - x) = 16 * (y - x) * (1 - (x + y)) := by ring
      nlinarith [hx.1, hx.2, hy.1, hy.2, hxy]
  have hfc : ContinuousOn (fun t : ℝ ↦ 5 * (2 * t - 1) ^ 6) (Icc 0 1) := by fun_prop
  have hf_conv : ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ 5 * (2 * t - 1) ^ 6) :=
    (((Even.convexOn_pow (by decide : Even 6)).comp_affineMap
      ⟨fun t : ℝ ↦ 2 * t - 1, (2 : ℝ) • LinearMap.id, fun q v ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        ring⟩).smul (by norm_num : (0 : ℝ) ≤ 5)).subset (subset_univ _) (convex_Icc 0 1)
  have hi : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ ↦ (2 * t - 1) ^ n) volume 0 1 :=
    fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1
  have hp_int : (∫ t in (0 : ℝ)..1, 16 * t * (1 - t)) = 8 / 3 := by
    rw [show (fun t : ℝ ↦ 16 * t * (1 - t)) = fun t : ℝ ↦ 4 - 4 * (2 * t - 1) ^ 2 by ext t; ring,
      intervalIntegral.integral_sub intervalIntegrable_const ((hi 2).const_mul 4),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_two_mul_sub_one_pow_unit 2 (by decide), smul_eq_mul]; norm_num
  have hp2_unit : (∫ t in (0 : ℝ)..1, (16 * t * (1 - t)) ^ 2) = 128 / 15 := by
    rw [show (fun t : ℝ ↦ (16 * t * (1 - t)) ^ 2) =
        fun t : ℝ ↦ (16 - 32 * (2 * t - 1) ^ 2) + 16 * (2 * t - 1) ^ 4 by ext t; ring,
      intervalIntegral.integral_add (intervalIntegrable_const.sub ((hi 2).const_mul 32))
        ((hi 4).const_mul 16),
      intervalIntegral.integral_sub intervalIntegrable_const ((hi 2).const_mul 32),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one_pow_unit 2 (by decide),
      integral_two_mul_sub_one_pow_unit 4 (by decide), smul_eq_mul]; norm_num
  have hp2_half : 2 * (∫ t in (0 : ℝ)..(1 / 2), (16 * t * (1 - t)) ^ 2) = 128 / 15 := by
    rw [← hp_symm.sq.integral_unit_eq_two_mul_half
      ((hpc.pow 2).intervalIntegrable_of_Icc zero_le_one), hp2_unit]
  have hf_int : (∫ t in (0 : ℝ)..1, 5 * (2 * t - 1) ^ 6) = 5 / 7 := by
    rw [intervalIntegral.integral_const_mul, integral_two_mul_sub_one_pow_unit 6 (by decide)]
    norm_num
  have hf_symm_int :
      (∫ t in (0 : ℝ)..1, (5 * (2 * t - 1) ^ 6 + 5 * (2 * (1 - t) - 1) ^ 6)) = 10 / 7 := by
    rw [show (fun t : ℝ ↦ 5 * (2 * t - 1) ^ 6 + 5 * (2 * (1 - t) - 1) ^ 6) =
        fun t : ℝ ↦ 10 * (2 * t - 1) ^ 6 by ext t; ring,
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one_pow_unit 6 (by decide)]
    norm_num
  have hf2_unit :
      (∫ t in (0 : ℝ)..1, (5 * (2 * t - 1) ^ 6 + 5 * (2 * (1 - t) - 1) ^ 6) ^ 2) = 100 / 13 := by
    rw [show (fun t : ℝ ↦ (5 * (2 * t - 1) ^ 6 + 5 * (2 * (1 - t) - 1) ^ 6) ^ 2) =
        fun t : ℝ ↦ 100 * (2 * t - 1) ^ 12 by ext t; ring,
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one_pow_unit 12 (by decide)]
    norm_num
  have hf2_half :
      (∫ t in (0 : ℝ)..(1 / 2), (5 * (2 * t - 1) ^ 6 + 5 * (2 * (1 - t) - 1) ^ 6) ^ 2) =
        50 / 13 := by
    rw [show (fun t : ℝ ↦ (5 * (2 * t - 1) ^ 6 + 5 * (2 * (1 - t) - 1) ^ 6) ^ 2) =
        fun t : ℝ ↦ 100 * (2 * t - 1) ^ 12 by ext t; ring,
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one_pow_half 12 (by decide)]
    norm_num
  have hpf_int : (∫ t in (0 : ℝ)..1, 16 * t * (1 - t) * (5 * (2 * t - 1) ^ 6)) = 40 / 63 := by
    rw [show (fun t : ℝ ↦ 16 * t * (1 - t) * (5 * (2 * t - 1) ^ 6)) =
        fun t : ℝ ↦ 20 * (2 * t - 1) ^ 6 - 20 * (2 * t - 1) ^ 8 by ext t; ring,
      intervalIntegral.integral_sub ((hi 6).const_mul 20) ((hi 8).const_mul 20),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_two_mul_sub_one_pow_unit 6 (by decide),
      integral_two_mul_sub_one_pow_unit 8 (by decide)]; norm_num
  refine ⟨hpc, hp_symm, hp_nonneg, hp_mono, hfc, hf_conv, ?_, ?_⟩
  · rw [hp_int, hf_int, hpf_int, hp2_half, hf2_half, hf_symm_int]; norm_num
  · rw [hp_int, hf_int, hpf_int, hp2_unit, hf2_unit]; norm_num

/-- **Non-vacuity witness for the repaired `min` bounds of Theorem 5.1**: on $[0, 1]$, the
non-constant pairs $(t, 2t)$ (synchronous) and $(t, -2t)$ (asynchronous) satisfy all hypotheses of
`synchronous_min_variance_le_chebyshev_of_oscillation_le` and
`asynchronous_min_variance_le_chebyshev_of_oscillation_le`, with strictly positive variance
lower bound $\min(\frac{1}{12}, \frac{1}{3}) = \frac{1}{12} \le \frac{1}{6}$. -/
theorem witness_thm5_1_min_variance_le_chebyshev :
    let f : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ 2 * t
    let h : ℝ → ℝ := fun t ↦ -(2 * t)
    (0 : ℝ) < 1 ∧
      ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧ ContinuousOn h (Icc 0 1) ∧
      IsSynchronousOn (Icc 0 1) f g ∧ IsAsynchronousOn (Icc 0 1) f h ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f t - f s| ≤ |g t - g s|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f t - f s| ≤ |h t - h s|) ∧
      0 < min ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, f t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f t) ^ 2)
        ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, g t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, g t) ^ 2) ∧
      min ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, f t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f t) ^ 2)
        ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, g t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, g t) ^ 2) ≤
        (1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, f t * g t) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f t) *
            ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, g t) ∧
      min ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, f t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f t) ^ 2)
        ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, h t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, h t) ^ 2) ≤
        ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f t) *
            ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, h t) -
          (1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, f t * h t) := by
  dsimp only
  have hfc : ContinuousOn (fun t : ℝ ↦ t) (Icc 0 1) := by fun_prop
  have hgc : ContinuousOn (fun t : ℝ ↦ 2 * t) (Icc 0 1) := by fun_prop
  have hhc : ContinuousOn (fun t : ℝ ↦ -(2 * t)) (Icc 0 1) := by fun_prop
  have hf_mono : MonotoneOn (fun t : ℝ ↦ t) (Icc 0 1) := monotone_id.monotoneOn _
  have hg_mono : MonotoneOn (fun t : ℝ ↦ 2 * t) (Icc 0 1) :=
    (monotone_id.const_mul (by norm_num : (0 : ℝ) ≤ 2)).monotoneOn _
  have hsync := isSynchronousOn_of_monotoneOn hf_mono hg_mono
  have hasync := isAsynchronousOn_of_monotoneOn_antitoneOn hf_mono hg_mono.neg
  have hosc_g : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| ≤ |2 * t - 2 * s| :=
    fun s _ t _ ↦ by
      rw [show 2 * t - 2 * s = 2 * (t - s) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (t - s)]
  have hosc_h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| ≤ |-(2 * t) - -(2 * s)| :=
    fun s _ t _ ↦ by
      rw [show -(2 * t) - -(2 * s) = -(2 * (t - s)) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (t - s)]
  have hpos_var :
      0 < min ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, t ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, t) ^ 2)
        ((1 - 0 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, (2 * t) ^ 2) -
          ((1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, 2 * t) ^ 2) := by
    rw [show (fun t : ℝ ↦ (2 * t) ^ 2) = fun t ↦ 4 * t ^ 2 by ext t; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num
  exact ⟨zero_lt_one, hfc, hgc, hhc, hsync, hasync, hosc_g, hosc_h, hpos_var,
    synchronous_min_variance_le_chebyshev_of_oscillation_le zero_lt_one hfc hgc hsync
      (Or.inl hosc_g),
    asynchronous_min_variance_le_chebyshev_of_oscillation_le zero_lt_one hfc hhc hasync
      (Or.inl hosc_h)⟩

/-- **Non-vacuity witness for the repaired `min` bounds of Theorem 5.2**: on $[0, 1]$, the
non-constant pair $p(t) = t(1 - t)$ and $f(t) = (2t - 1)^2$ satisfies all hypotheses of
`min_le_reverse_levinSteckin_half_of_oscillation_le` and
`min_le_reverse_levinSteckin_of_oscillation_le`, with strictly positive variance lower bound
$\min\left(\frac{1}{180}, \frac{4}{45}\right) = \frac{1}{180} \le \frac{2}{45}$. -/
theorem witness_thm5_2_min_le_reverse_levinSteckin :
    let p : ℝ → ℝ := fun t ↦ t * (1 - t)
    let f : ℝ → ℝ := fun t ↦ (2 * t - 1) ^ 2
    IsSymmetricOnUnit p ∧ MonotoneOn p (Icc 0 (1 / 2)) ∧ ContinuousOn p (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) ∧ ConvexOn ℝ (Icc 0 1) f ∧ ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        |p t - p s| ≤ |(f t + f (1 - t)) / 2 - (f s + f (1 - s)) / 2|) ∧
      0 < min (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
        ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2) -
          ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t))) ^ 2) ∧
      min (2 * (∫ t in (0 : ℝ)..(1 / 2), p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
          ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2), (f t + f (1 - t)) ^ 2) -
            ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (f t + f (1 - t))) ^ 2) ≤
        (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
          (∫ t in (0 : ℝ)..1, p t * f t) ∧
      min ((∫ t in (0 : ℝ)..1, p t ^ 2) - (∫ t in (0 : ℝ)..1, p t) ^ 2)
          ((1 / 4 : ℝ) * (∫ t in (0 : ℝ)..1, (f t + f (1 - t)) ^ 2) -
            (∫ t in (0 : ℝ)..1, f t) ^ 2) ≤
        (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) -
          (∫ t in (0 : ℝ)..1, p t * f t) := by
  dsimp only
  have hp_symm : IsSymmetricOnUnit (fun t : ℝ ↦ t * (1 - t)) :=
    isSymmetricOnUnit_iff.mpr fun t _ ↦ by ring
  have hp_mono : MonotoneOn (fun t : ℝ ↦ t * (1 - t)) (Icc 0 (1 / 2)) := fun x hx y hy hxy ↦ by
    dsimp only
    have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - (x + y)) := by ring
    nlinarith [hx.1, hx.2, hy.1, hy.2, hxy]
  have hpc : ContinuousOn (fun t : ℝ ↦ t * (1 - t)) (Icc 0 1) := by fun_prop
  have hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t) :=
    fun t ht ↦ mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hf_conv : ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ (2 * t - 1) ^ 2) :=
    ((Even.convexOn_pow (by decide : Even 2)).comp_affineMap
      ⟨fun t : ℝ ↦ 2 * t - 1, (2 : ℝ) • LinearMap.id, fun q v ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        ring⟩).subset (subset_univ _) (convex_Icc 0 1)
  have hfc : ContinuousOn (fun t : ℝ ↦ (2 * t - 1) ^ 2) (Icc 0 1) := by fun_prop
  have hosc : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2), |t * (1 - t) - s * (1 - s)| ≤
      |((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2) / 2 -
        ((2 * s - 1) ^ 2 + (2 * (1 - s) - 1) ^ 2) / 2| := fun s _ t _ ↦ by
    rw [show ((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2) / 2 -
          ((2 * s - 1) ^ 2 + (2 * (1 - s) - 1) ^ 2) / 2 =
        -(4 * (t * (1 - t) - s * (1 - s))) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_nonneg (t * (1 - t) - s * (1 - s))]
  have hpos_var :
      0 < min (2 * (∫ t in (0 : ℝ)..(1 / 2), (t * (1 - t)) ^ 2) -
          (∫ t in (0 : ℝ)..1, t * (1 - t)) ^ 2)
        ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2),
            ((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2) ^ 2) -
          ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2)) ^ 2) := by
    have hi : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ ↦ (2 * t - 1) ^ n) volume 0 1 :=
      fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1
    have hp_int : (∫ t in (0 : ℝ)..1, t * (1 - t)) = 1 / 6 := by
      rw [show (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ (1 - (2 * t - 1) ^ 2) / 4 by ext t; ring,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub intervalIntegrable_const (hi 2),
        intervalIntegral.integral_const, integral_two_mul_sub_one_pow_unit 2 (by decide),
        smul_eq_mul]; norm_num
    have hp2_unit : (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2) = 1 / 30 := by
      rw [show (fun t : ℝ ↦ (t * (1 - t)) ^ 2) =
          fun t ↦ (1 - 2 * (2 * t - 1) ^ 2 + (2 * t - 1) ^ 4) / 16 by ext t; ring,
        intervalIntegral.integral_div,
        intervalIntegral.integral_add (intervalIntegrable_const.sub ((hi 2).const_mul 2)) (hi 4),
        intervalIntegral.integral_sub intervalIntegrable_const ((hi 2).const_mul 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_two_mul_sub_one_pow_unit 2 (by decide),
        integral_two_mul_sub_one_pow_unit 4 (by decide), smul_eq_mul]; norm_num
    have hp2_half : 2 * (∫ t in (0 : ℝ)..(1 / 2), (t * (1 - t)) ^ 2) = 1 / 30 := by
      rw [← hp_symm.sq.integral_unit_eq_two_mul_half
        ((hpc.pow 2).intervalIntegrable_of_Icc zero_le_one), hp2_unit]
    have hf_symm_int :
        (∫ t in (0 : ℝ)..1, ((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2)) = 2 / 3 := by
      rw [show (fun t : ℝ ↦ (2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2) =
          fun t ↦ 2 * (2 * t - 1) ^ 2 by ext t; ring, intervalIntegral.integral_const_mul,
        integral_two_mul_sub_one_pow_unit 2 (by decide)]; norm_num
    have hf2_half :
        (∫ t in (0 : ℝ)..(1 / 2), ((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2) ^ 2) = 2 / 5 := by
      rw [show (fun t : ℝ ↦ ((2 * t - 1) ^ 2 + (2 * (1 - t) - 1) ^ 2) ^ 2) =
          fun t ↦ 4 * (2 * t - 1) ^ 4 by ext t; ring, intervalIntegral.integral_const_mul,
        integral_two_mul_sub_one_pow_half 4 (by decide)]; norm_num
    rw [hp_int, hp2_half, hf2_half, hf_symm_int]; norm_num
  exact ⟨hp_symm, hp_mono, hpc, hp_nonneg, hf_conv, hfc, hosc, hpos_var,
    min_le_reverse_levinSteckin_half_of_oscillation_le hp_symm hp_mono hpc hf_conv hfc
      (Or.inl hosc),
    min_le_reverse_levinSteckin_of_oscillation_le hp_symm hp_mono hpc hf_conv hfc (Or.inl hosc)⟩

end Papers.arxiv_2102_07335
