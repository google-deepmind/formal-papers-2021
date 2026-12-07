module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Bell based
   Apostol type polynomials and its properties", arXiv:2109.10550v1,
   https://arxiv.org/abs/2109.10550. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Combinatorics.Enumerative.Bell

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Preliminaries for Bell-Based Apostol-Type Polynomials

This module builds the formal exponential generating series, complex Taylor-series bridge,
Touchard and bivariate Bell polynomial theory, and Stirling polynomial identities used in the
formalization of Khan and Husain's *Bell based Apostol type polynomials and its properties*
(`arXiv:2109.10550`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10550.formalEGF`: formal exponential generating series
  $\sum_{n=0}^{\infty} \frac{f^{(n)}(0)}{n!} X^n \in \mathbb{C}\llbracket X \rrbracket$, with
  linearity, Leibniz product, power, monomial, exponential, differentiation, and Taylor-series
  convergence bridges (`hasSum_of_differentiableOn_ball`, `hasSum_of_differentiable`).
- `Papers.arxiv_2109_10550.touchardPoly`, `Papers.arxiv_2109_10550.touchardSeries`: Touchard
  polynomials $T_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ and their exponential
  generating series $\exp(x(e^X - 1))$, with `formalEGF_exp_sub_one_mul` and
  `touchardSeries_add`.
- `Papers.arxiv_2109_10550.bivariateBellPoly`,
  `Papers.arxiv_2109_10550.bivariateBellSeries`: bivariate Bell polynomials
  $\mathfrak{B}_n(x_1, x_2) = \sum_{k=0}^{n} \binom{n}{k} x_1^{n-k} T_k(x_2)$, specializations to
  Touchard polynomials and Bell numbers, exponential generating series, addition formula
  `bivariateBellPoly_add`, and partial derivatives `hasDerivAt_bivariateBellPoly_left` and
  `hasDerivAt_bivariateBellPoly_right`.
- `Papers.arxiv_2109_10550.stirlingSecondPoly`: Stirling polynomials of the second kind
  $\mathcal{S}_2(m, n; x_1)$, their exponential generating series, and the falling-factorial
  monomial expansion `pow_eq_sum_stirlingSecond_descPochhammer`.

## Source correspondence

Source file: `main.tex` (Section 1):

- Bivariate Bell polynomials and generating function (Eq. (1.1)): `bivariateBellPoly`,
  `bivariateBellSeries`, `formalEGF_bivariateBell`, `hasSum_bivariateBellPoly`.
- Classical Bell / Touchard polynomials (Eq. (1.2)): `touchardPoly`, `touchardSeries`,
  `bivariateBellPoly_zero_left`, `formalEGF_exp_sub_one_mul`, `hasSum_touchardPoly`.
- Bell numbers (Eq. (1.3)): `touchardPoly_one_right`, `bivariateBellPoly_zero_one`,
  `hasSum_bellNumber`.
- Stirling polynomials of the second kind and Stirling numbers (Eqs. (1.19)–(1.20)):
  `stirlingSecondPoly`, `stirlingSecondPoly_zero`, `formalEGF_stirlingSecondPoly`,
  `hasSum_stirlingSecondPoly`, `hasSum_stirlingSecond`.
- Falling-factorial expansion used in Section 3 (Eq. (3.5)):
  `pow_eq_sum_stirlingSecond_descPochhammer`.

## Formalization Notes

None in the preliminary identities formalized here (note that Eqs. (1.19) and (1.20) in
the source print $n \ge 0$ beneath the summation sign while summing over the first index $m \ge 0$
of $\mathcal{S}_2(m, n; x_1)$).
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2109_10550

/-! ### Formal exponential generating series and complex Taylor bridge -/

section FormalEGF

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{f^{(n)}(0)}{n!} X^n \in \mathbb{C}\llbracket X \rrbracket$ attached to
a complex function $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def formalEGF (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- Definitional unfolding of `formalEGF`. -/
theorem formalEGF_def (f : ℂ → ℂ) :
    formalEGF f = PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
  unfold formalEGF
  rfl

/-- The $n$-th coefficient of `formalEGF f` is $\frac{f^{(n)}(0)}{n!}$. -/
@[simp, grind =]
theorem coeff_formalEGF (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (formalEGF f) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  PowerSeries.coeff_mk _ _

/-- The constant term of `formalEGF f` is $f(0)$. -/
@[simp]
theorem constantCoeff_formalEGF (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (formalEGF f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalEGF]
  simp

/-- Multiplying the $n$-th coefficient of `formalEGF f` by $n!$ recovers $f^{(n)}(0)$. -/
theorem factorial_mul_coeff_formalEGF (f : ℂ → ℂ) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (formalEGF f) = iteratedDeriv n f 0 := by
  rw [coeff_formalEGF, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Local germ invariance: functions agreeing on a neighborhood of $0$ have the same formal
exponential generating series. -/
theorem formalEGF_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    formalEGF f = formalEGF g := by
  ext n
  rw [coeff_formalEGF, coeff_formalEGF, h.iteratedDeriv_eq n]

/-- Formal exponential generating series of a constant function. -/
@[simp]
theorem formalEGF_const (c : ℂ) :
    formalEGF (fun _ : ℂ ↦ c) = PowerSeries.C c := by
  ext n
  rw [coeff_formalEGF, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp
  · simp [iteratedDeriv_const]

/-- Additivity of `formalEGF` on functions analytic at $0$. -/
theorem formalEGF_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalEGF (f + g) = formalEGF f + formalEGF g := by
  ext n
  rw [map_add, coeff_formalEGF, coeff_formalEGF, coeff_formalEGF,
    iteratedDeriv_add (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), mul_add]

/-- Pointwise-lambda form of `formalEGF_add`. -/
theorem formalEGF_fun_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalEGF (fun z ↦ f z + g z) = formalEGF f + formalEGF g :=
  formalEGF_add hf hg

/-- Subtractivity of `formalEGF` on functions analytic at $0$. -/
theorem formalEGF_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalEGF (f - g) = formalEGF f - formalEGF g := by
  ext n
  rw [map_sub, coeff_formalEGF, coeff_formalEGF, coeff_formalEGF,
    iteratedDeriv_sub (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), mul_sub]

/-- Pointwise-lambda form of `formalEGF_sub`. -/
theorem formalEGF_fun_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalEGF (fun z ↦ f z - g z) = formalEGF f - formalEGF g :=
  formalEGF_sub hf hg

/-- Negation compatibility of `formalEGF`. -/
@[simp]
theorem formalEGF_neg (f : ℂ → ℂ) :
    formalEGF (-f) = -formalEGF f := by
  ext n
  rw [map_neg, coeff_formalEGF, coeff_formalEGF, iteratedDeriv_neg, mul_neg]

/-- Pointwise-lambda negation compatibility of `formalEGF`. -/
@[simp]
theorem formalEGF_fun_neg (f : ℂ → ℂ) :
    formalEGF (fun z ↦ -f z) = -formalEGF f :=
  formalEGF_neg f

/-- Constant scalar multiplication compatibility of `formalEGF`. -/
@[simp]
theorem formalEGF_const_mul (c : ℂ) (f : ℂ → ℂ) :
    formalEGF (fun z ↦ c * f z) = PowerSeries.C c * formalEGF f := by
  ext n
  rw [PowerSeries.coeff_C_mul, coeff_formalEGF, coeff_formalEGF, iteratedDeriv_const_mul_field]
  ring

/-- Leibniz product rule for `formalEGF` on functions analytic at $0$. -/
theorem formalEGF_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalEGF (f * g) = formalEGF f * formalEGF g := by
  ext n
  rw [coeff_formalEGF,
    iteratedDeriv_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top),
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (formalEGF f) * PowerSeries.coeff j (formalEGF g)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  rw [coeff_formalEGF, coeff_formalEGF, ← hch]
  have hch0 : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hch0, hi0, hni0]

/-- Pointwise-lambda form of `formalEGF_mul`. -/
theorem formalEGF_fun_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalEGF (fun z ↦ f z * g z) = formalEGF f * formalEGF g :=
  formalEGF_mul hf hg

/-- Natural-number power compatibility of `formalEGF` on functions analytic at $0$. -/
theorem formalEGF_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    formalEGF (f ^ k) = formalEGF f ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact formalEGF_const 1
  | succ k ih =>
    rw [pow_succ, pow_succ, formalEGF_mul (hf.pow k) hf, ih]

/-- Pointwise-lambda form of `formalEGF_pow`. -/
theorem formalEGF_fun_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    formalEGF (fun z ↦ f z ^ k) = formalEGF f ^ k :=
  formalEGF_pow hf k

/-- Formal exponential generating series of monomials $z \mapsto z^m$. -/
@[simp]
theorem formalEGF_X_pow (m : ℕ) :
    formalEGF (fun z : ℂ ↦ z ^ m) = (PowerSeries.X : PowerSeries ℂ) ^ m := by
  ext n
  rw [coeff_formalEGF, iteratedDeriv_fun_pow_zero, PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · simp

/-- Formal exponential generating series of the identity function $z \mapsto z$. -/
@[simp]
theorem formalEGF_id :
    formalEGF (fun z : ℂ ↦ z) = (PowerSeries.X : PowerSeries ℂ) := by
  simpa using formalEGF_X_pow 1

/-- Formal exponential generating series of $z \mapsto e^{c z}$. -/
theorem formalEGF_exp_const_mul (c : ℂ) :
    formalEGF (fun z ↦ Complex.exp (c * z)) = PowerSeries.rescale c (PowerSeries.exp ℂ) := by
  ext n
  rw [coeff_formalEGF, iteratedDeriv_cexp_const_mul]
  dsimp only
  rw [mul_zero, Complex.exp_zero, mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div]
  ring

/-- Formal exponential generating series of `Complex.exp`. -/
@[simp]
theorem formalEGF_exp :
    formalEGF Complex.exp = PowerSeries.exp ℂ := by
  have h : Complex.exp = fun z : ℂ ↦ Complex.exp (1 * z) := by
    ext z
    rw [one_mul]
  rw [h, formalEGF_exp_const_mul, PowerSeries.rescale_one, RingHom.id_apply]

/-- Term-by-term differentiation identity for `formalEGF`. -/
theorem derivative_formalEGF (f : ℂ → ℂ) :
    PowerSeries.derivative (R := ℂ) (formalEGF f) = formalEGF (deriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_formalEGF, coeff_formalEGF, iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

/-- Taylor-series convergence bridge on an open disk centered at $0$: if $f$ is complex
differentiable on $B(0, R)$ with formal exponential generating series $F$, then
$\sum_{n=0}^{\infty} (n!\,[X^n]F)\,\frac{z^n}{n!} = f(z)$ for all $\lVert z \rVert < R$. -/
theorem hasSum_of_differentiableOn_ball {f : ℂ → ℂ} {R : ℝ} {F : PowerSeries ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hF : formalEGF f = F) (hz : ‖z‖ < R) :
    HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ) * PowerSeries.coeff n F) * z ^ n / (n.factorial : ℂ))
      (f z) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  refine (Complex.hasSum_taylorSeries_on_ball hf hz_ball).congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hF, coeff_formalEGF, mul_inv_cancel_left₀ hn0, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- Taylor-series convergence bridge for entire functions $f : \mathbb{C} \to \mathbb{C}$. -/
theorem hasSum_of_differentiable {f : ℂ → ℂ} {F : PowerSeries ℂ}
    (hf : Differentiable ℂ f) (hF : formalEGF f = F) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ) * PowerSeries.coeff n F) * z ^ n / (n.factorial : ℂ))
      (f z) :=
  hasSum_of_differentiableOn_ball hf.differentiableOn hF (lt_add_one ‖z‖)

end FormalEGF

/-! ### Touchard polynomials and bivariate Bell polynomials -/

section BellPolynomials

/-- The $n$-th Touchard (exponential) polynomial
$T_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ over $\mathbb{C}$, specialized from
`Combinatorics.touchardBellPoly`. -/
def touchardPoly (n : ℕ) (x : ℂ) : ℂ :=
  Combinatorics.touchardBellPoly n x

/-- Definitional identification of `touchardPoly` with `Combinatorics.touchardBellPoly`. -/
theorem touchardPoly_eq_touchardBellPoly (n : ℕ) (x : ℂ) :
    touchardPoly n x = Combinatorics.touchardBellPoly n x := by
  unfold touchardPoly
  rfl

/-- Explicit finite-sum expansion of `touchardPoly`. -/
theorem touchardPoly_def (n : ℕ) (x : ℂ) :
    touchardPoly n x = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℂ) * x ^ k := by
  unfold touchardPoly
  rfl

/-- Base evaluation $T_0(x) = 1$. -/
@[simp, grind =]
theorem touchardPoly_zero (x : ℂ) : touchardPoly 0 x = 1 := by
  rw [touchardPoly_eq_touchardBellPoly, Combinatorics.touchardBellPoly_zero]

/-- Evaluation at $x = 0$: $T_0(0) = 1$ and $T_n(0) = 0$ for $n \ge 1$. -/
@[simp]
theorem touchardPoly_zero_right (n : ℕ) :
    touchardPoly n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [touchardPoly_def, ite_eq_right (Nat.succ_ne_zero m)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ j => simp

/-- Evaluation at $x = 1$: $T_n(1)$ equals the $n$-th Bell number `Nat.bell n`. -/
@[simp]
theorem touchardPoly_one_right (n : ℕ) :
    touchardPoly n 1 = (Nat.bell n : ℂ) := by
  rw [touchardPoly_def, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{T_n(x)}{n!} X^n \in \mathbb{C}\llbracket X \rrbracket$ of the
Touchard polynomials. -/
noncomputable def touchardSeries (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * Combinatorics.touchardBellPoly n x

/-- Definitional unfolding of `touchardSeries`. -/
theorem touchardSeries_def (x : ℂ) :
    touchardSeries x =
      PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * Combinatorics.touchardBellPoly n x := by
  unfold touchardSeries
  rfl

/-- Coefficient of $X^n$ in `touchardSeries x`. -/
@[simp, grind =]
theorem coeff_touchardSeries (n : ℕ) (x : ℂ) :
    PowerSeries.coeff n (touchardSeries x) = (n.factorial : ℂ)⁻¹ * touchardPoly n x :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `touchardSeries x` is $1$. -/
@[simp]
theorem constantCoeff_touchardSeries (x : ℂ) :
    PowerSeries.constantCoeff (touchardSeries x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_touchardSeries]
  simp

private lemma eq_zero_of_derivative_eq_mul {u H : PowerSeries ℂ}
    (hd : PowerSeries.derivative (R := ℂ) H = u * H)
    (hc : PowerSeries.constantCoeff H = 0) :
    H = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact hc
    | succ m =>
      have h1 : PowerSeries.coeff (m + 1) H * ((m : ℂ) + 1) = PowerSeries.coeff m (u * H) := by
        have hderiv := congrArg (PowerSeries.coeff m) hd
        rwa [PowerSeries.coeff_derivative] at hderiv
      have h2 : PowerSeries.coeff m (u * H) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpm : p.2 ≤ m := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
        rw [ih p.2 (Nat.lt_succ_of_le hpm), mul_zero]
      rw [h2] at h1
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact (mul_eq_zero.mp h1).resolve_right hm1

private lemma touchardSeries_eq_subst_exp (x : ℂ) :
    touchardSeries x =
      (PowerSeries.exp ℂ).subst (PowerSeries.C x * (PowerSeries.exp ℂ - 1)) := by
  let g : PowerSeries ℂ := PowerSeries.C x * (PowerSeries.exp ℂ - 1)
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg0 n, coeff_touchardSeries, touchardPoly_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : g ^ k = PowerSeries.C (x ^ k) * (PowerSeries.exp ℂ - 1) ^ k := by
    dsimp [g]
    rw [mul_pow, ← map_pow]
  rw [PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div,
    smul_eq_mul, hpow, PowerSeries.coeff_C_mul,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := ℂ) k,
    PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_stirlingSecondPow, eq_ratCast,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]

private lemma derivative_touchardSeries (x : ℂ) :
    PowerSeries.derivative (R := ℂ) (touchardSeries x) =
      (PowerSeries.C x * PowerSeries.exp ℂ) * touchardSeries x := by
  let g : PowerSeries ℂ := PowerSeries.C x * (PowerSeries.exp ℂ - 1)
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hdg : PowerSeries.derivative (R := ℂ) g = PowerSeries.C x * PowerSeries.exp ℂ := by
    dsimp [g]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, map_sub,
      PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
  rw [touchardSeries_eq_subst_exp x]
  change PowerSeries.derivative (R := ℂ) ((PowerSeries.exp ℂ).subst g) = _
  rw [PowerSeries.derivative_subst hg_sub, PowerSeries.derivative_exp, hdg, mul_comm]

/-- Formal exponential generating series identity
$\sum_{n=0}^{\infty} \frac{f^{(n)}(0)}{n!} X^n = \sum_{n=0}^{\infty} \frac{T_n(x)}{n!} X^n$ for
$f(z) = \exp(x(e^z - 1))$. -/
theorem formalEGF_exp_sub_one_mul (x : ℂ) :
    formalEGF (fun z ↦ Complex.exp (x * (Complex.exp z - 1))) = touchardSeries x := by
  let h : ℂ → ℂ := fun z ↦ Complex.exp (x * (Complex.exp z - 1))
  have hderiv : deriv h = fun z ↦ x * (Complex.exp z * h z) := by
    ext z
    have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.exp w - 1) (Complex.exp z) z :=
      (Complex.hasDerivAt_exp z).sub_const 1
    have hd2 : HasDerivAt (fun w : ℂ ↦ x * (Complex.exp w - 1)) (x * Complex.exp z) z :=
      hd1.const_mul x
    have hd3 : HasDerivAt h (Complex.exp (x * (Complex.exp z - 1)) * (x * Complex.exp z)) z :=
      hd2.cexp
    simpa [h, mul_comm, mul_left_comm, mul_assoc] using hd3.deriv
  have hdF : PowerSeries.derivative (R := ℂ) (formalEGF h) =
      (PowerSeries.C x * PowerSeries.exp ℂ) * formalEGF h := by
    rw [derivative_formalEGF, hderiv, formalEGF_const_mul,
      formalEGF_fun_mul (by fun_prop) (by fun_prop), formalEGF_exp, mul_assoc]
  have hdG : PowerSeries.derivative (R := ℂ) (touchardSeries x) =
      (PowerSeries.C x * PowerSeries.exp ℂ) * touchardSeries x :=
    derivative_touchardSeries x
  have hdiff : PowerSeries.derivative (R := ℂ) (formalEGF h - touchardSeries x) =
      (PowerSeries.C x * PowerSeries.exp ℂ) * (formalEGF h - touchardSeries x) := by
    rw [map_sub, hdF, hdG, mul_sub]
  have hc : PowerSeries.constantCoeff (formalEGF h - touchardSeries x) = 0 := by
    simp [h]
  exact sub_eq_zero.mp (eq_zero_of_derivative_eq_mul hdiff hc)

/-- Multiplicative functional equation $\exp((x + y)(e^X - 1)) = \exp(x(e^X - 1))\exp(y(e^X - 1))$
for `touchardSeries`. -/
theorem touchardSeries_add (x y : ℂ) :
    touchardSeries (x + y) = touchardSeries x * touchardSeries y := by
  have hdF : PowerSeries.derivative (R := ℂ) (touchardSeries (x + y)) =
      (PowerSeries.C (x + y) * PowerSeries.exp ℂ) * touchardSeries (x + y) :=
    derivative_touchardSeries (x + y)
  have hdG : PowerSeries.derivative (R := ℂ) (touchardSeries x * touchardSeries y) =
      (PowerSeries.C (x + y) * PowerSeries.exp ℂ) * (touchardSeries x * touchardSeries y) := by
    rw [Derivation.leibniz, derivative_touchardSeries x, derivative_touchardSeries y,
      smul_eq_mul, smul_eq_mul, map_add]
    ring
  have hdiff :
      PowerSeries.derivative (R := ℂ)
          (touchardSeries (x + y) - touchardSeries x * touchardSeries y) =
        (PowerSeries.C (x + y) * PowerSeries.exp ℂ) *
          (touchardSeries (x + y) - touchardSeries x * touchardSeries y) := by
    rw [map_sub, hdF, hdG, mul_sub]
  have hc :
      PowerSeries.constantCoeff (touchardSeries (x + y) - touchardSeries x * touchardSeries y) =
        0 := by
    simp
  exact sub_eq_zero.mp (eq_zero_of_derivative_eq_mul hdiff hc)

/-- The $n$-th bivariate Bell polynomial
$\mathfrak{B}_n(x_1, x_2) = \sum_{k=0}^{n} \binom{n}{k} x_1^{n-k} T_k(x_2)$. -/
def bivariateBellPoly (n : ℕ) (x₁ x₂ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * x₁ ^ (n - k) * touchardPoly k x₂

/-- Definitional unfolding of `bivariateBellPoly`. -/
theorem bivariateBellPoly_def (n : ℕ) (x₁ x₂ : ℂ) :
    bivariateBellPoly n x₁ x₂ =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * x₁ ^ (n - k) * touchardPoly k x₂ := by
  unfold bivariateBellPoly
  rfl

/-- Base evaluation $\mathfrak{B}_0(x_1, x_2) = 1$. -/
@[simp]
theorem bivariateBellPoly_zero (x₁ x₂ : ℂ) :
    bivariateBellPoly 0 x₁ x₂ = 1 := by
  simp [bivariateBellPoly_def]

/-- Specialization $x_1 = 0$: $\mathfrak{B}_n(0, x_2) = T_n(x_2)$. -/
@[simp]
theorem bivariateBellPoly_zero_left (n : ℕ) (x₂ : ℂ) :
    bivariateBellPoly n 0 x₂ = touchardPoly n x₂ := by
  rw [bivariateBellPoly_def, Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hkn : k < n := by have := Finset.mem_range.mp hk; omega
    have hsub : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hkn
    rw [zero_pow hsub, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr n.lt_succ_self) h

/-- Specialization $x_2 = 0$: $\mathfrak{B}_n(x_1, 0) = x_1^n$. -/
@[simp]
theorem bivariateBellPoly_zero_right (n : ℕ) (x₁ : ℂ) :
    bivariateBellPoly n x₁ 0 = x₁ ^ n := by
  rw [bivariateBellPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hne
    rw [touchardPoly_zero_right, ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr n.succ_pos) h

/-- Specialization $(x_1, x_2) = (0, 1)$: $\mathfrak{B}_n(0, 1)$ equals the $n$-th Bell number
`Nat.bell n`. -/
theorem bivariateBellPoly_zero_one (n : ℕ) :
    bivariateBellPoly n 0 1 = (Nat.bell n : ℂ) := by
  rw [bivariateBellPoly_zero_left, touchardPoly_one_right]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\mathfrak{B}_n(x_1, x_2)}{n!} X^n =
e^{x_1 X} \exp(x_2(e^X - 1)) \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def bivariateBellSeries (x₁ x₂ : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale x₁ (PowerSeries.exp ℂ) * touchardSeries x₂

/-- Definitional unfolding of `bivariateBellSeries`. -/
theorem bivariateBellSeries_def (x₁ x₂ : ℂ) :
    bivariateBellSeries x₁ x₂ =
      PowerSeries.rescale x₁ (PowerSeries.exp ℂ) * touchardSeries x₂ := by
  unfold bivariateBellSeries
  rfl

/-- Coefficient of $X^n$ in `bivariateBellSeries x₁ x₂` equals
$\frac{\mathfrak{B}_n(x_1, x_2)}{n!}$. -/
@[simp, grind =]
theorem coeff_bivariateBellSeries (n : ℕ) (x₁ x₂ : ℂ) :
    PowerSeries.coeff n (bivariateBellSeries x₁ x₂) =
      (n.factorial : ℂ)⁻¹ * bivariateBellPoly n x₁ x₂ := by
  have href :
      (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) *
          PowerSeries.coeff (n - k) (touchardSeries x₂)) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - k) (PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) *
          PowerSeries.coeff k (touchardSeries x₂) := by
    rw [← Finset.sum_range_reflect
      (fun k ↦ PowerSeries.coeff (n - k) (PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) *
        PowerSeries.coeff k (touchardSeries x₂)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_sub_one, Nat.sub_sub_self hkn]
  rw [bivariateBellSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) *
        PowerSeries.coeff j (touchardSeries x₂)),
    href, bivariateBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, one_div, coeff_touchardSeries, ← hch]
  have hch0 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hch0, hk0, hnk0]

/-- Constant term of `bivariateBellSeries x₁ x₂` is $1$. -/
@[simp]
theorem constantCoeff_bivariateBellSeries (x₁ x₂ : ℂ) :
    PowerSeries.constantCoeff (bivariateBellSeries x₁ x₂) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bivariateBellSeries]
  simp

/-- Formal exponential generating series identity for $t \mapsto e^{x_1 t} \exp(x_2(e^t - 1))$. -/
theorem formalEGF_bivariateBell (x₁ x₂ : ℂ) :
    formalEGF (fun t ↦ Complex.exp (x₁ * t) * Complex.exp (x₂ * (Complex.exp t - 1))) =
      bivariateBellSeries x₁ x₂ := by
  rw [formalEGF_fun_mul (by fun_prop) (by fun_prop), formalEGF_exp_const_mul,
    formalEGF_exp_sub_one_mul, bivariateBellSeries_def]

/-- Combined-exponential form of `formalEGF_bivariateBell` for
$t \mapsto \exp(x_1 t + x_2(e^t - 1))$. -/
theorem formalEGF_bivariateBell_exp_add (x₁ x₂ : ℂ) :
    formalEGF (fun t ↦ Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) =
      bivariateBellSeries x₁ x₂ := by
  simpa only [Complex.exp_add] using formalEGF_bivariateBell x₁ x₂

/-- Convergent complex exponential generating series for the bivariate Bell polynomials:
$\sum_{n=0}^{\infty} \mathfrak{B}_n(x_1, x_2) \frac{t^n}{n!} =
e^{x_1 t} \exp(x_2(e^t - 1))$. -/
theorem hasSum_bivariateBellPoly (x₁ x₂ t : ℂ) :
    HasSum (fun n : ℕ ↦ bivariateBellPoly n x₁ x₂ * t ^ n / (n.factorial : ℂ))
      (Complex.exp (x₁ * t) * Complex.exp (x₂ * (Complex.exp t - 1))) := by
  have hf :
      Differentiable ℂ (fun z ↦ Complex.exp (x₁ * z) * Complex.exp (x₂ * (Complex.exp z - 1))) :=
    by fun_prop
  refine (hasSum_of_differentiable hf (formalEGF_bivariateBell x₁ x₂) t).congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_bivariateBellSeries, mul_inv_cancel_left₀ hn0]

/-- Combined-exponential form of `hasSum_bivariateBellPoly`:
$\sum_{n=0}^{\infty} \mathfrak{B}_n(x_1, x_2) \frac{t^n}{n!} =
\exp(x_1 t + x_2(e^t - 1))$. -/
theorem hasSum_bivariateBellPoly_exp_add (x₁ x₂ t : ℂ) :
    HasSum (fun n : ℕ ↦ bivariateBellPoly n x₁ x₂ * t ^ n / (n.factorial : ℂ))
      (Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  simpa only [Complex.exp_add] using hasSum_bivariateBellPoly x₁ x₂ t

/-- Convergent complex exponential generating series for the Touchard polynomials:
$\sum_{n=0}^{\infty} T_n(x_2) \frac{t^n}{n!} = \exp(x_2(e^t - 1))$. -/
theorem hasSum_touchardPoly (x₂ t : ℂ) :
    HasSum (fun n : ℕ ↦ touchardPoly n x₂ * t ^ n / (n.factorial : ℂ))
      (Complex.exp (x₂ * (Complex.exp t - 1))) := by
  simpa using hasSum_bivariateBellPoly 0 x₂ t

/-- Convergent complex exponential generating series for the Bell numbers:
$\sum_{n=0}^{\infty} \mathfrak{B}_n \frac{t^n}{n!} = \exp(e^t - 1)$. -/
theorem hasSum_bellNumber (t : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℂ) * t ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.exp t - 1)) := by
  simpa using hasSum_touchardPoly 1 t

/-- Multiplicative addition identity for `bivariateBellSeries`. -/
theorem bivariateBellSeries_add (x₁ x₂ y₁ y₂ : ℂ) :
    bivariateBellSeries (x₁ + y₁) (x₂ + y₂) =
      bivariateBellSeries x₁ x₂ * bivariateBellSeries y₁ y₂ := by
  rw [bivariateBellSeries_def, ← PowerSeries.exp_mul_exp_eq_exp_add, touchardSeries_add,
    bivariateBellSeries_def, bivariateBellSeries_def]
  ring

/-- Binomial addition formula
$\mathfrak{B}_n(x_1 + y_1, x_2 + y_2) =
\sum_{k=0}^{n} \binom{n}{k} \mathfrak{B}_k(x_1, x_2)\, \mathfrak{B}_{n-k}(y_1, y_2)$. -/
theorem bivariateBellPoly_add (n : ℕ) (x₁ x₂ y₁ y₂ : ℂ) :
    bivariateBellPoly n (x₁ + y₁) (x₂ + y₂) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * bivariateBellPoly k x₁ x₂ * bivariateBellPoly (n - k) y₁ y₂ := by
  have hcoeff := congrArg (PowerSeries.coeff n) (bivariateBellSeries_add x₁ x₂ y₁ y₂)
  rw [coeff_bivariateBellSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (bivariateBellSeries x₁ x₂) *
        PowerSeries.coeff j (bivariateBellSeries y₁ y₂))] at hcoeff
  have hmul := congrArg ((n.factorial : ℂ) * ·) hcoeff
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_inv_cancel_left₀ hn0, Finset.mul_sum] at hmul
  refine hmul.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [coeff_bivariateBellSeries, coeff_bivariateBellSeries, ← hch]
  have hch0 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hch0, hk0, hnk0]

private lemma hasDerivAt_pow_zero (d : ℕ) :
    HasDerivAt (fun h : ℂ ↦ h ^ d) (if d = 1 then 1 else 0) 0 := by
  rcases d with _ | _ | d
  · simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  · have hid : (fun h : ℂ ↦ h ^ 1) = id := by
      ext h
      simp
    rw [hid]
    simpa using hasDerivAt_id (0 : ℂ)
  · simpa [Nat.succ_ne_zero] using hasDerivAt_pow (d + 2) (0 : ℂ)

private lemma hasDerivAt_touchardPoly_zero (m : ℕ) :
    HasDerivAt (fun h : ℂ ↦ touchardPoly m h) (if m = 0 then 0 else 1) 0 := by
  cases m with
  | zero =>
    simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | succ m' =>
    have hsum : HasDerivAt
        (fun h : ℂ ↦ ∑ j ∈ Finset.range (m' + 2), (Nat.stirlingSecond (m' + 1) j : ℂ) * h ^ j)
        (∑ j ∈ Finset.range (m' + 2),
          (Nat.stirlingSecond (m' + 1) j : ℂ) * (if j = 1 then 1 else 0)) 0 :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pow_zero j).const_mul (Nat.stirlingSecond (m' + 1) j : ℂ)
    have heval : (∑ j ∈ Finset.range (m' + 2),
        (Nat.stirlingSecond (m' + 1) j : ℂ) * (if j = 1 then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [Nat.stirlingSecond_one_right]
      · intro j _ hj1
        rw [ite_eq_right hj1, mul_zero]
      · intro h1
        exact absurd (Finset.mem_range.mpr (by omega)) h1
    rw [heval] at hsum
    simpa [touchardPoly_def] using hsum

/-- Partial derivative with respect to the first variable:
$\frac{\partial}{\partial x_1} \mathfrak{B}_n(x_1, x_2) = n\, \mathfrak{B}_{n-1}(x_1, x_2)$. -/
theorem hasDerivAt_bivariateBellPoly_left (n : ℕ) (x₁ x₂ : ℂ) :
    HasDerivAt (fun x ↦ bivariateBellPoly n x x₂)
      ((n : ℂ) * bivariateBellPoly (n - 1) x₁ x₂) x₁ := by
  let F : ℂ → ℂ := fun h ↦ bivariateBellPoly n (x₁ + h) x₂
  have hF_eq : F = fun h ↦ ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * h ^ (n - k) := by
    ext h
    simpa [F] using bivariateBellPoly_add n x₁ x₂ h 0
  have hF_deriv : HasDerivAt F
      (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * (if n - k = 1 then 1 else 0)) 0 := by
    rw [hF_eq]
    exact HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_pow_zero (n - k)).const_mul ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂)
  have hval : (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * (if n - k = 1 then 1 else 0)) =
      (n : ℂ) * bivariateBellPoly (n - 1) x₁ x₂ := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_eq_single m]
      · simp [Nat.choose_succ_self_right, mul_comm]
      · intro k hk hkm
        have hkm' : m + 1 - k ≠ 1 := by have := Finset.mem_range.mp hk; omega
        rw [ite_eq_right hkm', mul_zero]
      · intro hm
        exact absurd (Finset.mem_range.mpr (by omega)) hm
  rw [hval] at hF_deriv
  have hcomp : HasDerivAt (fun x ↦ F (x - x₁)) ((n : ℂ) * bivariateBellPoly (n - 1) x₁ x₂) x₁ := by
    convert hF_deriv.comp_of_eq x₁ ((hasDerivAt_id x₁).sub_const x₁) (sub_self x₁).symm using 1
    · rfl
    · ring
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [F, add_sub_cancel]

/-- Partial derivative with respect to the second variable:
$\frac{\partial}{\partial x_2} \mathfrak{B}_n(x_1, x_2) =
\mathfrak{B}_n(x_1 + 1, x_2) - \mathfrak{B}_n(x_1, x_2)$. -/
theorem hasDerivAt_bivariateBellPoly_right (n : ℕ) (x₁ x₂ : ℂ) :
    HasDerivAt (fun x ↦ bivariateBellPoly n x₁ x)
      (bivariateBellPoly n (x₁ + 1) x₂ - bivariateBellPoly n x₁ x₂) x₂ := by
  let F : ℂ → ℂ := fun h ↦ bivariateBellPoly n x₁ (x₂ + h)
  have hF_eq : F = fun h ↦ ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * touchardPoly (n - k) h := by
    ext h
    have hadd := bivariateBellPoly_add n x₁ x₂ 0 h
    simpa [F] using hadd
  have hF_deriv : HasDerivAt F
      (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * (if n - k = 0 then 0 else 1)) 0 := by
    rw [hF_eq]
    exact HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_touchardPoly_zero (n - k)).const_mul
        ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂)
  have hval : (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * (if n - k = 0 then 0 else 1)) =
      bivariateBellPoly n (x₁ + 1) x₂ - bivariateBellPoly n x₁ x₂ := by
    have h1 : bivariateBellPoly n (x₁ + 1) x₂ =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * bivariateBellPoly k x₁ x₂ := by
      have hadd := bivariateBellPoly_add n x₁ x₂ 1 0
      simpa using hadd
    have hsum_eq : (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * (if n - k = 0 then 0 else 1)) =
        ∑ k ∈ Finset.range n, (n.choose k : ℂ) * bivariateBellPoly k x₁ x₂ := by
      rw [Finset.sum_range_succ
        (fun k ↦ ((n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) * (if n - k = 0 then 0 else 1))
        n]
      simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
      rw [ite_eq_right hsub, mul_one]
    rw [h1, hsum_eq, eq_sub_iff_add_eq,
      Finset.sum_range_succ (fun k ↦ (n.choose k : ℂ) * bivariateBellPoly k x₁ x₂) n]
    simp
  rw [hval] at hF_deriv
  have hcomp : HasDerivAt (fun x ↦ F (x - x₂))
      (bivariateBellPoly n (x₁ + 1) x₂ - bivariateBellPoly n x₁ x₂) x₂ := by
    convert hF_deriv.comp_of_eq x₂ ((hasDerivAt_id x₂).sub_const x₂) (sub_self x₂).symm using 1
    · rfl
    · ring
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [F, add_sub_cancel]

end BellPolynomials

/-! ### Stirling polynomials of the second kind and falling-factorial expansion -/

section StirlingPolynomials

/-- The Stirling polynomial of the second kind
$\mathcal{S}_2(m, n; x_1) = \sum_{k=0}^{m} \binom{m}{k} \genfrac{\{}{\}}{0pt}{}{k}{n} x_1^{m-k}$
over $\mathbb{C}$. -/
def stirlingSecondPoly (m n : ℕ) (x₁ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℂ) * (Nat.stirlingSecond k n : ℂ) * x₁ ^ (m - k)

/-- Definitional unfolding of `stirlingSecondPoly`. -/
theorem stirlingSecondPoly_def (m n : ℕ) (x₁ : ℂ) :
    stirlingSecondPoly m n x₁ =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * (Nat.stirlingSecond k n : ℂ) * x₁ ^ (m - k) := by
  unfold stirlingSecondPoly
  rfl

/-- Evaluation at $x_1 = 0$: $\mathcal{S}_2(m, n; 0) = \genfrac{\{}{\}}{0pt}{}{m}{n}$. -/
@[simp]
theorem stirlingSecondPoly_zero (m n : ℕ) :
    stirlingSecondPoly m n 0 = (Nat.stirlingSecond m n : ℂ) := by
  rw [stirlingSecondPoly_def, Finset.sum_eq_single m]
  · simp
  · intro k hk hne
    have hkm : k < m := by have := Finset.mem_range.mp hk; omega
    have hsub : m - k ≠ 0 := Nat.sub_ne_zero_of_lt hkm
    rw [zero_pow hsub, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr m.lt_succ_self) h

/-- Formal exponential generating series of $t \mapsto \frac{(e^t - 1)^n}{n!}$. -/
theorem formalEGF_exp_sub_one_pow_div_factorial (n : ℕ) :
    formalEGF (fun t : ℂ ↦ (Complex.exp t - 1) ^ n / (n.factorial : ℂ)) =
      PowerSeries.stirlingSecondPow ℂ n := by
  have hsub : formalEGF (fun t : ℂ ↦ Complex.exp t - 1) = PowerSeries.exp ℂ - 1 := by
    rw [formalEGF_fun_sub (by fun_prop) (by fun_prop), formalEGF_exp, formalEGF_const, map_one]
  have hpow : formalEGF (fun t : ℂ ↦ (Complex.exp t - 1) ^ n) = (PowerSeries.exp ℂ - 1) ^ n := by
    rw [formalEGF_fun_pow (by fun_prop) n, hsub]
  have hdiv : (fun t : ℂ ↦ (Complex.exp t - 1) ^ n / (n.factorial : ℂ)) =
      fun t : ℂ ↦ (n.factorial : ℂ)⁻¹ * (Complex.exp t - 1) ^ n := by
    ext t
    rw [div_eq_inv_mul]
  rw [hdiv, formalEGF_const_mul, hpow,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := ℂ) n,
    PowerSeries.smul_eq_C_mul, ← mul_assoc,
    ← map_mul PowerSeries.C (n.factorial : ℂ)⁻¹ (n.factorial : ℂ),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Coefficient formula for
`PowerSeries.stirlingSecondPow ℂ n * PowerSeries.rescale x₁ (PowerSeries.exp ℂ)`. -/
theorem coeff_stirlingSecondPow_mul_rescale_exp (m n : ℕ) (x₁ : ℂ) :
    PowerSeries.coeff m
        (PowerSeries.stirlingSecondPow ℂ n * PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) =
      (m.factorial : ℂ)⁻¹ * stirlingSecondPoly m n x₁ := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.stirlingSecondPow ℂ n) *
        PowerSeries.coeff j (PowerSeries.rescale x₁ (PowerSeries.exp ℂ))),
    stirlingSecondPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  rw [PowerSeries.coeff_stirlingSecondPow, eq_ratCast, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast, one_div, ← hch]
  have hch0 : (m.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hch0, hk0, hmk0]

/-- Factored formal exponential generating series identity for the Stirling polynomials of the
second kind:
$\mathrm{formalEGF}\!\left(t \mapsto \frac{(e^t - 1)^n}{n!} e^{x_1 t}\right) =
S_2(n) \cdot \mathrm{rescale}(x_1, \exp)$. -/
theorem formalEGF_stirlingSecondPoly_eq (n : ℕ) (x₁ : ℂ) :
    formalEGF (fun t : ℂ ↦
        ((Complex.exp t - 1) ^ n / (n.factorial : ℂ)) * Complex.exp (x₁ * t)) =
      PowerSeries.stirlingSecondPow ℂ n * PowerSeries.rescale x₁ (PowerSeries.exp ℂ) := by
  rw [formalEGF_fun_mul (by fun_prop) (by fun_prop), formalEGF_exp_sub_one_pow_div_factorial,
    formalEGF_exp_const_mul]

/-- Formal exponential generating series identity for the Stirling polynomials of the second kind:
$\sum_{m=0}^{\infty} \frac{f^{(m)}(0)}{m!} X^m =
\sum_{m=0}^{\infty} \frac{\mathcal{S}_2(m, n; x_1)}{m!} X^m$ for
$f(t) = \frac{(e^t - 1)^n}{n!} e^{x_1 t}$. -/
theorem formalEGF_stirlingSecondPoly (n : ℕ) (x₁ : ℂ) :
    formalEGF (fun t : ℂ ↦
        ((Complex.exp t - 1) ^ n / (n.factorial : ℂ)) * Complex.exp (x₁ * t)) =
      PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * stirlingSecondPoly m n x₁ := by
  rw [formalEGF_stirlingSecondPoly_eq]
  ext m
  rw [coeff_stirlingSecondPow_mul_rescale_exp, PowerSeries.coeff_mk]

/-- Convergent complex exponential generating series for the Stirling polynomials of the second
kind: $\sum_{m=0}^{\infty} \mathcal{S}_2(m, n; x_1) \frac{t^m}{m!} =
\frac{(e^t - 1)^n}{n!} e^{x_1 t}$. -/
theorem hasSum_stirlingSecondPoly (n : ℕ) (x₁ t : ℂ) :
    HasSum (fun m : ℕ ↦ stirlingSecondPoly m n x₁ * t ^ m / (m.factorial : ℂ))
      (((Complex.exp t - 1) ^ n / (n.factorial : ℂ)) * Complex.exp (x₁ * t)) := by
  have hf : Differentiable ℂ
      (fun z : ℂ ↦ ((Complex.exp z - 1) ^ n / (n.factorial : ℂ)) * Complex.exp (x₁ * z)) := by
    fun_prop
  refine (hasSum_of_differentiable hf (formalEGF_stirlingSecondPoly n x₁) t).congr_fun fun m ↦ ?_
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [PowerSeries.coeff_mk, mul_inv_cancel_left₀ hm0]

/-- Convergent complex exponential generating series for the Stirling numbers of the second kind:
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m}{n} \frac{t^m}{m!} = \frac{(e^t - 1)^n}{n!}$. -/
theorem hasSum_stirlingSecond (n : ℕ) (t : ℂ) :
    HasSum (fun m : ℕ ↦ (Nat.stirlingSecond m n : ℂ) * t ^ m / (m.factorial : ℂ))
      ((Complex.exp t - 1) ^ n / (n.factorial : ℂ)) := by
  simpa using hasSum_stirlingSecondPoly n 0 t

/-- Monomial expansion in the falling-factorial basis over $\mathbb{C}$:
$x_1^j = \sum_{k=0}^{j} (x_1)_k\, \genfrac{\{}{\}}{0pt}{}{j}{k}$. -/
theorem pow_eq_sum_stirlingSecond_descPochhammer (x₁ : ℂ) (j : ℕ) :
    x₁ ^ j =
      ∑ k ∈ Finset.range (j + 1),
        (descPochhammer ℂ k).eval x₁ * (Nat.stirlingSecond j k : ℂ) := by
  simpa [mul_comm] using TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval j x₁

end StirlingPolynomials

end Papers.arxiv_2109_10550
