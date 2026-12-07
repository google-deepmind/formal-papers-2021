module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Hendrickson, Claude F. Leibovici,
   "Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$", arXiv:2105.00135
   (v1), https://arxiv.org/abs/2105.00135. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Definitions, Rational Derivatives, and Strict Convexity of $f_m(x)$

This module formalizes Section 2 (through Lemma 1) and the sign-variation and boundary-derivative
estimates of Section 3 from Aaron Hendrickson and Claude F. Leibovici, *Exact and approximate
solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`):

1. **Polynomial definition and rational form** (`fPoly`, `f`, `f_eq_one_sub_pow_div`):
   for $m \in \mathbb{N}$ and $x \ne 1$, $f_m(x) = \sum_{j=0}^m x^j = (1 - x^{m+1})/(1 - x)$,
   with numerator polynomials `gPoly` and `hPoly` governing $f_m'(x)$ and $f_m''(x)$.
2. **Strict convexity** (`f_strictConvexOn`, Lemma 1): for every positive even integer $m$,
   $f_m''(x) > 0$ on $[0, \infty)$ directly and on $(-\infty, 0)$ via Descartes' rule of signs
   (`Polynomial.roots_countP_pos_le_signVariations`) applied to $h_m(-x)$ together with
   $f_m''(-1) = m^2 / 2 > 0$, proving `StrictConvexOn ℝ Set.univ (f m)`.
3. **Sign variations and derivative bounds** (`signVariations_gPoly_comp_neg_X`,
   `deriv_f_neg_one`, `deriv_f_neg_half`, `deriv_f_neg_half_nonneg`, `deriv_f_pos_of_nonneg`):
   $g_m(-X)$ has sign-variation count `1`, $f_m'(-1) = -m / 2$, $f_m'(-1/2) \ge 0$ for every
   positive even $m$, and $f_m'(x) > 0$ for all $m \ge 1$ and $x \ge 0$.

## Main declarations

* `Papers.arxiv_2105_00135.fPoly`, `Papers.arxiv_2105_00135.f`,
  `Papers.arxiv_2105_00135.f_eq_one_sub_pow_div`: the geometric-sum polynomial and closed form
  (Eq. (1)).
* `Papers.arxiv_2105_00135.gPoly`, `Papers.arxiv_2105_00135.hPoly`,
  `Papers.arxiv_2105_00135.deriv_f_eq_gPoly_div`,
  `Papers.arxiv_2105_00135.deriv2_f_eq_neg_hPoly_div`: rational forms of $f_m'$ and $f_m''$.
* `Papers.arxiv_2105_00135.deriv2_f_neg_one`, `Papers.arxiv_2105_00135.f_strictConvexOn`:
  second derivative at $-1$ and strict convexity of $f_m$ on $\mathbb{R}$ for positive even $m$
  (Lemma 1).
* `Papers.arxiv_2105_00135.signVariations_gPoly_comp_neg_X`,
  `Papers.arxiv_2105_00135.deriv_f_neg_one`, `Papers.arxiv_2105_00135.deriv_f_neg_half`,
  `Papers.arxiv_2105_00135.deriv_f_neg_half_nonneg`,
  `Papers.arxiv_2105_00135.deriv_f_pos_of_nonneg`: sign-variation count and derivative bounds for
  $f_m'$.

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`):
  * Section 2 (``): `fPoly`, `f`.
  * Eq. (1) (``): `f_eq_one_sub_pow_div`.
  * Lemma 1 (``): `f_strictConvexOn`.
  * Section 3 (``): `signVariations_gPoly_comp_neg_X`,
    `deriv_f_neg_one`, `deriv_f_neg_half`, `deriv_f_neg_half_nonneg`, `deriv_f_pos_of_nonneg`.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped Polynomial

/-- Every positive even natural number is at least `2`. -/
theorem two_le_of_even_of_pos {m : ℕ} (hm : Even m) (hm0 : 0 < m) : 2 ≤ m := by
  rcases hm with ⟨k, rfl⟩
  omega

/-- The geometric-sum polynomial $f_m(X) = 1 + X + \cdots + X^m \in \mathbb{R}[X]$. -/
@[expose]
noncomputable def fPoly (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.X ^ j

theorem fPoly_def (m : ℕ) :
    fPoly m = ∑ j ∈ Finset.range (m + 1), Polynomial.X ^ j :=
  rfl

/-- Evaluation of $f_m(x) = 1 + x + \cdots + x^m$ on $\mathbb{R}$. -/
@[expose]
noncomputable def f (m : ℕ) (x : ℝ) : ℝ :=
  (fPoly m).eval x

theorem f_def (m : ℕ) (x : ℝ) : f m x = (fPoly m).eval x :=
  rfl

@[simp]
theorem f_apply (m : ℕ) (x : ℝ) : f m x = ∑ j ∈ Finset.range (m + 1), x ^ j := by
  simp [f, fPoly]

/-- Closed-form geometric sum $f_m(x) = (1 - x^{m+1})/(1 - x)$ for $x \ne 1$. -/
theorem f_eq_one_sub_pow_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    f m x = (1 - x ^ (m + 1)) / (1 - x) := by
  rw [f_apply, geom_sum_eq hx (m + 1)]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hx2 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp
  ring

/-- The numerator polynomial $g_m(X) = m X^{m+1} - (m + 1) X^m + 1$ of $(1 - x)^2 f_m'(x)$. -/
@[expose]
noncomputable def gPoly (m : ℕ) : ℝ[X] :=
  Polynomial.C (m : ℝ) * Polynomial.X ^ (m + 1) -
    Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m + 1

theorem gPoly_def (m : ℕ) :
    gPoly m = Polynomial.C (m : ℝ) * Polynomial.X ^ (m + 1) -
      Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m + 1 :=
  rfl

@[simp]
theorem gPoly_eval (m : ℕ) (x : ℝ) :
    (gPoly m).eval x = (m : ℝ) * x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m + 1 := by
  simp [gPoly]

/-- The numerator polynomial
$h_m(X) = (m - 1)m X^{m+1} - 2(m^2 - 1) X^m + m(m + 1) X^{m-1} - 2$
of $-(1 - x)^3 f_m''(x)$. -/
@[expose]
noncomputable def hPoly (m : ℕ) : ℝ[X] :=
  Polynomial.C (((m : ℝ) - 1) * (m : ℝ)) * Polynomial.X ^ (m + 1) -
    Polynomial.C (2 * ((m : ℝ) ^ 2 - 1)) * Polynomial.X ^ m +
    Polynomial.C ((m : ℝ) * ((m : ℝ) + 1)) * Polynomial.X ^ (m - 1) - 2

theorem hPoly_def (m : ℕ) :
    hPoly m = Polynomial.C (((m : ℝ) - 1) * (m : ℝ)) * Polynomial.X ^ (m + 1) -
      Polynomial.C (2 * ((m : ℝ) ^ 2 - 1)) * Polynomial.X ^ m +
      Polynomial.C ((m : ℝ) * ((m : ℝ) + 1)) * Polynomial.X ^ (m - 1) - 2 :=
  rfl

@[simp]
theorem hPoly_eval (m : ℕ) (x : ℝ) :
    (hPoly m).eval x = ((m : ℝ) - 1) * (m : ℝ) * x ^ (m + 1) -
      2 * ((m : ℝ) ^ 2 - 1) * x ^ m +
      (m : ℝ) * ((m : ℝ) + 1) * x ^ (m - 1) - 2 := by
  simp [hPoly]

/-- Derivative of $f_m$ expressed via `Polynomial.derivative`. -/
theorem deriv_f_eq_eval_derivative (m : ℕ) (x : ℝ) :
    deriv (f m) x = (Polynomial.derivative (fPoly m)).eval x := by
  have hfn : f m = fun y ↦ (fPoly m).eval y := rfl
  rw [hfn, Polynomial.deriv]

/-- Second derivative of $f_m$ expressed via iterated `Polynomial.derivative`. -/
theorem deriv2_f_eq_eval_derivative (m : ℕ) (x : ℝ) :
    (deriv^[2] (f m)) x = (Polynomial.derivative (Polynomial.derivative (fPoly m))).eval x := by
  change deriv (deriv (f m)) x = _
  have hfn : deriv (f m) = fun y ↦ (Polynomial.derivative (fPoly m)).eval y := by
    ext y
    exact deriv_f_eq_eval_derivative m y
  rw [hfn, Polynomial.deriv]

/-- Rational formula $f_m'(x) = g_m(x)/(1 - x)^2$ for $x \ne 1$. -/
theorem deriv_f_eq_gPoly_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    deriv (f m) x = (gPoly m).eval x / (1 - x) ^ 2 := by
  have hev : f m =ᶠ[nhds x] fun y ↦ (1 - y ^ (m + 1)) / (1 - y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact f_eq_one_sub_pow_div hy m
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ (m + 1)) (-(((m + 1 : ℕ) : ℝ) * x ^ m)) x := by
    simpa using ((hasDerivAt_pow (m + 1) x).const_sub (1 : ℝ))
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using ((hasDerivAt_id x).const_sub (1 : ℝ))
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hdiv := h1.div h2 hx1
  rw [hev.deriv_eq]
  change deriv ((fun y : ℝ ↦ 1 - y ^ (m + 1)) / fun y : ℝ ↦ 1 - y) x = _
  rw [hdiv.deriv, gPoly_eval]
  push_cast
  field_simp
  ring

/-- Rational formula $f_m''(x) = -h_m(x)/(1 - x)^3$ for $x \ne 1$ and $1 \le m$. -/
theorem deriv2_f_eq_neg_hPoly_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm1 : 1 ≤ m) :
    (deriv^[2] (f m)) x = -(hPoly m).eval x / (1 - x) ^ 3 := by
  change deriv (deriv (f m)) x = _
  have hev : deriv (f m) =ᶠ[nhds x] fun y ↦ (gPoly m).eval y / (1 - y) ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact deriv_f_eq_gPoly_div hy m
  have hgp : HasDerivAt (fun y : ℝ ↦ (gPoly m).eval y)
      ((Polynomial.derivative (gPoly m)).eval x) x :=
    (gPoly m).hasDerivAt x
  have hden : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
    ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 2
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hden0 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
  have hdiv := hgp.div hden hden0
  rw [hev.deriv_eq]
  change deriv ((fun y : ℝ ↦ (gPoly m).eval y) / fun y : ℝ ↦ (1 - y) ^ 2) x = _
  rw [hdiv.deriv]
  have hgp_deriv : (Polynomial.derivative (gPoly m)).eval x =
      (m : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m - ((m + 1 : ℕ) : ℝ) * (m : ℝ) * x ^ (m - 1) := by
    simp [gPoly, Polynomial.derivative_X_pow]
    ring
  rw [hgp_deriv, gPoly_eval, hPoly_eval]
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hxm : x ^ m = x ^ (m - 1) * x := by
    conv_lhs => rw [← hm_sub, pow_succ]
  have hxm1 : x ^ (m + 1) = x ^ (m - 1) * x ^ 2 := by
    rw [pow_succ, hxm]
    ring
  rw [hxm1, hxm]
  push_cast
  field_simp
  ring

private lemma fPoly_coeff (m k : ℕ) :
    (fPoly m).coeff k = if k < m + 1 then 1 else 0 := by
  induction m with
  | zero =>
    have h0 : fPoly 0 = 1 := by simp [fPoly]
    rw [h0, Polynomial.coeff_one]
    by_cases hk : k = 0 <;> simp [hk]
  | succ m ih =>
    have hs : fPoly (m + 1) = fPoly m + Polynomial.X ^ (m + 1) := by
      simp [fPoly, Finset.sum_range_succ]
    rw [hs, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]
    by_cases h1 : k < m + 1 <;> by_cases h2 : k = m + 1 <;> simp [h1, h2] <;> omega

private lemma deriv2_f_pos_of_nonneg {m : ℕ} (hm2 : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    0 < (deriv^[2] (f m)) x := by
  have hcoeff_f : ∀ k : ℕ, 0 ≤ (fPoly m).coeff k := by
    intro k
    rw [fPoly_coeff]
    split_ifs <;> norm_num
  have hcoeff_d2 :
      ∀ i : ℕ, 0 ≤ (Polynomial.derivative (Polynomial.derivative (fPoly m))).coeff i := by
    intro i
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    have := hcoeff_f (i + 1 + 1)
    positivity
  have h0 : (Polynomial.derivative (Polynomial.derivative (fPoly m))).coeff 0 = 2 := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, fPoly_coeff,
      ite_eq_left_iff.mpr (by omega)]
    norm_num
  rw [deriv2_f_eq_eval_derivative, Polynomial.eval_eq_sum_range]
  have h0_mem : 0 ∈ Finset.range
      ((Polynomial.derivative (Polynomial.derivative (fPoly m))).natDegree + 1) := by simp
  have hsum_ge : 2 ≤ ∑ i ∈ Finset.range
      ((Polynomial.derivative (Polynomial.derivative (fPoly m))).natDegree + 1),
      (Polynomial.derivative (Polynomial.derivative (fPoly m))).coeff i * x ^ i := by
    calc
      (2 : ℝ) = (Polynomial.derivative (Polynomial.derivative (fPoly m))).coeff 0 * x ^ 0 := by
        rw [h0, pow_zero, mul_one]
      _ ≤ _ := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hcoeff_d2 i) (pow_nonneg hx i)) h0_mem
  linarith

private lemma hPoly_comp_neg_X_eq {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (hPoly m).comp (-Polynomial.X) =
      Polynomial.monomial (m + 1) (-(((m : ℝ) - 1) * (m : ℝ))) +
      Polynomial.monomial m (-(2 * ((m : ℝ) ^ 2 - 1))) +
      Polynomial.monomial (m - 1) (-((m : ℝ) * ((m : ℝ) + 1))) +
      Polynomial.monomial 0 (-2 : ℝ) := by
  have hodd1 : Odd (m + 1) := hm.add_one
  have hodd2 : Odd (m - 1) := by
    rcases hm with ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    omega
  simp only [hPoly, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.ofNat_comp,
    hodd1.neg_pow, hm.neg_pow, hodd2.neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_neg]
  have h2 : (Polynomial.C 2 : ℝ[X]) = 2 := map_ofNat Polynomial.C 2
  rw [h2]
  ring

private lemma sign_neg_of_pos {a : ℝ} (ha : 0 < a) : SignType.sign (-a) = -1 := by
  change (if 0 < -a then (1 : SignType) else if -a < 0 then -1 else 0) = -1
  simp [show ¬(0 : ℝ) < -a by linarith, show -a < 0 by linarith]

private lemma signVariations_hPoly_comp_neg_X {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ((hPoly m).comp (-Polynomial.X)).signVariations = 0 := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 : (0 : ℝ) < ((m : ℝ) - 1) * (m : ℝ) := by nlinarith
  have h2 : (0 : ℝ) < 2 * ((m : ℝ) ^ 2 - 1) := by nlinarith
  have h3 : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
  let q3 : ℝ[X] := Polynomial.monomial (m - 1) (-((m : ℝ) * ((m : ℝ) + 1))) +
    Polynomial.monomial 0 (-2 : ℝ)
  let q2 : ℝ[X] := Polynomial.monomial m (-(2 * ((m : ℝ) ^ 2 - 1))) + q3
  let q1 : ℝ[X] := Polynomial.monomial (m + 1) (-(((m : ℝ) - 1) * (m : ℝ))) + q2
  have hdeg3 : q3.natDegree = m - 1 := by
    have hlead :
        (Polynomial.monomial (m - 1) (-((m : ℝ) * ((m : ℝ) + 1)))).natDegree = m - 1 :=
      Polynomial.natDegree_monomial_eq _ (by linarith)
    have hrest : (Polynomial.monomial 0 (-2 : ℝ)).natDegree <
        (Polynomial.monomial (m - 1) (-((m : ℝ) * ((m : ℝ) + 1)))).natDegree := by
      rw [hlead, Polynomial.natDegree_monomial_eq _ (by norm_num)]
      omega
    change ((Polynomial.monomial (m - 1) (-((m : ℝ) * ((m : ℝ) + 1)))) +
      Polynomial.monomial 0 (-2 : ℝ)).natDegree = m - 1
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest, hlead]
  have hdeg2 : q2.natDegree = m := by
    have hlead : (Polynomial.monomial m (-(2 * ((m : ℝ) ^ 2 - 1)))).natDegree = m :=
      Polynomial.natDegree_monomial_eq _ (by linarith)
    have hrest :
        q3.natDegree < (Polynomial.monomial m (-(2 * ((m : ℝ) ^ 2 - 1)))).natDegree := by
      rw [hdeg3, hlead]
      omega
    dsimp [q2]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest, hlead]
  have hdeg1 : q1.natDegree = m + 1 := by
    have hlead :
        (Polynomial.monomial (m + 1) (-(((m : ℝ) - 1) * (m : ℝ)))).natDegree = m + 1 :=
      Polynomial.natDegree_monomial_eq _ (by linarith)
    have hrest : q2.natDegree <
        (Polynomial.monomial (m + 1) (-(((m : ℝ) - 1) * (m : ℝ)))).natDegree := by
      rw [hdeg2, hlead]
      omega
    dsimp [q1]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest, hlead]
  have hlead1 : q1.leadingCoeff = -(((m : ℝ) - 1) * (m : ℝ)) := by
    rw [Polynomial.leadingCoeff, hdeg1]
    dsimp [q1, q2, q3]
    simp [Polynomial.coeff_monomial, show m - 1 ≠ m + 1 by omega]
  have herase1 : q1.eraseLead = q2 := by
    ext n
    by_cases hn : n = m + 1
    · rw [hn, ← hdeg1, Polynomial.eraseLead_coeff, hdeg1]
      dsimp [q2, q3]
      simp [Polynomial.coeff_monomial, show m - 1 ≠ m + 1 by omega]
    · rw [Polynomial.eraseLead_coeff_of_ne _ (by rw [hdeg1]; exact hn)]
      dsimp [q1]
      simp [Polynomial.coeff_monomial, Ne.symm hn]
  have hlead2 : q2.leadingCoeff = -(2 * ((m : ℝ) ^ 2 - 1)) := by
    rw [Polynomial.leadingCoeff, hdeg2]
    dsimp [q2, q3]
    simp [Polynomial.coeff_monomial, Polynomial.coeff_C, show m - 1 ≠ m by omega,
      show m ≠ 0 by omega]
  have herase2 : q2.eraseLead = q3 := by
    ext n
    by_cases hn : n = m
    · rw [hn, ← hdeg2, Polynomial.eraseLead_coeff, hdeg2]
      dsimp [q3]
      simp [Polynomial.coeff_monomial, Polynomial.coeff_C, show m - 1 ≠ m by omega,
        show m ≠ 0 by omega]
    · rw [Polynomial.eraseLead_coeff_of_ne _ (by rw [hdeg2]; exact hn)]
      dsimp [q2]
      simp [Polynomial.coeff_monomial, Ne.symm hn]
  have hlead3 : q3.leadingCoeff = -((m : ℝ) * ((m : ℝ) + 1)) := by
    rw [Polynomial.leadingCoeff, hdeg3]
    dsimp [q3]
    simp [Polynomial.coeff_C, show m - 1 ≠ 0 by omega]
  have herase3 : q3.eraseLead = Polynomial.monomial 0 (-2 : ℝ) := by
    ext n
    by_cases hn : n = m - 1
    · rw [hn, ← hdeg3, Polynomial.eraseLead_coeff, hdeg3]
      simp [Polynomial.coeff_C, show m - 1 ≠ 0 by omega]
    · rw [Polynomial.eraseLead_coeff_of_ne _ (by rw [hdeg3]; exact hn)]
      dsimp [q3]
      simp [Polynomial.coeff_monomial, Ne.symm hn]
  have step1 : q2.signVariations = q1.signVariations := by
    rw [← herase1]
    apply Polynomial.signVariations_eraseLead
    rw [hlead1, Polynomial.nextCoeff_of_natDegree_pos (by rw [hdeg1]; omega), hdeg1,
      Nat.add_sub_cancel]
    have hnext1 : q1.coeff m = -(2 * ((m : ℝ) ^ 2 - 1)) := by
      dsimp [q1, q2, q3]
      simp [Polynomial.coeff_monomial, Polynomial.coeff_C, show m - 1 ≠ m by omega,
        show m ≠ 0 by omega]
    rw [hnext1, sign_neg_of_pos h1, sign_neg_of_pos h2]
  have step2 : q3.signVariations = q2.signVariations := by
    rw [← herase2]
    apply Polynomial.signVariations_eraseLead
    rw [hlead2, Polynomial.nextCoeff_of_natDegree_pos (by rw [hdeg2]; omega), hdeg2]
    have hnext2 : q2.coeff (m - 1) = -((m : ℝ) * ((m : ℝ) + 1)) := by
      dsimp [q2, q3]
      simp [Polynomial.coeff_monomial, Polynomial.coeff_C, show m ≠ m - 1 by omega,
        show m - 1 ≠ 0 by omega]
    rw [hnext2, sign_neg_of_pos h2, sign_neg_of_pos h3]
  have hq3_ne : q3 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hlead3]; linarith)
  have step3 : q3.signVariations = 0 := by
    rw [Polynomial.signVariations_eq_eraseLead_add_ite hq3_ne, herase3, hlead3,
      Polynomial.signVariations_monomial]
    have hlead_c : (Polynomial.monomial 0 (-2 : ℝ)).leadingCoeff = -2 :=
      Polynomial.leadingCoeff_monomial (-2 : ℝ) 0
    rw [hlead_c, sign_neg_of_pos h3, sign_neg_of_pos (by norm_num)]
    decide
  have hcomp_eq : (hPoly m).comp (-Polynomial.X) = q1 := by
    rw [hPoly_comp_neg_X_eq hm hm0]
    dsimp [q1, q2, q3]
    abel
  rw [hcomp_eq, ← step1, ← step2, step3]

private lemma hPoly_eval_neg_of_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m) {x : ℝ} (hx : x < 0) :
    (hPoly m).eval x < 0 := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hsv : ((hPoly m).comp (-Polynomial.X)).signVariations = 0 :=
    signVariations_hPoly_comp_neg_X hm hm0
  have hroots := Polynomial.roots_countP_pos_le_signVariations ((hPoly m).comp (-Polynomial.X))
  rw [hsv, Nat.le_zero, Multiset.countP_eq_zero] at hroots
  have hne : ∀ t : ℝ, 0 < t → ((hPoly m).comp (-Polynomial.X)).eval t ≠ 0 := by
    intro t ht hev
    have hq0 : (hPoly m).comp (-Polynomial.X) ≠ 0 := by
      intro hz
      have h0 : ((hPoly m).comp (-Polynomial.X)).eval 0 = 0 := by simp [hz]
      rw [hPoly_comp_neg_X_eq hm hm0] at h0
      simp only [Polynomial.eval_add, Polynomial.eval_monomial,
        zero_pow (by omega : m + 1 ≠ 0), zero_pow (by omega : m ≠ 0),
        zero_pow (by omega : m - 1 ≠ 0), mul_zero, zero_add] at h0
      norm_num at h0
    have hmem : t ∈ ((hPoly m).comp (-Polynomial.X)).roots :=
      (Polynomial.mem_roots hq0).mpr hev
    exact hroots t hmem ht
  have hat1 : ((hPoly m).comp (-Polynomial.X)).eval 1 < 0 := by
    rw [hPoly_comp_neg_X_eq hm hm0]
    simp only [Polynomial.eval_add, Polynomial.eval_monomial, one_pow, mul_one]
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    nlinarith
  have hneg_t : ∀ t : ℝ, 0 < t → ((hPoly m).comp (-Polynomial.X)).eval t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have h0_in : (0 : ℝ) ∈ Set.Icc (((hPoly m).comp (-Polynomial.X)).eval 1)
          (((hPoly m).comp (-Polynomial.X)).eval t) := ⟨hat1.le, hge⟩
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hlt.le
        ((hPoly m).comp (-Polynomial.X)).continuous.continuousOn h0_in
      exact hne c (lt_of_lt_of_le ht hc.1) hce
    · linarith
    · have h0_in : (0 : ℝ) ∈ Set.Icc (((hPoly m).comp (-Polynomial.X)).eval 1)
          (((hPoly m).comp (-Polynomial.X)).eval t) := ⟨hat1.le, hge⟩
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hgt.le
        ((hPoly m).comp (-Polynomial.X)).continuous.continuousOn h0_in
      exact hne c (lt_of_lt_of_le zero_lt_one hc.1) hce
  have hcomp : ((hPoly m).comp (-Polynomial.X)).eval (-x) = (hPoly m).eval x := by
    simp [Polynomial.eval_comp]
  rw [← hcomp]
  exact hneg_t (-x) (neg_pos.mpr hx)

/-- Evaluation $f_m''(-1) = \frac{1}{2} m^2$ for positive even $m$. -/
theorem deriv2_f_neg_one {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (deriv^[2] (f m)) (-1) = (m : ℝ) ^ 2 / 2 := by
  rw [deriv2_f_eq_neg_hPoly_div (by norm_num) hm0, hPoly_eval]
  have hodd1 : Odd (m + 1) := hm.add_one
  have hodd2 : Odd (m - 1) := by
    rcases hm with ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    omega
  rw [hodd1.neg_one_pow, hm.neg_one_pow, hodd2.neg_one_pow]
  ring

/-- **Lemma 1** (`lem:fn_is_strictly_convex`): for every positive even integer $m$, the
polynomial $f_m(x) = 1 + x + \cdots + x^m$ is strictly convex on $\mathbb{R}$. -/
theorem f_strictConvexOn {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    StrictConvexOn ℝ Set.univ (f m) := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  refine strictConvexOn_of_deriv2_pos' convex_univ (fPoly m).continuous.continuousOn ?_
  intro x _
  by_cases hx : 0 ≤ x
  · exact deriv2_f_pos_of_nonneg hm2 hx
  · push Not at hx
    have hx1 : x ≠ 1 := by linarith
    rw [deriv2_f_eq_neg_hPoly_div hx1 hm0]
    have hnum : 0 < -(hPoly m).eval x := neg_pos.mpr (hPoly_eval_neg_of_neg hm hm0 hx)
    have hden : 0 < (1 - x) ^ 3 := pow_pos (by linarith) 3
    exact div_pos hnum hden

/-- Descartes sign-variation count for $g_m(-X)$: for every positive even $m$, the coefficient
sequence $(-m, -(m+1), 1)$ has exactly `1` sign variation. -/
theorem signVariations_gPoly_comp_neg_X {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ((gPoly m).comp (-Polynomial.X)).signVariations = 1 := by
  have hodd : Odd (m + 1) := hm.add_one
  have h1 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let q2 : ℝ[X] := Polynomial.monomial m (-((m + 1 : ℕ) : ℝ)) + Polynomial.monomial 0 (1 : ℝ)
  let q1 : ℝ[X] := Polynomial.monomial (m + 1) (-(m : ℝ)) + q2
  have hcomp : (gPoly m).comp (-Polynomial.X) = q1 := by
    dsimp [q1, q2]
    simp only [gPoly, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.one_comp,
      hodd.neg_pow, hm.neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_neg]
    rw [map_one]
    ring
  have hdeg2 : q2.natDegree = m := by
    have hlead : (Polynomial.monomial m (-((m + 1 : ℕ) : ℝ))).natDegree = m :=
      Polynomial.natDegree_monomial_eq _ (by linarith)
    have hrest : (Polynomial.monomial 0 (1 : ℝ)).natDegree <
        (Polynomial.monomial m (-((m + 1 : ℕ) : ℝ))).natDegree := by
      rw [hlead, Polynomial.natDegree_monomial_eq _ (by norm_num)]
      omega
    change ((Polynomial.monomial m (-((m + 1 : ℕ) : ℝ))) +
      Polynomial.monomial 0 (1 : ℝ)).natDegree = m
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest, hlead]
  have hdeg1 : q1.natDegree = m + 1 := by
    have hlead : (Polynomial.monomial (m + 1) (-(m : ℝ))).natDegree = m + 1 :=
      Polynomial.natDegree_monomial_eq _ (by linarith)
    have hrest : q2.natDegree < (Polynomial.monomial (m + 1) (-(m : ℝ))).natDegree := by
      rw [hdeg2, hlead]
      omega
    dsimp [q1]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest, hlead]
  have hlead1 : q1.leadingCoeff = -(m : ℝ) := by
    rw [Polynomial.leadingCoeff, hdeg1]
    dsimp [q1, q2]
    simp [Polynomial.coeff_monomial, Polynomial.coeff_one]
  have herase1 : q1.eraseLead = q2 := by
    ext n
    by_cases hn : n = m + 1
    · rw [hn, ← hdeg1, Polynomial.eraseLead_coeff, hdeg1]
      dsimp [q2]
      simp [Polynomial.coeff_monomial, Polynomial.coeff_one]
    · rw [Polynomial.eraseLead_coeff_of_ne _ (by rw [hdeg1]; exact hn)]
      dsimp [q1]
      simp [Polynomial.coeff_monomial, Ne.symm hn]
  have hlead2 : q2.leadingCoeff = -((m + 1 : ℕ) : ℝ) := by
    rw [Polynomial.leadingCoeff, hdeg2]
    dsimp [q2]
    simp [Polynomial.coeff_one, show m ≠ 0 by omega]
  have herase2 : q2.eraseLead = Polynomial.monomial 0 (1 : ℝ) := by
    ext n
    by_cases hn : n = m
    · rw [hn, ← hdeg2, Polynomial.eraseLead_coeff, hdeg2]
      simp [Polynomial.coeff_one, show m ≠ 0 by omega]
    · rw [Polynomial.eraseLead_coeff_of_ne _ (by rw [hdeg2]; exact hn)]
      dsimp [q2]
      simp [Polynomial.coeff_monomial, Ne.symm hn]
  have step1 : q2.signVariations = q1.signVariations := by
    rw [← herase1]
    apply Polynomial.signVariations_eraseLead
    rw [hlead1, Polynomial.nextCoeff_of_natDegree_pos (by rw [hdeg1]; omega), hdeg1,
      Nat.add_sub_cancel]
    have hnext1 : q1.coeff m = -((m + 1 : ℕ) : ℝ) := by
      dsimp [q1, q2]
      simp [Polynomial.coeff_monomial, Polynomial.coeff_one, show m ≠ 0 by omega]
    rw [hnext1, sign_neg_of_pos h1, sign_neg_of_pos h2]
  have hq2_ne : q2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hlead2]; linarith)
  have step2 : q2.signVariations = 1 := by
    rw [Polynomial.signVariations_eq_eraseLead_add_ite hq2_ne, herase2, hlead2,
      Polynomial.signVariations_monomial]
    have hlead_c : (Polynomial.monomial 0 (1 : ℝ)).leadingCoeff = 1 :=
      Polynomial.leadingCoeff_monomial (1 : ℝ) 0
    have hpos1 : SignType.sign (1 : ℝ) = 1 := by
      change (if (0 : ℝ) < 1 then (1 : SignType) else if (1 : ℝ) < 0 then -1 else 0) = 1
      simp
    rw [hlead_c, sign_neg_of_pos h2, hpos1]
    decide
  rw [hcomp, ← step1, step2]

/-- Evaluation $f_m'(-1) = -m / 2$ for even $m$. -/
theorem deriv_f_neg_one {m : ℕ} (hm : Even m) :
    deriv (f m) (-1) = -(m : ℝ) / 2 := by
  rw [deriv_f_eq_gPoly_div (by norm_num) m, gPoly_eval]
  have hodd : Odd (m + 1) := hm.add_one
  rw [hodd.neg_one_pow, hm.neg_one_pow]
  push_cast
  ring

/-- Evaluation $f_m'(-1/2) = \frac{1}{9} 2^{1 - m} (2^{m+1} - 3m - 2)$ for even $m$. -/
theorem deriv_f_neg_half {m : ℕ} (hm : Even m) :
    deriv (f m) (-1 / 2) =
      (1 / 9 : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)) * ((2 : ℝ) ^ (m + 1) - 3 * (m : ℝ) - 2) := by
  rw [deriv_f_eq_gPoly_div (by norm_num) m, gPoly_eval]
  have hodd : Odd (m + 1) := hm.add_one
  have hneg1 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
  rw [hneg1, hodd.neg_pow, hm.neg_pow, one_div_pow, one_div_pow]
  have hpow : (2 : ℝ) ^ (1 - (m : ℤ)) = 2 / (2 : ℝ) ^ m := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
  rw [hpow, pow_succ]
  push_cast
  field_simp
  ring

/-- For every positive even $m$, $f_m'(-1/2) \ge 0$. -/
theorem deriv_f_neg_half_nonneg {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    0 ≤ deriv (f m) (-1 / 2) := by
  rw [deriv_f_neg_half hm]
  have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) - 3 * (m : ℝ) - 2 := by
    rcases hm with ⟨k, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hind : ∀ n : ℕ, 3 * ((2 * (n + 1) : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * (n + 1) + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hexp : 2 * (n + 1 + 1) + 1 = (2 * (n + 1) + 1) + 2 := by ring
        rw [hexp, pow_add]
        push_cast at ih ⊢
        linarith
    have h := hind n
    have hm_eq : (n + 1) + (n + 1) + 1 = 2 * (n + 1) + 1 := by ring
    have hm_eq2 : (n + 1) + (n + 1) = 2 * (n + 1) := by ring
    rw [hm_eq, hm_eq2]
    linarith
  positivity

/-- For every positive $m$ and $x \ge 0$, $f_m'(x) > 0$. -/
theorem deriv_f_pos_of_nonneg {m : ℕ} (hm0 : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    0 < deriv (f m) x := by
  have hcoeff_f : ∀ k : ℕ, 0 ≤ (fPoly m).coeff k := by
    intro k
    rw [fPoly_coeff]
    split_ifs <;> norm_num
  have hcoeff_d : ∀ i : ℕ, 0 ≤ (Polynomial.derivative (fPoly m)).coeff i := by
    intro i
    rw [Polynomial.coeff_derivative]
    have := hcoeff_f (i + 1)
    positivity
  have h0 : (Polynomial.derivative (fPoly m)).coeff 0 = 1 := by
    rw [Polynomial.coeff_derivative, fPoly_coeff, ite_eq_left_iff.mpr (by omega)]
    norm_num
  rw [deriv_f_eq_eval_derivative, Polynomial.eval_eq_sum_range]
  have h0_mem : 0 ∈ Finset.range ((Polynomial.derivative (fPoly m)).natDegree + 1) := by simp
  have hsum_ge : 1 ≤ ∑ i ∈ Finset.range ((Polynomial.derivative (fPoly m)).natDegree + 1),
      (Polynomial.derivative (fPoly m)).coeff i * x ^ i := by
    calc
      (1 : ℝ) = (Polynomial.derivative (fPoly m)).coeff 0 * x ^ 0 := by
        rw [h0, pow_zero, mul_one]
      _ ≤ _ := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hcoeff_d i) (pow_nonneg hx i)) h0_mem
  linarith

end Papers.arxiv_2105_00135
