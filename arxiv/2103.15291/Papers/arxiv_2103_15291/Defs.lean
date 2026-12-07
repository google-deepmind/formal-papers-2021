module

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Poly-Cauchy Numbers, Polynomials, Generating Series, and Shifted Unit-Cube Integrals

This module develops the foundational sequences, polynomials, formal exponential generating series,
and multidimensional Lebesgue integral representations underlying Takao Komatsu,
*Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform*
(`main.tex`, `arXiv:2103.15291v2`).

Specifically, we define:
1. Poly-Cauchy numbers of the first and second kinds $c_n^{(k)}, \widehat{c}_n^{(k)} \in \mathbb{Q}$
   for all integer orders $k \in \mathbb{Z}$ and $n \in \mathbb{N}$, together with the classical
   Cauchy numbers $c_n = c_n^{(1)}$ and $\widehat{c}_n = \widehat{c}_n^{(1)}$, positive-index
   unsigned Stirling expansions, bidirectional classical Stirling transforms, negative-index
   polynomial-power expansions, $k = 0$ closed forms, and small-$n$ evaluations.
2. The formal polylogarithm factorial power series
   $\mathrm{Lif}_k(X) = \sum_{n=0}^{\infty} \frac{X^n}{n!(n+1)^k} \in R\llbracket X \rrbracket$ and
   the formal exponential generating series of $c_n^{(k)}$ and $\widehat{c}_n^{(k)}$ over arbitrary
   commutative $\mathbb{Q}$-algebras $R$, proving the compositional identities
   $\mathrm{Lif}_k(\log(1 + X)) = \sum_{n=0}^{\infty} c_n^{(k)} \frac{X^n}{n!}$,
   $\mathrm{Lif}_k(-\log(1 + X)) = \sum_{n=0}^{\infty} \widehat{c}_n^{(k)} \frac{X^n}{n!}$, and the
   classical generating equations $\log(1 + X) \sum_{n=0}^{\infty} c_n \frac{X^n}{n!} = X$ and
   $(1 + X)\log(1 + X) \sum_{n=0}^{\infty} \widehat{c}_n \frac{X^n}{n!} = X$.
3. Poly-Cauchy polynomials of both kinds $c_n^{(k)}(X), \widehat{c}_n^{(k)}(X) \in \mathbb{Q}[X]$
   and their real evaluation functions $c_n^{(k)}(q), \widehat{c}_n^{(k)}(q) \in \mathbb{R}$,
   together with their formal exponential generating series
   $(1 + X)^z \mathrm{Lif}_k(\log(1 + X))$ and $(1 + X)^{-z} \mathrm{Lif}_k(-\log(1 + X))$.
4. Shifted poly-Cauchy numbers of both kinds $c_{n,\alpha}^{(k)}, \widehat{c}_{n,\alpha}^{(k)} \in
   \mathbb{R}$ and their $k$-fold unit-cube Lebesgue integral representations on $[0, 1]^k$.

## Main declarations

- `polyCauchyFirst`, `polyCauchySecond`, `cauchyFirst`, `cauchySecond`,
  `polyCauchyFirst_eq_sum_Icc`, `polyCauchySecond_eq_sum_Icc`,
  `polyCauchyFirst_neg_natCast`, `polyCauchySecond_neg_natCast`,
  `polyCauchyFirst_zero_left`, `polyCauchySecond_zero_left`,
  `cauchySecond_one_ne_polyCauchySecond_two_one`: poly-Cauchy and classical Cauchy numbers of
  both kinds and their explicit combinatorial and closed-form identities.
- `polylogFactorial`, `polyCauchyFirstSeries`,
  `polyCauchySecondSeries`, `subst_polylogFactorial_log`,
  `subst_polylogFactorial_neg_log`,
  `log_mul_polyCauchyFirstSeries_one`,
  `one_add_X_mul_log_mul_polyCauchySecondSeries_one`: formal polylogarithm factorial
  series and formal exponential generating equations over commutative $\mathbb{Q}$-algebras.
- `polyCauchyFirstQPoly`, `polyCauchySecondQPoly`, `polyCauchyFirstPoly`,
  `polyCauchySecondPoly`, `subst_exp_C_mul_log_mul_polyCauchyFirstSeries`,
  `subst_exp_neg_C_mul_log_mul_polyCauchySecondSeries`,
  `binomialSeries_mul_polyCauchyFirstSeries`,
  `binomialSeries_neg_mul_polyCauchySecondSeries`: poly-Cauchy polynomials of both kinds
  and their formal exponential generating series.
- `shiftedPolyCauchyFirst`, `shiftedPolyCauchySecond`, `integral_unitCube_prod_rpow`,
  `integral_unitCube_shiftedPolyCauchyFirst`, `integral_unitCube_shiftedPolyCauchySecond`,
  `neg_integral_unitCube_neg_sub_eq_shiftedPolyCauchySecond`,
  `integral_Icc_neg_sq_ne_shiftedPolyCauchySecond`,
  `integral_unitCube_shiftedPolyCauchyFirst_zero`,
  `integral_unitCube_shiftedPolyCauchySecond_zero`,
  `integral_unitCube_shiftedPolyCauchyFirst_zero_printed_ne`: shifted poly-Cauchy numbers of both
  kinds and $k$-fold unit-cube Lebesgue integral identities.

## Source correspondence

Source file: `main.tex` (`arXiv:2103.15291v2`):

- Section 1 (lines 161–179, ``) and Section 3 (lines 324–332, ``):
  `polyCauchyFirst`, `polyCauchySecond`, `cauchyFirst`, `cauchySecond`,
  `polyCauchyFirst_eq_sum_Icc`, `polyCauchySecond_eq_sum_Icc`,
  `cauchySecond_one_ne_polyCauchySecond_two_one`,
  `polylogFactorial`, `polyCauchyFirstSeries`,
  `polyCauchySecondSeries`, `subst_polylogFactorial_log`,
  `subst_polylogFactorial_neg_log`,
  `log_mul_polyCauchyFirstSeries_one`,
  `one_add_X_mul_log_mul_polyCauchySecondSeries_one`.
- Section 5 (lines 525–580, ``, ``):
  `polyCauchyFirstQPoly`, `polyCauchySecondQPoly`, `polyCauchyFirstPoly`,
  `polyCauchySecondPoly`, `polyCauchyFirstPoly_eq_sum`, `polyCauchySecondPoly_eq_sum`,
  `binomialSeries_mul_polyCauchyFirstSeries`,
  `binomialSeries_neg_mul_polyCauchySecondSeries`.
- Section 6 (lines 602–620): `shiftedPolyCauchyFirst`, `shiftedPolyCauchySecond`,
  `shiftedPolyCauchyFirst_one`, `shiftedPolyCauchySecond_one`,
  `integral_unitCube_prod_rpow`, `integral_unitCube_shiftedPolyCauchyFirst`,
  `integral_unitCube_shiftedPolyCauchySecond`,
  `neg_integral_unitCube_neg_sub_eq_shiftedPolyCauchySecond`,
  `integral_Icc_neg_sq_ne_shiftedPolyCauchySecond`,
  `integral_unitCube_shiftedPolyCauchyFirst_zero`,
  `integral_unitCube_shiftedPolyCauchySecond_zero`,
  `integral_unitCube_shiftedPolyCauchyFirst_zero_printed_ne`.

## Formalization Notes

In Section 6 (line 613 of `main.tex`), the integral display for
$\widehat{c}_{n,\alpha}^{(k)}$ writes $(-x_1 \cdots x_k)^\alpha$ inside the unit-cube integral over
$[0, 1]^k$ for real $\alpha > 0$. Over $\mathbb{R}$, negative bases do not admit real fractional
powers for general $\alpha > 0$, and even at integer $\alpha = 2$ with $k = 1, n = 1$ the literal
integrand $(-x)^2$ integrates to $1/3$ whereas $\widehat{c}_{1,2}^{(1)} = -1/3$
(`integral_Icc_neg_sq_ne_shiftedPolyCauchySecond`). Factoring the sign outside the real fractional
power yields the valid identity for all real $\alpha > 0$
(`integral_unitCube_shiftedPolyCauchySecond` and
`neg_integral_unitCube_neg_sub_eq_shiftedPolyCauchySecond`). In addition, the unshifted integrand
$(x_1 \cdots x_k)^\alpha \prod_{s=1}^{n - 1} (x_1 \cdots x_k - s)$ in Section 6 (lines 602–605)
requires $1 \le n$ (`integral_unitCube_shiftedPolyCauchyFirst`): at $n = 0$ with $k = 1, \alpha = 1$
it evaluates to $1/2 \neq 1 = c_{0,1}^{(1)}$
(`integral_unitCube_shiftedPolyCauchyFirst_zero_printed_ne`), whereas the $n = 0$ unit-cube
integrals use exponent $\alpha - 1$ (`integral_unitCube_shiftedPolyCauchyFirst_zero` and
`integral_unitCube_shiftedPolyCauchySecond_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2103_15291

open Finset
open scoped Polynomial

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ m ∈ Finset.range (n + 1), f m = ∑ m ∈ Finset.Icc 1 n, f m := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), hf0, zero_add]

private lemma stirlingFirst_zero_right_of_one_le {n : ℕ} (hn : 1 ≤ n) : n.stirlingFirst 0 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Nat.stirlingFirst_succ_zero d

/-! ### Poly-Cauchy numbers of the first and second kinds -/

section PolyCauchyNumbers

/-- The poly-Cauchy number of the first kind $c_n^{(k)} \in \mathbb{Q}$ of integer order
$k \in \mathbb{Z}$ and index $n \in \mathbb{N}$, defined by
$c_n^{(k)} = \sum_{m=0}^{n} \frac{(-1)^{n - m} \genfrac{[}{]}{0pt}{}{n}{m}}{(m + 1)^k}$. -/
def polyCauchyFirst (k : ℤ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ)) / ((m + 1 : ℚ) ^ k)

/-- The poly-Cauchy number of the second kind $\widehat{c}_n^{(k)} \in \mathbb{Q}$ of integer order
$k \in \mathbb{Z}$ and index $n \in \mathbb{N}$, defined by
$\widehat{c}_n^{(k)} = \sum_{m=0}^{n} \frac{(-1)^n \genfrac{[}{]}{0pt}{}{n}{m}}{(m + 1)^k}$. -/
def polyCauchySecond (k : ℤ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), ((-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ)) / ((m + 1 : ℚ) ^ k)

/-- The classical Cauchy number of the first kind $c_n = c_n^{(1)} \in \mathbb{Q}$. -/
def cauchyFirst (n : ℕ) : ℚ := polyCauchyFirst 1 n

/-- The classical Cauchy number of the second kind
$\widehat{c}_n = \widehat{c}_n^{(1)} \in \mathbb{Q}$. -/
def cauchySecond (n : ℕ) : ℚ := polyCauchySecond 1 n

/-- Definitional unfolding of `polyCauchyFirst`. -/
theorem polyCauchyFirst_def (k : ℤ) (n : ℕ) :
    polyCauchyFirst k n =
      ∑ m ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ)) / ((m + 1 : ℚ) ^ k) :=
  rfl

/-- Definitional unfolding of `polyCauchySecond`. -/
theorem polyCauchySecond_def (k : ℤ) (n : ℕ) :
    polyCauchySecond k n =
      ∑ m ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ)) / ((m + 1 : ℚ) ^ k) :=
  rfl

/-- Definitional unfolding of `cauchyFirst`. -/
theorem cauchyFirst_def (n : ℕ) : cauchyFirst n = polyCauchyFirst 1 n :=
  rfl

/-- Definitional unfolding of `cauchySecond`. -/
theorem cauchySecond_def (n : ℕ) : cauchySecond n = polyCauchySecond 1 n :=
  rfl

/-- Representation of `polyCauchyFirst k n` via signed Stirling numbers of the first kind:
$c_n^{(k)} = \sum_{m=0}^{n} \frac{s(n, m)}{(m + 1)^k}$. -/
theorem polyCauchyFirst_eq_sum_signedStirlingFirst (k : ℤ) (n : ℕ) :
    polyCauchyFirst k n =
      ∑ m ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n m : ℚ) / ((m + 1 : ℚ) ^ k) := by
  rw [polyCauchyFirst_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Nat.signedStirlingFirst_def]

/-- Representation of `polyCauchySecond k n` with $(-1)^n$ factored outside the Stirling sum:
$\widehat{c}_n^{(k)} = (-1)^n \sum_{m=0}^{n} \frac{\genfrac{[}{]}{0pt}{}{n}{m}}{(m + 1)^k}$. -/
theorem polyCauchySecond_eq_neg_one_pow_mul_sum (k : ℤ) (n : ℕ) :
    polyCauchySecond k n =
      (-1 : ℚ) ^ n * ∑ m ∈ Finset.range (n + 1), (n.stirlingFirst m : ℚ) / ((m + 1 : ℚ) ^ k) := by
  rw [polyCauchySecond_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_div_assoc]

/-- Signed-Stirling representation of `polyCauchySecond k n`:
$\widehat{c}_n^{(k)} = \sum_{m=0}^{n} s(n, m) \frac{(-1)^m}{(m + 1)^k}$. -/
theorem polyCauchySecond_eq_sum_signedStirlingFirst (k : ℤ) (n : ℕ) :
    polyCauchySecond k n =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : ℚ) * ((-1 : ℚ) ^ m / ((m + 1 : ℚ) ^ k)) := by
  rw [polyCauchySecond_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - m) * (-1 : ℚ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  simp only [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, hpow]
  ring

/-- Base value $c_0^{(k)} = 1$ for every $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem polyCauchyFirst_zero_right (k : ℤ) : polyCauchyFirst k 0 = 1 := by
  simp [polyCauchyFirst_def]

/-- Base value $\widehat{c}_0^{(k)} = 1$ for every $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem polyCauchySecond_zero_right (k : ℤ) : polyCauchySecond k 0 = 1 := by
  simp [polyCauchySecond_def]

/-- Base value $c_0 = 1$ for the classical Cauchy numbers of the first kind. -/
@[simp, grind =]
theorem cauchyFirst_zero : cauchyFirst 0 = 1 := by
  simp [cauchyFirst_def]

/-- Base value $\widehat{c}_0 = 1$ for the classical Cauchy numbers of the second kind. -/
@[simp, grind =]
theorem cauchySecond_zero : cauchySecond 0 = 1 := by
  simp [cauchySecond_def]

/-- Explicit unsigned-Stirling sum for $c_n^{(k)}$ when $n \ge 1$:
$c_n^{(k)} = \sum_{\ell=1}^{n} \frac{(-1)^{n - \ell}}{(\ell + 1)^k}
\genfrac{[}{]}{0pt}{}{n}{\ell}$. -/
theorem polyCauchyFirst_eq_sum_Icc (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    polyCauchyFirst k n =
      ∑ ℓ ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n - ℓ) / ((ℓ + 1 : ℚ) ^ k) * (n.stirlingFirst ℓ : ℚ) := by
  rw [polyCauchyFirst_def, sum_range_succ_eq_sum_Icc hn]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  · simp [stirlingFirst_zero_right_of_one_le hn]

/-- Explicit unsigned-Stirling sum for $\widehat{c}_n^{(k)}$ when $n \ge 1$:
$\widehat{c}_n^{(k)} = \sum_{\ell=1}^{n} \frac{(-1)^n}{(\ell + 1)^k}
\genfrac{[}{]}{0pt}{}{n}{\ell}$. -/
theorem polyCauchySecond_eq_sum_Icc (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    polyCauchySecond k n =
      ∑ ℓ ∈ Finset.Icc 1 n, (-1 : ℚ) ^ n / ((ℓ + 1 : ℚ) ^ k) * (n.stirlingFirst ℓ : ℚ) := by
  rw [polyCauchySecond_def, sum_range_succ_eq_sum_Icc hn]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  · simp [stirlingFirst_zero_right_of_one_le hn]

/-- Negative-order polynomial-power expansion of $c_n^{(-k)}$ for $k \in \mathbb{N}$:
$c_n^{(-k)} = \sum_{m=0}^{n} (-1)^{n - m} \genfrac{[}{]}{0pt}{}{n}{m} (m + 1)^k$. -/
theorem polyCauchyFirst_neg_natCast (k n : ℕ) :
    polyCauchyFirst (-(k : ℤ)) n =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ) * ((m + 1 : ℚ) ^ k) := by
  rw [polyCauchyFirst_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [zpow_neg, zpow_natCast, div_inv_eq_mul]

/-- Negative-order polynomial-power expansion of $\widehat{c}_n^{(-k)}$ for $k \in \mathbb{N}$:
$\widehat{c}_n^{(-k)} = \sum_{m=0}^{n} (-1)^n \genfrac{[}{]}{0pt}{}{n}{m} (m + 1)^k$. -/
theorem polyCauchySecond_neg_natCast (k n : ℕ) :
    polyCauchySecond (-(k : ℤ)) n =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ) * ((m + 1 : ℚ) ^ k) := by
  rw [polyCauchySecond_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [zpow_neg, zpow_natCast, div_inv_eq_mul]

/-- Closed form of the order-$0$ poly-Cauchy numbers of the first kind:
$c_n^{(0)} = 1$ for $n \le 1$ and $c_n^{(0)} = 0$ for $n \ge 2$, corresponding to
$\mathrm{Lif}_0(\log(1 + X)) = 1 + X$. -/
@[simp, grind =]
theorem polyCauchyFirst_zero_left (n : ℕ) :
    polyCauchyFirst 0 n = if n ≤ 1 then 1 else 0 := by
  have heval : polyCauchyFirst 0 n = (descPochhammer ℚ n).eval 1 := by
    rw [polyCauchyFirst_eq_sum_signedStirlingFirst, descPochhammer_eq_sum_C_signedStirlingFirst,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  have hdp : ∀ d : ℕ, (descPochhammer ℚ (d + 2)).eval 1 = 0 := by
    intro d
    induction d with
    | zero =>
      rw [descPochhammer_succ_eval, descPochhammer_one, Polynomial.eval_X]
      norm_num
    | succ d ih =>
      rw [descPochhammer_succ_eval, ih, zero_mul]
  rw [heval]
  match n with
  | 0 => simp
  | 1 => simp
  | d + 2 =>
    rw [ite_eq_right (by omega : ¬ d + 2 ≤ 1), hdp d]

/-- Closed form of the order-$0$ poly-Cauchy numbers of the second kind:
$\widehat{c}_n^{(0)} = (-1)^n n!$, corresponding to
$\mathrm{Lif}_0(-\log(1 + X)) = (1 + X)^{-1}$. -/
@[simp, grind =]
theorem polyCauchySecond_zero_left (n : ℕ) :
    polyCauchySecond 0 n = (-1 : ℚ) ^ n * (n.factorial : ℚ) := by
  rw [polyCauchySecond_eq_neg_one_pow_mul_sum]
  simp only [zpow_zero, div_one]
  have hsum : ∑ m ∈ Finset.range (n + 1), (n.stirlingFirst m : ℚ) = (n.factorial : ℚ) :=
    mod_cast Nat.sum_stirlingFirst n
  rw [hsum]

/-- Classical Stirling inversion for `polyCauchyFirst`:
$\sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{m} c_m^{(k)} = \frac{1}{(n + 1)^k}$. -/
theorem sum_stirlingSecond_mul_polyCauchyFirst (k : ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (n.stirlingSecond m : ℚ) * polyCauchyFirst k m =
      1 / ((n + 1 : ℚ) ^ k) := by
  have hinv := (Nat.stirling_inversion_iff (polyCauchyFirst k)
    (fun m ↦ 1 / ((m + 1 : ℚ) ^ k))).mpr fun m ↦ by
      rw [polyCauchyFirst_eq_sum_signedStirlingFirst]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, mul_one_div]
  simpa [Nat.cast_smul_eq_nsmul ℚ] using (hinv n).symm

/-- Classical Stirling inversion for `polyCauchySecond`:
$\sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{m} \widehat{c}_m^{(k)} = \frac{(-1)^n}{(n + 1)^k}$. -/
theorem sum_stirlingSecond_mul_polyCauchySecond (k : ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (n.stirlingSecond m : ℚ) * polyCauchySecond k m =
      (-1 : ℚ) ^ n / ((n + 1 : ℚ) ^ k) := by
  have hinv := (Nat.stirling_inversion_iff (polyCauchySecond k)
    (fun m ↦ (-1 : ℚ) ^ m / ((m + 1 : ℚ) ^ k))).mpr fun m ↦ by
      rw [polyCauchySecond_eq_sum_signedStirlingFirst]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]
  simpa [Nat.cast_smul_eq_nsmul ℚ] using (hinv n).symm

/-- Index-$1$ evaluation $c_1^{(k)} = \frac{1}{2^k}$. -/
theorem polyCauchyFirst_one_right (k : ℤ) : polyCauchyFirst k 1 = 1 / (2 : ℚ) ^ k := by
  rw [polyCauchyFirst_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.stirlingFirst]

/-- Index-$1$ evaluation $\widehat{c}_1^{(k)} = -\frac{1}{2^k}$. -/
theorem polyCauchySecond_one_right (k : ℤ) : polyCauchySecond k 1 = -1 / (2 : ℚ) ^ k := by
  rw [polyCauchySecond_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.stirlingFirst]

/-- Index-$2$ evaluation $c_2^{(k)} = -\frac{1}{2^k} + \frac{1}{3^k}$. -/
theorem polyCauchyFirst_two_right (k : ℤ) :
    polyCauchyFirst k 2 = -1 / (2 : ℚ) ^ k + 1 / (3 : ℚ) ^ k := by
  rw [polyCauchyFirst_def]
  simp only [Finset.sum_range_succ, Nat.stirlingFirst]
  norm_num

/-- Index-$2$ evaluation $\widehat{c}_2^{(k)} = \frac{1}{2^k} + \frac{1}{3^k}$. -/
theorem polyCauchySecond_two_right (k : ℤ) :
    polyCauchySecond k 2 = 1 / (2 : ℚ) ^ k + 1 / (3 : ℚ) ^ k := by
  rw [polyCauchySecond_def]
  simp only [Finset.sum_range_succ, Nat.stirlingFirst]
  norm_num

/-- Index-$3$ evaluation $c_3^{(k)} = \frac{2}{2^k} - \frac{3}{3^k} + \frac{1}{4^k}$. -/
theorem polyCauchyFirst_three_right (k : ℤ) :
    polyCauchyFirst k 3 = 2 / (2 : ℚ) ^ k - 3 / (3 : ℚ) ^ k + 1 / (4 : ℚ) ^ k := by
  rw [polyCauchyFirst_def]
  simp only [Finset.sum_range_succ, Nat.stirlingFirst]
  norm_num
  ring

/-- Index-$3$ evaluation
$\widehat{c}_3^{(k)} = -\frac{2}{2^k} - \frac{3}{3^k} - \frac{1}{4^k}$. -/
theorem polyCauchySecond_three_right (k : ℤ) :
    polyCauchySecond k 3 = -2 / (2 : ℚ) ^ k - 3 / (3 : ℚ) ^ k - 1 / (4 : ℚ) ^ k := by
  rw [polyCauchySecond_def]
  simp only [Finset.sum_range_succ, Nat.stirlingFirst]
  norm_num
  ring

/-- Classical Cauchy number $c_1 = \frac{1}{2}$. -/
@[simp, grind =]
theorem cauchyFirst_one : cauchyFirst 1 = 1 / 2 := by
  rw [cauchyFirst_def, polyCauchyFirst_one_right]
  norm_num

/-- Classical Cauchy number of the second kind $\widehat{c}_1 = -\frac{1}{2}$. -/
@[simp, grind =]
theorem cauchySecond_one : cauchySecond 1 = -1 / 2 := by
  rw [cauchySecond_def, polyCauchySecond_one_right]
  norm_num

/-- Classical Cauchy number $c_2 = -\frac{1}{6}$. -/
@[simp, grind =]
theorem cauchyFirst_two : cauchyFirst 2 = -1 / 6 := by
  rw [cauchyFirst_def, polyCauchyFirst_two_right]
  norm_num

/-- Classical Cauchy number of the second kind $\widehat{c}_2 = \frac{5}{6}$. -/
@[simp, grind =]
theorem cauchySecond_two : cauchySecond 2 = 5 / 6 := by
  rw [cauchySecond_def, polyCauchySecond_two_right]
  norm_num

/-- Classical Cauchy number $c_3 = \frac{1}{4}$. -/
@[simp, grind =]
theorem cauchyFirst_three : cauchyFirst 3 = 1 / 4 := by
  rw [cauchyFirst_def, polyCauchyFirst_three_right]
  norm_num

/-- Classical Cauchy number of the second kind $\widehat{c}_3 = -\frac{9}{4}$. -/
@[simp, grind =]
theorem cauchySecond_three : cauchySecond 3 = -9 / 4 := by
  rw [cauchySecond_def, polyCauchySecond_three_right]
  norm_num

/-- Witness at $k = 2$, $n = 1$ showing that $\widehat{c}_1 = -\frac{1}{2}$ whereas
$\widehat{c}_1^{(2)} = -\frac{1}{4}$, so the classical Cauchy generating equation holds
specifically at $k = 1$. -/
theorem cauchySecond_one_ne_polyCauchySecond_two_one :
    cauchySecond 1 = -1 / 2 ∧ polyCauchySecond 2 1 = -1 / 4 ∧
      cauchySecond 1 ≠ polyCauchySecond 2 1 := by
  have h1 : cauchySecond 1 = -1 / 2 := cauchySecond_one
  have h2 : polyCauchySecond 2 1 = -1 / 4 := by
    rw [polyCauchySecond_one_right]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end PolyCauchyNumbers

/-! ### Polylogarithm factorial and formal exponential generating power series -/

section PolyCauchySeries

open PowerSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal polylogarithm factorial (polyfactorial) power series
$\mathrm{Lif}_k(X) = \sum_{n=0}^{\infty} \frac{X^n}{n!(n + 1)^k} \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
def polylogFactorial (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n.factorial : ℚ) * ((n + 1 : ℚ) ^ k)))

/-- The formal exponential generating power series
$\sum_{n=0}^{\infty} c_n^{(k)} \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the poly-Cauchy
numbers of the first kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def polyCauchyFirstSeries (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (polyCauchyFirst k n / (n.factorial : ℚ))

/-- The formal exponential generating power series
$\sum_{n=0}^{\infty} \widehat{c}_n^{(k)} \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
poly-Cauchy numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def polyCauchySecondSeries (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (polyCauchySecond k n / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `polylogFactorial`. -/
theorem polylogFactorial_def (k : ℤ) :
    polylogFactorial R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n.factorial : ℚ) * ((n + 1 : ℚ) ^ k))) :=
  rfl

/-- Definitional unfolding of `polyCauchyFirstSeries`. -/
theorem polyCauchyFirstSeries_def (k : ℤ) :
    polyCauchyFirstSeries R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (polyCauchyFirst k n / (n.factorial : ℚ)) :=
  rfl

/-- Definitional unfolding of `polyCauchySecondSeries`. -/
theorem polyCauchySecondSeries_def (k : ℤ) :
    polyCauchySecondSeries R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (polyCauchySecond k n / (n.factorial : ℚ)) :=
  rfl

@[simp, grind =]
theorem coeff_polylogFactorial (k : ℤ) (n : ℕ) :
    coeff n (polylogFactorial R k) =
      algebraMap ℚ R (1 / ((n.factorial : ℚ) * ((n + 1 : ℚ) ^ k))) :=
  coeff_mk _ _

@[simp, grind =]
theorem coeff_polyCauchyFirstSeries (k : ℤ) (n : ℕ) :
    coeff n (polyCauchyFirstSeries R k) =
      algebraMap ℚ R (polyCauchyFirst k n / (n.factorial : ℚ)) :=
  coeff_mk _ _

@[simp, grind =]
theorem coeff_polyCauchySecondSeries (k : ℤ) (n : ℕ) :
    coeff n (polyCauchySecondSeries R k) =
      algebraMap ℚ R (polyCauchySecond k n / (n.factorial : ℚ)) :=
  coeff_mk _ _

@[simp, grind =]
theorem constantCoeff_polylogFactorial (k : ℤ) : constantCoeff (polylogFactorial R k) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

@[simp, grind =]
theorem constantCoeff_polyCauchyFirstSeries (k : ℤ) :
    constantCoeff (polyCauchyFirstSeries R k) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

@[simp, grind =]
theorem constantCoeff_polyCauchySecondSeries (k : ℤ) :
    constantCoeff (polyCauchySecondSeries R k) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

@[simp, grind =]
theorem map_polylogFactorial {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    map f (polylogFactorial R k) = polylogFactorial S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

@[simp, grind =]
theorem map_polyCauchyFirstSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    map f (polyCauchyFirstSeries R k) = polyCauchyFirstSeries S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

@[simp, grind =]
theorem map_polyCauchySecondSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    map f (polyCauchySecondSeries R k) = polyCauchySecondSeries S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- At $k = 0$, the polylogarithm factorial series reduces to $\exp(X)$. -/
@[simp, grind =]
theorem polylogFactorial_zero : polylogFactorial R 0 = exp R := by
  ext n
  simp

/-- Multiplication by $X$ turns $\mathrm{Lif}_1(X)$ into $e^X - 1$:
$X\, \mathrm{Lif}_1(X) = \exp(X) - 1$. -/
theorem X_mul_polylogFactorial_one : X * polylogFactorial R 1 = exp R - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_succ_X_mul, coeff_polylogFactorial, zpow_one, map_sub, coeff_exp,
      coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
      Nat.factorial_succ]
    congr 1
    push_cast
    ring

private lemma hasSubst_neg_log : HasSubst (-log R) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private lemma coeff_subst_C_mul_log (F : R⟦X⟧) (c : R) (n : ℕ) :
    coeff n (F.subst (C c * log R)) =
      ∑ m ∈ Finset.range (n + 1),
        coeff m F *
          (c ^ m * (m.factorial : R) *
            algebraMap ℚ R ((Nat.signedStirlingFirst n m : ℚ) / (n.factorial : ℚ))) := by
  have hsub : HasSubst (C c * log R) := HasSubst.log.mul_right
  rw [coeff_subst' hsub]
  have hpow : ∀ m : ℕ,
      coeff n ((C c * log R) ^ m) =
        c ^ m * (m.factorial : R) *
          algebraMap ℚ R ((Nat.signedStirlingFirst n m : ℚ) / (n.factorial : ℚ)) := by
    intro m
    rw [mul_pow, ← map_pow, log_pow_eq_factorial_smul_stirlingFirstPow, smul_eq_C_mul, ← mul_assoc,
      ← map_mul, coeff_C_mul, coeff_stirlingFirstPow]
  have hsupp : Function.support (fun m ↦ coeff m F • coeff n ((C c * log R) ^ m)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    exact hm (by simp [hpow, Nat.signedStirlingFirst_eq_zero_of_lt hlt])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, hpow]

/-- Formal generating-series composition
$\mathrm{Lif}_k(\log(1 + X)) = \sum_{n=0}^{\infty} c_n^{(k)} \frac{X^n}{n!}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem subst_polylogFactorial_log (k : ℤ) :
    (polylogFactorial R k).subst (log R) = polyCauchyFirstSeries R k := by
  ext n
  have hlog : log R = C (1 : R) * log R := by simp
  rw [hlog, coeff_subst_C_mul_log, coeff_polyCauchyFirstSeries,
    polyCauchyFirst_eq_sum_signedStirlingFirst, sum_div, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, one_mul, coeff_polylogFactorial, ← map_natCast (algebraMap ℚ R) m.factorial,
    ← map_mul, ← map_mul]
  congr 1
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm]

/-- Formal generating-series composition
$\mathrm{Lif}_k(-\log(1 + X)) = \sum_{n=0}^{\infty} \widehat{c}_n^{(k)} \frac{X^n}{n!}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_polylogFactorial_neg_log (k : ℤ) :
    (polylogFactorial R k).subst (-log R) = polyCauchySecondSeries R k := by
  ext n
  have hlog : (-log R : R⟦X⟧) = C (-1 : R) * log R := by simp
  rw [hlog, coeff_subst_C_mul_log, coeff_polyCauchySecondSeries,
    polyCauchySecond_eq_sum_signedStirlingFirst, sum_div, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm1 : (-1 : R) ^ m = algebraMap ℚ R ((-1 : ℚ) ^ m) := by simp
  rw [hm1, coeff_polylogFactorial, ← map_natCast (algebraMap ℚ R) m.factorial, ← map_mul,
    ← map_mul, ← map_mul]
  congr 1
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm]

/-- Compositional inversion recovering $\mathrm{Lif}_k(X)$ from `polyCauchyFirstSeries R k` upon
substituting $X \mapsto e^X - 1$. -/
theorem subst_polyCauchyFirstSeries_exp_sub_one (k : ℤ) :
    (polyCauchyFirstSeries R k).subst (exp R - 1) = polylogFactorial R k := by
  rw [← subst_polylogFactorial_log, subst_comp_subst_apply HasSubst.log HasSubst.exp_sub_one,
    subst_log_exp_sub_one R, X_subst]

/-- Classical formal generating identity
$\log(1 + X) \sum_{n=0}^{\infty} c_n \frac{X^n}{n!} = X$ over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem log_mul_polyCauchyFirstSeries_one :
    log R * polyCauchyFirstSeries R 1 = X := by
  have h := congrArg (fun f : R⟦X⟧ ↦ f.subst (log R)) (X_mul_polylogFactorial_one (R := R))
  rw [subst_mul HasSubst.log, subst_X HasSubst.log, subst_polylogFactorial_log,
    subst_sub HasSubst.log, subst_exp_log R, ← coe_substAlgHom HasSubst.log (R := R), map_one,
    add_sub_cancel_left] at h
  exact h

/-- Classical formal generating identity
$(1 + X) \log(1 + X) \sum_{n=0}^{\infty} \widehat{c}_n \frac{X^n}{n!} = X$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem one_add_X_mul_log_mul_polyCauchySecondSeries_one :
    (1 + X) * log R * polyCauchySecondSeries R 1 = X := by
  have hexp_inv : (1 + X : R⟦X⟧) * (exp R).subst (-log R) = 1 := by
    have hmul := congrArg (fun f : R⟦X⟧ ↦ f.subst (log R))
      (exp_mul_exp_eq_exp_add (A := R) 1 (-1))
    rw [add_neg_cancel, rescale_zero, RingHom.coe_comp, Function.comp_apply, constantCoeff_exp,
      map_one, subst_mul HasSubst.log, rescale_one, RingHom.id_apply, subst_exp_log R,
      rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' (-1 : R)) HasSubst.log,
      subst_smul HasSubst.log, subst_X HasSubst.log, neg_one_smul,
      ← coe_substAlgHom HasSubst.log (R := R), map_one] at hmul
    exact hmul
  have h := congrArg (fun f : R⟦X⟧ ↦ f.subst (-log R)) (X_mul_polylogFactorial_one (R := R))
  rw [subst_mul hasSubst_neg_log, subst_X hasSubst_neg_log, subst_polylogFactorial_neg_log,
    subst_sub hasSubst_neg_log, ← coe_substAlgHom hasSubst_neg_log (R := R), map_one,
    coe_substAlgHom hasSubst_neg_log] at h
  calc
    (1 + X) * log R * polyCauchySecondSeries R 1
        = -((1 + X) * ((-log R) * polyCauchySecondSeries R 1)) := by ring
    _ = -((1 + X) * ((exp R).subst (-log R) - 1)) := by rw [h]
    _ = -((1 + X) * (exp R).subst (-log R) - (1 + X)) := by rw [mul_sub, mul_one]
    _ = X := by
        rw [hexp_inv]
        ring

end PolyCauchySeries

/-! ### Poly-Cauchy polynomials of both kinds and their exponential generating series -/

section PolyCauchyPolynomials

/-- The poly-Cauchy polynomial of the first kind $c_n^{(k)}(X) \in \mathbb{Q}[X]$ of order
$k \in \mathbb{Z}$ and degree index $n \in \mathbb{N}$, defined by
$c_n^{(k)}(X) = \sum_{m=0}^{n} (-1)^{n - m} \genfrac{[}{]}{0pt}{}{n}{m}
\sum_{i=0}^{m} \frac{\binom{m}{i}}{(i + 1)^k} X^{m - i}$. -/
noncomputable def polyCauchyFirstQPoly (k : ℤ) (n : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ)) *
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * Polynomial.X ^ (m - i)

/-- The poly-Cauchy polynomial of the second kind $\widehat{c}_n^{(k)}(X) \in \mathbb{Q}[X]$ of
order $k \in \mathbb{Z}$ and degree index $n \in \mathbb{N}$, defined by
$\widehat{c}_n^{(k)}(X) = \sum_{m=0}^{n} (-1)^n \genfrac{[}{]}{0pt}{}{n}{m}
\sum_{i=0}^{m} \frac{\binom{m}{i}}{(i + 1)^k} X^{m - i}$. -/
noncomputable def polyCauchySecondQPoly (k : ℤ) (n : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ)) *
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * Polynomial.X ^ (m - i)

/-- Real evaluation $c_n^{(k)}(q) \in \mathbb{R}$ of the poly-Cauchy polynomial of the first kind
at $q \in \mathbb{R}$. -/
noncomputable def polyCauchyFirstPoly (k : ℤ) (n : ℕ) (q : ℝ) : ℝ :=
  Polynomial.aeval q (polyCauchyFirstQPoly k n)

/-- Real evaluation $\widehat{c}_n^{(k)}(q) \in \mathbb{R}$ of the poly-Cauchy polynomial of the
second kind at $q \in \mathbb{R}$. -/
noncomputable def polyCauchySecondPoly (k : ℤ) (n : ℕ) (q : ℝ) : ℝ :=
  Polynomial.aeval q (polyCauchySecondQPoly k n)

/-- Definitional unfolding of `polyCauchyFirstQPoly`. -/
theorem polyCauchyFirstQPoly_def (k : ℤ) (n : ℕ) :
    polyCauchyFirstQPoly k n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ)) *
          ∑ i ∈ Finset.range (m + 1),
            Polynomial.C ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * Polynomial.X ^ (m - i) :=
  rfl

/-- Definitional unfolding of `polyCauchySecondQPoly`. -/
theorem polyCauchySecondQPoly_def (k : ℤ) (n : ℕ) :
    polyCauchySecondQPoly k n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ)) *
          ∑ i ∈ Finset.range (m + 1),
            Polynomial.C ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * Polynomial.X ^ (m - i) :=
  rfl

/-- Definitional unfolding of `polyCauchyFirstPoly`. -/
theorem polyCauchyFirstPoly_def (k : ℤ) (n : ℕ) (q : ℝ) :
    polyCauchyFirstPoly k n q = Polynomial.aeval q (polyCauchyFirstQPoly k n) :=
  rfl

/-- Definitional unfolding of `polyCauchySecondPoly`. -/
theorem polyCauchySecondPoly_def (k : ℤ) (n : ℕ) (q : ℝ) :
    polyCauchySecondPoly k n q = Polynomial.aeval q (polyCauchySecondQPoly k n) :=
  rfl

/-- Base polynomial $c_0^{(k)}(X) = 1$ in $\mathbb{Q}[X]$. -/
@[simp, grind =]
theorem polyCauchyFirstQPoly_zero_right (k : ℤ) :
    polyCauchyFirstQPoly k 0 = 1 := by
  simp [polyCauchyFirstQPoly_def]

/-- Base polynomial $\widehat{c}_0^{(k)}(X) = 1$ in $\mathbb{Q}[X]$. -/
@[simp, grind =]
theorem polyCauchySecondQPoly_zero_right (k : ℤ) :
    polyCauchySecondQPoly k 0 = 1 := by
  simp [polyCauchySecondQPoly_def]

/-- Evaluation of `polyCauchyFirstQPoly k n` in any commutative $\mathbb{Q}$-algebra $R$. -/
@[simp, grind =]
theorem aeval_polyCauchyFirstQPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (n : ℕ) (z : R) :
    Polynomial.aeval z (polyCauchyFirstQPoly k n) =
      ∑ m ∈ Finset.range (n + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ)) *
          ∑ i ∈ Finset.range (m + 1),
            algebraMap ℚ R ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * z ^ (m - i) := by
  simp [polyCauchyFirstQPoly_def]

/-- Evaluation of `polyCauchySecondQPoly k n` in any commutative $\mathbb{Q}$-algebra $R$. -/
@[simp, grind =]
theorem aeval_polyCauchySecondQPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (n : ℕ) (z : R) :
    Polynomial.aeval z (polyCauchySecondQPoly k n) =
      ∑ m ∈ Finset.range (n + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ)) *
          ∑ i ∈ Finset.range (m + 1),
            algebraMap ℚ R ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * z ^ (m - i) := by
  simp [polyCauchySecondQPoly_def]

/-- Rational evaluation of `polyCauchyFirstQPoly k n` at $z \in \mathbb{Q}$. -/
theorem eval_polyCauchyFirstQPoly (k : ℤ) (n : ℕ) (z : ℚ) :
    (polyCauchyFirstQPoly k n).eval z =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ) *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) / ((i + 1 : ℚ) ^ k) * z ^ (m - i) := by
  change Polynomial.aeval z (polyCauchyFirstQPoly k n) = _
  simp

/-- Rational evaluation of `polyCauchySecondQPoly k n` at $z \in \mathbb{Q}$. -/
theorem eval_polyCauchySecondQPoly (k : ℤ) (n : ℕ) (z : ℚ) :
    (polyCauchySecondQPoly k n).eval z =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ) *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) / ((i + 1 : ℚ) ^ k) * z ^ (m - i) := by
  change Polynomial.aeval z (polyCauchySecondQPoly k n) = _
  simp

/-- Explicit real Stirling-binomial expansion of `polyCauchyFirstPoly k n q`:
$c_n^{(k)}(q) = \sum_{m=0}^{n} \genfrac{[}{]}{0pt}{}{n}{m} (-1)^{n - m}
\sum_{i=0}^{m} \binom{m}{i} \frac{q^{m - i}}{(i + 1)^k}$. -/
theorem polyCauchyFirstPoly_eq_sum (k : ℤ) (n : ℕ) (q : ℝ) :
    polyCauchyFirstPoly k n q =
      ∑ m ∈ Finset.range (n + 1),
        (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ (n - m) *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * q ^ (m - i) / ((i + 1 : ℝ) ^ k) := by
  rw [polyCauchyFirstPoly_def, aeval_polyCauchyFirstQPoly]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  · simp only [eq_ratCast]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eq_ratCast]
    push_cast
    ring

/-- Explicit real Stirling-binomial expansion of `polyCauchySecondPoly k n q`:
$\widehat{c}_n^{(k)}(q) = \sum_{m=0}^{n} \genfrac{[}{]}{0pt}{}{n}{m} (-1)^n
\sum_{i=0}^{m} \binom{m}{i} \frac{q^{m - i}}{(i + 1)^k}$. -/
theorem polyCauchySecondPoly_eq_sum (k : ℤ) (n : ℕ) (q : ℝ) :
    polyCauchySecondPoly k n q =
      ∑ m ∈ Finset.range (n + 1),
        (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ n *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * q ^ (m - i) / ((i + 1 : ℝ) ^ k) := by
  rw [polyCauchySecondPoly_def, aeval_polyCauchySecondQPoly]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  · simp only [eq_ratCast]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eq_ratCast]
    push_cast
    ring

/-- Positive-index `Finset.Icc 1 n` form of `polyCauchyFirstPoly k n q` for $n \ge 1$. -/
theorem polyCauchyFirstPoly_eq_sum_Icc (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    polyCauchyFirstPoly k n q =
      ∑ m ∈ Finset.Icc 1 n,
        (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ (n - m) *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * q ^ (m - i) / ((i + 1 : ℝ) ^ k) := by
  rw [polyCauchyFirstPoly_eq_sum, sum_range_succ_eq_sum_Icc hn]
  simp [stirlingFirst_zero_right_of_one_le hn]

/-- Positive-index `Finset.Icc 1 n` form of `polyCauchySecondPoly k n q` for $n \ge 1$. -/
theorem polyCauchySecondPoly_eq_sum_Icc (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    polyCauchySecondPoly k n q =
      ∑ m ∈ Finset.Icc 1 n,
        (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ n *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * q ^ (m - i) / ((i + 1 : ℝ) ^ k) := by
  rw [polyCauchySecondPoly_eq_sum, sum_range_succ_eq_sum_Icc hn]
  simp [stirlingFirst_zero_right_of_one_le hn]

private lemma sum_choose_div_mul_zero_pow (k : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) / ((i + 1 : ℚ) ^ k) * (0 : ℚ) ^ (m - i)) =
      1 / ((m + 1 : ℚ) ^ k) := by
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have hlt : i < m := Finset.mem_range.mp hi
    rw [zero_pow (by omega : m - i ≠ 0), mul_zero]

/-- Evaluating $c_n^{(k)}(X)$ at $X = 0$ recovers $c_n^{(k)}$. -/
@[simp, grind =]
theorem eval_polyCauchyFirstQPoly_zero (k : ℤ) (n : ℕ) :
    (polyCauchyFirstQPoly k n).eval 0 = polyCauchyFirst k n := by
  rw [eval_polyCauchyFirstQPoly, polyCauchyFirst_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_choose_div_mul_zero_pow, mul_one_div]

/-- Evaluating $\widehat{c}_n^{(k)}(X)$ at $X = 0$ recovers $\widehat{c}_n^{(k)}$. -/
@[simp, grind =]
theorem eval_polyCauchySecondQPoly_zero (k : ℤ) (n : ℕ) :
    (polyCauchySecondQPoly k n).eval 0 = polyCauchySecond k n := by
  rw [eval_polyCauchySecondQPoly, polyCauchySecond_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_choose_div_mul_zero_pow, mul_one_div]

/-- At $q = 0$, `polyCauchyFirstPoly k n 0` equals $(c_n^{(k)} : \mathbb{R})$. -/
@[simp, grind =]
theorem polyCauchyFirstPoly_zero (k : ℤ) (n : ℕ) :
    polyCauchyFirstPoly k n 0 = (polyCauchyFirst k n : ℝ) := by
  rw [polyCauchyFirstPoly_def, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    eval_polyCauchyFirstQPoly_zero, eq_ratCast]

/-- At $q = 0$, `polyCauchySecondPoly k n 0` equals $(\widehat{c}_n^{(k)} : \mathbb{R})$. -/
@[simp, grind =]
theorem polyCauchySecondPoly_zero (k : ℤ) (n : ℕ) :
    polyCauchySecondPoly k n 0 = (polyCauchySecond k n : ℝ) := by
  rw [polyCauchySecondPoly_def, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    eval_polyCauchySecondQPoly_zero, eq_ratCast]

end PolyCauchyPolynomials

section PolyCauchyPolynomialSeries

open PowerSeries

private lemma coeff_rescale_exp_mul_polylogFactorial {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (z : R) (m : ℕ) :
    coeff m (rescale z (exp R) * polylogFactorial R k) * (m.factorial : R) =
      ∑ i ∈ Finset.range (m + 1),
        algebraMap ℚ R ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * z ^ (m - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun j ↦
      coeff j (rescale z (exp R)) * coeff (m - j) (polylogFactorial R k)) (m + 1),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 1 - 1 - i = m - i by omega, Nat.sub_sub_self him, coeff_rescale, coeff_exp,
    coeff_polylogFactorial]
  have hscalar :
      algebraMap ℚ R (1 / ((m - i).factorial : ℚ)) *
          algebraMap ℚ R (1 / ((i.factorial : ℚ) * ((i + 1 : ℚ) ^ k))) * (m.factorial : R) =
        algebraMap ℚ R ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) := by
    rw [← map_natCast (algebraMap ℚ R) m.factorial, ← map_mul, ← map_mul]
    congr 1
    have hch : (m.choose i : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ) =
        (m.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial him
    have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmi0 : ((m - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
    rw [← hch]
    field_simp [hi0, hmi0]
  calc
    z ^ (m - i) * algebraMap ℚ R (1 / ((m - i).factorial : ℚ)) *
        algebraMap ℚ R (1 / ((i.factorial : ℚ) * ((i + 1 : ℚ) ^ k))) * (m.factorial : R)
        = (algebraMap ℚ R (1 / ((m - i).factorial : ℚ)) *
            algebraMap ℚ R (1 / ((i.factorial : ℚ) * ((i + 1 : ℚ) ^ k))) * (m.factorial : R)) *
            z ^ (m - i) := by ring
    _ = algebraMap ℚ R ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * z ^ (m - i) := by rw [hscalar]

/-- Formal exponential generating series for `polyCauchyFirstQPoly` over any commutative
$\mathbb{Q}$-algebra $R$ (expressed via $\exp(z \log(1 + X))$ without requiring a `BinomialRing`
structure):
$\exp(z \log(1 + X))\, \mathrm{Lif}_k(\log(1 + X)) =
\sum_{n=0}^{\infty} c_n^{(k)}(z) \frac{X^n}{n!}$. -/
theorem subst_exp_C_mul_log_mul_polyCauchyFirstSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (z : R) :
    (exp R).subst (C z * log R) * polyCauchyFirstSeries R k =
      PowerSeries.mk fun n ↦
        Polynomial.aeval z (polyCauchyFirstQPoly k n) *
          algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  have hresc : (exp R).subst (C z * log R) = (rescale z (exp R)).subst (log R) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' z) HasSubst.log,
      subst_smul HasSubst.log, subst_X HasSubst.log, smul_eq_C_mul]
  rw [hresc, ← subst_polylogFactorial_log, ← subst_mul HasSubst.log]
  ext n
  have hlog : log R = C (1 : R) * log R := by simp
  rw [hlog, coeff_subst_C_mul_log, coeff_mk, aeval_polyCauchyFirstQPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, one_mul, ← mul_assoc, coeff_rescale_exp_mul_polylogFactorial]
  have hcoef :
      algebraMap ℚ R ((Nat.signedStirlingFirst n m : ℚ) / (n.factorial : ℚ)) =
        algebraMap ℚ R ((-1 : ℚ) ^ (n - m) * (n.stirlingFirst m : ℚ)) *
          algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    rw [← map_mul]
    congr 1
    simp only [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    ring
  rw [hcoef]
  ring

/-- Formal exponential generating series for `polyCauchySecondQPoly` over any commutative
$\mathbb{Q}$-algebra $R$ (expressed via $\exp(-z \log(1 + X))$ without requiring a `BinomialRing`
structure):
$\exp(-z \log(1 + X))\, \mathrm{Lif}_k(-\log(1 + X)) =
\sum_{n=0}^{\infty} \widehat{c}_n^{(k)}(z) \frac{X^n}{n!}$. -/
theorem subst_exp_neg_C_mul_log_mul_polyCauchySecondSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (z : R) :
    (exp R).subst (C (-z) * log R) * polyCauchySecondSeries R k =
      PowerSeries.mk fun n ↦
        Polynomial.aeval z (polyCauchySecondQPoly k n) *
          algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  have hresc : (exp R).subst (C (-z) * log R) = (rescale z (exp R)).subst (-log R) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' z) hasSubst_neg_log,
      subst_smul hasSubst_neg_log, subst_X hasSubst_neg_log, smul_eq_C_mul, map_neg]
    ring_nf
  rw [hresc, ← subst_polylogFactorial_neg_log, ← subst_mul hasSubst_neg_log]
  ext n
  have hlog : (-log R : R⟦X⟧) = C (-1 : R) * log R := by simp
  rw [hlog, coeff_subst_C_mul_log, coeff_mk, aeval_polyCauchySecondQPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmid :
      coeff m (rescale z (exp R) * polylogFactorial R k) *
          ((-1 : R) ^ m * (m.factorial : R) *
            algebraMap ℚ R ((Nat.signedStirlingFirst n m : ℚ) / (n.factorial : ℚ))) =
        (coeff m (rescale z (exp R) * polylogFactorial R k) * (m.factorial : R)) *
          ((-1 : R) ^ m *
            algebraMap ℚ R ((Nat.signedStirlingFirst n m : ℚ) / (n.factorial : ℚ))) := by
    ring
  rw [hmid, coeff_rescale_exp_mul_polylogFactorial]
  have hcoef :
      (-1 : R) ^ m * algebraMap ℚ R ((Nat.signedStirlingFirst n m : ℚ) / (n.factorial : ℚ)) =
        algebraMap ℚ R ((-1 : ℚ) ^ n * (n.stirlingFirst m : ℚ)) *
          algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    have hm1 : (-1 : R) ^ m = algebraMap ℚ R ((-1 : ℚ) ^ m) := by simp
    have hpow : (-1 : ℚ) ^ n = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hm1, ← map_mul, ← map_mul]
    congr 1
    simp only [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, hpow]
    ring
  rw [hcoef]
  ring

/-- Formal exponential generating series for `polyCauchyFirstQPoly` using
`PowerSeries.binomialSeries`:
$(1 + X)^z \sum_{n=0}^{\infty} c_n^{(k)} \frac{X^n}{n!} =
\sum_{n=0}^{\infty} c_n^{(k)}(z) \frac{X^n}{n!}$. -/
theorem binomialSeries_mul_polyCauchyFirstSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (k : ℤ) (z : R) :
    binomialSeries R z * polyCauchyFirstSeries R k =
      PowerSeries.mk fun n ↦
        Polynomial.aeval z (polyCauchyFirstQPoly k n) *
          algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rw [← subst_exp_C_mul_log z, subst_exp_C_mul_log_mul_polyCauchyFirstSeries]

/-- Formal exponential generating series for `polyCauchySecondQPoly` using
`PowerSeries.binomialSeries`:
$(1 + X)^{-z} \sum_{n=0}^{\infty} \widehat{c}_n^{(k)} \frac{X^n}{n!} =
\sum_{n=0}^{\infty} \widehat{c}_n^{(k)}(z) \frac{X^n}{n!}$. -/
theorem binomialSeries_neg_mul_polyCauchySecondSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (k : ℤ) (z : R) :
    binomialSeries R (-z) * polyCauchySecondSeries R k =
      PowerSeries.mk fun n ↦
        Polynomial.aeval z (polyCauchySecondQPoly k n) *
          algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rw [← subst_exp_C_mul_log (-z), subst_exp_neg_C_mul_log_mul_polyCauchySecondSeries]

end PolyCauchyPolynomialSeries

/-! ### Shifted poly-Cauchy numbers and unit-cube Lebesgue integral representations -/

section ShiftedPolyCauchy

open MeasureTheory

/-- The shifted poly-Cauchy number of the first kind $c_{n,\alpha}^{(k)} \in \mathbb{R}$, defined
by $c_{n,\alpha}^{(k)} =
\sum_{m=0}^{n} \genfrac{[}{]}{0pt}{}{n}{m} \frac{(-1)^{n - m}}{(m + \alpha)^k}$. -/
noncomputable def shiftedPolyCauchyFirst (k : ℤ) (n : ℕ) (α : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ (n - m) / ((m : ℝ) + α) ^ k

/-- The shifted poly-Cauchy number of the second kind $\widehat{c}_{n,\alpha}^{(k)} \in \mathbb{R}$,
defined by
$\widehat{c}_{n,\alpha}^{(k)} =
(-1)^n \sum_{m=0}^{n} \frac{\genfrac{[}{]}{0pt}{}{n}{m}}{(m + \alpha)^k}$. -/
noncomputable def shiftedPolyCauchySecond (k : ℤ) (n : ℕ) (α : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), (n.stirlingFirst m : ℝ) / ((m : ℝ) + α) ^ k

/-- Definitional unfolding of `shiftedPolyCauchyFirst`. -/
theorem shiftedPolyCauchyFirst_def (k : ℤ) (n : ℕ) (α : ℝ) :
    shiftedPolyCauchyFirst k n α =
      ∑ m ∈ Finset.range (n + 1),
        (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ (n - m) / ((m : ℝ) + α) ^ k :=
  rfl

/-- Definitional unfolding of `shiftedPolyCauchySecond`. -/
theorem shiftedPolyCauchySecond_def (k : ℤ) (n : ℕ) (α : ℝ) :
    shiftedPolyCauchySecond k n α =
      (-1 : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), (n.stirlingFirst m : ℝ) / ((m : ℝ) + α) ^ k :=
  rfl

/-- Base value $c_{0,\alpha}^{(k)} = \frac{1}{\alpha^k}$. -/
@[simp, grind =]
theorem shiftedPolyCauchyFirst_zero_right (k : ℤ) (α : ℝ) :
    shiftedPolyCauchyFirst k 0 α = 1 / α ^ k := by
  simp [shiftedPolyCauchyFirst_def]

/-- Base value $\widehat{c}_{0,\alpha}^{(k)} = \frac{1}{\alpha^k}$. -/
@[simp, grind =]
theorem shiftedPolyCauchySecond_zero_right (k : ℤ) (α : ℝ) :
    shiftedPolyCauchySecond k 0 α = 1 / α ^ k := by
  simp [shiftedPolyCauchySecond_def]

/-- At shift $\alpha = 1$, $c_{n,1}^{(k)}$ recovers $(c_n^{(k)} : \mathbb{R})$. -/
@[simp, grind =]
theorem shiftedPolyCauchyFirst_one (k : ℤ) (n : ℕ) :
    shiftedPolyCauchyFirst k n 1 = (polyCauchyFirst k n : ℝ) := by
  rw [shiftedPolyCauchyFirst_def, polyCauchyFirst_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- At shift $\alpha = 1$, $\widehat{c}_{n,1}^{(k)}$ recovers
$(\widehat{c}_n^{(k)} : \mathbb{R})$. -/
@[simp, grind =]
theorem shiftedPolyCauchySecond_one (k : ℤ) (n : ℕ) :
    shiftedPolyCauchySecond k n 1 = (polyCauchySecond k n : ℝ) := by
  rw [shiftedPolyCauchySecond_def, polyCauchySecond_eq_neg_one_pow_mul_sum]
  push_cast
  rfl

/-- Positive-index `Finset.Icc 1 n` representation of `shiftedPolyCauchyFirst k n α` for
$n \ge 1$. -/
theorem shiftedPolyCauchyFirst_eq_sum_Icc (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    shiftedPolyCauchyFirst k n α =
      ∑ m ∈ Finset.Icc 1 n, (n.stirlingFirst m : ℝ) * (-1 : ℝ) ^ (n - m) / ((m : ℝ) + α) ^ k := by
  rw [shiftedPolyCauchyFirst_def, sum_range_succ_eq_sum_Icc hn]
  simp [stirlingFirst_zero_right_of_one_le hn]

/-- Positive-index `Finset.Icc 1 n` representation of `shiftedPolyCauchySecond k n α` for
$n \ge 1$. -/
theorem shiftedPolyCauchySecond_eq_sum_Icc (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    shiftedPolyCauchySecond k n α =
      (-1 : ℝ) ^ n * ∑ m ∈ Finset.Icc 1 n, (n.stirlingFirst m : ℝ) / ((m : ℝ) + α) ^ k := by
  rw [shiftedPolyCauchySecond_def, sum_range_succ_eq_sum_Icc hn]
  simp [stirlingFirst_zero_right_of_one_le hn]

private lemma integrableOn_unitCube_prod_rpow (k : ℕ) {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun x : Fin k → ℝ ↦ (∏ j : Fin k, x j) ^ β)
      (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
  have h1d : IntegrableOn (fun t : ℝ ↦ t ^ β) (Set.Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hβ).1
  have hprod : IntegrableOn (fun x : Fin k → ℝ ↦ ∏ j : Fin k, x j ^ β)
      (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ ↦ h1d
  refine hprod.congr_fun (fun x hx ↦ ?_)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  exact Real.finsetProd_rpow Finset.univ x (fun j _ ↦ (hx j trivial).1) β

/-- Unit-cube $k$-fold Lebesgue integral of a real power of the coordinate product: for every
$k \in \mathbb{N}$ and real $\beta > -1$,
$\int_{[0, 1]^k} (x_1 \cdots x_k)^\beta\, \mathrm{d}x = \left(\frac{1}{\beta + 1}\right)^k$. -/
theorem integral_unitCube_prod_rpow {k : ℕ} {β : ℝ} (hβ : -1 < β) :
    (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), (∏ j : Fin k, x j) ^ β) =
      (1 / (β + 1)) ^ k := by
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcongr :
      (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), (∏ j : Fin k, x j) ^ β) =
        ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), ∏ j : Fin k, x j ^ β := by
    refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
    exact (Real.finsetProd_rpow Finset.univ x (fun j _ ↦ (hx j trivial).1) β).symm
  have h1d : (∫ t in Set.Icc (0 : ℝ) 1, t ^ β) = 1 / (β + 1) := by
    have hpos : 0 < β + 1 := by linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hβ), Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
  rw [hcongr, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact (MeasureTheory.integral_fintype_prod_eq_pow (fun t : ℝ ↦ t ^ β)).trans
    (by rw [Fintype.card_fin, h1d])

private lemma prod_Icc_sub_eq_sum_signedStirlingFirst (d : ℕ) (t : ℝ) :
    ∏ s ∈ Finset.Icc 1 d, (t - (s : ℝ)) =
      ∑ j ∈ Finset.range (d + 1), (Nat.signedStirlingFirst (d + 1) (j + 1) : ℝ) * t ^ j := by
  have hpoly :
      Polynomial.X * ∏ s ∈ Finset.Icc 1 d, (Polynomial.X - (s : ℝ[X])) =
        descPochhammer ℝ (d + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      calc
        Polynomial.X * ∏ s ∈ Finset.Icc 1 (d + 1), (Polynomial.X - (s : ℝ[X]))
            = (Polynomial.X * ∏ s ∈ Finset.Icc 1 d, (Polynomial.X - (s : ℝ[X]))) *
                (Polynomial.X - ((d + 1 : ℕ) : ℝ[X])) := by
              rw [hIcc, Finset.prod_insert (by simp)]
              ring
        _ = descPochhammer ℝ (d + 2) := by rw [ih, ← descPochhammer_succ_right]
  have hsum : descPochhammer ℝ (d + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (Nat.signedStirlingFirst (d + 1) (j + 1) : ℝ) * (Polynomial.X : ℝ[X]) ^ j := by
    rw [descPochhammer_eq_sum_C_signedStirlingFirst, Finset.sum_range_succ',
      Nat.signedStirlingFirst_succ_zero, Int.cast_zero, map_zero, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  have hcancel := mul_left_cancel₀ Polynomial.X_ne_zero (hpoly.trans hsum)
  have heval := congrArg (Polynomial.eval t) hcancel
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using heval

private lemma prod_Icc_add_eq_sum_stirlingFirst (d : ℕ) (t : ℝ) :
    ∏ s ∈ Finset.Icc 1 d, (t + (s : ℝ)) =
      ∑ j ∈ Finset.range (d + 1), ((d + 1).stirlingFirst (j + 1) : ℝ) * t ^ j := by
  have hpoly :
      Polynomial.X * ∏ s ∈ Finset.Icc 1 d, (Polynomial.X + (s : ℝ[X])) =
        ascPochhammer ℝ (d + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      calc
        Polynomial.X * ∏ s ∈ Finset.Icc 1 (d + 1), (Polynomial.X + (s : ℝ[X]))
            = (Polynomial.X * ∏ s ∈ Finset.Icc 1 d, (Polynomial.X + (s : ℝ[X]))) *
                (Polynomial.X + ((d + 1 : ℕ) : ℝ[X])) := by
              rw [hIcc, Finset.prod_insert (by simp)]
              ring
        _ = ascPochhammer ℝ (d + 2) := by rw [ih, ← ascPochhammer_succ_right]
  have hsum : ascPochhammer ℝ (d + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (d + 1),
        Polynomial.C ((d + 1).stirlingFirst (j + 1) : ℝ) * (Polynomial.X : ℝ[X]) ^ j := by
    rw [ascPochhammer_eq_sum_C_stirlingFirst, Finset.sum_range_succ', Nat.stirlingFirst_succ_zero,
      Nat.cast_zero, map_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  have hcancel := mul_left_cancel₀ Polynomial.X_ne_zero (hpoly.trans hsum)
  have heval := congrArg (Polynomial.eval t) hcancel
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using heval

/-- Genuine $k$-fold unit-cube Lebesgue integral representation of the shifted poly-Cauchy numbers
of the first kind for all $k \in \mathbb{N}$, $n \ge 1$, and real $\alpha > 0$:
$\int_{[0, 1]^k} (x_1 \cdots x_k)^\alpha \prod_{s=1}^{n - 1} (x_1 \cdots x_k - s)\, \mathrm{d}x
= c_{n,\alpha}^{(k)}$. -/
theorem integral_unitCube_shiftedPolyCauchyFirst (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) :
    (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
        (∏ j : Fin k, x j) ^ α * ∏ s ∈ Finset.Icc 1 (n - 1), ((∏ j : Fin k, x j) - (s : ℝ))) =
      shiftedPolyCauchyFirst (k : ℤ) n α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let cube : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have hmeas : MeasurableSet cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcongr :
      (∫ x in cube,
          (∏ j : Fin k, x j) ^ α * ∏ s ∈ Finset.Icc 1 d, ((∏ j : Fin k, x j) - (s : ℝ))) =
        ∫ x in cube,
          ∑ j ∈ Finset.range (d + 1),
            (Nat.signedStirlingFirst (d + 1) (j + 1) : ℝ) *
              (∏ i : Fin k, x i) ^ (α + (j : ℝ)) := by
    refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
    have ht : 0 ≤ ∏ i : Fin k, x i := Finset.prod_nonneg fun i _ ↦ (hx i trivial).1
    rw [prod_Icc_sub_eq_sum_signedStirlingFirst d (∏ i : Fin k, x i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (∏ i : Fin k, x i) j,
      Real.rpow_add_of_nonneg ht hα.le (Nat.cast_nonneg j)]
    ring
  rw [hcongr, integral_finsetSum _ fun j _ ↦
    (integrableOn_unitCube_prod_rpow k (by linarith [Nat.cast_nonneg (α := ℝ) j])).const_mul _]
  rw [shiftedPolyCauchyFirst_def, Finset.sum_range_succ' _ (d + 1), Nat.stirlingFirst_succ_zero,
    Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_unitCube_prod_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]),
    one_div_pow, zpow_natCast]
  simp only [Nat.signedStirlingFirst_def, Nat.succ_sub_succ_eq_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Genuine $k$-fold unit-cube Lebesgue integral representation of the shifted poly-Cauchy numbers
of the second kind for all $k \in \mathbb{N}$, $n \ge 1$, and real $\alpha > 0$:
$(-1)^n \int_{[0, 1]^k} (x_1 \cdots x_k)^\alpha \prod_{s=1}^{n - 1} (x_1 \cdots x_k + s)\,
\mathrm{d}x = \widehat{c}_{n,\alpha}^{(k)}$. -/
theorem integral_unitCube_shiftedPolyCauchySecond (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) :
    (-1 : ℝ) ^ n *
        (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
          (∏ j : Fin k, x j) ^ α * ∏ s ∈ Finset.Icc 1 (n - 1), ((∏ j : Fin k, x j) + (s : ℝ))) =
      shiftedPolyCauchySecond (k : ℤ) n α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let cube : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have hmeas : MeasurableSet cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcongr :
      (∫ x in cube,
          (∏ j : Fin k, x j) ^ α * ∏ s ∈ Finset.Icc 1 d, ((∏ j : Fin k, x j) + (s : ℝ))) =
        ∫ x in cube,
          ∑ j ∈ Finset.range (d + 1),
            ((d + 1).stirlingFirst (j + 1) : ℝ) * (∏ i : Fin k, x i) ^ (α + (j : ℝ)) := by
    refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
    have ht : 0 ≤ ∏ i : Fin k, x i := Finset.prod_nonneg fun i _ ↦ (hx i trivial).1
    rw [prod_Icc_add_eq_sum_stirlingFirst d (∏ i : Fin k, x i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (∏ i : Fin k, x i) j,
      Real.rpow_add_of_nonneg ht hα.le (Nat.cast_nonneg j)]
    ring
  rw [hcongr, integral_finsetSum _ fun j _ ↦
    (integrableOn_unitCube_prod_rpow k (by linarith [Nat.cast_nonneg (α := ℝ) j])).const_mul _]
  rw [shiftedPolyCauchySecond_def, Finset.sum_range_succ' _ (d + 1), Nat.stirlingFirst_succ_zero,
    Nat.cast_zero, zero_div, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_unitCube_prod_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]),
    one_div_pow, zpow_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Equivalent negated-factor unit-cube integral representation of the shifted poly-Cauchy numbers
of the second kind for all $k \in \mathbb{N}$, $n \ge 1$, and real $\alpha > 0$:
$-\int_{[0, 1]^k} (x_1 \cdots x_k)^\alpha \prod_{s=1}^{n - 1} (-x_1 \cdots x_k - s)\, \mathrm{d}x
= \widehat{c}_{n,\alpha}^{(k)}$. -/
theorem neg_integral_unitCube_neg_sub_eq_shiftedPolyCauchySecond (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) :
    -(∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
        (∏ j : Fin k, x j) ^ α * ∏ s ∈ Finset.Icc 1 (n - 1), (-(∏ j : Fin k, x j) - (s : ℝ))) =
      shiftedPolyCauchySecond (k : ℤ) n α := by
  have hprod : ∀ t : ℝ,
      ∏ s ∈ Finset.Icc 1 (n - 1), (-t - (s : ℝ)) =
        (-1 : ℝ) ^ (n - 1) * ∏ s ∈ Finset.Icc 1 (n - 1), (t + (s : ℝ)) := by
    intro t
    have hrew : ∏ s ∈ Finset.Icc 1 (n - 1), (-t - (s : ℝ)) =
        ∏ s ∈ Finset.Icc 1 (n - 1), ((-1 : ℝ) * (t + (s : ℝ))) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hpull :
      (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
          (∏ j : Fin k, x j) ^ α * ∏ s ∈ Finset.Icc 1 (n - 1), (-(∏ j : Fin k, x j) - (s : ℝ))) =
        (-1 : ℝ) ^ (n - 1) *
          ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
            (∏ j : Fin k, x j) ^ α *
              ∏ s ∈ Finset.Icc 1 (n - 1), ((∏ j : Fin k, x j) + (s : ℝ)) := by
    have hfun :
        (fun x : Fin k → ℝ ↦
            (∏ j : Fin k, x j) ^ α *
              ∏ s ∈ Finset.Icc 1 (n - 1), (-(∏ j : Fin k, x j) - (s : ℝ))) =
          fun x : Fin k → ℝ ↦
            (-1 : ℝ) ^ (n - 1) *
              ((∏ j : Fin k, x j) ^ α *
                ∏ s ∈ Finset.Icc 1 (n - 1), ((∏ j : Fin k, x j) + (s : ℝ))) := by
      ext x
      rw [hprod]
      ring
    rw [hfun, integral_const_mul]
  have hsign : -((-1 : ℝ) ^ (n - 1)) = (-1 : ℝ) ^ n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [hpull, ← neg_mul, hsign, integral_unitCube_shiftedPolyCauchySecond k hn hα]

/-- Counterexample at $k = 1$, $n = 1$, $\alpha = 2$ showing that the unfactored integrand
$(-x)^2$ on $[0, 1]$ evaluates to $\frac{1}{3}$, whereas
$\widehat{c}_{1,2}^{(1)} = -\frac{1}{3}$. -/
theorem integral_Icc_neg_sq_ne_shiftedPolyCauchySecond :
    (∫ x in Set.Icc (0 : ℝ) 1, (-x) ^ (2 : ℕ)) = 1 / 3 ∧
      shiftedPolyCauchySecond 1 1 2 = -1 / 3 ∧
      (∫ x in Set.Icc (0 : ℝ) 1, (-x) ^ (2 : ℕ)) ≠ shiftedPolyCauchySecond 1 1 2 := by
  have hint : (∫ x in Set.Icc (0 : ℝ) 1, (-x) ^ (2 : ℕ)) = 1 / 3 := by
    simp only [neg_sq]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  have hval : shiftedPolyCauchySecond 1 1 2 = -1 / 3 := by
    rw [shiftedPolyCauchySecond_def, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.stirlingFirst]
  refine ⟨hint, hval, ?_⟩
  rw [hint, hval]
  norm_num

/-- Unit-cube $k$-fold Lebesgue integral representation of the $n = 0$ shifted poly-Cauchy
number of the first kind for all $k \in \mathbb{N}$ and real $\alpha > 0$:
$\int_{[0, 1]^k} (x_1 \cdots x_k)^{\alpha - 1}\, \mathrm{d}x = c_{0,\alpha}^{(k)}$. -/
theorem integral_unitCube_shiftedPolyCauchyFirst_zero (k : ℕ) {α : ℝ} (hα : 0 < α) :
    (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), (∏ j : Fin k, x j) ^ (α - 1)) =
      shiftedPolyCauchyFirst (k : ℤ) 0 α := by
  rw [integral_unitCube_prod_rpow (by linarith), sub_add_cancel,
    shiftedPolyCauchyFirst_zero_right, one_div_pow, zpow_natCast]

/-- Unit-cube $k$-fold Lebesgue integral representation of the $n = 0$ shifted poly-Cauchy
number of the second kind for all $k \in \mathbb{N}$ and real $\alpha > 0$:
$\int_{[0, 1]^k} (x_1 \cdots x_k)^{\alpha - 1}\, \mathrm{d}x = \widehat{c}_{0,\alpha}^{(k)}$. -/
theorem integral_unitCube_shiftedPolyCauchySecond_zero (k : ℕ) {α : ℝ} (hα : 0 < α) :
    (∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), (∏ j : Fin k, x j) ^ (α - 1)) =
      shiftedPolyCauchySecond (k : ℤ) 0 α := by
  rw [integral_unitCube_prod_rpow (by linarith), sub_add_cancel,
    shiftedPolyCauchySecond_zero_right, one_div_pow, zpow_natCast]

/-- Witness at $k = 1$, $n = 0$, $\alpha = 1$ showing that the unshifted integrand
$(x_1 \cdots x_k)^\alpha \prod_{s=1}^{n - 1} (x_1 \cdots x_k - s)$ evaluates to $\frac{1}{2}$
for $n = 0$ (where the empty product is $1$), whereas $c_{0,1}^{(1)} = 1$, explaining why the
unshifted integral formula requires $1 \le n$. -/
theorem integral_unitCube_shiftedPolyCauchyFirst_zero_printed_ne :
    (∫ x in Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        (∏ j : Fin 1, x j) ^ (1 : ℝ) *
          ∏ s ∈ Finset.Icc (1 : ℕ) (0 - 1), ((∏ j : Fin 1, x j) - (s : ℝ))) = 1 / 2 ∧
      shiftedPolyCauchyFirst 1 0 1 = 1 ∧
      (∫ x in Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
          (∏ j : Fin 1, x j) ^ (1 : ℝ) *
            ∏ s ∈ Finset.Icc (1 : ℕ) (0 - 1), ((∏ j : Fin 1, x j) - (s : ℝ))) ≠
        shiftedPolyCauchyFirst 1 0 1 := by
  have hint :
      (∫ x in Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
          (∏ j : Fin 1, x j) ^ (1 : ℝ) *
            ∏ s ∈ Finset.Icc (1 : ℕ) (0 - 1), ((∏ j : Fin 1, x j) - (s : ℝ))) = 1 / 2 := by
    have hempty : Finset.Icc (1 : ℕ) (0 - 1) = ∅ := by decide
    simp only [hempty, Finset.prod_empty, mul_one]
    rw [integral_unitCube_prod_rpow (by norm_num)]
    norm_num
  have hval : shiftedPolyCauchyFirst 1 0 1 = 1 := by
    rw [shiftedPolyCauchyFirst_zero_right]
    norm_num
  refine ⟨hint, hval, ?_⟩
  rw [hint, hval]
  norm_num

end ShiftedPolyCauchy

end Papers.arxiv_2103_15291
