module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad,
"Explicit Formula for the n-th Derivative of a Quotient", arXiv:2104.07024 (v4),
https://arxiv.org/abs/2104.07024 (DOI: 10.30538/psrp-oma2022.0117).
Original paper copyright (c) 2021 Roudy El Haddad, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.IteratedDifferentiable
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2104_07024.PartitionMultinomial

import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2104_07024.ReciprocalQuotient

/-!
# Special $n$-th Derivatives of Logarithmic Functions

This module formalizes Section 4.2 of Roudy El Haddad, *Explicit Formula for the $n$-th Derivative
of a Quotient* (`arXiv:2104.07024v4`), deriving explicit integer-partition formulas for higher
derivatives of logarithmic functions on $\mathbb{R}$ inside `namespace Papers.arxiv_2104_07024`
from the general reciprocal and quotient rules:

- **Higher derivatives of the natural logarithm (`iteratedDeriv_log_of_pos`)**:
  Establishes $(\ln x)^{(i)} = \frac{(-1)^{i - 1} (i - 1)!}{x^i}$ for all $i \ge 1$ and $x > 0$.
- **$n$-th derivatives of $1 / \ln x$ and $\log_x a$**:
  Applies the explicit reciprocal rule to $v(y) = \ln y$ for $x > 0$, $x \neq 1$, proving both the
  explicit factorial-product and rational cycle-index coefficient (`coeffC`) partition formulas
  for $(1 / \ln x)^{(n)}$ and $(\log_x a)^{(n)}$ for arbitrary real $a \in \mathbb{R}$ as well as
  natural-number arguments $a \in \mathbb{N}$.
- **$n$-th derivative of composite logarithms $\ln v(x)$**:
  Applies the explicit quotient rule to $v' / v$ at order $n - 1$ under minimal pointwise
  regularity (`IteratedDifferentiableAt ℝ n v x`, $1 \le n$, $v(x) > 0$), proving both the
  $(|p| - 1)!$ factorial-product partition formula and the repaired multinomial partition formula
  with $|p|$ in the denominator, accompanied by a smooth counterexample at $n = 3$ for the unedited
  $(|p|)!$-denominator formula.
- **Intended-domain non-vacuity and regularity-sharpness witnesses**:
  Verifies applicability to the non-$C^1$ inner function $v(y) = 2 + y^2 \sin(1 / y)$ at $x = 0$,
  $n = 1$, and evaluates $(\log_x 2)^{(2)}$ explicitly at $x = e$ via the partition sum.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2104_07024`:

- `iteratedDeriv_log_of_pos`
- `iteratedDeriv_one_div_log_eq_partition_sum`
- `iteratedDeriv_one_div_log_eq_partition_sum_coeffC`
- `iteratedDeriv_logb_eq_partition_sum`
- `iteratedDeriv_logb_eq_partition_sum_coeffC`
- `iteratedDeriv_logb_natCast_eq_partition_sum`
- `iteratedDeriv_logb_natCast_eq_partition_sum_coeffC`
- `iteratedDeriv_log_comp_eq_partition_sum_div_card`
- `iteratedDeriv_log_comp_eq_partition_sum_pred_factorial`
- `iteratedDeriv_three_log_one_add_ne_factorial_denom`
- `iteratedDeriv_one_log_two_add_sqMulSinInv_zero`
- `iteratedDeriv_two_logb_two_exp_one`

## Source correspondence

Source file: `DerivativeOfAQuotient.tex` (`arXiv:2104.07024v4`),
Section 4.2 (``, lines 495–588):

- Higher derivatives of $\ln x$ used in the proof of Proposition 4.4 (lines 535–538):
  `Papers.arxiv_2104_07024.iteratedDeriv_log_of_pos`.
- Proposition 4.4 ($n$-th derivative of $\log_x a$ and $1 / \ln x$, lines 498, 512–548):
  `Papers.arxiv_2104_07024.iteratedDeriv_one_div_log_eq_partition_sum`,
  `Papers.arxiv_2104_07024.iteratedDeriv_one_div_log_eq_partition_sum_coeffC`,
  `Papers.arxiv_2104_07024.iteratedDeriv_logb_eq_partition_sum`,
  `Papers.arxiv_2104_07024.iteratedDeriv_logb_eq_partition_sum_coeffC`,
  `Papers.arxiv_2104_07024.iteratedDeriv_logb_natCast_eq_partition_sum`,
  `Papers.arxiv_2104_07024.iteratedDeriv_logb_natCast_eq_partition_sum_coeffC`.
- Proposition 4.5 ($n$-th derivative of $\ln v(x)$, lines 550–588):
  `Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_pred_factorial`
  (second displayed formula, line 556),
  `Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_div_card`
  (repaired first displayed formula, line 555), and
  `Papers.arxiv_2104_07024.iteratedDeriv_three_log_one_add_ne_factorial_denom`.

## Formalization Notes

- **Section 4.2, Proposition 4.5 (`arXiv:2104.07024v4`, lines 555 and 584)**:
  In Proposition 4.5, the first displayed equation (line 555) and the penultimate step of its proof
  (line 584) write $(\sum y_{k,i})!$ in the denominator of the partition summand:
  $$n! \sum_{\sum i y_{k,i} = n} \binom{\sum y_{k,i}}{y_{k,1}, \dots, y_{k,n}}
    \frac{(-1)^{\sum y_{k,i} - 1}}{(\sum y_{k,i})!\, v^{\sum y_{k,i}}}
    \prod_{i=1}^n \left[\frac{v^{(i)}}{i!}\right]^{y_{k,i}}.$$
  Rewriting the shifted multinomial coefficient on line 583 in terms of the full multinomial
  coefficient divides by the part count $\sum Y_{k,i}$ rather than $(\sum Y_{k,i})!$:
  $$\binom{\sum Y_{k,i} - 1}{Y_{k,1}, \dots, Y_{k,\ell} - 1, \dots, Y_{k,n}}
    = \binom{\sum Y_{k,i}}{Y_{k,1}, \dots, Y_{k,n}} \frac{Y_{k,\ell}}{\sum Y_{k,i}}.$$
  Canceling $\frac{(\sum y_{k,i})!}{\sum y_{k,i}} = (\sum y_{k,i} - 1)!$ yields the second
  displayed equation of Proposition 4.5 (line 556), which holds as printed
  (`Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_pred_factorial`). Because
  $r! = r$ for $r \in \{1, 2\}$, the two denominators coincide for $n \in \{1, 2\}$ and first differ
  at $n = 3$ on the partition $1 + 1 + 1 = 3$ ($r = 3$, $3! = 6 \neq 3$). For the smooth strictly
  positive function $v(y) = 1 + y$ at $x = 0$ and $n = 3$, $(\ln v)^{(3)}(0) = 2$ whereas the
  unedited line-555 formula evaluates to $1$
  (`Papers.arxiv_2104_07024.iteratedDeriv_three_log_one_add_ne_factorial_denom`); replacing
  $(\sum y_{k,i})!$ by $\sum y_{k,i}$ gives the valid multinomial formula
  (`Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_div_card`).
-/

public section

namespace Papers.arxiv_2104_07024

open Filter Topology
open scoped Nat ContDiff

/-! ### Section 1: Higher Derivatives of the Natural Logarithm -/

/-- For every positive order `i ≥ 1` and positive real `x > 0`, the `i`-th iterated derivative of
`Real.log` at `x` equals `(-1) ^ (i - 1) * (i - 1)! / x ^ i`. -/
theorem iteratedDeriv_log_of_pos {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv i Real.log x = (-1 : ℝ) ^ (i - 1) * ((i - 1)! : ℝ) / x ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  rw [Nat.add_sub_cancel, iteratedDeriv_succ', Real.deriv_log',
    show (Inv.inv : ℝ → ℝ) = fun w ↦ w⁻¹ from rfl, iteratedDeriv_inv hx.ne' k, inv_pow,
    ← div_eq_mul_inv]

/-! ### Section 2: `n`-th Derivatives of `1 / Real.log` and `Real.logb` -/

private lemma cast_coeffC_eq_prod {n : ℕ} (p : n.Partition) :
    (coeffC p : ℝ) =
      ∏ i ∈ Finset.Icc 1 n,
        (1 : ℝ) / ((i : ℝ) ^ (p.parts.count i) * ((p.parts.count i)! : ℝ)) := by
  have h := congr_arg (algebraMap ℚ ℝ) (coeffC_def p)
  simpa [map_prod] using h

private lemma one_div_log_partition_term_eq {n : ℕ} (p : n.Partition) {x : ℝ} (hx : 0 < x) :
    (partCountMultinomial p : ℝ) *
        ((-1 : ℝ) ^ p.parts.card / (Real.log x) ^ (p.parts.card + 1)) *
        (∏ i ∈ Finset.Icc 1 n,
          (iteratedDeriv i Real.log x / (i ! : ℝ)) ^ (p.parts.count i)) =
      ((-1 : ℝ) ^ n / (x ^ n * Real.log x)) *
        ((coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card)) := by
  have hprod_step :
      (∏ i ∈ Finset.Icc 1 n,
          (iteratedDeriv i Real.log x / (i ! : ℝ)) ^ (p.parts.count i)) =
        (∏ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ((i - 1) * p.parts.count i)) *
          (∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ (p.parts.count i)) *
          (∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / x ^ (i * p.parts.count i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hfac_i : (i ! : ℝ) = (i : ℝ) * ((i - 1)! : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi1, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hi1, Nat.cast_mul]
    have hfac_ne : ((i - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_ne : x ^ i ≠ 0 := pow_ne_zero i hx.ne'
    have hbase :
        iteratedDeriv i Real.log x / (i ! : ℝ) =
          (-1 : ℝ) ^ (i - 1) * ((1 : ℝ) / (i : ℝ)) * ((1 : ℝ) / x ^ i) := by
      rw [iteratedDeriv_log_of_pos hi1 hx, hfac_i]
      field_simp [hfac_ne, hi_ne, hx_ne]
    rw [hbase, mul_pow, mul_pow, ← pow_mul, one_div_pow, one_div_pow, ← pow_mul]
  have hexp : p.parts.card + ∑ i ∈ Finset.Icc 1 n, (i - 1) * p.parts.count i = n := by
    rw [← sum_Icc_count p, ← Finset.sum_add_distrib]
    calc
      ∑ i ∈ Finset.Icc 1 n, (p.parts.count i + (i - 1) * p.parts.count i)
          = ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            calc
              p.parts.count i + (i - 1) * p.parts.count i
                  = (1 + (i - 1)) * p.parts.count i := by ring
              _ = i * p.parts.count i := by rw [Nat.add_sub_cancel' hi1]
      _ = n := sum_Icc_mul_count p
  have hsign :
      (-1 : ℝ) ^ p.parts.card *
          (∏ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ((i - 1) * p.parts.count i)) =
        (-1 : ℝ) ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hexp]
  have hPx :
      (∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / x ^ (i * p.parts.count i)) = 1 / x ^ n := by
    simp only [one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_Icc_mul_count p]
  have hPinv :
      (partCountMultinomial p : ℝ) *
          (∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ (p.parts.count i)) =
        (p.parts.card ! : ℝ) * (coeffC p : ℝ) := by
    have h := congr_arg (algebraMap ℚ ℝ)
      (partCountMultinomial_mul_prod_inv_pow_eq_card_factorial_mul_coeffC p)
    simpa [map_prod] using h
  rw [hprod_step, hPx, pow_succ' (Real.log x) p.parts.card]
  calc
    (partCountMultinomial p : ℝ) *
        ((-1 : ℝ) ^ p.parts.card / (Real.log x * (Real.log x) ^ p.parts.card)) *
        ((∏ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ((i - 1) * p.parts.count i)) *
          (∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ (p.parts.count i)) *
          (1 / x ^ n))
      = ((-1 : ℝ) ^ p.parts.card *
            ∏ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ((i - 1) * p.parts.count i)) *
          ((partCountMultinomial p : ℝ) *
            ∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ (p.parts.count i)) /
          (x ^ n * Real.log x * (Real.log x) ^ p.parts.card) := by ring
    _ = ((-1 : ℝ) ^ n / (x ^ n * Real.log x)) *
          ((coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card)) := by
      rw [hsign, hPinv]
      ring

/-- Partition-sum formula for the `n`-th iterated derivative of `y ↦ 1 / Real.log y` at `x > 0`,
`x ≠ 1`, expressed in terms of `coeffC`. -/
theorem iteratedDeriv_one_div_log_eq_partition_sum_coeffC (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    iteratedDeriv n (fun y ↦ 1 / Real.log y) x =
      ((-1 : ℝ) ^ n * (n ! : ℝ) / (x ^ n * Real.log x)) *
        ∑ p : n.Partition,
          (coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) := by
  have hlog_diff : IteratedDifferentiableAt ℝ n Real.log x :=
    (Real.contDiffAt_log.mpr hx.ne').iteratedDifferentiableAt
  have hlog_ne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [iteratedDeriv_one_div_eq_partition_sum hlog_diff hlog_ne]
  have hsum :
      (∑ p : n.Partition,
          (partCountMultinomial p : ℝ) *
            ((-1 : ℝ) ^ p.parts.card / (Real.log x) ^ (p.parts.card + 1)) *
            ∏ i ∈ Finset.Icc 1 n,
              (iteratedDeriv i Real.log x / (i ! : ℝ)) ^ (p.parts.count i)) =
        ((-1 : ℝ) ^ n / (x ^ n * Real.log x)) *
          ∑ p : n.Partition,
            (coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ one_div_log_partition_term_eq p hx
  rw [hsum]
  ring

/-- Explicit factorial-product partition-sum formula for the `n`-th iterated derivative of
`y ↦ 1 / Real.log y` at `x > 0`, `x ≠ 1`. -/
theorem iteratedDeriv_one_div_log_eq_partition_sum (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    iteratedDeriv n (fun y ↦ 1 / Real.log y) x =
      ((-1 : ℝ) ^ n * (n ! : ℝ) / (x ^ n * Real.log x)) *
        ∑ p : n.Partition,
          ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) *
            ∏ i ∈ Finset.Icc 1 n,
              (1 : ℝ) / ((i : ℝ) ^ (p.parts.count i) * ((p.parts.count i)! : ℝ)) := by
  rw [iteratedDeriv_one_div_log_eq_partition_sum_coeffC n hx hx1]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [cast_coeffC_eq_prod p, mul_comm]

/-- Partition-sum formula for the `n`-th iterated derivative of the variable-base logarithm
`y ↦ Real.logb y a` (`a : ℝ`) at `x > 0`, `x ≠ 1`, expressed in terms of `coeffC`. -/
theorem iteratedDeriv_logb_eq_partition_sum_coeffC (a : ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    iteratedDeriv n (fun y ↦ Real.logb y a) x =
      Real.logb x a * ((-1 : ℝ) ^ n * (n ! : ℝ) / x ^ n) *
        ∑ p : n.Partition,
          (coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) := by
  have hfun : (fun y ↦ Real.logb y a) = fun y ↦ Real.log a * (1 / Real.log y) := by
    funext y
    rw [← Real.log_div_log, div_eq_mul_one_div]
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_one_div_log_eq_partition_sum_coeffC n hx hx1, ← Real.log_div_log]
  ring

/-- Explicit factorial-product partition-sum formula for the `n`-th iterated derivative of the
variable-base logarithm `y ↦ Real.logb y a` (`a : ℝ`) at `x > 0`, `x ≠ 1`. -/
theorem iteratedDeriv_logb_eq_partition_sum (a : ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    iteratedDeriv n (fun y ↦ Real.logb y a) x =
      Real.logb x a * ((-1 : ℝ) ^ n * (n ! : ℝ) / x ^ n) *
        ∑ p : n.Partition,
          ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) *
            ∏ i ∈ Finset.Icc 1 n,
              (1 : ℝ) / ((i : ℝ) ^ (p.parts.count i) * ((p.parts.count i)! : ℝ)) := by
  rw [iteratedDeriv_logb_eq_partition_sum_coeffC a n hx hx1]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [cast_coeffC_eq_prod p, mul_comm]

/-- Specialization of `iteratedDeriv_logb_eq_partition_sum` to natural-number arguments
`a : ℕ` at `x > 0`, `x ≠ 1`. -/
theorem iteratedDeriv_logb_natCast_eq_partition_sum (a n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    iteratedDeriv n (fun y ↦ Real.logb y a) x =
      Real.logb x a * ((-1 : ℝ) ^ n * (n ! : ℝ) / x ^ n) *
        ∑ p : n.Partition,
          ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) *
            ∏ i ∈ Finset.Icc 1 n,
              (1 : ℝ) / ((i : ℝ) ^ (p.parts.count i) * ((p.parts.count i)! : ℝ)) :=
  iteratedDeriv_logb_eq_partition_sum (a : ℝ) n hx hx1

/-- Specialization of `iteratedDeriv_logb_eq_partition_sum_coeffC` to natural-number
arguments `a : ℕ` at `x > 0`, `x ≠ 1`. -/
theorem iteratedDeriv_logb_natCast_eq_partition_sum_coeffC (a n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    iteratedDeriv n (fun y ↦ Real.logb y a) x =
      Real.logb x a * ((-1 : ℝ) ^ n * (n ! : ℝ) / x ^ n) *
        ∑ p : n.Partition,
          (coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log x) ^ p.parts.card) :=
  iteratedDeriv_logb_eq_partition_sum_coeffC (a : ℝ) n hx hx1

/-! ### Section 3: `n`-th Derivative of Composite Logarithms `Real.log ∘ v` -/

private lemma iteratedDeriv_log_comp_eq_iteratedDeriv_div
    {v : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hv : IteratedDifferentiableAt ℝ n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ Real.log (v y)) x =
        iteratedDeriv (n - 1) (fun y ↦ deriv v y / v y) x ∧
      IteratedDifferentiableAt ℝ (n - 1) (deriv v) x := by
  match n with
  | 0 => omega
  | 1 =>
    simp only [tsub_self, iteratedDeriv_one, iteratedDeriv_zero]
    exact ⟨deriv.log (iteratedDifferentiableAt_one.mp hv) hvx,
      iteratedDifferentiableAt_zero _ _⟩
  | m + 2 =>
    obtain ⟨hv_nhd, hdv⟩ := iteratedDifferentiableAt_succ_succ.mp hv
    have hv_ne : ∀ᶠ y in 𝓝 x, v y ≠ 0 :=
      (hv.continuousAt (by omega)).eventually_ne hvx
    have hderiv_eq : deriv (fun y ↦ Real.log (v y)) =ᶠ[𝓝 x] fun y ↦ deriv v y / v y := by
      filter_upwards [hv_nhd, hv_ne] with y hy_diff hy_ne using deriv.log hy_diff hy_ne
    refine ⟨?_, hdv⟩
    rw [show m + 2 - 1 = m + 1 by omega, iteratedDeriv_succ',
      hderiv_eq.iteratedDeriv_eq (m + 1)]

/-- Multinomial partition-sum formula for the `n`-th iterated derivative (`1 ≤ n`) of
`y ↦ Real.log (v y)` at `x` when `v` is `n` times pointwise differentiable at `x` and `0 < v x`,
carrying the part count `p.parts.card` in the denominator. -/
theorem iteratedDeriv_log_comp_eq_partition_sum_div_card
    {v : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hv : IteratedDifferentiableAt ℝ n v x) (hvx : 0 < v x) :
    iteratedDeriv n (fun y ↦ Real.log (v y)) x =
      (n ! : ℝ) *
        ∑ p : n.Partition,
          (partCountMultinomial p : ℝ) *
            ((-1 : ℝ) ^ (p.parts.card - 1) /
              ((p.parts.card : ℝ) * (v x) ^ p.parts.card)) *
            ∏ i ∈ Finset.Icc 1 n,
              (iteratedDeriv i v x / (i ! : ℝ)) ^ (p.parts.count i) := by
  obtain ⟨hred, hdv⟩ := iteratedDeriv_log_comp_eq_iteratedDeriv_div hn hv hvx.ne'
  have hvk : IteratedDifferentiableAt ℝ (n - 1) v x := hv.of_le (Nat.sub_le n 1)
  rw [hred, iteratedDeriv_div_eq_partition_sum hdv hvk hvx.ne', Nat.sub_add_cancel hn]
  set w : ℕ → ℝ := fun i ↦ iteratedDeriv i v x / (i ! : ℝ)
  set g : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r / (v x) ^ (r + 1)
  have hreindex :
      (∑ j ∈ Finset.range n,
          (iteratedDeriv (n - 1 - j) (deriv v) x / ((n - 1 - j)! : ℝ)) *
            ∑ q : j.Partition,
              (partCountMultinomial q : ℝ) * g q.parts.card *
                ∏ i ∈ Finset.Icc 1 j, w i ^ (q.parts.count i)) =
        ∑ l ∈ Finset.Icc 1 n,
          (iteratedDeriv (l - 1) (deriv v) x / ((l - 1)! : ℝ)) *
            ∑ q : (n - l).Partition,
              (partCountMultinomial q : ℝ) * g q.parts.card *
                ∏ i ∈ Finset.Icc 1 (n - l), w i ^ (q.parts.count i) := by
    refine Finset.sum_nbij' (fun j ↦ n - j) (fun l ↦ n - l) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      omega
    · intro l hl
      rw [Finset.mem_Icc] at hl
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hsub1 : n - 1 - j = n - j - 1 := by omega
      have hsub2 : n - (n - j) = j := by omega
      rw [hsub1, hsub2]
  change ((n - 1)! : ℝ) *
      (∑ j ∈ Finset.range n,
        (iteratedDeriv (n - 1 - j) (deriv v) x / ((n - 1 - j)! : ℝ)) *
          ∑ q : j.Partition,
            (partCountMultinomial q : ℝ) * g q.parts.card *
              ∏ i ∈ Finset.Icc 1 j, w i ^ (q.parts.count i)) = _
  rw [hreindex]
  have hstep :
      ∀ l ∈ Finset.Icc 1 n,
        (iteratedDeriv (l - 1) (deriv v) x / ((l - 1)! : ℝ)) *
            (∑ q : (n - l).Partition,
              (partCountMultinomial q : ℝ) * g q.parts.card *
                ∏ i ∈ Finset.Icc 1 (n - l), w i ^ (q.parts.count i)) =
          ∑ p : n.Partition,
            (l : ℝ) *
              (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l : ℝ) *
              g (p.parts.card - 1) *
              ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i) := by
    intro l hl
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hiter : iteratedDeriv (l - 1) (deriv v) x = iteratedDeriv l v x := by
      conv_rhs => rw [← Nat.sub_add_cancel hl1, iteratedDeriv_succ']
    have hfac_l : (l ! : ℝ) = (l : ℝ) * ((l - 1)! : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl1, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hl1, Nat.cast_mul]
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((l - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hwl : iteratedDeriv (l - 1) (deriv v) x / ((l - 1)! : ℝ) = (l : ℝ) * w l := by
      dsimp only [w]
      rw [hiter, hfac_l]
      field_simp [hl_ne, hfac_ne]
    rw [hwl, mul_assoc, Finset.mul_sum]
    have hpush_w :
        (∑ q : (n - l).Partition,
            w l *
              ((partCountMultinomial q : ℝ) * g q.parts.card *
                ∏ i ∈ Finset.Icc 1 (n - l), w i ^ (q.parts.count i))) =
          ∑ q : (n - l).Partition,
            (partCountMultinomial q : ℝ) * g q.parts.card *
              (w l * ∏ i ∈ Finset.Icc 1 (n - l), w i ^ (q.parts.count i)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpush_w, sum_sub_partition_eq_sum_shiftedMultinomial hl1 hln g w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  have hn_fac : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hn, Nat.cast_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcard_pos : 1 ≤ p.parts.card := card_parts_pos hn p
  have hcard_ne : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift_nat := card_mul_sum_Icc_mul_shiftedMultinomial n p
  have hshift_real :
      (p.parts.card : ℝ) *
          (∑ l ∈ Finset.Icc 1 n,
            (l : ℝ) *
              (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l : ℝ)) =
        (n : ℝ) * (partCountMultinomial p : ℝ) := by
    exact_mod_cast hshift_nat
  have hshift_div :
      (∑ l ∈ Finset.Icc 1 n,
          (l : ℝ) *
            (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l : ℝ)) =
        (n : ℝ) * (partCountMultinomial p : ℝ) / (p.parts.card : ℝ) := by
    rw [eq_div_iff hcard_ne, mul_comm]
    exact hshift_real
  have hg_card :
      g (p.parts.card - 1) = (-1 : ℝ) ^ (p.parts.card - 1) / (v x) ^ p.parts.card := by
    dsimp only [g]
    rw [Nat.sub_add_cancel hcard_pos]
  have hfactor :
      (∑ l ∈ Finset.Icc 1 n,
          (l : ℝ) *
            (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l : ℝ) *
            g (p.parts.card - 1) *
            ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i)) =
        (∑ l ∈ Finset.Icc 1 n,
          (l : ℝ) *
            (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l : ℝ)) *
          g (p.parts.card - 1) *
          ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i) := by
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hfactor, hshift_div, hg_card, hn_fac]
  ring

/-- Factorial-product partition-sum formula for the `n`-th iterated derivative (`1 ≤ n`) of
`y ↦ Real.log (v y)` at `x` when `v` is `n` times pointwise differentiable at `x` and `0 < v x`,
weighted by `(p.parts.card - 1)! * (-1) ^ (p.parts.card - 1) / (v x) ^ p.parts.card`. -/
theorem iteratedDeriv_log_comp_eq_partition_sum_pred_factorial
    {v : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hv : IteratedDifferentiableAt ℝ n v x) (hvx : 0 < v x) :
    iteratedDeriv n (fun y ↦ Real.log (v y)) x =
      (n ! : ℝ) *
        ∑ p : n.Partition,
          (((p.parts.card - 1)! : ℝ) * (-1 : ℝ) ^ (p.parts.card - 1) /
              (v x) ^ p.parts.card) *
            ∏ i ∈ Finset.Icc 1 n,
              ((1 : ℝ) / ((p.parts.count i)! : ℝ)) *
                (iteratedDeriv i v x / (i ! : ℝ)) ^ (p.parts.count i) := by
  rw [iteratedDeriv_log_comp_eq_partition_sum_div_card hn hv hvx]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcard_pos : 1 ≤ p.parts.card := card_parts_pos hn p
  have hcard_ne : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set P : ℝ := ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i)! : ℝ)
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac :
      (partCountMultinomial p : ℝ) * P =
        (p.parts.card : ℝ) * ((p.parts.card - 1)! : ℝ) := by
    have h1 : (partCountMultinomial p : ℝ) * P = (p.parts.card ! : ℝ) := by
      dsimp only [P]
      exact_mod_cast partCountMultinomial_mul_prod_factorial p
    have h2 : (p.parts.card ! : ℝ) = (p.parts.card : ℝ) * ((p.parts.card - 1)! : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hcard_pos, Nat.cast_mul]
    exact h1.trans h2
  have hdiv_P :
      (∏ i ∈ Finset.Icc 1 n, ((1 : ℝ) / ((p.parts.count i)! : ℝ))) = P⁻¹ := by
    simp only [one_div, P, Finset.prod_inv_distrib]
  have hratio : (partCountMultinomial p : ℝ) / (p.parts.card : ℝ) =
      ((p.parts.card - 1)! : ℝ) * P⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_div_iff hcard_ne hP_ne]
    linear_combination hfac
  rw [Finset.prod_mul_distrib, hdiv_P]
  calc
    (partCountMultinomial p : ℝ) *
        ((-1 : ℝ) ^ (p.parts.card - 1) / ((p.parts.card : ℝ) * (v x) ^ p.parts.card)) *
        (∏ i ∈ Finset.Icc 1 n, (iteratedDeriv i v x / (i ! : ℝ)) ^ (p.parts.count i))
      = ((partCountMultinomial p : ℝ) / (p.parts.card : ℝ)) *
          ((-1 : ℝ) ^ (p.parts.card - 1) / (v x) ^ p.parts.card) *
          (∏ i ∈ Finset.Icc 1 n, (iteratedDeriv i v x / (i ! : ℝ)) ^ (p.parts.count i)) := by
        ring
    _ = (((p.parts.card - 1)! : ℝ) * (-1 : ℝ) ^ (p.parts.card - 1) / (v x) ^ p.parts.card) *
          (P⁻¹ * ∏ i ∈ Finset.Icc 1 n,
            (iteratedDeriv i v x / (i ! : ℝ)) ^ (p.parts.count i)) := by
        rw [hratio]
        ring

/-- Counterexample at `n = 3`, `x = 0` for `v(y) = 1 + y` demonstrating that replacing
`p.parts.card` in the denominator of `iteratedDeriv_log_comp_eq_partition_sum_div_card` by
`(p.parts.card)!` changes the value from `iteratedDeriv 3 (fun y ↦ Real.log (v y)) 0 = 2` to `1`,
even for a smooth strictly positive affine function. -/
theorem iteratedDeriv_three_log_one_add_ne_factorial_denom :
    let v : ℝ → ℝ := fun y ↦ 1 + y
    ContDiff ℝ ∞ v ∧
      IteratedDifferentiableAt ℝ 3 v 0 ∧
      0 < v 0 ∧
      iteratedDeriv 3 (fun y ↦ Real.log (v y)) 0 = 2 ∧
      (3 ! : ℝ) *
          (∑ p : (3 : ℕ).Partition,
            (partCountMultinomial p : ℝ) *
              ((-1 : ℝ) ^ (p.parts.card - 1) /
                (((p.parts.card)! : ℝ) * (v 0) ^ p.parts.card)) *
              ∏ i ∈ Finset.Icc 1 3,
                (iteratedDeriv i v 0 / (i ! : ℝ)) ^ (p.parts.count i)) = 1 ∧
      iteratedDeriv 3 (fun y ↦ Real.log (v y)) 0 ≠
        (3 ! : ℝ) *
          ∑ p : (3 : ℕ).Partition,
            (partCountMultinomial p : ℝ) *
              ((-1 : ℝ) ^ (p.parts.card - 1) /
                (((p.parts.card)! : ℝ) * (v 0) ^ p.parts.card)) *
              ∏ i ∈ Finset.Icc 1 3,
                (iteratedDeriv i v 0 / (i ! : ℝ)) ^ (p.parts.count i) := by
  dsimp only
  set v : ℝ → ℝ := fun y ↦ 1 + y
  have hcd : ContDiff ℝ ∞ v := contDiff_const.add contDiff_id
  have hv3 : IteratedDifferentiableAt ℝ 3 v 0 :=
    (iteratedDifferentiableAt_const (1 : ℝ)).add iteratedDifferentiableAt_id
  have hv0_eq : v 0 = 1 := by dsimp only [v]; norm_num
  have hv0_pos : 0 < v 0 := by rw [hv0_eq]; norm_num
  have hderiv_v : deriv v = fun _ ↦ (1 : ℝ) := by
    funext y
    dsimp only [v]
    rw [deriv_const_add, deriv_id'']
  have hderiv_log : deriv (fun y ↦ Real.log (v y)) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ (1 + y)⁻¹ := by
    filter_upwards [eventually_ne_nhds (show (0 : ℝ) ≠ -1 by norm_num)] with y hy
    have hy1 : v y ≠ 0 := by dsimp only [v]; intro h; exact hy (by linarith)
    have hdiff : DifferentiableAt ℝ v y := differentiableAt_id.const_add 1
    rw [deriv.log hdiff hy1, hderiv_v, one_div]
  have hval : iteratedDeriv 3 (fun y ↦ Real.log (v y)) 0 = 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hderiv_log.iteratedDeriv_eq 2,
      iteratedDeriv_inv_const_add (1 : ℝ) (by norm_num : (1 : ℝ) + 0 ≠ 0) 2]
    norm_num
  have hv1 : iteratedDeriv 1 v 0 = 1 := by
    rw [iteratedDeriv_one, hderiv_v]
  have hv2 : iteratedDeriv 2 v 0 = 0 := by
    rw [iteratedDeriv_succ', hderiv_v, iteratedDeriv_const]
    simp
  have hv3_zero : iteratedDeriv 3 v 0 = 0 := by
    rw [iteratedDeriv_succ', hderiv_v, iteratedDeriv_const]
    simp
  let p₁ : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {1, 1, 1} rfl
  have hIcc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hp1_c1 : p₁.parts.count 1 = 3 := by decide
  have hp1_c2 : p₁.parts.count 2 = 0 := by decide
  have hp1_c3 : p₁.parts.count 3 = 0 := by decide
  have hp1_card : p₁.parts.card = 3 := by decide
  have hp1_mult : partCountMultinomial p₁ = 1 := by
    rw [partCountMultinomial_def]
    decide
  have hbad :
      (3 ! : ℝ) *
          (∑ p : (3 : ℕ).Partition,
            (partCountMultinomial p : ℝ) *
              ((-1 : ℝ) ^ (p.parts.card - 1) /
                (((p.parts.card)! : ℝ) * (v 0) ^ p.parts.card)) *
              ∏ i ∈ Finset.Icc 1 3,
                (iteratedDeriv i v 0 / (i ! : ℝ)) ^ (p.parts.count i)) = 1 := by
    rw [Finset.sum_eq_single p₁]
    · rw [hIcc3]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hp1_card, hp1_mult,
        hp1_c1, hp1_c2, hp1_c3, hv0_eq, hv1, hv2, hv3_zero]
      norm_num
    · intro p _ hp_ne
      have hne23 : p.parts.count 2 ≠ 0 ∨ p.parts.count 3 ≠ 0 := by
        by_contra! h0
        obtain ⟨hc2, hc3⟩ := h0
        have hsum := sum_Icc_mul_count p
        rw [hIcc3] at hsum
        simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
          or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hc2, hc3] at hsum
        have hc1 : p.parts.count 1 = 3 := by omega
        apply hp_ne
        apply (equivMultiplicityTuple 3).injective
        ext i
        simp only [equivMultiplicityTuple_apply_coe]
        fin_cases i
        · simp [hc1, hp1_c1]
        · simp [hc2, hp1_c2]
        · simp [hc3, hp1_c3]
      rw [hIcc3]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hv2, hv3_zero,
        zero_div]
      rcases hne23 with hc2 | hc3
      · rw [zero_pow hc2]; ring
      · rw [zero_pow hc3]; ring
    · intro hnot
      exact absurd (Finset.mem_univ p₁) hnot
  refine ⟨hcd, hv3, hv0_pos, hval, hbad, ?_⟩
  rw [hval, hbad]
  norm_num

/-! ### Section 4: Intended-Domain Non-Vacuity and Sharpness Witnesses -/

/-- Non-`C^1` intended-domain witness at `n = 1`, `x = 0`: for `v(y) = 2 + Real.sqMulSinInv y`,
all hypotheses of `iteratedDeriv_log_comp_eq_partition_sum_pred_factorial` hold while
`¬ ContDiffAt ℝ 1 v 0`, and `iteratedDeriv 1 (fun y ↦ Real.log (v y)) 0 = 0`. -/
theorem iteratedDeriv_one_log_two_add_sqMulSinInv_zero :
    let v : ℝ → ℝ := fun y ↦ 2 + Real.sqMulSinInv y
    IteratedDifferentiableAt ℝ 1 v 0 ∧
      0 < v 0 ∧
      ¬ ContDiffAt ℝ 1 v 0 ∧
      iteratedDeriv 1 (fun y ↦ Real.log (v y)) 0 = 0 := by
  dsimp only
  set v : ℝ → ℝ := fun y ↦ 2 + Real.sqMulSinInv y
  have hv : IteratedDifferentiableAt ℝ 1 v 0 :=
    (iteratedDifferentiableAt_const (2 : ℝ)).add Real.iteratedDifferentiableAt_one_sqMulSinInv_zero
  have hv0_eq : v 0 = 2 := by simp only [v, Real.sqMulSinInv_apply]; norm_num
  have hv0_pos : 0 < v 0 := by rw [hv0_eq]; norm_num
  have hnot_cd : ¬ ContDiffAt ℝ 1 v 0 := by
    intro hcd
    have hsub : ContDiffAt ℝ 1 (fun y ↦ v y - 2) 0 := hcd.sub contDiffAt_const
    have heq : (fun y ↦ v y - 2) = Real.sqMulSinInv := by
      funext y
      dsimp only [v]
      ring
    rw [heq] at hsub
    exact Real.not_contDiffAt_one_sqMulSinInv_zero hsub
  obtain ⟨_, _, _, _, hq⟩ := iteratedDeriv_div_one_add_div_two_add_sqMulSinInv_zero
  have hv1 : iteratedDeriv 1 v 0 = 0 := by
    let u : ℝ → ℝ := fun y ↦ 1 + y
    have hu_diff : DifferentiableAt ℝ u 0 := differentiableAt_id.const_add 1
    have hv_diff : DifferentiableAt ℝ v 0 := iteratedDifferentiableAt_one.mp hv
    have hu0 : u 0 = 1 := by dsimp only [u]; norm_num
    have hdu0 : deriv u 0 = 1 := by dsimp only [u]; rw [deriv_const_add, deriv_id'']
    change iteratedDeriv 1 (fun y ↦ u y / v y) 0 = 1 / 2 at hq
    rw [iteratedDeriv_one, deriv_fun_div hu_diff hv_diff hv0_pos.ne', hu0, hdu0, hv0_eq] at hq
    rw [iteratedDeriv_one]
    linarith
  refine ⟨hv, hv0_pos, hnot_cd, ?_⟩
  rw [iteratedDeriv_log_comp_eq_partition_sum_pred_factorial le_rfl hv hv0_pos]
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hsum_zero :
      (∑ p : (1 : ℕ).Partition,
          (((p.parts.card - 1)! : ℝ) * (-1 : ℝ) ^ (p.parts.card - 1) /
              (v 0) ^ p.parts.card) *
            ∏ i ∈ Finset.Icc 1 1,
              ((1 : ℝ) / ((p.parts.count i)! : ℝ)) *
                (iteratedDeriv i v 0 / (i ! : ℝ)) ^ (p.parts.count i)) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hc1 : p.parts.count 1 = 1 := by
      have h := sum_Icc_mul_count p
      rw [hIcc1, Finset.sum_singleton, one_mul] at h
      exact h
    rw [hIcc1, Finset.prod_singleton, hc1, hv1]
    norm_num
  rw [hsum_zero, mul_zero]

/-- Concrete `n = 2` evaluation of `iteratedDeriv_logb_eq_partition_sum_coeffC` at
`x = Real.exp 1` (`0 < Real.exp 1`, `Real.exp 1 ≠ 1`) and base-argument `a = 2`, confirming
`iteratedDeriv 2 (fun y ↦ Real.logb y 2) (Real.exp 1) = 3 * Real.log 2 / Real.exp 1 ^ 2`. -/
theorem iteratedDeriv_two_logb_two_exp_one :
    0 < Real.exp 1 ∧
      Real.exp 1 ≠ 1 ∧
      iteratedDeriv 2 (fun y ↦ Real.logb y 2) (Real.exp 1) =
        3 * Real.log 2 / Real.exp 1 ^ 2 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_ne : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  refine ⟨hexp_pos, hexp_ne, ?_⟩
  rw [iteratedDeriv_logb_eq_partition_sum_coeffC 2 2 hexp_pos hexp_ne]
  let p₂ : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {2} rfl
  let p₁₁ : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {1, 1} rfl
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hp2_c1 : p₂.parts.count 1 = 0 := by decide
  have hp2_c2 : p₂.parts.count 2 = 1 := by decide
  have hp2_card : p₂.parts.card = 1 := by decide
  have hp11_c1 : p₁₁.parts.count 1 = 2 := by decide
  have hp11_c2 : p₁₁.parts.count 2 = 0 := by decide
  have hp11_card : p₁₁.parts.card = 2 := by decide
  have hp_ne : p₂ ≠ p₁₁ := by
    intro h
    have hc := congr_arg (fun q : (2 : ℕ).Partition ↦ q.parts.count 1) h
    rw [hp2_c1, hp11_c1] at hc
    omega
  have huniv2 : (Finset.univ : Finset (2 : ℕ).Partition) = {p₂, p₁₁} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum := sum_Icc_mul_count p
    rw [hIcc2] at hsum
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton] at hsum
    have hcases :
        (p.parts.count 1 = 0 ∧ p.parts.count 2 = 1) ∨
          (p.parts.count 1 = 2 ∧ p.parts.count 2 = 0) := by omega
    rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · left
      apply (equivMultiplicityTuple 2).injective
      ext i
      simp only [equivMultiplicityTuple_apply_coe]
      fin_cases i
      · simp [hc1, hp2_c1]
      · simp [hc2, hp2_c2]
    · right
      apply (equivMultiplicityTuple 2).injective
      ext i
      simp only [equivMultiplicityTuple_apply_coe]
      fin_cases i
      · simp [hc1, hp11_c1]
      · simp [hc2, hp11_c2]
  have hp2_C : coeffC p₂ = 1 / 2 := by
    rw [coeffC_def p₂, hIcc2]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_insert,
      Finset.prod_singleton, hp2_c1, hp2_c2]
    norm_num
  have hp11_C : coeffC p₁₁ = 1 / 2 := by
    rw [coeffC_def p₁₁, hIcc2]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_insert,
      Finset.prod_singleton, hp11_c1, hp11_c2]
    norm_num
  change Real.logb (Real.exp 1) 2 * ((-1 : ℝ) ^ 2 * (2 ! : ℝ) / Real.exp 1 ^ 2) *
      (∑ p ∈ (Finset.univ : Finset (2 : ℕ).Partition),
        (coeffC p : ℝ) * ((p.parts.card ! : ℝ) / (Real.log (Real.exp 1)) ^ p.parts.card)) = _
  rw [huniv2, Finset.sum_pair hp_ne, hp2_C, hp11_C, hp2_card, hp11_card, ← Real.log_div_log,
    Real.log_exp]
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  ring

end Papers.arxiv_2104_07024
