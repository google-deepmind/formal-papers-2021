module

public import PaperLib.Combinatorics.Enumerative.RStirlingFirst
public import Papers.arxiv_2103_15291.Defs

import Papers.arxiv_2103_15291.StirlingIdentities

/-!
# $r$-Stirling Transform Identities for Poly-Cauchy Numbers and Polynomials

This module establishes the unshifted and successor-shifted $r$-Stirling transform identities,
inverse $r$-Stirling expansions, small-$r$ and classical Cauchy specializations, and polynomial
extensions for poly-Cauchy numbers and polynomials of both kinds from Sections 3, 4, and 5 of
Takao Komatsu, *Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform*
(`main.tex`, `arXiv:2103.15291v2`).

Specifically, we formalize:
1. **Unshifted and successor-shifted $r$-Stirling transforms of $c_n^{(k)}$**:
   `sum_rStirlingSecond_mul_polyCauchyFirst` for $1 \le r \le n$, its explicit specializations at
   $r = 1, 2, 3, 4$ and on the diagonal $n = r$, its inverse $r$-Stirling expansion
   `polyCauchyFirst_eq_sum_rStirlingFirst`, the successor-shifted transform
   `sum_rStirlingSecond_succ_mul_polyCauchyFirst` for $1 \le r \le n + 1$ together with its inverse
   `polyCauchyFirst_eq_sum_rStirlingFirst_succ`, the binomial-reciprocal closed forms
   `sum_choose_mul_pow_div_succ` and `sum_choose_div_succ`, the classical Cauchy specializations
   at $k = 1$ and $r = 1, 2, 3$, and the three-step boundary derivation at $n = r - 1$
   (`polyCauchyFirst_pred_derivation`).
2. **Unshifted and successor-shifted $r$-Stirling transforms of $\widehat{c}_n^{(k)}$**:
   `sum_rStirlingSecond_mul_polyCauchySecond` for $1 \le r \le n$,
   `sum_rStirlingSecond_succ_mul_polyCauchySecond` for $1 \le r \le n + 1$, and their inverse
   $r$-Stirling expansions `polyCauchySecond_eq_sum_rStirlingFirst` and
   `polyCauchySecond_eq_sum_rStirlingFirst_succ`.
3. **$r$-Stirling transforms of poly-Cauchy polynomials $c_n^{(k)}(X)$ and
   $\widehat{c}_n^{(k)}(X)$**:
   polynomial identities in $\mathbb{Q}[X]$ (`sum_rStirlingSecond_mul_polyCauchyFirst_poly`,
   `sum_rStirlingSecond_mul_polyCauchySecond_poly`) and real evaluation identities
   (`sum_rStirlingSecond_mul_polyCauchyFirstPoly`, `sum_rStirlingSecond_mul_polyCauchySecondPoly`),
   the $k = 1$ Cauchy polynomial closed form, the $q = 0$ reductions,   the $q = 1$ bridge to the
   successor-shifted transform for the first kind, the $q = 1$
   non-coincidence witness and universal non-coincidence theorem for the second kind
   (`sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ`,
   `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ_of_le`), and concrete
   counterexamples documenting the statement discrepancies in the printed polynomial formulas.

## Main declarations

- `sum_rStirlingSecond_mul_polyCauchyFirst`, `sum_Icc_stirlingSecond_mul_polyCauchyFirst`,
  `sum_rStirlingSecond_two_mul_polyCauchyFirst`, `sum_rStirlingSecond_three_mul_polyCauchyFirst`,
  `sum_rStirlingSecond_four_mul_polyCauchyFirst`, `sum_rStirlingSecond_self_mul_polyCauchyFirst`,
  `polyCauchyFirst_eq_sum_rStirlingFirst`: unshifted $r$-Stirling transform of $c_j^{(k)}$,
  small-$r$ and diagonal specializations, and inverse $r$-Stirling expansion.
- `sum_rStirlingSecond_succ_mul_polyCauchyFirst`, `polyCauchyFirst_eq_sum_rStirlingFirst_succ`,
  `sum_stirlingSecond_succ_mul_polyCauchyFirst`, `sum_choose_mul_pow_div_succ`,
  `sum_choose_div_succ`, `sum_stirlingSecond_succ_mul_cauchyFirst`,
  `sum_rStirlingSecond_two_succ_mul_cauchyFirst`, `sum_rStirlingSecond_three_succ_mul_cauchyFirst`,
  `polyCauchyFirst_pred_derivation`, `polyCauchyFirst_pred_printed_range_counterexample`:
  successor-shifted $r$-Stirling transform of $c_j^{(k)}$, classical Cauchy closed forms, and
  boundary $n = r - 1$ derivation.
- `sum_rStirlingSecond_mul_polyCauchySecond`, `polyCauchySecond_eq_sum_rStirlingFirst`,
  `sum_rStirlingSecond_succ_mul_polyCauchySecond`, `polyCauchySecond_eq_sum_rStirlingFirst_succ`:
  unshifted and successor-shifted $r$-Stirling transforms of $\widehat{c}_j^{(k)}$ and their
  inverses.
- `sum_rStirlingSecond_mul_polyCauchyFirst_poly`, `sum_rStirlingSecond_mul_polyCauchyFirstPoly`,
  `polyCauchyFirstPoly_eq_sum_rStirlingFirst`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_one_left`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_zero`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_one`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_neg_one`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_two`: $r$-Stirling transform
  of poly-Cauchy polynomials of the first kind, specializations, and statement-discrepancy
  counterexamples.
- `sum_rStirlingSecond_mul_polyCauchySecond_poly`, `sum_rStirlingSecond_mul_polyCauchySecondPoly`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_zero`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ_of_le`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_one`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_two`: $r$-Stirling transform
  of poly-Cauchy polynomials of the second kind, $q = 0$ specialization, $q = 1$ non-equality
  witness and universal non-coincidence for all $1 \le r \le n$ and $k \in \mathbb{Z}$, and
  statement-discrepancy counterexamples.

## Source correspondence

Source file: `main.tex` (`arXiv:2103.15291v2`):

- Section 3, `` (lines 274–280) and Remark (lines 283–291):
  `sum_rStirlingSecond_mul_polyCauchyFirst`, `sum_Icc_stirlingSecond_mul_polyCauchyFirst`,
  `sum_rStirlingSecond_two_mul_polyCauchyFirst`, `sum_rStirlingSecond_three_mul_polyCauchyFirst`,
  `sum_rStirlingSecond_four_mul_polyCauchyFirst`, `sum_rStirlingSecond_self_mul_polyCauchyFirst`.
- Section 3, `` (lines 295–301) and Remark (lines 304–321):
  `sum_rStirlingSecond_succ_mul_polyCauchyFirst`, `sum_stirlingSecond_succ_mul_polyCauchyFirst`,
  `sum_choose_mul_pow_div_succ`, `sum_choose_div_succ`, `sum_stirlingSecond_succ_mul_cauchyFirst`,
  `sum_rStirlingSecond_two_succ_mul_cauchyFirst`, `sum_rStirlingSecond_three_succ_mul_cauchyFirst`,
  `polyCauchyFirst_pred_derivation`, `polyCauchyFirst_pred_printed_range_counterexample`.
- Section 3, `` (lines 335–341) and `` (lines 343–349):
  `sum_rStirlingSecond_mul_polyCauchySecond`, `sum_rStirlingSecond_succ_mul_polyCauchySecond`.
- Section 4, `` (lines 426–430) and inverse expansion in Proof of ``
  (line 461): `polyCauchyFirst_eq_sum_rStirlingFirst`,
  `polyCauchyFirst_eq_sum_rStirlingFirst_succ`, `polyCauchySecond_eq_sum_rStirlingFirst`,
  `polyCauchySecond_eq_sum_rStirlingFirst_succ`.
- Section 5, `` (lines 540–567), Remark (lines 549–558), `` (lines 582–588),
  and Notice (lines 591–594): `sum_rStirlingSecond_mul_polyCauchyFirst_poly`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly`, `polyCauchyFirstPoly_eq_sum_rStirlingFirst`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_one_left`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_zero`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_one`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_neg_one`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_two`,
  `sum_rStirlingSecond_mul_polyCauchySecond_poly`, `sum_rStirlingSecond_mul_polyCauchySecondPoly`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_zero`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ_of_le`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_one`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_two`.

## Formalization Notes

In `main.tex` (`arXiv:2103.15291v2`), several display formulas in
Sections 3, 4, and 5 contain minor statement discrepancies:
1. In Section 3 (line 317), the first line of the $n = r - 1$ boundary remark prints the outer index
   range as $\sum_{\ell=0}^{r-1}$ rather than $\sum_{\ell=1}^{r}$ (whereas line 318 immediately uses
   $\ell \le r$ in $\sum_{\ell=i+1}^{r}$); at $r = 1, k = 1$ the $\sum_{\ell=0}^{0}$ sum evaluates
   to $0 \ne 1 = c_0^{(1)}$ (`polyCauchyFirst_pred_printed_range_counterexample`), while the
   $\sum_{\ell=1}^{r}$ chain holds for all $r \ge 1$ (`polyCauchyFirst_pred_derivation`).
2. In Section 4 (line 462) and Section 5 (line 564), the denominator exponent in the intermediate
   summation is printed as $(i + 1)^m$ instead of $(i + 1)^k$, and line 563 prints the shifted
   inverse kernel $\genfrac{[}{]}{0pt}{}{n+1}{j+1}_r$ rather than the unshifted kernel
   $\genfrac{[}{]}{0pt}{}{n}{j}_r$ (`polyCauchyFirstPoly_eq_sum_rStirlingFirst`).
3. In Section 5, `` (line 543) prints $q^{n - i}$ in the inner sum instead of
   $q^{n - r + \ell - i}$ (which appears as $q^{j - r + \ell - i}$ in the proof on line 563 and is
   required by all three remarks on lines 552, 554, and 557). At $(n, r, k) = (2, 2, 1)$, the
   printed right-hand side fails both at $q = -1$ ($5/6 \ne -1/6$,
   `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_neg_one`) and at $q = 2 > 0$
   ($23/6 \ne 4/3$, `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_two`).
4. In Section 5, `` (line 585) prints
   $\sum_{\ell=0}^{r-1} (-1)^{r-\ell} \genfrac{[}{]}{0pt}{}{r}{\ell} \sum_{i=0}^{n-r+\ell}
   \binom{n-r+\ell}{i} \frac{(-q)^{n-r-\ell} q^{-i}}{(i+1)^k}$ instead of
   $\sum_{\ell=1}^{r} (-1)^n \genfrac{[}{]}{0pt}{}{r}{\ell} \sum_{i=0}^{n-r+\ell}
   \binom{n-r+\ell}{i} \frac{q^{n-r+\ell-i}}{(i+1)^k}$
   (`sum_rStirlingSecond_mul_polyCauchySecond_poly` and
   `sum_rStirlingSecond_mul_polyCauchySecondPoly`). The printed formula fails at
   $(n, r, k, q) = (1, 1, 1, 1)$ ($-3/2 \ne 0$,
   `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_one`) and at
   $(n, r, k, q) = (2, 2, 1, 2)$ ($53/6 \ne 5/8$,
   `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_two`).
-/

@[expose] public section

namespace Papers.arxiv_2103_15291

open Finset PaperLib
open scoped Polynomial

/-! ### Private combinatorial and cast helpers -/

private lemma stirlingFirst_zero_right_of_one_le {n : ℕ} (hn : 1 ≤ n) : n.stirlingFirst 0 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Nat.stirlingFirst_succ_zero d

private lemma sum_range_succ_eq_sum_Icc_of_zero {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ m ∈ Finset.range (n + 1), f m = ∑ m ∈ Finset.Icc 1 n, f m := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), hf0, zero_add]

private lemma sum_Icc_one_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ ℓ ∈ Finset.Icc 1 1, f ℓ = f 1 := by
  simp

private lemma sum_Icc_one_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ ℓ ∈ Finset.Icc 1 2, f ℓ = f 1 + f 2 := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_Icc_one_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ ℓ ∈ Finset.Icc 1 3, f ℓ = f 1 + f 2 + f 3 := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]

private lemma sum_Icc_one_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ ℓ ∈ Finset.Icc 1 4, f ℓ = f 1 + f 2 + f 3 + f 4 := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, ← add_assoc]

private lemma natCast_sub_add_one {R : Type*} [AddGroupWithOne R] {n r : ℕ} (hrn : r ≤ n)
    (ℓ : ℕ) : (((n - r + ℓ : ℕ) : R) + 1) = (n : R) - (r : R) + (ℓ : R) + 1 := by
  rw [Nat.cast_add, Nat.cast_sub hrn]

private lemma eq_and_eq_and_ne {α : Type*} {x a y b : α} (hx : x = a) (hy : y = b)
    (hab : a ≠ b) : x = a ∧ y = b ∧ x ≠ y := by
  subst hx hy
  exact ⟨rfl, rfl, hab⟩

private lemma sum_range_rStirlingSecond_succ_mul_eq_sum_Icc {R : Type*} [Semiring R] (n r : ℕ)
    (g : ℕ → R) :
    ∑ j ∈ Finset.range (n + 1), (Nat.rStirlingSecond r (n + 1) (j + 1) : R) * g j =
      ∑ j ∈ Finset.Icc (r - 1) n, (Nat.rStirlingSecond r (n + 1) (j + 1) : R) * g j := by
  refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hnot ↦ ?_).symm
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  · have hlt : j + 1 < r := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hj hnot
      omega
    rw [Nat.rStirlingSecond_eq_zero_of_lt_right hlt, Nat.cast_zero, zero_mul]

private lemma eq_sum_rStirlingFirst_of_sum_rStirlingSecond {R : Type*} [CommRing R] {r n : ℕ}
    (hrn : r ≤ n) (a b : ℕ → R)
    (hfwd : ∀ m ∈ Finset.Icc r n,
      ∑ j ∈ Finset.Icc r m, (Nat.rStirlingSecond r m j : R) * a j = b m) :
    a n = ∑ j ∈ Finset.Icc r n, (-1 : R) ^ (n - j) * (Nat.rStirlingFirst r n j : R) * b j := by
  have hinv := (Nat.rStirling_inversion_iff r n a b).mp
    (fun m hm ↦ by simpa [nsmul_eq_mul] using (hfwd m hm).symm) n
    (Finset.mem_Icc.mpr ⟨hrn, le_rfl⟩)
  rw [hinv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, smul_eq_mul, Nat.signedRStirlingFirst_def]
  push_cast
  rfl

private lemma eq_sum_rStirlingFirst_succ_of_sum_rStirlingSecond_succ {R : Type*} [CommRing R]
    {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n + 1) (a b : ℕ → R)
    (hfwd : ∀ m ∈ Finset.Icc (r - 1) n,
      ∑ j ∈ Finset.Icc (r - 1) m, (Nat.rStirlingSecond r (m + 1) (j + 1) : R) * a j = b m) :
    a n =
      ∑ j ∈ Finset.Icc (r - 1) n,
        (-1 : R) ^ (n - j) * (Nat.rStirlingFirst r (n + 1) (j + 1) : R) * b j := by
  have hinv := (Nat.rStirling_succ_inversion_iff hr n a b).mp
    (fun m hm ↦ by simpa [nsmul_eq_mul] using (hfwd m hm).symm) n
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [hinv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, smul_eq_mul, Nat.signedRStirlingFirst_def,
    Nat.succ_sub_succ_eq_sub]
  push_cast
  rfl

/-! ### Unshifted and shifted $r$-Stirling transforms of poly-Cauchy numbers of the first kind -/

section PolyCauchyFirstTransforms

/-- Unshifted $r$-Stirling transform of the poly-Cauchy numbers of the first kind: for integers
$1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)} =
\sum_{\ell=1}^{r} \frac{(-1)^{r - \ell}}{(n - r + \ell + 1)^k}
\genfrac{[}{]}{0pt}{}{r}{\ell}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirst {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ) * polyCauchyFirst k j =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - ℓ) / ((n - r + ℓ + 1 : ℚ) ^ k) * (r.stirlingFirst ℓ : ℚ) := by
  have hlhs :
      ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ) * polyCauchyFirst k j =
        ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ) *
          ∑ m ∈ Finset.Icc 1 j,
            (-1 : ℚ) ^ (j - m) * (j.stirlingFirst m : ℚ) * (1 / ((m + 1 : ℚ) ^ k)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [polyCauchyFirst_eq_sum_Icc k (hr.trans (Finset.mem_Icc.mp hj).1)]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hlhs, sum_rStirlingSecond_mul_alternating_stirlingFirst hr hrn]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [natCast_sub_add_one hrn]
  ring

/-- Specialization at $r = 1$ ($n \ge 1$):
$\sum_{j=1}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j} c_j^{(k)} = \frac{1}{(n + 1)^k}$. -/
theorem sum_Icc_stirlingSecond_mul_polyCauchyFirst {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc 1 n, (n.stirlingSecond j : ℚ) * polyCauchyFirst k j =
      1 / ((n + 1 : ℚ) ^ k) := by
  have h := sum_rStirlingSecond_mul_polyCauchyFirst le_rfl hn k
  have hlhs :
      ∑ j ∈ Finset.Icc 1 n, (n.stirlingSecond j : ℚ) * polyCauchyFirst k j =
        ∑ j ∈ Finset.Icc 1 n, (Nat.rStirlingSecond 1 n j : ℚ) * polyCauchyFirst k j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Nat.rStirlingSecond_one_left hn (Finset.mem_Icc.mp hj).1]
  rw [hlhs, h, sum_Icc_one_one, (by decide : Nat.stirlingFirst 1 1 = 1)]
  norm_num

/-- Specialization at $r = 2$ ($n \ge 2$):
$\sum_{j=2}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_2 c_j^{(k)} =
-\frac{1}{n^k} + \frac{1}{(n + 1)^k}$. -/
theorem sum_rStirlingSecond_two_mul_polyCauchyFirst {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc 2 n, (Nat.rStirlingSecond 2 n j : ℚ) * polyCauchyFirst k j =
      -1 / (n : ℚ) ^ k + 1 / (n + 1 : ℚ) ^ k := by
  rw [sum_rStirlingSecond_mul_polyCauchyFirst (by decide : 1 ≤ 2) hn k, sum_Icc_one_two,
    (by decide : Nat.stirlingFirst 2 1 = 1), (by decide : Nat.stirlingFirst 2 2 = 1)]
  norm_num
  ring_nf

/-- Specialization at $r = 3$ ($n \ge 3$):
$\sum_{j=3}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_3 c_j^{(k)} =
\frac{2}{(n - 1)^k} - \frac{3}{n^k} + \frac{1}{(n + 1)^k}$. -/
theorem sum_rStirlingSecond_three_mul_polyCauchyFirst {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc 3 n, (Nat.rStirlingSecond 3 n j : ℚ) * polyCauchyFirst k j =
      2 / (n - 1 : ℚ) ^ k - 3 / (n : ℚ) ^ k + 1 / (n + 1 : ℚ) ^ k := by
  rw [sum_rStirlingSecond_mul_polyCauchyFirst (by decide : 1 ≤ 3) hn k, sum_Icc_one_three,
    (by decide : Nat.stirlingFirst 3 1 = 2), (by decide : Nat.stirlingFirst 3 2 = 3),
    (by decide : Nat.stirlingFirst 3 3 = 1)]
  norm_num
  ring_nf

/-- Specialization at $r = 4$ ($n \ge 4$):
$\sum_{j=4}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_4 c_j^{(k)} =
-\frac{6}{(n - 2)^k} + \frac{11}{(n - 1)^k} - \frac{6}{n^k} + \frac{1}{(n + 1)^k}$. -/
theorem sum_rStirlingSecond_four_mul_polyCauchyFirst {n : ℕ} (hn : 4 ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc 4 n, (Nat.rStirlingSecond 4 n j : ℚ) * polyCauchyFirst k j =
      -6 / (n - 2 : ℚ) ^ k + 11 / (n - 1 : ℚ) ^ k - 6 / (n : ℚ) ^ k +
        1 / (n + 1 : ℚ) ^ k := by
  rw [sum_rStirlingSecond_mul_polyCauchyFirst (by decide : 1 ≤ 4) hn k, sum_Icc_one_four,
    (by decide : Nat.stirlingFirst 4 1 = 6), (by decide : Nat.stirlingFirst 4 2 = 11),
    (by decide : Nat.stirlingFirst 4 3 = 6), (by decide : Nat.stirlingFirst 4 4 = 1)]
  norm_num
  ring_nf

/-- Diagonal specialization at $n = r \ge 1$ recovering the unsigned Stirling expansion of
$c_r^{(k)}$ via $\genfrac{\{}{\}}{0pt}{}{r}{r}_r = 1$. -/
theorem sum_rStirlingSecond_self_mul_polyCauchyFirst {r : ℕ} (hr : 1 ≤ r) (k : ℤ) :
    ∑ j ∈ Finset.Icc r r, (Nat.rStirlingSecond r r j : ℚ) * polyCauchyFirst k j =
      polyCauchyFirst k r ∧
    polyCauchyFirst k r =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - ℓ) / ((ℓ + 1 : ℚ) ^ k) * (r.stirlingFirst ℓ : ℚ) := by
  have hlhs :
      ∑ j ∈ Finset.Icc r r, (Nat.rStirlingSecond r r j : ℚ) * polyCauchyFirst k j =
        polyCauchyFirst k r := by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.rStirlingSecond_self_self, Nat.cast_one,
      one_mul]
  refine ⟨hlhs, ?_⟩
  rw [← hlhs, sum_rStirlingSecond_mul_polyCauchyFirst hr le_rfl k]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sub_self, zero_add]

/-- Inverse $r$-Stirling expansion of $c_n^{(k)}$ for $1 \le r \le n$, together with its commuted
double-sum form:
$c_n^{(k)} = \sum_{i=r}^{n} (-1)^{n - i} \genfrac{[}{]}{0pt}{}{n}{i}_r
\sum_{\ell=1}^{r} \frac{(-1)^{r - \ell}}{(i - r + \ell + 1)^k} \genfrac{[}{]}{0pt}{}{r}{\ell} =
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=r}^{n} \frac{(-1)^{n - i}}{(i - r + \ell + 1)^k} \genfrac{[}{]}{0pt}{}{n}{i}_r$. -/
theorem polyCauchyFirst_eq_sum_rStirlingFirst {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ) :
    polyCauchyFirst k n =
      (∑ i ∈ Finset.Icc r n, (-1 : ℚ) ^ (n - i) * (Nat.rStirlingFirst r n i : ℚ) *
        ∑ ℓ ∈ Finset.Icc 1 r,
          (-1 : ℚ) ^ (r - ℓ) / ((i - r + ℓ + 1 : ℚ) ^ k) * (r.stirlingFirst ℓ : ℚ)) ∧
    (∑ i ∈ Finset.Icc r n, (-1 : ℚ) ^ (n - i) * (Nat.rStirlingFirst r n i : ℚ) *
        ∑ ℓ ∈ Finset.Icc 1 r,
          (-1 : ℚ) ^ (r - ℓ) / ((i - r + ℓ + 1 : ℚ) ^ k) * (r.stirlingFirst ℓ : ℚ)) =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
        ∑ i ∈ Finset.Icc r n,
          (-1 : ℚ) ^ (n - i) / ((i - r + ℓ + 1 : ℚ) ^ k) * (Nat.rStirlingFirst r n i : ℚ) := by
  refine ⟨eq_sum_rStirlingFirst_of_sum_rStirlingSecond hrn (polyCauchyFirst k) _ fun m hm ↦
    sum_rStirlingSecond_mul_polyCauchyFirst hr (Finset.mem_Icc.mp hm).1 k, ?_⟩
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Successor-shifted $r$-Stirling transform of the poly-Cauchy numbers of the first kind: for
$1 \le r \le n + 1$ and $k \in \mathbb{Z}$,
$\sum_{j=r-1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r c_j^{(k)} =
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n + \ell - r} \binom{n + \ell - r}{i} \frac{1}{(i + 1)^k}$. -/
theorem sum_rStirlingSecond_succ_mul_polyCauchyFirst {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n + 1)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) * polyCauchyFirst k j =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
        ∑ i ∈ Finset.range (n + ℓ - r + 1),
          ((n + ℓ - r).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k)) := by
  have hlhs :
      ∑ j ∈ Finset.Icc (r - 1) n,
          (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) * polyCauchyFirst k j =
        ∑ j ∈ Finset.Icc (r - 1) n, (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) *
          ∑ m ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j - m) * (j.stirlingFirst m : ℚ) * (1 / ((m + 1 : ℚ) ^ k)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyCauchyFirst_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hlhs, sum_rStirlingSecond_succ_mul_alternating_stirlingFirst hr hrn]

/-- Inverse successor-shifted $r$-Stirling expansion of $c_n^{(k)}$ for $1 \le r \le n + 1$:
$c_n^{(k)} = \sum_{j=r-1}^{n} (-1)^{n - j} \genfrac{[}{]}{0pt}{}{n + 1}{j + 1}_r
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{j + \ell - r} \binom{j + \ell - r}{i} \frac{1}{(i + 1)^k}$. -/
theorem polyCauchyFirst_eq_sum_rStirlingFirst_succ {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n + 1)
    (k : ℤ) :
    polyCauchyFirst k n =
      ∑ j ∈ Finset.Icc (r - 1) n,
        (-1 : ℚ) ^ (n - j) * (Nat.rStirlingFirst r (n + 1) (j + 1) : ℚ) *
          ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
            ∑ i ∈ Finset.range (j + ℓ - r + 1),
              ((j + ℓ - r).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k)) := by
  exact eq_sum_rStirlingFirst_succ_of_sum_rStirlingSecond_succ hr hrn (polyCauchyFirst k) _
    fun m hm ↦ sum_rStirlingSecond_succ_mul_polyCauchyFirst hr
      (by have := (Finset.mem_Icc.mp hm).1; omega) k

/-- Classical successor-shifted Stirling transform of $c_j^{(k)}$ ($r = 1$):
$\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1} c_j^{(k)} =
\sum_{i=0}^{n} \binom{n}{i} \frac{1}{(i + 1)^k}$. -/
theorem sum_stirlingSecond_succ_mul_polyCauchyFirst (n : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (n + 1), ((n + 1).stirlingSecond (j + 1) : ℚ) * polyCauchyFirst k j =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k)) := by
  have hlhs :
      ∑ j ∈ Finset.range (n + 1), ((n + 1).stirlingSecond (j + 1) : ℚ) * polyCauchyFirst k j =
        ∑ j ∈ Finset.Icc (1 - 1) n,
          (Nat.rStirlingSecond 1 (n + 1) (j + 1) : ℚ) * polyCauchyFirst k j := by
    rw [← sum_range_rStirlingSecond_succ_mul_eq_sum_Icc n 1]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Nat.rStirlingSecond_one_left (Nat.succ_pos n) (Nat.succ_pos j)]
  rw [hlhs, sum_rStirlingSecond_succ_mul_polyCauchyFirst le_rfl (Nat.succ_pos n) k,
    sum_Icc_one_one, (by decide : Nat.stirlingFirst 1 1 = 1), Nat.add_sub_cancel]
  simp

/-- Closed form of the weighted binomial-reciprocal polynomial sum over any field $K$ of
characteristic zero: for every $m \in \mathbb{N}$ and $q \in K$,
$\sum_{i=0}^{m} \binom{m}{i} \frac{q^{m - i}}{i + 1} =
\frac{(q + 1)^{m + 1} - q^{m + 1}}{m + 1}$. -/
theorem sum_choose_mul_pow_div_succ {K : Type*} [Field K] [CharZero K] (m : ℕ) (q : K) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : K) * (q ^ (m - i) / (i + 1 : K)) =
      ((q + 1) ^ (m + 1) - q ^ (m + 1)) / (m + 1 : K) := by
  have hm1 : (m + 1 : K) ≠ 0 := mod_cast Nat.succ_ne_zero m
  rw [eq_div_iff hm1, Finset.sum_mul]
  have hterm :
      ∑ i ∈ Finset.range (m + 1),
          (m.choose i : K) * (q ^ (m - i) / (i + 1 : K)) * (m + 1 : K) =
        ∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : K) * q ^ (m - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : (i + 1 : K) ≠ 0 := mod_cast Nat.succ_ne_zero i
    have hch : (m + 1 : K) * (m.choose i : K) =
        ((m + 1).choose (i + 1) : K) * (i + 1 : K) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m i
    calc
      (m.choose i : K) * (q ^ (m - i) / (i + 1 : K)) * (m + 1 : K)
          = ((m + 1 : K) * (m.choose i : K)) * q ^ (m - i) / (i + 1 : K) := by ring
      _ = ((m + 1).choose (i + 1) : K) * q ^ (m - i) := by
          rw [hch, mul_right_comm, mul_div_cancel_right₀ _ hi1]
  rw [hterm]
  have hbinom := add_pow (1 : K) q (m + 1)
  rw [Finset.sum_range_succ' _ (m + 1)] at hbinom
  simp only [pow_zero, one_pow, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.succ_sub_succ_eq_sub] at hbinom
  rw [add_comm q 1, hbinom, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Binomial-reciprocal sum identity in $\mathbb{Q}$: for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m} \frac{\binom{m}{i}}{i + 1} = \frac{2^{m + 1} - 1}{m + 1}$. -/
theorem sum_choose_div_succ (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) / (i + 1 : ℚ) =
      (2 ^ (m + 1) - 1 : ℚ) / (m + 1 : ℚ) := by
  have h := sum_choose_mul_pow_div_succ (K := ℚ) m 1
  rw [show (1 : ℚ) + 1 = 2 by norm_num, one_pow] at h
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  rw [one_pow, mul_one_div]

private lemma sum_choose_mul_one_div_zpow_one (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ (1 : ℤ))) =
      (2 ^ (m + 1) - 1 : ℚ) / (m + 1 : ℚ) := by
  rw [← sum_choose_div_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zpow_one, mul_one_div]

/-- Successor-shifted Stirling transform of the classical Cauchy numbers at $r = 1$:
$\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1} c_j = \frac{2^{n + 1} - 1}{n + 1}$. -/
theorem sum_stirlingSecond_succ_mul_cauchyFirst (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((n + 1).stirlingSecond (j + 1) : ℚ) * cauchyFirst j =
      (2 ^ (n + 1) - 1 : ℚ) / (n + 1 : ℚ) := by
  simp_rw [cauchyFirst_def]
  rw [sum_stirlingSecond_succ_mul_polyCauchyFirst, sum_choose_mul_one_div_zpow_one]

/-- Successor-shifted $2$-Stirling transform of the classical Cauchy numbers for $n \ge 1$:
$\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_2 c_j =
-\frac{2^n - 1}{n} + \frac{2^{n + 1} - 1}{n + 1}$. -/
theorem sum_rStirlingSecond_two_succ_mul_cauchyFirst {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (Nat.rStirlingSecond 2 (n + 1) (j + 1) : ℚ) * cauchyFirst j =
      -(2 ^ n - 1 : ℚ) / (n : ℚ) + (2 ^ (n + 1) - 1 : ℚ) / (n + 1 : ℚ) := by
  have hrn : 2 ≤ n + 1 := by omega
  rw [sum_range_rStirlingSecond_succ_mul_eq_sum_Icc]
  simp_rw [cauchyFirst_def]
  rw [sum_rStirlingSecond_succ_mul_polyCauchyFirst (by decide : 1 ≤ 2) hrn 1, sum_Icc_one_two,
    (by decide : Nat.stirlingFirst 2 1 = 1), (by decide : Nat.stirlingFirst 2 2 = 1),
    show n + 1 - 2 = n - 1 by omega, show n + 2 - 2 = n by omega,
    sum_choose_mul_one_div_zpow_one (n - 1), sum_choose_mul_one_div_zpow_one n,
    Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one]
  norm_num
  ring

/-- Successor-shifted $3$-Stirling transform of the classical Cauchy numbers for $n \ge 2$:
$\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_3 c_j =
\frac{2 (2^{n - 1} - 1)}{n - 1} - \frac{3 (2^n - 1)}{n} + \frac{2^{n + 1} - 1}{n + 1}$. -/
theorem sum_rStirlingSecond_three_succ_mul_cauchyFirst {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (Nat.rStirlingSecond 3 (n + 1) (j + 1) : ℚ) * cauchyFirst j =
      2 * (2 ^ (n - 1) - 1 : ℚ) / (n - 1 : ℚ) - 3 * (2 ^ n - 1 : ℚ) / (n : ℚ) +
        (2 ^ (n + 1) - 1 : ℚ) / (n + 1 : ℚ) := by
  have hrn : 3 ≤ n + 1 := by omega
  have hn1 : 1 ≤ n := by omega
  rw [sum_range_rStirlingSecond_succ_mul_eq_sum_Icc]
  simp_rw [cauchyFirst_def]
  rw [sum_rStirlingSecond_succ_mul_polyCauchyFirst (by decide : 1 ≤ 3) hrn 1, sum_Icc_one_three,
    (by decide : Nat.stirlingFirst 3 1 = 2), (by decide : Nat.stirlingFirst 3 2 = 3),
    (by decide : Nat.stirlingFirst 3 3 = 1),
    show n + 1 - 3 = n - 2 by omega, show n + 2 - 3 = n - 1 by omega,
    show n + 3 - 3 = n by omega,
    sum_choose_mul_one_div_zpow_one (n - 2), sum_choose_mul_one_div_zpow_one (n - 1),
    sum_choose_mul_one_div_zpow_one n,
    show n - 2 + 1 = n - 1 by omega, Nat.sub_add_cancel hn1,
    Nat.cast_sub hn, Nat.cast_sub hn1]
  norm_num
  ring

/-- Three-step boundary derivation at $n = r - 1$ ($r \ge 1$): specializing the successor-shifted
$r$-Stirling transform at $n = r - 1$, interchanging the double sum, and applying the alternating
binomial-Stirling identity recovers the explicit unsigned Stirling expansion of
$c_{r - 1}^{(k)}$. -/
theorem polyCauchyFirst_pred_derivation {r : ℕ} (hr : 1 ≤ r) (k : ℤ) :
    polyCauchyFirst k (r - 1) =
      (∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
        ∑ i ∈ Finset.range ℓ, ((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k))) ∧
    (∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
        ∑ i ∈ Finset.range ℓ, ((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k))) =
      (∑ i ∈ Finset.range r, (1 / ((i + 1 : ℚ) ^ k)) *
        ∑ ℓ ∈ Finset.Icc (i + 1) r,
          (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) * ((ℓ - 1).choose i : ℚ)) ∧
    (∑ i ∈ Finset.range r, (1 / ((i + 1 : ℚ) ^ k)) *
        ∑ ℓ ∈ Finset.Icc (i + 1) r,
          (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) * ((ℓ - 1).choose i : ℚ)) =
      ∑ i ∈ Finset.range r,
        (-1 : ℚ) ^ (r - 1 - i) / ((i + 1 : ℚ) ^ k) * ((r - 1).stirlingFirst i : ℚ) := by
  have hrn : r ≤ r - 1 + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hth2 := sum_rStirlingSecond_succ_mul_polyCauchyFirst hr hrn k
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_add_cancel hr,
      Nat.rStirlingSecond_self_self, Nat.cast_one, one_mul] at hth2
    rw [hth2]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
    rw [show r - 1 + ℓ - r = ℓ - 1 by omega, show ℓ - 1 + 1 = ℓ by omega]
  · have hext :
        (∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
            ∑ i ∈ Finset.range ℓ, ((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k))) =
          ∑ ℓ ∈ Finset.Icc 1 r, ∑ i ∈ Finset.range r,
            (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
              (((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k))) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      obtain ⟨_, hℓr⟩ := Finset.mem_Icc.mp hℓ
      rw [Finset.mul_sum]
      refine Finset.sum_subset (Finset.range_mono hℓr) fun i _ hnot ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hnot; omega)]
      simp
    rw [hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hsub :
        ∑ ℓ ∈ Finset.Icc 1 r,
            (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
              (((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k))) =
          ∑ ℓ ∈ Finset.Icc (i + 1) r,
            (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
              (((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ k))) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.succ_le_succ (Nat.zero_le i)))
        fun ℓ hℓ hnot ↦ ?_).symm
      have hlt : ℓ - 1 < i := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hℓ hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    rw [hsub]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r - 1 := by have := Finset.mem_range.mp hi; omega
    have hid := congrArg (Int.castRingHom ℚ)
      (sum_neg_one_pow_stirlingFirst_mul_choose_pred hr hir)
    simp only [eq_intCast, map_sum, map_mul, map_pow, map_neg, map_one, Int.cast_natCast] at hid
    rw [hid]
    ring

/-- Concrete witness at $r = 1$, $k = 1$ showing that replacing the outer summation range
$\sum_{\ell=1}^{r}$ by $\sum_{\ell=0}^{r - 1}$ in the $n = r - 1$ boundary formula yields $0$
instead of $c_0^{(1)} = 1$. -/
theorem polyCauchyFirst_pred_printed_range_counterexample :
    polyCauchyFirst 1 (1 - 1) = 1 ∧
      (∑ ℓ ∈ Finset.range (1 - 1 + 1), (-1 : ℚ) ^ (1 - ℓ) * (Nat.stirlingFirst 1 ℓ : ℚ) *
        ∑ i ∈ Finset.range ℓ, ((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ (1 : ℤ)))) = 0 ∧
      polyCauchyFirst 1 (1 - 1) ≠
        ∑ ℓ ∈ Finset.range (1 - 1 + 1), (-1 : ℚ) ^ (1 - ℓ) * (Nat.stirlingFirst 1 ℓ : ℚ) *
          ∑ i ∈ Finset.range ℓ, ((ℓ - 1).choose i : ℚ) * (1 / ((i + 1 : ℚ) ^ (1 : ℤ))) := by
  exact eq_and_eq_and_ne (by simp) (by simp [Nat.stirlingFirst]) (by norm_num)

end PolyCauchyFirstTransforms

/-! ### Unshifted and shifted $r$-Stirling transforms of poly-Cauchy numbers of the second kind -/

section PolyCauchySecondTransforms

/-- Unshifted $r$-Stirling transform of the poly-Cauchy numbers of the second kind: for integers
$1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)} =
\sum_{\ell=1}^{r} \frac{(-1)^n}{(n - r + \ell + 1)^k} \genfrac{[}{]}{0pt}{}{r}{\ell}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ) * polyCauchySecond k j =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ n / ((n - r + ℓ + 1 : ℚ) ^ k) * (r.stirlingFirst ℓ : ℚ) := by
  have hlhs :
      ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ) * polyCauchySecond k j =
        ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ) *
          ∑ m ∈ Finset.Icc 1 j,
            (-1 : ℚ) ^ j * (j.stirlingFirst m : ℚ) * (1 / ((m + 1 : ℚ) ^ k)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [polyCauchySecond_eq_sum_Icc k (hr.trans (Finset.mem_Icc.mp hj).1)]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hlhs, sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst hr hrn]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [natCast_sub_add_one hrn]
  ring

/-- Inverse $r$-Stirling expansion of $\widehat{c}_n^{(k)}$ for $1 \le r \le n$:
$\widehat{c}_n^{(k)} = \sum_{i=r}^{n} (-1)^{n - i} \genfrac{[}{]}{0pt}{}{n}{i}_r
\sum_{\ell=1}^{r} \frac{(-1)^i}{(i - r + \ell + 1)^k} \genfrac{[}{]}{0pt}{}{r}{\ell}$. -/
theorem polyCauchySecond_eq_sum_rStirlingFirst {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ) :
    polyCauchySecond k n =
      ∑ i ∈ Finset.Icc r n, (-1 : ℚ) ^ (n - i) * (Nat.rStirlingFirst r n i : ℚ) *
        ∑ ℓ ∈ Finset.Icc 1 r,
          (-1 : ℚ) ^ i / ((i - r + ℓ + 1 : ℚ) ^ k) * (r.stirlingFirst ℓ : ℚ) := by
  exact eq_sum_rStirlingFirst_of_sum_rStirlingSecond hrn (polyCauchySecond k) _ fun m hm ↦
    sum_rStirlingSecond_mul_polyCauchySecond hr (Finset.mem_Icc.mp hm).1 k

/-- Successor-shifted $r$-Stirling transform of the poly-Cauchy numbers of the second kind: for
$1 \le r \le n + 1$ and $k \in \mathbb{Z}$,
$\sum_{j=r-1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \widehat{c}_j^{(k)} =
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n + \ell - r} \binom{n + \ell - r}{i} \frac{(-1)^i}{(i + 1)^k}$. -/
theorem sum_rStirlingSecond_succ_mul_polyCauchySecond {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n + 1)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) * polyCauchySecond k j =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
        ∑ i ∈ Finset.range (n + ℓ - r + 1),
          ((n + ℓ - r).choose i : ℚ) * ((-1 : ℚ) ^ i / ((i + 1 : ℚ) ^ k)) := by
  have hlhs :
      ∑ j ∈ Finset.Icc (r - 1) n,
          (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) * polyCauchySecond k j =
        ∑ j ∈ Finset.Icc (r - 1) n, (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) *
          ∑ m ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ j * (j.stirlingFirst m : ℚ) * (1 / ((m + 1 : ℚ) ^ k)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyCauchySecond_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hlhs, sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst hr hrn]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Inverse successor-shifted $r$-Stirling expansion of $\widehat{c}_n^{(k)}$ for
$1 \le r \le n + 1$:
$\widehat{c}_n^{(k)} = \sum_{j=r-1}^{n} (-1)^{n - j} \genfrac{[}{]}{0pt}{}{n + 1}{j + 1}_r
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{j + \ell - r} \binom{j + \ell - r}{i} \frac{(-1)^i}{(i + 1)^k}$. -/
theorem polyCauchySecond_eq_sum_rStirlingFirst_succ {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n + 1)
    (k : ℤ) :
    polyCauchySecond k n =
      ∑ j ∈ Finset.Icc (r - 1) n,
        (-1 : ℚ) ^ (n - j) * (Nat.rStirlingFirst r (n + 1) (j + 1) : ℚ) *
          ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ) *
            ∑ i ∈ Finset.range (j + ℓ - r + 1),
              ((j + ℓ - r).choose i : ℚ) * ((-1 : ℚ) ^ i / ((i + 1 : ℚ) ^ k)) := by
  exact eq_sum_rStirlingFirst_succ_of_sum_rStirlingSecond_succ hr hrn (polyCauchySecond k) _
    fun m hm ↦ sum_rStirlingSecond_succ_mul_polyCauchySecond hr
      (by have := (Finset.mem_Icc.mp hm).1; omega) k

end PolyCauchySecondTransforms

/-! ### $r$-Stirling transforms of poly-Cauchy polynomials of both kinds -/

section PolyCauchyPolynomialTransforms

/-- Polynomial $r$-Stirling transform of the poly-Cauchy polynomials of the first kind in
$\mathbb{Q}[X]$: for $1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(X) =
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n - r + \ell} \frac{\binom{n - r + \ell}{i}}{(i + 1)^k} X^{n - r + \ell - i}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirst_poly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n,
        Polynomial.C (Nat.rStirlingSecond r n j : ℚ) * polyCauchyFirstQPoly k j =
      ∑ ℓ ∈ Finset.Icc 1 r,
        Polynomial.C ((-1 : ℚ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℚ)) *
          ∑ i ∈ Finset.range (n - r + ℓ + 1),
            Polynomial.C (((n - r + ℓ).choose i : ℚ) / ((i + 1 : ℚ) ^ k)) *
              Polynomial.X ^ (n - r + ℓ - i) := by
  let F : ℕ → ℚ[X] := fun m ↦
    ∑ i ∈ Finset.range (m + 1),
      Polynomial.C ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * Polynomial.X ^ (m - i)
  have hlhs :
      ∑ j ∈ Finset.Icc r n,
          Polynomial.C (Nat.rStirlingSecond r n j : ℚ) * polyCauchyFirstQPoly k j =
        ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ[X]) *
          ∑ m ∈ Finset.Icc 1 j, (-1 : ℚ[X]) ^ (j - m) * (j.stirlingFirst m : ℚ[X]) * F m := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := hr.trans (Finset.mem_Icc.mp hj).1
    rw [Polynomial.C_eq_natCast, polyCauchyFirstQPoly_def,
      sum_range_succ_eq_sum_Icc_of_zero hj1 _ (by
        simp [stirlingFirst_zero_right_of_one_le hj1])]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [F]
  rw [hlhs, sum_rStirlingSecond_mul_alternating_stirlingFirst hr hrn F]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [F]

/-- Real evaluation of the $r$-Stirling transform of the poly-Cauchy polynomials of the first kind:
for $1 \le r \le n$, $k \in \mathbb{Z}$, and $q \in \mathbb{R}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(q) =
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n - r + \ell} \binom{n - r + \ell}{i} \frac{q^{n - r + \ell - i}}{(i + 1)^k}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ)
    (q : ℝ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchyFirstPoly k j q =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) *
        ∑ i ∈ Finset.range (n - r + ℓ + 1),
          ((n - r + ℓ).choose i : ℝ) * (q ^ (n - r + ℓ - i) / ((i + 1 : ℝ) ^ k)) := by
  have heval := congrArg (Polynomial.aeval q)
    (sum_rStirlingSecond_mul_polyCauchyFirst_poly hr hrn k)
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    ← polyCauchyFirstPoly_def, eq_ratCast] at heval
  refine (Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl).trans
    (heval.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_))
  congr 1
  · push_cast
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring

/-- Unshifted inverse $r$-Stirling expansion of $c_n^{(k)}(q)$ for $1 \le r \le n$, $k \in
\mathbb{Z}$, and $q \in \mathbb{R}$:
$c_n^{(k)}(q) = \sum_{j=r}^{n} (-1)^{n - j} \genfrac{[}{]}{0pt}{}{n}{j}_r
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{j - r + \ell} \binom{j - r + \ell}{i} \frac{q^{j - r + \ell - i}}{(i + 1)^k}$. -/
theorem polyCauchyFirstPoly_eq_sum_rStirlingFirst {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ)
    (q : ℝ) :
    polyCauchyFirstPoly k n q =
      ∑ j ∈ Finset.Icc r n, (-1 : ℝ) ^ (n - j) * (Nat.rStirlingFirst r n j : ℝ) *
        ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) *
          ∑ i ∈ Finset.range (j - r + ℓ + 1),
            ((j - r + ℓ).choose i : ℝ) * (q ^ (j - r + ℓ - i) / ((i + 1 : ℝ) ^ k)) := by
  exact eq_sum_rStirlingFirst_of_sum_rStirlingSecond hrn (fun j ↦ polyCauchyFirstPoly k j q) _
    fun m hm ↦ sum_rStirlingSecond_mul_polyCauchyFirstPoly hr (Finset.mem_Icc.mp hm).1 k q

/-- Cauchy polynomial specialization at $k = 1$ ($1 \le r \le n$, $q \in \mathbb{R}$):
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(1)}(q) =
\sum_{\ell=1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\frac{(q + 1)^{n - r + \ell + 1} - q^{n - r + \ell + 1}}{n - r + \ell + 1}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_one_left {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (q : ℝ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchyFirstPoly 1 j q =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) *
        (((q + 1) ^ (n - r + ℓ + 1) - q ^ (n - r + ℓ + 1)) / (n - r + ℓ + 1 : ℝ)) := by
  rw [sum_rStirlingSecond_mul_polyCauchyFirstPoly hr hrn 1 q]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1
  simp only [zpow_one]
  rw [sum_choose_mul_pow_div_succ (K := ℝ) (n - r + ℓ) q, natCast_sub_add_one hrn]

/-- Specialization at $q = 0$ recovering the unshifted $r$-Stirling transform of $c_j^{(k)}$ over
$\mathbb{R}$: for $1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(0) =
\sum_{\ell=1}^{r} \frac{(-1)^{r - \ell}}{(n - r + \ell + 1)^k}
\genfrac{[}{]}{0pt}{}{r}{\ell}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_zero {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchyFirstPoly k j 0 =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (r - ℓ) / ((n - r + ℓ + 1 : ℝ) ^ k) * (r.stirlingFirst ℓ : ℝ) := by
  simp_rw [polyCauchyFirstPoly_zero]
  have hq := congrArg (Rat.castHom ℝ) (sum_rStirlingSecond_mul_polyCauchyFirst hr hrn k)
  simpa [eq_ratCast] using hq

/-- Specialization at $q = 1$ bridging the unshifted polynomial $r$-Stirling transform of
$c_j^{(k)}(1)$ to the successor-shifted $r$-Stirling transform of $c_j^{(k)}$: for $1 \le r \le n$
and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(1) =
\sum_{j=r-1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r c_j^{(k)}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_one {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchyFirstPoly k j 1 =
      ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) * (polyCauchyFirst k j : ℝ) := by
  rw [sum_rStirlingSecond_mul_polyCauchyFirstPoly hr hrn k 1]
  have hth2 := congrArg (Rat.castHom ℝ)
    (sum_rStirlingSecond_succ_mul_polyCauchyFirst hr (Nat.le_succ_of_le hrn) k)
  simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_zpow, Rat.cast_add] at hth2
  rw [hth2]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hidx : n - r + ℓ = n + ℓ - r := by omega
  rw [hidx]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow]

/-- Counterexample at $(n, r, k, q) = (2, 2, 1, -1)$ showing that the unshifted exponent
$q^{n - i}$ in the inner binomial sum evaluates to $-1/6$, whereas
$\sum_{j=2}^{2} \genfrac{\{}{\}}{0pt}{}{2}{j}_2 c_j^{(1)}(-1) = 5/6$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_neg_one :
    (∑ j ∈ Finset.Icc 2 2, (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j (-1)) =
      5 / 6 ∧
    (∑ ℓ ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 - ℓ) * (Nat.stirlingFirst 2 ℓ : ℝ) *
        ∑ i ∈ Finset.range (2 - 2 + ℓ + 1),
          ((2 - 2 + ℓ).choose i : ℝ) * ((-1 : ℝ) ^ (2 - i) / ((i + 1 : ℝ) ^ (1 : ℤ)))) =
      -1 / 6 ∧
    (∑ j ∈ Finset.Icc 2 2, (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j (-1)) ≠
      ∑ ℓ ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 - ℓ) * (Nat.stirlingFirst 2 ℓ : ℝ) *
        ∑ i ∈ Finset.range (2 - 2 + ℓ + 1),
          ((2 - 2 + ℓ).choose i : ℝ) * ((-1 : ℝ) ^ (2 - i) / ((i + 1 : ℝ) ^ (1 : ℤ))) := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [sum_rStirlingSecond_mul_polyCauchyFirstPoly_one_left (by decide : 1 ≤ 2) le_rfl (-1),
      sum_Icc_one_two, (by decide : Nat.stirlingFirst 2 1 = 1),
      (by decide : Nat.stirlingFirst 2 2 = 1)]
    norm_num
  · rw [sum_Icc_one_two, (by decide : Nat.stirlingFirst 2 1 = 1),
      (by decide : Nat.stirlingFirst 2 2 = 1)]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num

/-- Counterexample at $(n, r, k, q) = (2, 2, 1, 2)$ with positive parameter $q = 2 > 0$ showing
that the unshifted exponent $q^{n - i}$ evaluates to $4/3$, whereas
$\sum_{j=2}^{2} \genfrac{\{}{\}}{0pt}{}{2}{j}_2 c_j^{(1)}(2) = 23/6$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_two :
    (∑ j ∈ Finset.Icc 2 2, (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j 2) =
      23 / 6 ∧
    (∑ ℓ ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 - ℓ) * (Nat.stirlingFirst 2 ℓ : ℝ) *
        ∑ i ∈ Finset.range (2 - 2 + ℓ + 1),
          ((2 - 2 + ℓ).choose i : ℝ) * ((2 : ℝ) ^ (2 - i) / ((i + 1 : ℝ) ^ (1 : ℤ)))) =
      4 / 3 ∧
    (∑ j ∈ Finset.Icc 2 2, (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j 2) ≠
      ∑ ℓ ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 - ℓ) * (Nat.stirlingFirst 2 ℓ : ℝ) *
        ∑ i ∈ Finset.range (2 - 2 + ℓ + 1),
          ((2 - 2 + ℓ).choose i : ℝ) * ((2 : ℝ) ^ (2 - i) / ((i + 1 : ℝ) ^ (1 : ℤ))) := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [sum_rStirlingSecond_mul_polyCauchyFirstPoly_one_left (by decide : 1 ≤ 2) le_rfl 2,
      sum_Icc_one_two, (by decide : Nat.stirlingFirst 2 1 = 1),
      (by decide : Nat.stirlingFirst 2 2 = 1)]
    norm_num
  · rw [sum_Icc_one_two, (by decide : Nat.stirlingFirst 2 1 = 1),
      (by decide : Nat.stirlingFirst 2 2 = 1)]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num

/-- Polynomial $r$-Stirling transform of the poly-Cauchy polynomials of the second kind in
$\mathbb{Q}[X]$: for $1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(X) =
\sum_{\ell=1}^{r} (-1)^n \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n - r + \ell} \frac{\binom{n - r + \ell}{i}}{(i + 1)^k} X^{n - r + \ell - i}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_poly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n,
        Polynomial.C (Nat.rStirlingSecond r n j : ℚ) * polyCauchySecondQPoly k j =
      ∑ ℓ ∈ Finset.Icc 1 r,
        Polynomial.C ((-1 : ℚ) ^ n * (r.stirlingFirst ℓ : ℚ)) *
          ∑ i ∈ Finset.range (n - r + ℓ + 1),
            Polynomial.C (((n - r + ℓ).choose i : ℚ) / ((i + 1 : ℚ) ^ k)) *
              Polynomial.X ^ (n - r + ℓ - i) := by
  let F : ℕ → ℚ[X] := fun m ↦
    ∑ i ∈ Finset.range (m + 1),
      Polynomial.C ((m.choose i : ℚ) / ((i + 1 : ℚ) ^ k)) * Polynomial.X ^ (m - i)
  have hlhs :
      ∑ j ∈ Finset.Icc r n,
          Polynomial.C (Nat.rStirlingSecond r n j : ℚ) * polyCauchySecondQPoly k j =
        ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℚ[X]) *
          ∑ m ∈ Finset.Icc 1 j, (-1 : ℚ[X]) ^ j * (j.stirlingFirst m : ℚ[X]) * F m := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := hr.trans (Finset.mem_Icc.mp hj).1
    rw [Polynomial.C_eq_natCast, polyCauchySecondQPoly_def,
      sum_range_succ_eq_sum_Icc_of_zero hj1 _ (by
        simp [stirlingFirst_zero_right_of_one_le hj1])]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [F]
  rw [hlhs, sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst hr hrn F]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [F]

/-- Real evaluation of the $r$-Stirling transform of the poly-Cauchy polynomials of the second
kind: for $1 \le r \le n$, $k \in \mathbb{Z}$, and $q \in \mathbb{R}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(q) =
\sum_{\ell=1}^{r} (-1)^n \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n - r + \ell} \binom{n - r + \ell}{i} \frac{q^{n - r + \ell - i}}{(i + 1)^k}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (k : ℤ)
    (q : ℝ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchySecondPoly k j q =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ n * (r.stirlingFirst ℓ : ℝ) *
        ∑ i ∈ Finset.range (n - r + ℓ + 1),
          ((n - r + ℓ).choose i : ℝ) * (q ^ (n - r + ℓ - i) / ((i + 1 : ℝ) ^ k)) := by
  have heval := congrArg (Polynomial.aeval q)
    (sum_rStirlingSecond_mul_polyCauchySecond_poly hr hrn k)
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    ← polyCauchySecondPoly_def, eq_ratCast] at heval
  refine (Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl).trans
    (heval.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_))
  congr 1
  · push_cast
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring

/-- Specialization at $q = 0$ recovering the unshifted $r$-Stirling transform of
$\widehat{c}_j^{(k)}$ over $\mathbb{R}$: for $1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(0) =
\sum_{\ell=1}^{r} \frac{(-1)^n}{(n - r + \ell + 1)^k} \genfrac{[}{]}{0pt}{}{r}{\ell}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_zero {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchySecondPoly k j 0 =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ n / ((n - r + ℓ + 1 : ℝ) ^ k) * (r.stirlingFirst ℓ : ℝ) := by
  simp_rw [polyCauchySecondPoly_zero]
  have hq := congrArg (Rat.castHom ℝ) (sum_rStirlingSecond_mul_polyCauchySecond hr hrn k)
  simpa [eq_ratCast] using hq

/-- Concrete witness at $(n, r, k) = (1, 1, 1)$ showing that for poly-Cauchy polynomials of the
second kind at $q = 1$, $\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(1) =
-3/2$ does not equal the successor-shifted transform
$\sum_{j=r-1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \widehat{c}_j^{(k)} = 1/2$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ :
    (∑ j ∈ Finset.Icc 1 1, (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j 1) =
      -3 / 2 ∧
    (∑ j ∈ Finset.Icc (1 - 1) 1,
        (Nat.rStirlingSecond 1 (1 + 1) (j + 1) : ℝ) * (polyCauchySecond 1 j : ℝ)) =
      1 / 2 ∧
    (∑ j ∈ Finset.Icc 1 1, (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j 1) ≠
      ∑ j ∈ Finset.Icc (1 - 1) 1,
        (Nat.rStirlingSecond 1 (1 + 1) (j + 1) : ℝ) * (polyCauchySecond 1 j : ℝ) := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [sum_rStirlingSecond_mul_polyCauchySecondPoly le_rfl le_rfl 1 1, sum_Icc_one_one,
      (by decide : Nat.stirlingFirst 1 1 = 1)]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num
  · have hq := congrArg (Rat.castHom ℝ)
      (sum_rStirlingSecond_succ_mul_polyCauchySecond le_rfl (by decide : 1 ≤ 1 + 1) 1)
    simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] at hq
    rw [hq, sum_Icc_one_one, (by decide : Nat.stirlingFirst 1 1 = 1)]
    simp only [Nat.sub_self, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num

private noncomputable def polyCauchySecondPosCoeff (n r i : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 r, (r.stirlingFirst ℓ : ℝ) * ((n - r + ℓ).choose i : ℝ)

private noncomputable def polyCauchySecondAltCoeff (n r i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ∑ ℓ ∈ Finset.Icc 1 r,
    (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) * ((n - r + ℓ).choose i : ℝ)

private lemma polyCauchySecondPosCoeff_nonneg (n r i : ℕ) : 0 ≤ polyCauchySecondPosCoeff n r i :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma sum_Icc_stirlingFirst_mul_neg_one_pow_sub_eq_zero {r : ℕ} (hr2 : 2 ≤ r) :
    ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) = 0 := by
  have heval : (ascPochhammer ℝ r).eval (-1 : ℝ) = 0 := by
    simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (by omega : 1 < r)
  rw [Polynomial.eval_eq_sum_range, ascPochhammer_natDegree] at heval
  simp_rw [coeff_ascPochhammer] at heval
  rw [sum_range_succ_eq_sum_Icc_of_zero (by omega : 1 ≤ r) _ (by
    rw [stirlingFirst_zero_right_of_one_le (by omega : 1 ≤ r), Nat.cast_zero, zero_mul])] at heval
  have hfactor :
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) =
        (-1 : ℝ) ^ r * ∑ ℓ ∈ Finset.Icc 1 r, (r.stirlingFirst ℓ : ℝ) * (-1 : ℝ) ^ ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓr : ℓ ≤ r := (Finset.mem_Icc.mp hℓ).2
    have hexp : (-1 : ℝ) ^ r * (-1 : ℝ) ^ ℓ = (-1 : ℝ) ^ (r - ℓ) := by
      calc
        (-1 : ℝ) ^ r * (-1 : ℝ) ^ ℓ = (-1 : ℝ) ^ (r + ℓ) := (pow_add (-1 : ℝ) r ℓ).symm
        _ = (-1 : ℝ) ^ ((r - ℓ) + 2 * ℓ) := by congr 1; omega
        _ = (-1 : ℝ) ^ (r - ℓ) * ((-1 : ℝ) ^ 2) ^ ℓ := by rw [pow_add, pow_mul]
        _ = (-1 : ℝ) ^ (r - ℓ) := by norm_num
    rw [← hexp]
    ring
  rw [hfactor, heval, mul_zero]

private lemma sum_rStirlingSecond_mul_polyCauchySecondPoly_one_eq {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (k : ℤ) :
    (∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchySecondPoly k j 1) =
      (-1 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1),
        polyCauchySecondPosCoeff n r i / ((i + 1 : ℝ) ^ k) := by
  rw [sum_rStirlingSecond_mul_polyCauchySecondPoly hr hrn k 1]
  have hext :
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ n * (r.stirlingFirst ℓ : ℝ) *
        ∑ i ∈ Finset.range (n - r + ℓ + 1),
          ((n - r + ℓ).choose i : ℝ) * ((1 : ℝ) ^ (n - r + ℓ - i) / ((i + 1 : ℝ) ^ k)) =
      ∑ ℓ ∈ Finset.Icc 1 r, ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ n *
          ((r.stirlingFirst ℓ : ℝ) * ((n - r + ℓ).choose i : ℝ) / ((i + 1 : ℝ) ^ k)) := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓr : ℓ ≤ r := (Finset.mem_Icc.mp hℓ).2
    have hsub :
        ∑ i ∈ Finset.range (n - r + ℓ + 1),
          ((n - r + ℓ).choose i : ℝ) * ((1 : ℝ) ^ (n - r + ℓ - i) / ((i + 1 : ℝ) ^ k)) =
        ∑ i ∈ Finset.range (n + 1),
          ((n - r + ℓ).choose i : ℝ) * ((1 : ℝ) ^ (n - r + ℓ - i) / ((i + 1 : ℝ) ^ k)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
      have hlt : n - r + ℓ < i := by
        rw [Finset.mem_range, not_lt] at hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow]
    ring
  rw [hext, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyCauchySecondPosCoeff, Finset.sum_div, Finset.mul_sum]

private lemma sum_rStirlingSecond_succ_mul_polyCauchySecond_real_eq {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (k : ℤ) :
    (∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) * (polyCauchySecond k j : ℝ)) =
      ∑ i ∈ Finset.range (n + 1), polyCauchySecondAltCoeff n r i / ((i + 1 : ℝ) ^ k) := by
  have hq := congrArg (Rat.castHom ℝ)
    (sum_rStirlingSecond_succ_mul_polyCauchySecond hr (by omega : r ≤ n + 1) k)
  simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_zpow, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_add] at hq
  rw [hq]
  have hext :
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) *
        ∑ i ∈ Finset.range (n + ℓ - r + 1),
          ((n + ℓ - r).choose i : ℝ) * ((-1 : ℝ) ^ i / ((i + 1 : ℝ) ^ k)) =
      ∑ ℓ ∈ Finset.Icc 1 r, ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ i *
          ((-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) * ((n - r + ℓ).choose i : ℝ))) /
          ((i + 1 : ℝ) ^ k) := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓr : ℓ ≤ r := (Finset.mem_Icc.mp hℓ).2
    have hidx : n + ℓ - r = n - r + ℓ := by omega
    rw [hidx]
    have hsub :
        ∑ i ∈ Finset.range (n - r + ℓ + 1),
          ((n - r + ℓ).choose i : ℝ) * ((-1 : ℝ) ^ i / ((i + 1 : ℝ) ^ k)) =
        ∑ i ∈ Finset.range (n + 1),
          ((n - r + ℓ).choose i : ℝ) * ((-1 : ℝ) ^ i / ((i + 1 : ℝ) ^ k)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
      have hlt : n - r + ℓ < i := by
        rw [Finset.mem_range, not_lt] at hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyCauchySecondAltCoeff, Finset.mul_sum, Finset.sum_div]

private lemma abs_polyCauchySecondAltCoeff_div_le (n r i : ℕ) (k : ℤ) :
    |polyCauchySecondAltCoeff n r i / ((i + 1 : ℝ) ^ k)| ≤
      polyCauchySecondPosCoeff n r i / ((i + 1 : ℝ) ^ k) := by
  have hden : 0 < (i + 1 : ℝ) ^ k := zpow_pos (by positivity) k
  rw [abs_div, abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [polyCauchySecondAltCoeff, polyCauchySecondPosCoeff, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]

/-- Universal non-coincidence at $q = 1$ for poly-Cauchy polynomials of the second kind: for all
integers $1 \le r \le n$ and $k \in \mathbb{Z}$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(1) \ne
\sum_{j=r-1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \widehat{c}_j^{(k)}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ_of_le {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * polyCauchySecondPoly k j 1 ≠
      ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) * (polyCauchySecond k j : ℝ) := by
  rw [sum_rStirlingSecond_mul_polyCauchySecondPoly_one_eq hr hrn k,
    sum_rStirlingSecond_succ_mul_polyCauchySecond_real_eq hr hrn k]
  intro heq
  have habs := congrArg abs heq
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
      div_nonneg (polyCauchySecondPosCoeff_nonneg n r i) (zpow_nonneg (by positivity) k))] at habs
  have hlt :
      |∑ i ∈ Finset.range (n + 1), polyCauchySecondAltCoeff n r i / ((i + 1 : ℝ) ^ k)| <
        ∑ i ∈ Finset.range (n + 1), polyCauchySecondPosCoeff n r i / ((i + 1 : ℝ) ^ k) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have hrange : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hn1 : n - 1 + 1 = n := by omega
      have h0_alt : polyCauchySecondAltCoeff n 1 0 / (((0 : ℕ) : ℝ) + 1) ^ k = 1 := by
        simp [polyCauchySecondAltCoeff, Nat.stirlingFirst_self]
      have h0_pos : polyCauchySecondPosCoeff n 1 0 / (((0 : ℕ) : ℝ) + 1) ^ k = 1 := by
        simp [polyCauchySecondPosCoeff, Nat.stirlingFirst_self]
      have h1_alt : polyCauchySecondAltCoeff n 1 1 / (((1 : ℕ) : ℝ) + 1) ^ k =
          -((n : ℝ) / (2 : ℝ) ^ k) := by
        rw [polyCauchySecondAltCoeff, sum_Icc_one_one, hn1]
        simp only [pow_one, Nat.sub_self, pow_zero, Nat.stirlingFirst_self, Nat.cast_one,
          Nat.choose_one_right, one_mul, mul_one, neg_mul]
        norm_num
        ring
      have h1_pos : polyCauchySecondPosCoeff n 1 1 / (((1 : ℕ) : ℝ) + 1) ^ k =
          (n : ℝ) / (2 : ℝ) ^ k := by
        rw [polyCauchySecondPosCoeff, sum_Icc_one_one, hn1]
        simp only [Nat.stirlingFirst_self, Nat.cast_one, Nat.choose_one_right, one_mul]
        norm_num
      rw [h0_alt, h0_pos, h1_alt, h1_pos, ← add_assoc, ← add_assoc]
      have hx : 0 < (n : ℝ) / (2 : ℝ) ^ k :=
        div_pos (Nat.cast_pos.mpr (by omega)) (zpow_pos (by norm_num) k)
      have hhead : |1 + -((n : ℝ) / (2 : ℝ) ^ k)| < 1 + (n : ℝ) / (2 : ℝ) ^ k := by
        rw [abs_lt]
        constructor <;> linarith
      have htail :
          |∑ i ∈ Finset.Icc 2 n, polyCauchySecondAltCoeff n 1 i / ((i + 1 : ℝ) ^ k)| ≤
            ∑ i ∈ Finset.Icc 2 n, polyCauchySecondPosCoeff n 1 i / ((i + 1 : ℝ) ^ k) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_polyCauchySecondAltCoeff_div_le n 1 i k)
      exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hhead htail)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      refine Finset.sum_lt_sum (fun i _ ↦ abs_polyCauchySecondAltCoeff_div_le n r i k)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      have hB0 : polyCauchySecondAltCoeff n r 0 = 0 := by
        simp only [polyCauchySecondAltCoeff, pow_zero, one_mul, Nat.choose_zero_right,
          Nat.cast_one, mul_one]
        exact sum_Icc_stirlingFirst_mul_neg_one_pow_sub_eq_zero hr2
      have hA0 : 0 < polyCauchySecondPosCoeff n r 0 := by
        have hle : (1 : ℝ) ≤ polyCauchySecondPosCoeff n r 0 := by
          have hterm :
              (r.stirlingFirst r : ℝ) * ((n - r + r).choose 0 : ℝ) ≤
                polyCauchySecondPosCoeff n r 0 :=
            Finset.single_le_sum
              (f := fun ℓ ↦ (r.stirlingFirst ℓ : ℝ) * ((n - r + ℓ).choose 0 : ℝ))
              (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
          simpa [Nat.stirlingFirst_self] using hterm
        linarith
      rw [hB0, zero_div, abs_zero]
      exact div_pos hA0 (zpow_pos (by positivity) k)
  linarith

/-- Counterexample at $(n, r, k, q) = (1, 1, 1, 1)$ showing that the printed outer range
$\sum_{\ell=0}^{r - 1}$ with $(-q)^{n - r - \ell} q^{-i}$ vanishes identically ($0$), whereas
$\sum_{j=1}^{1} \genfrac{\{}{\}}{0pt}{}{1}{j}_1 \widehat{c}_j^{(1)}(1) = -3/2$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_one :
    (∑ j ∈ Finset.Icc 1 1, (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j 1) =
      -3 / 2 ∧
    (∑ ℓ ∈ Finset.range 1, (-1 : ℝ) ^ (1 - ℓ) * (Nat.stirlingFirst 1 ℓ : ℝ) *
        ∑ i ∈ Finset.range (1 - 1 + ℓ + 1),
          ((1 - 1 + ℓ).choose i : ℝ) *
            ((-1 : ℝ) ^ ((1 : ℤ) - 1 - ℓ) * (1 : ℝ) ^ (-(i : ℤ)) / ((i + 1 : ℝ) ^ (1 : ℤ)))) =
      0 ∧
    (∑ j ∈ Finset.Icc 1 1, (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j 1) ≠
      ∑ ℓ ∈ Finset.range 1, (-1 : ℝ) ^ (1 - ℓ) * (Nat.stirlingFirst 1 ℓ : ℝ) *
        ∑ i ∈ Finset.range (1 - 1 + ℓ + 1),
          ((1 - 1 + ℓ).choose i : ℝ) *
            ((-1 : ℝ) ^ ((1 : ℤ) - 1 - ℓ) * (1 : ℝ) ^ (-(i : ℤ)) / ((i + 1 : ℝ) ^ (1 : ℤ))) := by
  exact eq_and_eq_and_ne sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ.1
    (by simp [Nat.stirlingFirst]) (by norm_num)

/-- Counterexample at $(n, r, k, q) = (2, 2, 1, 2)$ showing that even for $r = 2 > 1$ and $q = 2 >
0$, the printed sum $\sum_{\ell=0}^{r - 1} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{i=0}^{n - r + \ell} \binom{n - r + \ell}{i} \frac{(-q)^{n - r - \ell} q^{-i}}{(i + 1)^k}$
evaluates to $5/8$, whereas
$\sum_{j=2}^{2} \genfrac{\{}{\}}{0pt}{}{2}{j}_2 \widehat{c}_j^{(1)}(2) = 53/6$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_two :
    (∑ j ∈ Finset.Icc 2 2, (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchySecondPoly 1 j 2) =
      53 / 6 ∧
    (∑ ℓ ∈ Finset.range 2, (-1 : ℝ) ^ (2 - ℓ) * (Nat.stirlingFirst 2 ℓ : ℝ) *
        ∑ i ∈ Finset.range (2 - 2 + ℓ + 1),
          ((2 - 2 + ℓ).choose i : ℝ) *
            ((-2 : ℝ) ^ ((2 : ℤ) - 2 - ℓ) * (2 : ℝ) ^ (-(i : ℤ)) / ((i + 1 : ℝ) ^ (1 : ℤ)))) =
      5 / 8 ∧
    (∑ j ∈ Finset.Icc 2 2, (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchySecondPoly 1 j 2) ≠
      ∑ ℓ ∈ Finset.range 2, (-1 : ℝ) ^ (2 - ℓ) * (Nat.stirlingFirst 2 ℓ : ℝ) *
        ∑ i ∈ Finset.range (2 - 2 + ℓ + 1),
          ((2 - 2 + ℓ).choose i : ℝ) *
            ((-2 : ℝ) ^ ((2 : ℤ) - 2 - ℓ) * (2 : ℝ) ^ (-(i : ℤ)) / ((i + 1 : ℝ) ^ (1 : ℤ))) := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [sum_rStirlingSecond_mul_polyCauchySecondPoly (by decide : 1 ≤ 2) le_rfl 1 2,
      sum_Icc_one_two, (by decide : Nat.stirlingFirst 2 1 = 1),
      (by decide : Nat.stirlingFirst 2 2 = 1)]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, zero_add,
      Nat.stirlingFirst, Nat.choose]
    norm_num

end PolyCauchyPolynomialTransforms

end Papers.arxiv_2103_15291
