module

public import PaperLib.Combinatorics.Enumerative.RStirlingFirst
public import Mathlib.Algebra.Ring.NegOnePow

import PaperLib.Combinatorics.Enumerative.PartitionStats

/-!
# Convolution, Alternating Binomial, and $r$-Stirling Transform Identities

This module establishes the unsigned $r$-Stirling convolution decompositions, the shifted
alternating binomial-$r$-Stirling expansion, the general $r$-Stirling transform master formulas
over arbitrary commutative rings, and the polynomial finite-difference and shifted signed-Stirling
power expansions underlying Takao Komatsu, *Recurrence relations of poly-Cauchy numbers by the
$r$-Stirling transform* (`main.tex`, `arXiv:2103.15291v2`).

Specifically, we prove:
1. **Unsigned $r$-Stirling convolution decompositions of Stirling numbers of the first kind**:
   a unified rising-Pochhammer convolution identity `stirlingFirst_eq_sum_mul_rStirlingFirst`
   valid for all $r \le n$ and $m \in \mathbb{N}$, both range-split formulas of Section 4
   (`sum_stirlingFirst_mul_rStirlingFirst_of_le` for $1 \le m \le n - r + 1$ and
   `sum_stirlingFirst_mul_rStirlingFirst_of_ge` for $n - r + 2 \le m \le n$) together with
   their `Int.toNat` signed-index companions, and the concrete $n = 6, m = 3$ decompositions across
   $r = 2, 3, 4$ (`stirlingFirst_six_three_decompositions`).
2. **Shifted alternating binomial-$r$-Stirling identity**:
   both `stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst` (`Int.negOnePow`) and
   `stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst` (natural exponent)
   for $1 \le r \le n + 1$ and $i \le n$, together with its boundary specialization at $n = r - 1$
   (`sum_neg_one_pow_stirlingFirst_mul_choose_pred`).
3. **General $r$-Stirling transform master identities**:
   unshifted and successor-shifted $r$-Stirling transforms of alternating and $(-1)^j$-weighted
   unsigned Stirling sums over any commutative ring $R$
   (`sum_rStirlingSecond_mul_alternating_stirlingFirst`,
   `sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst`,
   `sum_rStirlingSecond_succ_mul_alternating_stirlingFirst`,
   `sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst`), plus the signed-Stirling basis
   indicator formula `sum_rStirlingSecond_mul_signedStirlingFirst`.
4. **Polynomial finite-difference vanishing and shifted signed-Stirling power expansion**:
   the alternating binomial vanishing `alternating_sum_choose_mul_add_one_pow_eq_zero` for
   $k < M$ (with boundary evaluation `alternating_sum_choose_mul_add_one_pow_self` at $k = M$)
   and the falling-Pochhammer shift expansion `sum_signedStirlingFirst_succ_mul_add_one_pow`
   for negative-order poly-Cauchy annihilation.

## Main declarations

- `stirlingFirst_eq_sum_mul_rStirlingFirst`,
  `sum_stirlingFirst_mul_rStirlingFirst_of_le`,
  `sum_stirlingFirst_mul_rStirlingFirst_toNat_of_le`,
  `sum_stirlingFirst_mul_rStirlingFirst_of_ge`,
  `sum_stirlingFirst_mul_rStirlingFirst_toNat_of_ge`,
  `stirlingFirst_six_three_decompositions`: unsigned $r$-Stirling convolution decompositions of
  $\genfrac{[}{]}{0pt}{}{n}{m}$ and concrete decompositions of $\genfrac{[}{]}{0pt}{}{6}{3} = 225$.
- `stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst`,
  `stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst`,
  `sum_neg_one_pow_stirlingFirst_mul_choose_pred`: shifted alternating binomial-$r$-Stirling
  expansion of $\genfrac{[}{]}{0pt}{}{n}{i}$ for $1 \le r \le n + 1$ and its $n = r - 1$ boundary
  specialization.
- `sum_rStirlingSecond_mul_alternating_stirlingFirst`,
  `sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst`,
  `sum_rStirlingSecond_mul_signedStirlingFirst`,
  `sum_rStirlingSecond_succ_mul_alternating_stirlingFirst`,
  `sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst`: general $r$-Stirling transform
  master formulas over commutative rings and signed-Stirling basis evaluation.
- `alternating_sum_choose_mul_add_one_pow_eq_zero`,
  `alternating_sum_choose_mul_add_one_pow_self`,
  `sum_signedStirlingFirst_succ_mul_add_one_pow`: alternating binomial power vanishing,
  top-degree sharpness evaluation, and shifted signed-Stirling power expansion.

## Source correspondence

Source file: `main.tex` (`arXiv:2103.15291v2`):

- Section 3, Remark on $n = r - 1$ (lines 315–321):
  `sum_neg_one_pow_stirlingFirst_mul_choose_pred`.
- Section 4, Lemma (``, lines 358–368) and Remark (lines 370–380):
  `stirlingFirst_eq_sum_mul_rStirlingFirst`,
  `sum_stirlingFirst_mul_rStirlingFirst_of_le`,
  `sum_stirlingFirst_mul_rStirlingFirst_toNat_of_le`,
  `sum_stirlingFirst_mul_rStirlingFirst_of_ge`,
  `sum_stirlingFirst_mul_rStirlingFirst_toNat_of_ge`,
  `stirlingFirst_six_three_decompositions`.
- Section 4, Proof of main $r$-Stirling transform identities (`` and ``,
  lines 424–520):
  `stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst`,
  `stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst`,
  `sum_rStirlingSecond_mul_alternating_stirlingFirst`,
  `sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst`,
  `sum_rStirlingSecond_mul_signedStirlingFirst`,
  `sum_rStirlingSecond_succ_mul_alternating_stirlingFirst`,
  `sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst`.
- Section 7, Algebraic annihilation kernels for negative-order poly-Cauchy numbers (lines 673–736,
  ``, ``):
  `alternating_sum_choose_mul_add_one_pow_eq_zero`,
  `alternating_sum_choose_mul_add_one_pow_self`,
  `sum_signedStirlingFirst_succ_mul_add_one_pow`.

## Formalization Notes

In Section 4 of `main.tex` (`arXiv:2103.15291v2`), line 464 states
the auxiliary identity `` under $n \ge r$, whereas `` (line 296) applies
the successor-shifted transform across $n \ge r - 1 \ge 0$; in
`stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst`, the identity is proved for all
$1 \le r \le n + 1$ and $0 \le i \le n$, covering the boundary case $n = r - 1$ uniformly. In
`` (lines 361 and 365), the signed-integer index expressions $r - \ell + m$ and
$m - n + r - 1 + \ell$ are positive throughout their summation ranges and are written without
truncated-subtraction ambiguity in $\mathbb{N}$ as `r + m - ℓ` and `m + r + ℓ - (n + 1)`, with
exact `Int.toNat` agreement recorded in `sum_stirlingFirst_mul_rStirlingFirst_toNat_of_le` and
`sum_stirlingFirst_mul_rStirlingFirst_toNat_of_ge`.
-/

@[expose] public section

open Finset Polynomial PaperLib

namespace Papers.arxiv_2103_15291

/-! ### Rising Pochhammer factorization and unsigned $r$-Stirling convolutions -/

private lemma ascPochhammer_eq_mul_prod_range {S : Type*} [CommSemiring S] {r n : ℕ}
    (hrn : r ≤ n) :
    ascPochhammer S n =
      ascPochhammer S r * ∏ j ∈ Finset.range (n - r), ((X : S[X]) + C ((r + j : ℕ) : S)) := by
  induction n, hrn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    have hrn_add : r + (n - r) = n := by omega
    rw [ascPochhammer_succ_right, ih, hsub, Finset.prod_range_succ, hrn_add, mul_assoc,
      C_eq_natCast]

private lemma coeff_sum_rStirlingFirst_add {S : Type*} [CommSemiring S] {r n : ℕ}
    (hrn : r ≤ n) (s : ℕ) :
    (∑ t ∈ Finset.range (n - r + 1),
        C (Nat.rStirlingFirst r n (r + t) : S) * (X : S[X]) ^ t).coeff s =
      (Nat.rStirlingFirst r n (r + s) : S) := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hs
  · rfl
  · symm
    rw [Nat.rStirlingFirst_eq_zero_of_lt (by omega : n < r + s), Nat.cast_zero]

private lemma stirlingFirst_zero_right_of_one_le {r : ℕ} (hr : 1 ≤ r) : r.stirlingFirst 0 = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact Nat.stirlingFirst_succ_zero r'

private lemma sum_range_succ_eq_sum_Icc_of_zero {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), hf0, zero_add]

/-- Unified convolution expressing the unsigned Stirling number of the first kind
$\genfrac{[}{]}{0pt}{}{n}{m}$ in terms of $\genfrac{[}{]}{0pt}{}{r}{\ell}$ and Broder's unsigned
$r$-Stirling numbers $\genfrac{[}{]}{0pt}{}{n}{r + m - \ell}_r$ for any $r \le n$ and
$m \in \mathbb{N}$. -/
theorem stirlingFirst_eq_sum_mul_rStirlingFirst {r n : ℕ} (hrn : r ≤ n) (m : ℕ) :
    n.stirlingFirst m =
      ∑ ℓ ∈ Finset.range (min r m + 1), r.stirlingFirst ℓ * Nat.rStirlingFirst r n (r + m - ℓ) := by
  let Q : ℕ[X] :=
    ∑ s ∈ Finset.range (n - r + 1), C (Nat.rStirlingFirst r n (r + s)) * (X : ℕ[X]) ^ s
  have hprod : ascPochhammer ℕ n = ascPochhammer ℕ r * Q := by
    rw [ascPochhammer_eq_mul_prod_range hrn]
    refine congrArg (ascPochhammer ℕ r * ·) ?_
    simpa [Q] using (Nat.sum_rStirlingFirst_add_mul_X_pow (R := ℕ) hrn).symm
  have hcoeff := congrArg (fun p : ℕ[X] ↦ p.coeff m) hprod
  rw [coeff_ascPochhammer, Nat.cast_id, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [hcoeff]
  have hterm :
      ∑ ℓ ∈ Finset.range (m + 1), (ascPochhammer ℕ r).coeff ℓ * Q.coeff (m - ℓ) =
        ∑ ℓ ∈ Finset.range (m + 1), r.stirlingFirst ℓ * Nat.rStirlingFirst r n (r + m - ℓ) := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓm : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hQ : Q.coeff (m - ℓ) = Nat.rStirlingFirst r n (r + m - ℓ) := by
      simpa [Q, show r + (m - ℓ) = r + m - ℓ by omega] using
        coeff_sum_rStirlingFirst_add (S := ℕ) hrn (m - ℓ)
    rw [coeff_ascPochhammer, Nat.cast_id, hQ]
  rw [hterm]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ hℓ hnot ↦ ?_).symm
  have hrℓ : r < ℓ := by
    simp only [Finset.mem_range, not_lt] at hℓ hnot
    omega
  rw [Nat.stirlingFirst_eq_zero_of_lt hrℓ, zero_mul]

/-- Lower-range $r$-Stirling convolution decomposition of $\genfrac{[}{]}{0pt}{}{n}{m}$: for
$1 \le r \le n$ and $1 \le m \le n - r + 1$,
$\sum_{\ell=1}^{m} \genfrac{[}{]}{0pt}{}{r}{\ell} \genfrac{[}{]}{0pt}{}{n}{r + m - \ell}_r =
\genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem sum_stirlingFirst_mul_rStirlingFirst_of_le {r n m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ n - r + 1) :
    ∑ ℓ ∈ Finset.Icc 1 m, r.stirlingFirst ℓ * Nat.rStirlingFirst r n (r + m - ℓ) =
      n.stirlingFirst m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
  let Q : ℕ[X] :=
    ∑ s ∈ Finset.range (n - r + 1), C (Nat.rStirlingFirst r n (r + s)) * (X : ℕ[X]) ^ s
  have hprod : ascPochhammer ℕ n = ascPochhammer ℕ r * Q := by
    rw [ascPochhammer_eq_mul_prod_range hrn]
    refine congrArg (ascPochhammer ℕ r * ·) ?_
    simpa [Q] using (Nat.sum_rStirlingFirst_add_mul_X_pow (R := ℕ) hrn).symm
  have hcoeff := congrArg (fun p : ℕ[X] ↦ p.coeff (m' + 1)) hprod
  rw [coeff_ascPochhammer, Nat.cast_id, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [hcoeff, sum_range_succ_eq_sum_Icc_of_zero (m' + 1) _ (by
    rw [coeff_ascPochhammer, Nat.cast_id, stirlingFirst_zero_right_of_one_le hr, zero_mul])]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨h1ℓ, hℓm⟩ := Finset.mem_Icc.mp hℓ
  have hs_mem : m' + 1 - ℓ ∈ Finset.range (n - r + 1) := Finset.mem_range.mpr (by omega)
  have hQcoeff : Q.coeff (m' + 1 - ℓ) = Nat.rStirlingFirst r n (r + (m' + 1) - ℓ) := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hs_mem, ↓reduceIte]
    congr 1
    omega
  rw [coeff_ascPochhammer, Nat.cast_id, hQcoeff]

/-- Signed-index `Int.toNat` form of `sum_stirlingFirst_mul_rStirlingFirst_of_le`: for
$1 \le r \le n$ and $1 \le m \le n - r + 1$, every index $(r : \mathbb{Z}) - \ell + m$ on
$1 \le \ell \le m$ is positive and satisfies
$\sum_{\ell=1}^{m} \genfrac{[}{]}{0pt}{}{r}{\ell}
\genfrac{[}{]}{0pt}{}{n}{((r : \mathbb{Z}) - \ell + m).\mathrm{toNat}}_r =
\genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem sum_stirlingFirst_mul_rStirlingFirst_toNat_of_le {r n m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ n - r + 1) :
    ∑ ℓ ∈ Finset.Icc 1 m,
        r.stirlingFirst ℓ * Nat.rStirlingFirst r n ((r : ℤ) - ℓ + m).toNat =
      n.stirlingFirst m := by
  rw [← sum_stirlingFirst_mul_rStirlingFirst_of_le hr hrn hm1 hm2]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨_, hℓm⟩ := Finset.mem_Icc.mp hℓ
  have hidx : ((r : ℤ) - ℓ + m).toNat = r + m - ℓ := by omega
  rw [hidx]

/-- Upper-range $r$-Stirling convolution decomposition of $\genfrac{[}{]}{0pt}{}{n}{m}$: for
$1 \le r \le n$ and $n - r + 2 \le m \le n$,
$\sum_{\ell=1}^{n + 1 - \max(m, r)} \genfrac{[}{]}{0pt}{}{r}{m + r + \ell - (n + 1)}
\genfrac{[}{]}{0pt}{}{n}{n + 1 - \ell}_r = \genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem sum_stirlingFirst_mul_rStirlingFirst_of_ge {r n m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm1 : n - r + 2 ≤ m) (hm2 : m ≤ n) :
    ∑ ℓ ∈ Finset.Icc 1 (n + 1 - max m r),
        r.stirlingFirst (m + r + ℓ - (n + 1)) * Nat.rStirlingFirst r n (n + 1 - ℓ) =
      n.stirlingFirst m := by
  rw [stirlingFirst_eq_sum_mul_rStirlingFirst hrn m,
    sum_range_succ_eq_sum_Icc_of_zero (min r m) _ (by
      rw [stirlingFirst_zero_right_of_one_le hr, zero_mul])]
  have hsub_trim :
      ∑ u ∈ Finset.Icc 1 (min r m), r.stirlingFirst u * Nat.rStirlingFirst r n (r + m - u) =
        ∑ u ∈ Finset.Icc (m + r - n) (min r m),
          r.stirlingFirst u * Nat.rStirlingFirst r n (r + m - u) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun u hu hnot ↦ ?_).symm
    have hgt : n < r + m - u := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hu hnot
      omega
    rw [Nat.rStirlingFirst_eq_zero_of_lt hgt, mul_zero]
  rw [hsub_trim]
  refine Finset.sum_nbij' (fun ℓ ↦ m + r + ℓ - (n + 1)) (fun u ↦ n + 1 + u - (m + r))
    (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ ⊢; omega)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
    (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ; omega)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu; omega)
    (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ; congr 2; omega)

/-- Signed-index `Int.toNat` form of `sum_stirlingFirst_mul_rStirlingFirst_of_ge`: for
$1 \le r \le n$ and $n - r + 2 \le m \le n$, every index $(m : \mathbb{Z}) - n + r - 1 + \ell$ on
$1 \le \ell \le n + 1 - \max(m, r)$ is positive and satisfies
$\sum_{\ell=1}^{n + 1 - \max(m, r)}
\genfrac{[}{]}{0pt}{}{r}{((m : \mathbb{Z}) - n + r - 1 + \ell).\mathrm{toNat}}
\genfrac{[}{]}{0pt}{}{n}{n + 1 - \ell}_r = \genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem sum_stirlingFirst_mul_rStirlingFirst_toNat_of_ge {r n m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm1 : n - r + 2 ≤ m) (hm2 : m ≤ n) :
    ∑ ℓ ∈ Finset.Icc 1 (n + 1 - max m r),
        r.stirlingFirst ((m : ℤ) - n + r - 1 + ℓ).toNat * Nat.rStirlingFirst r n (n + 1 - ℓ) =
      n.stirlingFirst m := by
  rw [← sum_stirlingFirst_mul_rStirlingFirst_of_ge hr hrn hm1 hm2]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
  have hidx : ((m : ℤ) - n + r - 1 + ℓ).toNat = m + r + ℓ - (n + 1) := by omega
  rw [hidx]

/-- Concrete $r$-Stirling decompositions of $\genfrac{[}{]}{0pt}{}{6}{3} = 225$ across
$r = 2, 3, 4$:
$225 = 1 \cdot 71 + 1 \cdot 154 = 2 \cdot 12 + 3 \cdot 47 + 1 \cdot 60 =
6 \cdot 1 + 11 \cdot 9 + 6 \cdot 20$. -/
theorem stirlingFirst_six_three_decompositions :
    Nat.stirlingFirst 6 3 = 225 ∧
      Nat.stirlingFirst 2 1 * Nat.rStirlingFirst 2 6 4 +
        Nat.stirlingFirst 2 2 * Nat.rStirlingFirst 2 6 3 = 225 ∧
      Nat.stirlingFirst 3 1 * Nat.rStirlingFirst 3 6 5 +
        Nat.stirlingFirst 3 2 * Nat.rStirlingFirst 3 6 4 +
        Nat.stirlingFirst 3 3 * Nat.rStirlingFirst 3 6 3 = 225 ∧
      Nat.stirlingFirst 4 1 * Nat.rStirlingFirst 4 6 6 +
        Nat.stirlingFirst 4 2 * Nat.rStirlingFirst 4 6 5 +
        Nat.stirlingFirst 4 3 * Nat.rStirlingFirst 4 6 4 = 225 := by
  decide

/-! ### Shifted alternating binomial-$r$-Stirling expansion -/

private lemma ascPochhammer_eq_X_mul_sum_Icc_pred {r : ℕ} (hr : 1 ≤ r) :
    ascPochhammer ℤ r =
      (X : ℤ[X]) * ∑ ℓ ∈ Finset.Icc 1 r, C (r.stirlingFirst ℓ : ℤ) * (X : ℤ[X]) ^ (ℓ - 1) := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst ℤ r,
    sum_range_succ_eq_sum_Icc_of_zero r _ (by
      rw [stirlingFirst_zero_right_of_one_le hr, Nat.cast_zero, map_zero, zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
  rw [← mul_assoc, mul_comm (X : ℤ[X]), mul_assoc, ← _root_.pow_succ',
    show ℓ - 1 + 1 = ℓ by omega]

private lemma sum_rStirlingFirst_succ_eq_sum_Icc {r n : ℕ} (hrn : r ≤ n + 1) :
    ∑ s ∈ Finset.range (n + 1 - r + 1),
        C (Nat.rStirlingFirst r (n + 1) (r + s) : ℤ) * (X : ℤ[X]) ^ s =
      ∑ j ∈ Finset.Icc 1 (n + 2 - r),
        C (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ) * (X : ℤ[X]) ^ (j - 1) := by
  refine Finset.sum_nbij' (· + 1) (· - 1)
    (fun s hs ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ ↦ by omega)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
    (fun s _ ↦ by rw [← add_assoc]; simp only [add_tsub_cancel_right])

private lemma coeff_X_sub_one_pow_int (m i : ℕ) :
    ((X - 1 : ℤ[X]) ^ m).coeff i = (-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) := by
  have hsub : (X - 1 : ℤ[X]) = X + C (-1 : ℤ) := by simp [sub_eq_add_neg]
  rw [hsub, coeff_X_add_C_pow]

/-- Shifted alternating binomial-$r$-Stirling expansion of $\genfrac{[}{]}{0pt}{}{n}{i}$ with
natural-number exponent: for $1 \le r \le n + 1$ and $i \le n$,
$\genfrac{[}{]}{0pt}{}{n}{i} = \sum_{\ell=1}^{r} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{j=1}^{n + 2 - r} (-1)^{\ell + j - i} \binom{\ell + j - 2}{i}
\genfrac{[}{]}{0pt}{}{n + 1}{r + j - 1}_r$. -/
theorem stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst {r n i : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n + 1) (hi : i ≤ n) :
    (n.stirlingFirst i : ℤ) =
      ∑ ℓ ∈ Finset.Icc 1 r, (r.stirlingFirst ℓ : ℤ) *
        ∑ j ∈ Finset.Icc 1 (n + 2 - r),
          (-1 : ℤ) ^ (ℓ + j - i) * ((ℓ + j - 2).choose i : ℤ) *
            (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ) := by
  let P : ℤ[X] := ∑ ℓ ∈ Finset.Icc 1 r, C (r.stirlingFirst ℓ : ℤ) * (X : ℤ[X]) ^ (ℓ - 1)
  let Q : ℤ[X] := ∑ j ∈ Finset.Icc 1 (n + 2 - r),
    C (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ) * (X : ℤ[X]) ^ (j - 1)
  have hXmul : (X : ℤ[X]) * (ascPochhammer ℤ n).comp (X + 1) = (X : ℤ[X]) * (P * Q) := by
    calc
      (X : ℤ[X]) * (ascPochhammer ℤ n).comp (X + 1)
          = ascPochhammer ℤ (n + 1) := (ascPochhammer_succ_left ℤ n).symm
      _ = ascPochhammer ℤ r *
            ∏ t ∈ Finset.range (n + 1 - r), ((X : ℤ[X]) + C ((r + t : ℕ) : ℤ)) :=
        ascPochhammer_eq_mul_prod_range hrn
      _ = ((X : ℤ[X]) * P) * Q := by
        rw [← ascPochhammer_eq_X_mul_sum_Icc_pred hr,
          ← Nat.sum_rStirlingFirst_add_mul_X_pow (R := ℤ) hrn,
          sum_rStirlingFirst_succ_eq_sum_Icc hrn]
      _ = (X : ℤ[X]) * (P * Q) := mul_assoc _ _ _
  have hcomp_shift : (ascPochhammer ℤ n).comp (X + 1) = P * Q := isRegular_X.left hXmul
  have hasc : ascPochhammer ℤ n = (P * Q).comp (X - 1) := by
    have hc := congrArg (fun p : ℤ[X] ↦ p.comp (X - 1)) hcomp_shift
    have hlin : (X + 1 : ℤ[X]).comp (X - 1) = X := by simp
    rwa [comp_assoc, hlin, comp_X] at hc
  have hlhs : (ascPochhammer ℤ n).coeff i = (n.stirlingFirst i : ℤ) := by
    rw [ascPochhammer_eq_sum_C_stirlingFirst ℤ n, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  rw [← hlhs, hasc]
  dsimp only [P, Q]
  rw [Finset.sum_mul, Polynomial.sum_comp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
  rw [Finset.mul_sum, Polynomial.sum_comp, finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h1j, _⟩ := Finset.mem_Icc.mp hj
  have hprod_term :
      (C (r.stirlingFirst ℓ : ℤ) * (X : ℤ[X]) ^ (ℓ - 1) *
          (C (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ) * (X : ℤ[X]) ^ (j - 1))).comp
          (X - 1) =
        C ((r.stirlingFirst ℓ : ℤ) * (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ)) *
          (X - 1 : ℤ[X]) ^ (ℓ + j - 2) := by
    have hexp : ℓ - 1 + (j - 1) = ℓ + j - 2 := by omega
    calc
      (C (r.stirlingFirst ℓ : ℤ) * (X : ℤ[X]) ^ (ℓ - 1) *
          (C (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ) * (X : ℤ[X]) ^ (j - 1))).comp (X - 1)
          = (C ((r.stirlingFirst ℓ : ℤ) * (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ)) *
              (X : ℤ[X]) ^ (ℓ - 1 + (j - 1))).comp (X - 1) := by
        rw [C_mul, _root_.pow_add]
        ring_nf
      _ = C ((r.stirlingFirst ℓ : ℤ) * (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ)) *
            (X - 1 : ℤ[X]) ^ (ℓ + j - 2) := by
        rw [hexp, mul_comp, C_comp, pow_comp, X_comp]
  rw [hprod_term, coeff_C_mul, coeff_X_sub_one_pow_int]
  by_cases hij : i ≤ ℓ + j - 2
  · have hpow : (-1 : ℤ) ^ (ℓ + j - 2 - i) = (-1 : ℤ) ^ (ℓ + j - i) := by
      rw [show ℓ + j - i = (ℓ + j - 2 - i) + 2 by omega, _root_.pow_add]
      norm_num
    rw [hpow]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : ℓ + j - 2 < i)]
    simp

/-- Shifted alternating binomial-$r$-Stirling expansion of $\genfrac{[}{]}{0pt}{}{n}{i}$ with
signed-exponent `Int.negOnePow`: for $1 \le r \le n + 1$ and $i \le n$,
$\genfrac{[}{]}{0pt}{}{n}{i} = \sum_{\ell=1}^{r} \genfrac{[}{]}{0pt}{}{r}{\ell}
\sum_{j=1}^{n + 2 - r} (-1)^{\ell + j - i} \binom{\ell + j - 2}{i}
\genfrac{[}{]}{0pt}{}{n + 1}{r + j - 1}_r$. -/
theorem stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst {r n i : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n + 1) (hi : i ≤ n) :
    (n.stirlingFirst i : ℤ) =
      ∑ ℓ ∈ Finset.Icc 1 r, (r.stirlingFirst ℓ : ℤ) *
        ∑ j ∈ Finset.Icc 1 (n + 2 - r),
          Int.negOnePow ((ℓ : ℤ) + j - i) * ((ℓ + j - 2).choose i : ℤ) *
            (Nat.rStirlingFirst r (n + 1) (r + j - 1) : ℤ) := by
  rw [stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst hr hrn hi]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg ((r.stirlingFirst ℓ : ℤ) * ·) ?_
  obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h1j, _⟩ := Finset.mem_Icc.mp hj
  by_cases hij : i ≤ ℓ + j - 2
  · have hcast : (ℓ : ℤ) + j - i = ((ℓ + j - i : ℕ) : ℤ) := by omega
    rw [hcast, Int.coe_negOnePow_natCast]
  · rw [Nat.choose_eq_zero_of_lt (by omega : ℓ + j - 2 < i)]
    simp

/-- Boundary specialization of the alternating binomial-Stirling expansion at $n = r - 1$: for
$1 \le r$ and $i \le r - 1$,
$\sum_{\ell = i + 1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell} \binom{\ell - 1}{i} =
(-1)^{r - 1 - i} \genfrac{[}{]}{0pt}{}{r - 1}{i}$. -/
theorem sum_neg_one_pow_stirlingFirst_mul_choose_pred {r i : ℕ} (hr : 1 ≤ r) (hi : i ≤ r - 1) :
    ∑ ℓ ∈ Finset.Icc (i + 1) r,
        (-1 : ℤ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℤ) * ((ℓ - 1).choose i : ℤ) =
      (-1 : ℤ) ^ (r - 1 - i) * ((r - 1).stirlingFirst i : ℤ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [add_tsub_cancel_right] at hi ⊢
  have hbase := stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst
    (by omega : 1 ≤ r' + 1) (le_rfl : r' + 1 ≤ r' + 1) hi
  have htop : r' + 2 - (r' + 1) = 1 := by omega
  rw [htop] at hbase
  simp only [Finset.Icc_self, Finset.sum_singleton, add_tsub_cancel_right,
    Nat.rStirlingFirst_self le_rfl, Nat.cast_one, mul_one] at hbase
  rw [hbase, Finset.mul_sum]
  have htrim :
      ∑ ℓ ∈ Finset.Icc (i + 1) (r' + 1),
          (-1 : ℤ) ^ (r' - i) * (((r' + 1).stirlingFirst ℓ : ℤ) *
            ((-1 : ℤ) ^ (ℓ + 1 - i) * ((ℓ + 1 - 2).choose i : ℤ))) =
        ∑ ℓ ∈ Finset.Icc 1 (r' + 1),
          (-1 : ℤ) ^ (r' - i) * (((r' + 1).stirlingFirst ℓ : ℤ) *
            ((-1 : ℤ) ^ (ℓ + 1 - i) * ((ℓ + 1 - 2).choose i : ℤ))) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.succ_le_succ (Nat.zero_le i)))
      fun ℓ hℓ hnot ↦ ?_
    have hlt : ℓ + 1 - 2 < i := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hℓ hnot
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [← htrim]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨hiℓ, hℓr⟩ := Finset.mem_Icc.mp hℓ
  have hsign : (-1 : ℤ) ^ (r' - i) * (-1 : ℤ) ^ (ℓ + 1 - i) = (-1 : ℤ) ^ (r' + 1 - ℓ) := by
    rw [← _root_.pow_add,
      show (r' - i) + (ℓ + 1 - i) = (r' + 1 - ℓ) + 2 * (ℓ - i) by omega,
      _root_.pow_add, _root_.pow_mul]
    norm_num
  symm
  calc
    (-1 : ℤ) ^ (r' - i) *
        (((r' + 1).stirlingFirst ℓ : ℤ) * ((-1 : ℤ) ^ (ℓ + 1 - i) * ((ℓ + 1 - 2).choose i : ℤ)))
        = ((-1 : ℤ) ^ (r' - i) * (-1 : ℤ) ^ (ℓ + 1 - i)) *
            ((r' + 1).stirlingFirst ℓ : ℤ) * ((ℓ - 1).choose i : ℤ) := by
      rw [show ℓ + 1 - 2 = ℓ - 1 by omega]
      ring
    _ = (-1 : ℤ) ^ (r' + 1 - ℓ) * ((r' + 1).stirlingFirst ℓ : ℤ) * ((ℓ - 1).choose i : ℤ) := by
      rw [hsign]

/-! ### General $r$-Stirling transform master formulas over commutative rings -/

section MasterTransforms

variable {R : Type*} [CommRing R]

private lemma neg_one_pow_sub_mul_pow (a b : ℕ) (h : b ≤ a) :
    (-1 : R) ^ (a - b) * (-1 : R) ^ b = (-1 : R) ^ a := by
  rw [← _root_.pow_add, Nat.sub_add_cancel h]

/-- Unshifted $r$-Stirling transform of alternating unsigned Stirling sums over any commutative
ring $R$: for $1 \le r \le n$ and $f : \mathbb{N} \to R$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \sum_{m=1}^{j} (-1)^{j - m}
\genfrac{[}{]}{0pt}{}{j}{m} f(m) = \sum_{\ell=1}^{r} (-1)^{r - \ell}
\genfrac{[}{]}{0pt}{}{r}{\ell} f(n - r + \ell)$. -/
theorem sum_rStirlingSecond_mul_alternating_stirlingFirst {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (f : ℕ → R) :
    ∑ j ∈ Finset.Icc r n,
        (Nat.rStirlingSecond r n j : R) *
          (∑ m ∈ Finset.Icc 1 j, (-1 : R) ^ (j - m) * (j.stirlingFirst m : R) * f m) =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) * f (n - r + ℓ) := by
  let a : ℕ → R := fun j ↦
    ∑ m ∈ Finset.Icc 1 j, (-1 : R) ^ (j - m) * (j.stirlingFirst m : R) * f m
  let b : ℕ → R := fun k ↦
    ∑ ℓ ∈ Finset.Icc 1 r, (-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) * f (k - r + ℓ)
  have hinv : ∀ M ∈ Finset.Icc r n,
      a M = ∑ k ∈ Finset.Icc r M, PaperLib.Nat.signedRStirlingFirst r M k • b k := by
    intro M hM
    obtain ⟨hrM, _⟩ := Finset.mem_Icc.mp hM
    let V := ((Finset.Icc 1 M).sigma fun m ↦ Finset.range (min r m + 1)).filter
      fun q ↦ 1 ≤ q.2 ∧ r + q.1 - q.2 ≤ M
    have hlhs : a M = ∑ q ∈ V,
        (-1 : R) ^ (M - q.1) * (r.stirlingFirst q.2 : R) *
          (Nat.rStirlingFirst r M (r + q.1 - q.2) : R) * f q.1 := by
      dsimp only [a, V]
      have hexp_a :
          ∑ m ∈ Finset.Icc 1 M, (-1 : R) ^ (M - m) * (M.stirlingFirst m : R) * f m =
            ∑ q ∈ (Finset.Icc 1 M).sigma (fun m ↦ Finset.range (min r m + 1)),
              (-1 : R) ^ (M - q.1) * (r.stirlingFirst q.2 : R) *
                (Nat.rStirlingFirst r M (r + q.1 - q.2) : R) * f q.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [stirlingFirst_eq_sum_mul_rStirlingFirst hrM m, Nat.cast_sum, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Nat.cast_mul]
        ring
      rw [hexp_a]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      rintro ⟨m, ℓ⟩ hq hnot
      have hnot' : ¬ (1 ≤ ℓ ∧ r + m - ℓ ≤ M) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
      by_cases hq2 : 1 ≤ ℓ
      · have hgt : M < r + m - ℓ := by omega
        rw [Nat.rStirlingFirst_eq_zero_of_lt hgt, Nat.cast_zero]
        ring
      · have hq2_zero : ℓ = 0 := by omega
        rw [hq2_zero, stirlingFirst_zero_right_of_one_le hr, Nat.cast_zero]
        ring
    have hrhs :
        ∑ k ∈ Finset.Icc r M, Nat.signedRStirlingFirst r M k • b k =
          ∑ p ∈ Finset.Icc r M ×ˢ Finset.Icc 1 r,
            (-1 : R) ^ (M - (p.1 - r + p.2)) * (r.stirlingFirst p.2 : R) *
              (Nat.rStirlingFirst r M p.1 : R) * f (p.1 - r + p.2) := by
      dsimp only [b]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hrk, hkM⟩ := Finset.mem_Icc.mp hk
      rw [← Int.cast_smul_eq_zsmul R, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      obtain ⟨_, hℓr⟩ := Finset.mem_Icc.mp hℓ
      rw [PaperLib.Nat.signedRStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast]
      have hexp : (-1 : R) ^ (M - k) * (-1 : R) ^ (r - ℓ) = (-1 : R) ^ (M - (k - r + ℓ)) := by
        rw [← _root_.pow_add, show (M - k) + (r - ℓ) = M - (k - r + ℓ) by omega]
      calc
        ((-1 : R) ^ (M - k) * (Nat.rStirlingFirst r M k : R)) *
            ((-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) * f (k - r + ℓ))
            = ((-1 : R) ^ (M - k) * (-1 : R) ^ (r - ℓ)) * (r.stirlingFirst ℓ : R) *
                (Nat.rStirlingFirst r M k : R) * f (k - r + ℓ) := by ring
        _ = (-1 : R) ^ (M - (k - r + ℓ)) * (r.stirlingFirst ℓ : R) *
              (Nat.rStirlingFirst r M k : R) * f (k - r + ℓ) := by rw [hexp]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun q ↦ (r + q.1 - q.2, q.2)) (fun p ↦ ⟨p.1 - r + p.2, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, ℓ⟩ hq
      simp only [V, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range,
        Nat.lt_succ_iff, le_min_iff, Finset.mem_product] at hq ⊢
      omega
    · rintro ⟨k, ℓ⟩ hp
      simp only [V, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range,
        Nat.lt_succ_iff, le_min_iff, Finset.mem_product] at hp ⊢
      omega
    · rintro ⟨m, ℓ⟩ hq
      simp only [V, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range,
        Nat.lt_succ_iff, le_min_iff] at hq
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · rintro ⟨k, ℓ⟩ hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      exact Prod.ext (by dsimp only; omega) rfl
    · rintro ⟨m, ℓ⟩ hq
      simp only [V, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range,
        Nat.lt_succ_iff, le_min_iff] at hq
      have hm_eq : r + m - ℓ - r + ℓ = m := by omega
      dsimp only
      rw [hm_eq]
  have hb := (PaperLib.Nat.rStirling_inversion_iff r n a b).mpr hinv n
    (Finset.mem_Icc.mpr ⟨hrn, le_rfl⟩)
  simpa [a, b, nsmul_eq_mul] using hb.symm

/-- Unshifted $r$-Stirling transform of $(-1)^j$-weighted unsigned Stirling sums over any
commutative ring $R$: for $1 \le r \le n$ and $f : \mathbb{N} \to R$,
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \sum_{m=1}^{j} (-1)^j
\genfrac{[}{]}{0pt}{}{j}{m} f(m) = \sum_{\ell=1}^{r} (-1)^n
\genfrac{[}{]}{0pt}{}{r}{\ell} f(n - r + \ell)$. -/
theorem sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (f : ℕ → R) :
    ∑ j ∈ Finset.Icc r n,
        (Nat.rStirlingSecond r n j : R) *
          (∑ m ∈ Finset.Icc 1 j, (-1 : R) ^ j * (j.stirlingFirst m : R) * f m) =
      ∑ ℓ ∈ Finset.Icc 1 r, (-1 : R) ^ n * (r.stirlingFirst ℓ : R) * f (n - r + ℓ) := by
  have h := sum_rStirlingSecond_mul_alternating_stirlingFirst hr hrn (fun m ↦ (-1 : R) ^ m * f m)
  refine (Finset.sum_congr rfl fun j _ ↦ congrArg ((Nat.rStirlingSecond r n j : R) * ·) ?_).trans
    (h.trans (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_))
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, hmj⟩ := Finset.mem_Icc.mp hm
    calc
      (-1 : R) ^ j * (j.stirlingFirst m : R) * f m
          = ((-1 : R) ^ (j - m) * (-1 : R) ^ m) * (j.stirlingFirst m : R) * f m := by
        rw [neg_one_pow_sub_mul_pow j m hmj]
      _ = (-1 : R) ^ (j - m) * (j.stirlingFirst m : R) * ((-1 : R) ^ m * f m) := by ring
  · obtain ⟨_, hℓr⟩ := Finset.mem_Icc.mp hℓ
    have hexp : (-1 : R) ^ (r - ℓ) * (-1 : R) ^ (n - r + ℓ) = (-1 : R) ^ n := by
      rw [← _root_.pow_add, show (r - ℓ) + (n - r + ℓ) = n by omega]
    calc
      (-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) * ((-1 : R) ^ (n - r + ℓ) * f (n - r + ℓ))
          = ((-1 : R) ^ (r - ℓ) * (-1 : R) ^ (n - r + ℓ)) *
              (r.stirlingFirst ℓ : R) * f (n - r + ℓ) := by ring
      _ = (-1 : R) ^ n * (r.stirlingFirst ℓ : R) * f (n - r + ℓ) := by rw [hexp]

/-- Successor-shifted $r$-Stirling transform of alternating unsigned Stirling sums over any
commutative ring $R$: for $1 \le r \le n + 1$ and $f : \mathbb{N} \to R$,
$\sum_{j = r - 1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \sum_{m=0}^{j} (-1)^{j - m}
\genfrac{[}{]}{0pt}{}{j}{m} f(m) = \sum_{\ell=1}^{r} (-1)^{r - \ell}
\genfrac{[}{]}{0pt}{}{r}{\ell} \sum_{i=0}^{n + \ell - r} \binom{n + \ell - r}{i} f(i)$. -/
theorem sum_rStirlingSecond_succ_mul_alternating_stirlingFirst {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n + 1) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : R) *
          (∑ m ∈ Finset.range (j + 1), (-1 : R) ^ (j - m) * (j.stirlingFirst m : R) * f m) =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) *
          ∑ i ∈ Finset.range (n + ℓ - r + 1), ((n + ℓ - r).choose i : R) * f i := by
  let a : ℕ → R := fun j ↦
    ∑ m ∈ Finset.range (j + 1), (-1 : R) ^ (j - m) * (j.stirlingFirst m : R) * f m
  let b : ℕ → R := fun k ↦
    ∑ ℓ ∈ Finset.Icc 1 r, (-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) *
      ∑ i ∈ Finset.range (k + ℓ - r + 1), ((k + ℓ - r).choose i : R) * f i
  have hinv : ∀ M ∈ Finset.Icc (r - 1) n,
      a M = ∑ k ∈ Finset.Icc (r - 1) M,
        PaperLib.Nat.signedRStirlingFirst r (M + 1) (k + 1) • b k := by
    intro M hM
    obtain ⟨hrM_sub, _⟩ := Finset.mem_Icc.mp hM
    have hrM : r ≤ M + 1 := by omega
    have hlhs : a M =
        ∑ i ∈ Finset.range (M + 1), ∑ ℓ ∈ Finset.Icc 1 r, ∑ k ∈ Finset.Icc (r - 1) M,
          (-1 : R) ^ (M - k + (r - ℓ)) * (r.stirlingFirst ℓ : R) *
            (Nat.rStirlingFirst r (M + 1) (k + 1) : R) * ((k + ℓ - r).choose i : R) * f i := by
      dsimp only [a]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast := congrArg (Int.castRingHom R)
        (stirlingFirst_eq_sum_neg_one_pow_choose_mul_rStirlingFirst hr hrM hiM)
      simp only [eq_intCast, Int.cast_natCast, map_sum, map_mul, map_pow, map_neg, map_one]
        at hcast
      rw [hcast, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      obtain ⟨h1ℓ, hℓr⟩ := Finset.mem_Icc.mp hℓ
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_nbij' (fun j ↦ r + j - 2) (fun k ↦ k + 2 - r)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) ?_
      intro j hj
      obtain ⟨h1j, hjM⟩ := Finset.mem_Icc.mp hj
      have hchoose_idx : ℓ + j - 2 = (r + j - 2) + ℓ - r := by omega
      have hr_idx : r + j - 1 = (r + j - 2) + 1 := by omega
      rw [hchoose_idx, hr_idx]
      by_cases hij : i ≤ (r + j - 2) + ℓ - r
      · have hsign :
            (-1 : R) ^ (M - i) * (-1 : R) ^ (ℓ + j - i) =
              (-1 : R) ^ (M - (r + j - 2) + (r - ℓ)) := by
          rw [← _root_.pow_add,
            show (M - i) + (ℓ + j - i) =
              (M - (r + j - 2) + (r - ℓ)) + 2 * (ℓ + j - 1 - i) by omega,
            _root_.pow_add, _root_.pow_mul]
          simp
        calc
          (-1 : R) ^ (M - i) *
              ((r.stirlingFirst ℓ : R) * ((-1 : R) ^ (ℓ + j - i) *
                (((r + j - 2 + ℓ - r).choose i : ℕ) : R) *
                (Nat.rStirlingFirst r (M + 1) (r + j - 2 + 1) : R))) * f i
              = ((-1 : R) ^ (M - i) * (-1 : R) ^ (ℓ + j - i)) * (r.stirlingFirst ℓ : R) *
                  (Nat.rStirlingFirst r (M + 1) (r + j - 2 + 1) : R) *
                  (((r + j - 2 + ℓ - r).choose i : ℕ) : R) * f i := by ring
          _ = (-1 : R) ^ (M - (r + j - 2) + (r - ℓ)) * (r.stirlingFirst ℓ : R) *
                (Nat.rStirlingFirst r (M + 1) (r + j - 2 + 1) : R) *
                (((r + j - 2 + ℓ - r).choose i : ℕ) : R) * f i := by rw [hsign]
      · rw [Nat.choose_eq_zero_of_lt (by omega : r + j - 2 + ℓ - r < i)]
        simp
    rw [hlhs, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (M + 1))]
    rw [Finset.sum_comm]
    dsimp only [b]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    rw [← Int.cast_smul_eq_zsmul R, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨_, hℓr⟩ := Finset.mem_Icc.mp hℓ
    have htrim :
        ∑ i ∈ Finset.range (M + 1),
            (-1 : R) ^ (M - k + (r - ℓ)) * (r.stirlingFirst ℓ : R) *
              (Nat.rStirlingFirst r (M + 1) (k + 1) : R) * ((k + ℓ - r).choose i : R) * f i =
          ∑ i ∈ Finset.range (k + ℓ - r + 1),
            (-1 : R) ^ (M - k + (r - ℓ)) * (r.stirlingFirst ℓ : R) *
              (Nat.rStirlingFirst r (M + 1) (k + 1) : R) * ((k + ℓ - r).choose i : R) * f i := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_).symm
      have hgt : k + ℓ - r < i := by
        simp only [Finset.mem_range, not_lt] at hnot
        exact hnot
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    rw [htrim, PaperLib.Nat.signedRStirlingFirst_def, Nat.succ_sub_succ_eq_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.pow_add]
    ring
  have hb := (PaperLib.Nat.rStirling_succ_inversion_iff hr n a b).mpr hinv n
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  simpa [a, b, nsmul_eq_mul] using hb.symm

/-- Successor-shifted $r$-Stirling transform of $(-1)^j$-weighted unsigned Stirling sums over any
commutative ring $R$: for $1 \le r \le n + 1$ and $f : \mathbb{N} \to R$,
$\sum_{j = r - 1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \sum_{m=0}^{j} (-1)^j
\genfrac{[}{]}{0pt}{}{j}{m} f(m) = \sum_{\ell=1}^{r} (-1)^{r - \ell}
\genfrac{[}{]}{0pt}{}{r}{\ell} \sum_{i=0}^{n + \ell - r} \binom{n + \ell - r}{i} (-1)^i f(i)$. -/
theorem sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n + 1) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : R) *
          (∑ m ∈ Finset.range (j + 1), (-1 : R) ^ j * (j.stirlingFirst m : R) * f m) =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) *
          ∑ i ∈ Finset.range (n + ℓ - r + 1),
            ((n + ℓ - r).choose i : R) * (-1 : R) ^ i * f i := by
  have h := sum_rStirlingSecond_succ_mul_alternating_stirlingFirst hr hrn
    (fun m ↦ (-1 : R) ^ m * f m)
  refine (Finset.sum_congr rfl fun j _ ↦
      congrArg ((Nat.rStirlingSecond r (n + 1) (j + 1) : R) * ·) ?_).trans
    (h.trans (Finset.sum_congr rfl fun ℓ _ ↦
      congrArg ((-1 : R) ^ (r - ℓ) * (r.stirlingFirst ℓ : R) * ·) ?_))
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc
      (-1 : R) ^ j * (j.stirlingFirst m : R) * f m
          = ((-1 : R) ^ (j - m) * (-1 : R) ^ m) * (j.stirlingFirst m : R) * f m := by
        rw [neg_one_pow_sub_mul_pow j m hmj]
      _ = (-1 : R) ^ (j - m) * (j.stirlingFirst m : R) * ((-1 : R) ^ m * f m) := by ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

end MasterTransforms

/-- Signed-Stirling basis evaluation under the $r$-Stirling transform of the second kind: for
$1 \le r \le M$ and any $t \in \mathbb{N}$,
$\sum_{j=r}^{M} \genfrac{\{}{\}}{0pt}{}{M}{j}_r s(j, t)$ vanishes when $t \le M - r$ and equals
$(-1)^{M - t} \genfrac{[}{]}{0pt}{}{r}{t - (M - r)}$ when $M - r < t$. -/
theorem sum_rStirlingSecond_mul_signedStirlingFirst {r M : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (t : ℕ) :
    ∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) * Nat.signedStirlingFirst j t =
      if t ≤ M - r then 0 else (-1 : ℤ) ^ (M - t) * (r.stirlingFirst (t - (M - r)) : ℤ) := by
  cases t with
  | zero =>
    rw [ite_eq_left (Nat.zero_le _)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hrj, _⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (hr.trans hrj)
    rw [Nat.signedStirlingFirst_succ_zero, mul_zero]
  | succ t' =>
    have hmaster := sum_rStirlingSecond_mul_alternating_stirlingFirst (R := ℤ) hr hrM
      (fun m ↦ if m = t' + 1 then (1 : ℤ) else 0)
    have hlhs :
        ∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) * Nat.signedStirlingFirst j (t' + 1) =
          ∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) *
            ∑ m ∈ Finset.Icc 1 j,
              (-1 : ℤ) ^ (j - m) * (j.stirlingFirst m : ℤ) *
                (if m = t' + 1 then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ congrArg ((Nat.rStirlingSecond r M j : ℤ) * ·) ?_
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_Icc]
      by_cases htj : t' + 1 ≤ j
      · rw [ite_eq_left ⟨Nat.succ_pos t', htj⟩, Nat.signedStirlingFirst_def]
      · rw [ite_eq_right (fun h ↦ htj h.2), Nat.signedStirlingFirst_eq_zero_of_lt (by omega)]
    rw [hlhs, hmaster]
    split_ifs with hle
    · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
      rw [ite_eq_right (by omega : M - r + ℓ ≠ t' + 1), mul_zero]
    · by_cases htM : t' + 1 ≤ M
      · have hmem : t' + 1 - (M - r) ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (t' + 1 - (M - r))]
        · rw [ite_eq_left (by omega : M - r + (t' + 1 - (M - r)) = t' + 1), mul_one,
            show r - (t' + 1 - (M - r)) = M - (t' + 1) by omega]
        · intro ℓ _ hne
          rw [ite_eq_right (by omega : M - r + ℓ ≠ t' + 1), mul_zero]
        · intro hnot
          exact absurd hmem hnot
      · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : r < t' + 1 - (M - r)), Nat.cast_zero,
          mul_zero]
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        obtain ⟨_, hℓr⟩ := Finset.mem_Icc.mp hℓ
        rw [ite_eq_right (by omega : M - r + ℓ ≠ t' + 1), mul_zero]

/-! ### Polynomial finite-difference vanishing and shifted signed-Stirling power expansion -/

/-- Alternating binomial finite-difference vanishing for shifted monomial powers: when $k < M$,
$\sum_{i=0}^{M} (-1)^i \binom{M}{i} (i + 1)^k = 0$. -/
theorem alternating_sum_choose_mul_add_one_pow_eq_zero {M k : ℕ} (hkM : k < M) :
    ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * ((i + 1 : ℤ) ^ k) = 0 := by
  have hdeg : ((X + 1 : ℤ[X]) ^ k).natDegree < M := by
    calc
      ((X + 1 : ℤ[X]) ^ k).natDegree
          ≤ k * (X + 1 : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left k (by
        rw [← C_1, Polynomial.natDegree_X_add_C])
      _ = k := mul_one k
      _ < M := hkM
  have hvan := Polynomial.sum_neg_one_pow_choose_mul_eval_of_natDegree_lt (R := ℤ) (v := M) hdeg
  simpa only [eval_pow, eval_add, eval_X, eval_one] using hvan

/-- Top-degree sharpness companion to `alternating_sum_choose_mul_add_one_pow_eq_zero`: at
$k = M$, $\sum_{i=0}^{M} (-1)^i \binom{M}{i} (i + 1)^M = (-1)^M M!$. -/
theorem alternating_sum_choose_mul_add_one_pow_self (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * ((i + 1 : ℤ) ^ M) =
      (-1 : ℤ) ^ M * (M.factorial : ℤ) := by
  let P : ℤ[X] := (X + 1 : ℤ[X]) ^ M - descPochhammer ℤ M
  have hdeg : P.degree < (M : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    dsimp only [P]
    rw [coeff_sub, coeff_X_add_one_pow, coeff_descPochhammer, Int.cast_id]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [Nat.signedStirlingFirst_self]
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.signedStirlingFirst_eq_zero_of_lt hgt]
      simp
  have hvan := Polynomial.sum_neg_one_pow_choose_mul_eval P hdeg
  have hsplit :
      ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * P.eval (i : ℤ) =
        (∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * ((i + 1 : ℤ) ^ M)) -
          ∑ i ∈ Finset.range (M + 1),
            (-1 : ℤ) ^ i * (M.choose i : ℤ) * (i.descFactorial M : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [P, eval_sub, eval_pow, eval_add, eval_X, eval_one,
      descPochhammer_eval_eq_descFactorial]
    ring
  have hdesc :
      ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * (i.descFactorial M : ℤ) =
        (-1 : ℤ) ^ M * (M.factorial : ℤ) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero],
      zero_add, Nat.choose_self, Nat.descFactorial_self, Nat.cast_one, mul_one]
  rw [hsplit, hdesc] at hvan
  exact sub_eq_zero.mp hvan

private lemma add_one_pow_eq_sum_stirlingSecond_choose (m k : ℕ) :
    ((m + 1 : ℤ) ^ k) =
      ∑ s ∈ Finset.range (k + 1),
        (s.factorial : ℤ) * ((k + 1).stirlingSecond (s + 1) : ℤ) * (m.choose s : ℤ) := by
  have heval := congrArg (Polynomial.eval ((m + 1 : ℕ) : ℤ))
    (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ (k + 1))
  simp_rw [zsmul_eq_mul] at heval
  simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_intCast, Int.cast_id,
    descPochhammer_eval_eq_descFactorial] at heval
  rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    at heval
  have hmul :
      ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℤ) ^ k) =
        ((m + 1 : ℕ) : ℤ) *
          ∑ s ∈ Finset.range (k + 1),
            (s.factorial : ℤ) * ((k + 1).stirlingSecond (s + 1) : ℤ) * (m.choose s : ℤ) := by
    calc
      ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℤ) ^ k)
          = ((m + 1 : ℕ) : ℤ) ^ (k + 1) := by
        push_cast
        rw [_root_.pow_succ']
      _ = ∑ s ∈ Finset.range (k + 1),
            ((k + 1).stirlingSecond (s + 1) : ℤ) * ((m + 1).descFactorial (s + 1) : ℤ) := heval
      _ = ((m + 1 : ℕ) : ℤ) *
            ∑ s ∈ Finset.range (k + 1),
              (s.factorial : ℤ) * ((k + 1).stirlingSecond (s + 1) : ℤ) * (m.choose s : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast
        ring
  exact mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℤ) ≠ 0) hmul

private lemma sum_signedStirlingFirst_succ_mul_choose (j s : ℕ) :
    ∑ m ∈ Finset.range (j + 2), Nat.signedStirlingFirst (j + 1) m * (m.choose s : ℤ) =
      Nat.signedStirlingFirst j s + if s = 0 then 0 else Nat.signedStirlingFirst j (s - 1) := by
  have hpoly : (descPochhammer ℤ (j + 1)).comp (X + 1) = (X + 1 : ℤ[X]) * descPochhammer ℤ j := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc,
      show (X - 1 : ℤ[X]).comp (X + 1) = X by simp, comp_X]
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff s) hpoly
  have hlhs :
      ((descPochhammer ℤ (j + 1)).comp (X + 1)).coeff s =
        ∑ m ∈ Finset.range (j + 2), Nat.signedStirlingFirst (j + 1) m * (m.choose s : ℤ) := by
    rw [descPochhammer_eq_sum_C_signedStirlingFirst ℤ (j + 1), Polynomial.sum_comp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_one_pow, Int.cast_id]
  have hrhs :
      ((X + 1 : ℤ[X]) * descPochhammer ℤ j).coeff s =
        Nat.signedStirlingFirst j s + if s = 0 then 0 else Nat.signedStirlingFirst j (s - 1) := by
    rw [add_mul, one_mul, coeff_add, coeff_descPochhammer, Int.cast_id, add_comm]
    refine congrArg (Nat.signedStirlingFirst j s + ·) ?_
    cases s with
    | zero => simp
    | succ s' => simp [coeff_descPochhammer]
  rwa [hlhs, hrhs] at hcoeff

/-- Shifted signed-Stirling power expansion for negative-order poly-Cauchy numbers: for all
$j, k \in \mathbb{N}$,
$\sum_{m=0}^{j + 1} s(j + 1, m) (m + 1)^k = \sum_{s=0}^{k} s!
\genfrac{\{}{\}}{0pt}{}{k + 1}{s + 1} \bigl(s(j, s) + [s \ne 0] s(j, s - 1)\bigr)$. -/
theorem sum_signedStirlingFirst_succ_mul_add_one_pow (j k : ℕ) :
    ∑ m ∈ Finset.range (j + 2), Nat.signedStirlingFirst (j + 1) m * ((m + 1 : ℤ) ^ k) =
      ∑ s ∈ Finset.range (k + 1),
        (s.factorial : ℤ) * ((k + 1).stirlingSecond (s + 1) : ℤ) *
          (Nat.signedStirlingFirst j s +
            if s = 0 then 0 else Nat.signedStirlingFirst j (s - 1)) := by
  simp_rw [add_one_pow_eq_sum_stirlingSecond_choose _ k, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← sum_signedStirlingFirst_succ_mul_choose j s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

end Papers.arxiv_2103_15291
