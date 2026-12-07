module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Repeated Sums and
   Binomial Coefficients", arXiv:2102.12391 (v2), https://arxiv.org/abs/2102.12391, DOI:
   https://doi.org/10.30538/psrp-odam2021.0057. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12391.Defs
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Sums and Repeated Sums of Binomial Coefficients

This module formalizes Section 2 of Roudy El Haddad, *Repeated Sums and Binomial Coefficients*
(`arXiv:2102.12391v2`), proving the hockey-stick identity on closed intervals `Finset.Icc q n`,
its shifted variants, and the closed-form formula for `(m + 1)`-fold repeated sums of binomial
coefficients under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_12391.theorem_2_1`: hockey-stick sum $\sum_{i=q}^{n} \binom{i}{k}$.
- `Papers.arxiv_2102_12391.corollary_2_1` and `corollary_2_2`: lower-bound specializations and
  shifted binomial sums.
- `Papers.arxiv_2102_12391.theorem_2_2` and `theorem_2_2_symm`: closed forms for the
  `(m + 1)`-fold repeated sum of binomial coefficients.
- `Papers.arxiv_2102_12391.corollary_2_3`, `corollary_2_4`, `corollary_2_5`, and
  `corollary_2_5_symm`: zero-lower-bound specialization, repeated sums of ones, and binomial
  convolution identities.

## Source correspondence

- Section 2 (``, lines 98–288 of `Repeated_Sums_2.tex`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2102_12391

public section

/-- Hockey-stick identity on `Finset.Icc q n`: for `q ≤ n`, the sum of `i.choose k` over
`q ≤ i ≤ n` equals `(n + 1).choose (k + 1) - q.choose (k + 1)`. -/
theorem theorem_2_1 (k q n : ℕ) (hqn : q ≤ n) :
    ∑ i ∈ Finset.Icc q n, i.choose k = (n + 1).choose (k + 1) - q.choose (k + 1) := by
  induction n, hqn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_succ_succ, Nat.add_sub_cancel]
  | succ n hqn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hle : q.choose (k + 1) ≤ (n + 1).choose (k + 1) :=
      Nat.choose_le_choose (k + 1) (by omega)
    rw [← Nat.sub_add_comm hle, Nat.add_comm ((n + 1).choose (k + 1)), ← Nat.choose_succ_succ]

/-- Specializing the lower bound of the hockey-stick identity to `0` or `k` yields
`(n + 1).choose (k + 1)`. -/
theorem corollary_2_1 (k n : ℕ) :
    (∑ i ∈ Finset.Icc 0 n, i.choose k = (n + 1).choose (k + 1)) ∧
    (∑ i ∈ Finset.Icc k n, i.choose k = (n + 1).choose (k + 1)) := by
  refine ⟨?_, Nat.sum_Icc_choose n k⟩
  simpa using theorem_2_1 k 0 n (Nat.zero_le n)

/-- Shifted binomial sum over `Finset.Icc m (n + m)` and `Finset.Icc 0 n`. -/
theorem corollary_2_2 (k m n : ℕ) :
    (∑ i ∈ Finset.Icc m (n + m), i.choose k = (n + m + 1).choose (k + 1) - m.choose (k + 1)) ∧
    (∑ i ∈ Finset.Icc 0 n, (i + m).choose k = (n + m + 1).choose (k + 1) - m.choose (k + 1)) := by
  have h1 : ∑ i ∈ Finset.Icc m (n + m), i.choose k =
      (n + m + 1).choose (k + 1) - m.choose (k + 1) :=
    theorem_2_1 k m (n + m) (Nat.le_add_left m n)
  refine ⟨h1, ?_⟩
  have hIcc : Finset.Icc m (n + m) = (Finset.Icc 0 n).image (· + m) := by
    ext x
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
    constructor
    · intro ⟨hmx, hxn⟩
      exact ⟨x - m, by omega, by omega⟩
    · rintro ⟨y, hyn, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [← h1, hIcc, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]

private theorem theorem_2_2_add (m k q n : ℕ) (hqn : q ≤ n) :
    repeatedSum (fun N ↦ N.choose k) (m + 1) q n +
      ∑ j ∈ Finset.Icc 1 (m + 1),
        (q + j - 1).choose (k + j) * (n - q + (m + 1 - j)).choose (m + 1 - j) =
    (n + m + 1).choose (k + m + 1) := by
  induction m generalizing n with
  | zero =>
    rw [repeatedSum_one, theorem_2_1 k q n hqn, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.mul_one]
    have hle : q.choose (k + 1) ≤ (n + 1).choose (k + 1) :=
      Nat.choose_le_choose (k + 1) (by omega)
    exact Nat.sub_add_cancel hle
  | succ m ih =>
    have hsum :
        ∑ N ∈ Finset.Icc q n,
          (repeatedSum (fun i ↦ i.choose k) (m + 1) q N +
            ∑ j ∈ Finset.Icc 1 (m + 1),
              (q + j - 1).choose (k + j) * (N - q + (m + 1 - j)).choose (m + 1 - j)) =
        ∑ N ∈ Finset.Icc q n, (N + m + 1).choose (k + m + 1) := by
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [Finset.mem_Icc] at hN
      exact ih N hN.1
    rw [Finset.sum_add_distrib, ← repeatedSum_succ] at hsum
    have hswap :
        ∑ N ∈ Finset.Icc q n, ∑ j ∈ Finset.Icc 1 (m + 1),
          (q + j - 1).choose (k + j) * (N - q + (m + 1 - j)).choose (m + 1 - j) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (q + j - 1).choose (k + j) * (n - q + (m + 2 - j)).choose (m + 2 - j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [← Finset.mul_sum]
      congr 1
      have hIcc : Finset.Icc q n = (Finset.Icc 0 (n - q)).image (· + q) := by
        ext x
        simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
        constructor
        · intro ⟨hqx, hxn⟩
          exact ⟨x - q, by omega, by omega⟩
        · rintro ⟨y, hyn, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
      have hcongr :
          ∑ x ∈ Finset.Icc 0 (n - q),
            (x + q - q + (m + 1 - j)).choose (m + 1 - j) =
          ∑ x ∈ Finset.Icc 0 (n - q), (x + (m + 1 - j)).choose (m + 1 - j) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
      rw [hcongr, (corollary_2_2 (m + 1 - j) (m + 1 - j) (n - q)).2]
      have hzero : (m + 1 - j).choose (m + 1 - j + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have h1 : n - q + (m + 1 - j) + 1 = n - q + (m + 2 - j) := by omega
      have h2 : m + 1 - j + 1 = m + 2 - j := by omega
      rw [hzero, Nat.sub_zero, h1, h2]
    have hrhs :
        ∑ N ∈ Finset.Icc q n, (N + m + 1).choose (k + m + 1) =
        (n + m + 2).choose (k + m + 2) - (q + m + 1).choose (k + m + 2) := by
      have hIcc : Finset.Icc q n = (Finset.Icc 0 (n - q)).image (· + q) := by
        ext x
        simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
        constructor
        · intro ⟨hqx, hxn⟩
          exact ⟨x - q, by omega, by omega⟩
        · rintro ⟨y, hyn, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
      have hcongr :
          ∑ x ∈ Finset.Icc 0 (n - q), (x + q + m + 1).choose (k + m + 1) =
          ∑ x ∈ Finset.Icc 0 (n - q), (x + (q + m + 1)).choose (k + m + 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have harg : x + q + m + 1 = x + (q + m + 1) := by omega
        rw [harg]
      rw [hcongr, (corollary_2_2 (k + m + 1) (q + m + 1) (n - q)).2]
      have h1 : n - q + (q + m + 1) + 1 = n + m + 2 := by omega
      have h2 : k + m + 1 + 1 = k + m + 2 := by omega
      rw [h1, h2]
    rw [hswap, hrhs] at hsum
    have hle : (q + m + 1).choose (k + m + 2) ≤ (n + m + 2).choose (k + m + 2) :=
      Nat.choose_le_choose (k + m + 2) (by omega)
    have hsplit :
        ∑ j ∈ Finset.Icc 1 (m + 2),
          (q + j - 1).choose (k + j) * (n - q + (m + 2 - j)).choose (m + 2 - j) =
        (∑ j ∈ Finset.Icc 1 (m + 1),
          (q + j - 1).choose (k + j) * (n - q + (m + 2 - j)).choose (m + 2 - j)) +
        (q + m + 1).choose (k + m + 2) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      have htop :
          (q + (m + 2) - 1).choose (k + (m + 2)) *
            (n - q + (m + 2 - (m + 2))).choose (m + 2 - (m + 2)) =
          (q + m + 1).choose (k + m + 2) := by
        have ha : q + (m + 2) - 1 = q + m + 1 := by omega
        have hb : k + (m + 2) = k + m + 2 := by omega
        have hc : m + 2 - (m + 2) = 0 := by omega
        rw [ha, hb, hc, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one]
      rw [htop]
    have h1 : n + (m + 1) + 1 = n + m + 2 := by omega
    have h2 : k + (m + 1) + 1 = k + m + 2 := by omega
    rw [h1, h2, hsplit, ← Nat.add_assoc, hsum, Nat.sub_add_cancel hle]

/-- Closed-form expression for the `(m + 1)`-fold repeated sum of `N.choose k` over
`q ≤ N ≤ n`. -/
theorem theorem_2_2 (m k q n : ℕ) (hqn : q ≤ n) :
    repeatedSum (fun N ↦ N.choose k) (m + 1) q n =
      (n + m + 1).choose (k + m + 1) -
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (q + j - 1).choose (k + j) * (n - q + (m + 1 - j)).choose (m + 1 - j) :=
  Nat.eq_sub_of_add_eq (theorem_2_2_add m k q n hqn)

/-- Symmetric form of the `(m + 1)`-fold repeated binomial sum obtained by applying binomial
coefficient symmetry to both factors in the correction sum when `k + 1 ≤ q`. -/
theorem theorem_2_2_symm (m k q n : ℕ) (hqn : q ≤ n) (hkq : k + 1 ≤ q) :
    repeatedSum (fun N ↦ N.choose k) (m + 1) q n =
      (n + m + 1).choose (k + m + 1) -
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (q + j - 1).choose (q - 1 - k) * (n - q + (m + 1 - j)).choose (n - q) := by
  rw [theorem_2_2 m k q n hqn]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have h1 : (q + j - 1).choose (k + j) = (q + j - 1).choose (q - 1 - k) := by
    have hle : k + j ≤ q + j - 1 := by omega
    have hdiff : q + j - 1 - (k + j) = q - 1 - k := by omega
    rw [← hdiff, Nat.choose_symm hle]
  have h2 : (n - q + (m + 1 - j)).choose (m + 1 - j) =
      (n - q + (m + 1 - j)).choose (n - q) :=
    Nat.choose_symm_add.symm
  rw [h1, h2]

/-- Starting the `(m + 1)`-fold repeated sum of `N.choose k` at `0` collapses the sum to
`(n + m + 1).choose (k + m + 1)`. -/
theorem corollary_2_3 (m k n : ℕ) :
    repeatedSum (fun N ↦ N.choose k) (m + 1) 0 n = (n + m + 1).choose (k + m + 1) := by
  rw [theorem_2_2 m k 0 n (Nat.zero_le n)]
  have hzero :
      ∑ j ∈ Finset.Icc 1 (m + 1),
        (0 + j - 1).choose (k + j) * (n - 0 + (m + 1 - j)).choose (m + 1 - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hlt : 0 + j - 1 < k + j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.zero_mul]
  rw [hzero, Nat.sub_zero]

/-- The `(m + 1)`-fold repeated sum of `1` over `q ≤ N ≤ n` equals
`(n - q + m + 1).choose (m + 1)`. -/
theorem corollary_2_4 (m q n : ℕ) (hqn : q ≤ n) :
    repeatedSum (fun _ ↦ (1 : ℕ)) (m + 1) q n = (n - q + m + 1).choose (m + 1) := by
  rw [repeatedSum_shift_of_le (fun _ ↦ (1 : ℕ)) (m + 1) hqn]
  have hcongr :
      repeatedSum (fun _ ↦ (1 : ℕ)) (m + 1) 0 (n - q) =
      repeatedSum (fun N ↦ N.choose 0) (m + 1) 0 (n - q) := by
    refine repeatedSum_succ_congr m 0 (n - q) fun i _ _ ↦ ?_
    exact (Nat.choose_zero_right i).symm
  rw [hcongr, corollary_2_3 m 0 (n - q), Nat.zero_add]

/-- Binomial convolution identity obtained by comparing the `k = 0` repeated binomial sum with
the repeated sum of ones. -/
theorem corollary_2_5 (m q n : ℕ) (hqn : q ≤ n) :
    ∑ j ∈ Finset.Icc 1 (m + 1),
      (q + j - 1).choose j * (n - q + (m + 1 - j)).choose (m + 1 - j) =
    (n + m + 1).choose (m + 1) - (n - q + m + 1).choose (m + 1) := by
  have hadd := theorem_2_2_add m 0 q n hqn
  have hcongr :
      repeatedSum (fun N ↦ N.choose 0) (m + 1) q n =
      repeatedSum (fun _ ↦ (1 : ℕ)) (m + 1) q n := by
    refine repeatedSum_succ_congr m q n fun i _ _ ↦ ?_
    exact Nat.choose_zero_right i
  rw [hcongr, corollary_2_4 m q n hqn, Nat.zero_add] at hadd
  have hsum :
      ∑ j ∈ Finset.Icc 1 (m + 1),
        (q + j - 1).choose (0 + j) * (n - q + (m + 1 - j)).choose (m + 1 - j) =
      ∑ j ∈ Finset.Icc 1 (m + 1),
        (q + j - 1).choose j * (n - q + (m + 1 - j)).choose (m + 1 - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.zero_add]
  rw [hsum, Nat.add_comm] at hadd
  exact Nat.eq_sub_of_add_eq hadd

/-- Symmetric form of the binomial convolution identity for `1 ≤ q`. -/
theorem corollary_2_5_symm (m q n : ℕ) (hqn : q ≤ n) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Icc 1 (m + 1),
      (q + j - 1).choose (q - 1) * (n - q + (m + 1 - j)).choose (n - q) =
    (n + m + 1).choose (m + 1) - (n - q + m + 1).choose (m + 1) := by
  rw [← corollary_2_5 m q n hqn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have h1 : (q + j - 1).choose (q - 1) = (q + j - 1).choose j := by
    have hle : j ≤ q + j - 1 := by omega
    have hdiff : q + j - 1 - j = q - 1 := by omega
    rw [← hdiff, Nat.choose_symm hle]
  have h2 : (n - q + (m + 1 - j)).choose (n - q) =
      (n - q + (m + 1 - j)).choose (m + 1 - j) :=
    Nat.choose_symm_add
  rw [h1, h2]

end

end Papers.arxiv_2102_12391
