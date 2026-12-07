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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Multiplicity Tuples, Shifted Multinomials, and Partition Coefficients

This module develops the combinatorial integer-partition and multinomial foundations for Roudy El
Haddad, *Explicit Formula for the $n$-th Derivative of a Quotient* (`arXiv:2104.07024v4`) inside
`namespace Papers.arxiv_2104_07024`:

- **Multiplicity representation of integer partitions**:
  For `p : m.Partition`, the part-multiplicity profile `i ↦ p.parts.count i` vanishes above `m`
  (`count_parts_eq_zero_of_gt`), satisfies the weighted sum $\sum_{i=1}^{m} i\, y_i = m$
  (`sum_Icc_mul_count`) and total-part-count identity $\sum_{i=1}^{m} y_i = |p|$
  (`sum_Icc_count`), extends unchanged to `Finset.Icc 1 n` for `m ≤ n`, and induces an explicit
  equivalence `equivMultiplicityTuple` between `m.Partition` and
  `{ y : Fin m → ℕ // ∑ i : Fin m, ((i : ℕ) + 1) * y i = m }`.
- **Partition multinomial coefficients**:
  Defines `partCountMultinomial` as $\binom{r_k}{y_{k,1}, \dots, y_{k,m}}$, proves stability under
  zero-extension to `Finset.Icc 1 n`, factorial clearing, equality with `Multiset.countPerms`, and
  the part-factorial identities connecting `p.parts.multinomial` and
  `((n - m) ::ₘ p.parts).multinomial` to $m!$ and $n!$.
- **Shifted multinomial coefficients and multinomial sum identities**:
  Defines `shiftedMultinomial s Y j` with an explicit zero guard when `Y j = 0`, proves the
  factorial absorption identity `sum_mul_shiftedMultinomial`, the shifted-multinomial sum
  identities (`sum_shiftedMultinomial_eq_multinomial`, `sum_range_shiftedMultinomial_sub`,
  `sum_Icc_shiftedMultinomial_eq_multinomial`,
  `sum_range_shiftedMultinomial_eq_partCountMultinomial`,
  `sum_Icc_shiftedMultinomial_eq_partCountMultinomial`), the weighted sum identity
  `card_mul_sum_Icc_mul_shiftedMultinomial`, and the bounded `Finset.piAntidiag` multinomial sum
  identities (`sum_piAntidiag_le_multinomial`, `sum_Icc_piAntidiag_le_multinomial`).
- **Single-part partition insertion reindexing**:
  Proves `sum_sub_partition_eq_sum_shiftedMultinomial` over any commutative semiring via
  `Nat.Partition.partitionWithPartEquiv`.
- **Rational partition coefficients**:
  Defines `coeffC`, `coeffCBar`, `coeffP`, `coeffPBar`, `coeffQ`, and `coeffQBar` in `ℚ`, along
  with sign factorizations by `(-1) ^ p.parts.card` and factorial-multinomial bridges.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2104_07024`:

- `count_parts_eq_zero_of_gt`, `sum_Icc_mul_count`, `sum_Icc_mul_count_of_le`, `sum_Icc_count`,
  `sum_Icc_count_of_le`, `card_parts_pos`, `equivMultiplicityTuple`,
  `equivMultiplicityTuple_apply_coe`, `count_parts_equivMultiplicityTuple_symm`.
- `partCountMultinomial`, `partCountMultinomial_def`, `partCountMultinomial_zero`,
  `partCountMultinomial_one`, `partCountMultinomial_eq_of_le`,
  `partCountMultinomial_mul_prod_factorial`, `partCountMultinomial_eq_countPerms`,
  `parts_multinomial_mul_prod_factorial_pow`, `cons_sub_multinomial_mul_factorial_mul_prod`.
- `shiftedMultinomial`, `shiftedMultinomial_def`, `shiftedMultinomial_of_eq_zero`,
  `shiftedMultinomial_of_ne_zero`, `sum_mul_shiftedMultinomial`,
  `sum_shiftedMultinomial_eq_multinomial`, `sum_range_shiftedMultinomial_sub`,
  `sum_Icc_shiftedMultinomial_eq_multinomial`,
  `sum_range_shiftedMultinomial_eq_partCountMultinomial`,
  `sum_Icc_shiftedMultinomial_eq_partCountMultinomial`,
  `card_mul_sum_Icc_mul_shiftedMultinomial`.
- `sum_piAntidiag_le_multinomial`, `sum_Icc_piAntidiag_le_multinomial`.
- `sum_sub_partition_eq_sum_shiftedMultinomial`.
- `coeffC`, `coeffCBar`, `coeffP`, `coeffPBar`, `coeffQ`, `coeffQBar`,
  `coeffCBar_eq_neg_one_pow_mul_coeffC`, `coeffPBar_eq_neg_one_pow_mul_coeffP`,
  `coeffQBar_eq_neg_one_pow_mul_coeffQ`,
  `partCountMultinomial_mul_coeffQ_eq_card_factorial_mul_coeffP`,
  `partCountMultinomial_mul_coeffQBar_eq_card_factorial_mul_coeffPBar`,
  `partCountMultinomial_mul_prod_inv_pow_eq_card_factorial_mul_coeffC`,
  `partition_two_one_one_witness`.

## Source correspondence

Source file: `DerivativeOfAQuotient.tex` (`arXiv:2104.07024v4`):

- Section 2, Definition of partition multiplicities, Eq. (1), ``, ``
  (lines 78–94), and zero-extended multiplicity tuples (lines 200, 571):
  `Papers.arxiv_2104_07024.count_parts_eq_zero_of_gt`,
  `Papers.arxiv_2104_07024.sum_Icc_mul_count`,
  `Papers.arxiv_2104_07024.sum_Icc_mul_count_of_le`,
  `Papers.arxiv_2104_07024.sum_Icc_count`,
  `Papers.arxiv_2104_07024.sum_Icc_count_of_le`,
  `Papers.arxiv_2104_07024.card_parts_pos`,
  `Papers.arxiv_2104_07024.equivMultiplicityTuple`.
- Section 2, partition multinomial coefficients and Remark on $I_k, P_k$ (lines 131, 150–155),
  and Section 3, Remark on $\binom{n}{I_k, n - \pi_k}$ (lines 349–356):
  `Papers.arxiv_2104_07024.partCountMultinomial`,
  `Papers.arxiv_2104_07024.partCountMultinomial_eq_of_le`,
  `Papers.arxiv_2104_07024.partCountMultinomial_mul_prod_factorial`,
  `Papers.arxiv_2104_07024.partCountMultinomial_eq_countPerms`,
  `Papers.arxiv_2104_07024.parts_multinomial_mul_prod_factorial_pow`,
  `Papers.arxiv_2104_07024.cons_sub_multinomial_mul_factorial_mul_prod`.
- Section 2, Lemma 2.1 (``, lines 105–124) and Section 4.2 weighted sum step
  (lines 583–585):
  `Papers.arxiv_2104_07024.shiftedMultinomial`,
  `Papers.arxiv_2104_07024.sum_mul_shiftedMultinomial`,
  `Papers.arxiv_2104_07024.sum_shiftedMultinomial_eq_multinomial`,
  `Papers.arxiv_2104_07024.sum_range_shiftedMultinomial_sub`,
  `Papers.arxiv_2104_07024.sum_Icc_shiftedMultinomial_eq_multinomial`,
  `Papers.arxiv_2104_07024.sum_range_shiftedMultinomial_eq_partCountMultinomial`,
  `Papers.arxiv_2104_07024.sum_Icc_shiftedMultinomial_eq_partCountMultinomial`,
  `Papers.arxiv_2104_07024.card_mul_sum_Icc_mul_shiftedMultinomial`.
- Section 2, Proposition 2.2 (``, lines 262–284):
  `Papers.arxiv_2104_07024.sum_piAntidiag_le_multinomial`,
  `Papers.arxiv_2104_07024.sum_Icc_piAntidiag_le_multinomial`.
- Section 2 (lines 200–221) and Section 4.2 (lines 571–583), single-part insertion reindexing:
  `Papers.arxiv_2104_07024.sum_sub_partition_eq_sum_shiftedMultinomial`.
- Section 4, Eqs. (7)–(9) (lines 359–370) and Section 4.1–4.2 coefficient relations
  (lines 390–406, 520–524):
  `Papers.arxiv_2104_07024.coeffC`, `Papers.arxiv_2104_07024.coeffCBar`,
  `Papers.arxiv_2104_07024.coeffP`, `Papers.arxiv_2104_07024.coeffPBar`,
  `Papers.arxiv_2104_07024.coeffQ`, `Papers.arxiv_2104_07024.coeffQBar`,
  `Papers.arxiv_2104_07024.coeffCBar_eq_neg_one_pow_mul_coeffC`,
  `Papers.arxiv_2104_07024.coeffPBar_eq_neg_one_pow_mul_coeffP`,
  `Papers.arxiv_2104_07024.coeffQBar_eq_neg_one_pow_mul_coeffQ`,
  `Papers.arxiv_2104_07024.partCountMultinomial_mul_coeffQ_eq_card_factorial_mul_coeffP`,
  `Papers.arxiv_2104_07024.partCountMultinomial_mul_coeffQBar_eq_card_factorial_mul_coeffPBar`,
  `Papers.arxiv_2104_07024.partCountMultinomial_mul_prod_inv_pow_eq_card_factorial_mul_coeffC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_07024

open scoped Nat

/-! ### Section 1: Multiplicity Representation of Integer Partitions -/

private theorem parts_toFinset_subset_Icc {m : ℕ} (p : m.Partition) :
    p.parts.toFinset ⊆ Finset.Icc 1 m := by
  intro i hi
  have hmem : i ∈ p.parts := Multiset.mem_toFinset.mp hi
  exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩

/-- Every integer strictly greater than `m` has multiplicity `0` in any partition `p` of `m`. -/
theorem count_parts_eq_zero_of_gt {m i : ℕ} (p : m.Partition) (hi : m < i) :
    p.parts.count i = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ hi.not_ge (p.le_of_mem_parts hmem)

/-- For any partition `p` of `m`, the size-weighted sum of part multiplicities over
`Finset.Icc 1 m` equals `m`. -/
theorem sum_Icc_mul_count {m : ℕ} (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i = m := by
  have hsub :
      ∑ i ∈ p.parts.toFinset, i * p.parts.count i =
        ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i := by
    refine Finset.sum_subset (parts_toFinset_subset_Icc p) fun i _ hi ↦ ?_
    rw [Multiset.mem_toFinset] at hi
    rw [Multiset.count_eq_zero.mpr hi, mul_zero]
  calc
    ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i
        = ∑ i ∈ p.parts.toFinset, i * p.parts.count i := hsub.symm
    _ = ∑ i ∈ p.parts.toFinset, p.parts.count i • i :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = m := p.parts_sum

/-- Zero-extended weighted multiplicity sum: if `m ≤ n`, summing `i * p.parts.count i` over
`Finset.Icc 1 n` for `p : m.Partition` equals `m`. -/
theorem sum_Icc_mul_count_of_le {m n : ℕ} (hmn : m ≤ n) (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i = m := by
  calc
    ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i
        = ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun i hi hni ↦ ?_
          rw [Finset.mem_Icc] at hi hni
          rw [count_parts_eq_zero_of_gt p (by omega), mul_zero]
    _ = m := sum_Icc_mul_count p

/-- For any partition `p` of `m`, the sum of part multiplicities over `Finset.Icc 1 m` equals the
number of parts `p.parts.card`. -/
theorem sum_Icc_count {m : ℕ} (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 m, p.parts.count i = p.parts.card := by
  rw [← Multiset.toFinset_sum_count_eq p.parts]
  symm
  refine Finset.sum_subset (parts_toFinset_subset_Icc p) fun i _ hi ↦ ?_
  rw [Multiset.mem_toFinset] at hi
  exact Multiset.count_eq_zero.mpr hi

/-- Zero-extended part-multiplicity sum: if `m ≤ n`, summing `p.parts.count i` over
`Finset.Icc 1 n` for `p : m.Partition` equals `p.parts.card`. -/
theorem sum_Icc_count_of_le {m n : ℕ} (hmn : m ≤ n) (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 n, p.parts.count i = p.parts.card := by
  rw [← sum_Icc_count p]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun i hi hni ↦ ?_
  rw [Finset.mem_Icc] at hi hni
  exact count_parts_eq_zero_of_gt p (by omega)

/-- Every partition of a positive integer `n ≥ 1` has at least one part. -/
theorem card_parts_pos {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    1 ≤ p.parts.card := by
  by_contra h0
  have hcard : p.parts.card = 0 := by omega
  have hsum := p.parts_sum
  rw [Multiset.card_eq_zero.mp hcard, Multiset.sum_zero] at hsum
  omega

private theorem sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ i : Fin m, f ((i : ℕ) + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  refine Finset.sum_bij (fun i _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private theorem count_sum_replicate_zero {m : ℕ} (y : Fin m → ℕ) :
    (∑ i : Fin m, Multiset.replicate (y i) ((i : ℕ) + 1)).count 0 = 0 := by
  rw [Multiset.count_sum']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Multiset.count_replicate, ite_eq_right (by omega)]

private theorem count_sum_replicate_succ {m : ℕ} (y : Fin m → ℕ) (k : ℕ) :
    (∑ i : Fin m, Multiset.replicate (y i) ((i : ℕ) + 1)).count (k + 1) =
      if hk : k < m then y ⟨k, hk⟩ else 0 := by
  rw [Multiset.count_sum']
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hval : (i : ℕ) + 1 ≠ k + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
      rw [Multiset.count_replicate, ite_eq_right hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right (by omega)]

private theorem sum_sum_replicate {m : ℕ} (y : Fin m → ℕ) :
    (∑ i : Fin m, Multiset.replicate (y i) ((i : ℕ) + 1)).sum =
      ∑ i : Fin m, ((i : ℕ) + 1) * y i := by
  rw [Multiset.sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- Equivalence between integer partitions `p : m.Partition` and multiplicity `m`-tuples
`y : Fin m → ℕ` satisfying $\sum_{i=0}^{m-1} (i + 1) y_i = m$. -/
def equivMultiplicityTuple (m : ℕ) :
    m.Partition ≃ { y : Fin m → ℕ // ∑ i : Fin m, ((i : ℕ) + 1) * y i = m } where
  toFun p :=
    ⟨fun i ↦ p.parts.count ((i : ℕ) + 1), by
      rw [sum_fin_succ_eq_sum_Icc m (fun k ↦ k * p.parts.count k)]
      exact sum_Icc_mul_count p⟩
  invFun y :=
    { parts := ∑ i : Fin m, Multiset.replicate (y.1 i) ((i : ℕ) + 1)
      parts_pos := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact absurd (Multiset.count_pos.mpr hk)
            (by rw [count_sum_replicate_zero]; omega)
        · exact hpos
      parts_sum := by
        rw [sum_sum_replicate, y.2] }
  left_inv p := by
    ext1
    apply Nat.Partition.parts_eq_of_count_succ
    intro k
    change (∑ i : Fin m,
        Multiset.replicate (p.parts.count ((i : ℕ) + 1)) ((i : ℕ) + 1)).count (k + 1) =
      p.parts.count (k + 1)
    rw [count_sum_replicate_succ]
    split_ifs with hk
    · rfl
    · exact (count_parts_eq_zero_of_gt p (by omega)).symm
  right_inv y := by
    ext i
    change (∑ j : Fin m, Multiset.replicate (y.1 j) ((j : ℕ) + 1)).count ((i : ℕ) + 1) = y.1 i
    rw [count_sum_replicate_succ, dite_eq_left i.isLt]

@[scoped simp]
theorem equivMultiplicityTuple_apply_coe {m : ℕ} (p : m.Partition) (i : Fin m) :
    (equivMultiplicityTuple m p : Fin m → ℕ) i = p.parts.count ((i : ℕ) + 1) := by
  rfl

@[scoped simp]
theorem count_parts_equivMultiplicityTuple_symm {m : ℕ}
    (y : { y : Fin m → ℕ // ∑ i : Fin m, ((i : ℕ) + 1) * y i = m }) (i : Fin m) :
    ((equivMultiplicityTuple m).symm y).parts.count ((i : ℕ) + 1) = (y : Fin m → ℕ) i :=
  congrFun (congrArg Subtype.val ((equivMultiplicityTuple m).apply_symm_apply y)) i

/-! ### Section 2: Partition Multinomial Coefficients -/

/-- The part-multiplicity multinomial coefficient $\binom{|p|}{y_1, \dots, y_m}$ of a partition
`p : m.Partition`, counting distinct permutations of `p.parts`. -/
def partCountMultinomial {m : ℕ} (p : m.Partition) : ℕ :=
  Nat.multinomial (Finset.Icc 1 m) (fun i ↦ p.parts.count i)

/-- Definitional unfolding of `partCountMultinomial`. -/
theorem partCountMultinomial_def {m : ℕ} (p : m.Partition) :
    partCountMultinomial p = Nat.multinomial (Finset.Icc 1 m) (fun i ↦ p.parts.count i) := by
  rfl

@[scoped simp]
theorem partCountMultinomial_zero (p : (0 : ℕ).Partition) :
    partCountMultinomial p = 1 := by
  simp [partCountMultinomial_def]

@[scoped simp]
theorem partCountMultinomial_one (p : (1 : ℕ).Partition) :
    partCountMultinomial p = 1 := by
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [partCountMultinomial_def, hIcc, Nat.multinomial_singleton]

/-- Zero-extension invariance: for `m ≤ n` and `p : m.Partition`, computing `Nat.multinomial` of
`i ↦ p.parts.count i` over `Finset.Icc 1 n` agrees with `partCountMultinomial p`. -/
theorem partCountMultinomial_eq_of_le {m n : ℕ} (hmn : m ≤ n) (p : m.Partition) :
    Nat.multinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) = partCountMultinomial p := by
  rw [partCountMultinomial_def]
  symm
  refine Nat.multinomial_congr_of_sdiff (Finset.Icc_subset_Icc_right hmn) (fun i hi ↦ ?_)
    (fun _ _ ↦ rfl)
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hi
  exact count_parts_eq_zero_of_gt p (by omega)

/-- Factorial clearing identity for `partCountMultinomial`: multiplying by
$\prod_{i=1}^m y_i!$ yields `p.parts.card !`. -/
theorem partCountMultinomial_mul_prod_factorial {m : ℕ} (p : m.Partition) :
    partCountMultinomial p * ∏ i ∈ Finset.Icc 1 m, (p.parts.count i)! = p.parts.card ! := by
  rw [partCountMultinomial_def, mul_comm, Nat.multinomial_spec, sum_Icc_count p]

/-- `partCountMultinomial p` equals `p.parts.countPerms`, the number of distinct permutations of
the multiset of parts of `p`. -/
theorem partCountMultinomial_eq_countPerms {m : ℕ} (p : m.Partition) :
    partCountMultinomial p = p.parts.countPerms := by
  rw [partCountMultinomial_def, Multiset.countPerms]
  have hsupp : p.parts.toFinsupp.support ⊆ Finset.Icc 1 m := by
    rw [Multiset.toFinsupp_support]
    exact parts_toFinset_subset_Icc p
  rw [← Finsupp.multinomial_of_support_subset hsupp]
  exact Nat.multinomial_congr fun i _ ↦ (Multiset.toFinsupp_apply p.parts i).symm

private theorem multiset_multinomial_mul_prod_map_factorial (s : Multiset ℕ) :
    s.multinomial * (s.map Nat.factorial).prod = s.sum ! := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.multinomial_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    calc
      (x + s.sum).choose x * s.multinomial * (x ! * (s.map Nat.factorial).prod)
          = (x + s.sum).choose x * x ! * (s.multinomial * (s.map Nat.factorial).prod) := by ring
      _ = (x + s.sum).choose x * x ! * s.sum ! := by rw [ih]
      _ = (x + s.sum)! := by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x s.sum)
          rwa [Nat.add_sub_cancel_left] at h

private theorem prod_Icc_factorial_pow_count {m : ℕ} (p : m.Partition) :
    ∏ i ∈ Finset.Icc 1 m, (i !) ^ (p.parts.count i) = (p.parts.map Nat.factorial).prod := by
  rw [Finset.prod_multiset_map_count]
  symm
  refine Finset.prod_subset (parts_toFinset_subset_Icc p) fun i _ hi ↦ ?_
  rw [Multiset.mem_toFinset] at hi
  rw [Multiset.count_eq_zero.mpr hi, pow_zero]

/-- Factorial clearing identity for `p.parts.multinomial`:
`p.parts.multinomial * ∏ i ∈ Finset.Icc 1 m, (i !) ^ (p.parts.count i) = m !`. -/
theorem parts_multinomial_mul_prod_factorial_pow {m : ℕ} (p : m.Partition) :
    p.parts.multinomial * ∏ i ∈ Finset.Icc 1 m, (i !) ^ (p.parts.count i) = m ! := by
  rw [prod_Icc_factorial_pow_count, multiset_multinomial_mul_prod_map_factorial, p.parts_sum]

/-- Factorial clearing identity for `((n - m) ::ₘ p.parts).multinomial` when `m ≤ n`:
multiplying by `(n - m)! * ∏ i ∈ Finset.Icc 1 m, (i !) ^ (p.parts.count i)` yields `n !`. -/
theorem cons_sub_multinomial_mul_factorial_mul_prod {m n : ℕ} (hmn : m ≤ n) (p : m.Partition) :
    ((n - m) ::ₘ p.parts).multinomial * (n - m)! *
      ∏ i ∈ Finset.Icc 1 m, (i !) ^ (p.parts.count i) = n ! := by
  have hcons := multiset_multinomial_mul_prod_map_factorial ((n - m) ::ₘ p.parts)
  rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, p.parts_sum,
    Nat.sub_add_cancel hmn, ← prod_Icc_factorial_pow_count, ← mul_assoc] at hcons
  exact hcons

/-! ### Section 3: Shifted Multinomial Coefficients and Multinomial Sum Identities -/

/-- The `j`-shifted multinomial coefficient
$\binom{\sum_{i \in s} Y_i - 1}{Y_1, \dots, Y_j - 1, \dots}$, explicitly guarded to equal `0` when
`Y j = 0` so that natural-number subtraction at `0` cannot produce a spurious positive term. -/
def shiftedMultinomial {α : Type*} [DecidableEq α] (s : Finset α) (Y : α → ℕ) (j : α) : ℕ :=
  if Y j = 0 then 0 else Nat.multinomial s (Function.update Y j (Y j - 1))

/-- Definitional unfolding of `shiftedMultinomial`. -/
theorem shiftedMultinomial_def {α : Type*} [DecidableEq α]
    (s : Finset α) (Y : α → ℕ) (j : α) :
    shiftedMultinomial s Y j =
      if Y j = 0 then 0 else Nat.multinomial s (Function.update Y j (Y j - 1)) := by
  rfl

@[scoped simp]
theorem shiftedMultinomial_of_eq_zero {α : Type*} [DecidableEq α]
    (s : Finset α) {Y : α → ℕ} {j : α} (h : Y j = 0) :
    shiftedMultinomial s Y j = 0 := by
  simp [shiftedMultinomial_def, h]

/-- When `Y j ≠ 0`, `shiftedMultinomial s Y j` unfolds to `Nat.multinomial` at the updated
profile `Function.update Y j (Y j - 1)`. -/
theorem shiftedMultinomial_of_ne_zero {α : Type*} [DecidableEq α]
    (s : Finset α) {Y : α → ℕ} {j : α} (h : Y j ≠ 0) :
    shiftedMultinomial s Y j = Nat.multinomial s (Function.update Y j (Y j - 1)) := by
  simp [shiftedMultinomial_def, h]

/-- Factorial absorption identity for `shiftedMultinomial`: for every `j ∈ s`,
`(∑ i ∈ s, Y i) * shiftedMultinomial s Y j = Y j * Nat.multinomial s Y`. -/
theorem sum_mul_shiftedMultinomial {α : Type*} [DecidableEq α] {s : Finset α}
    (Y : α → ℕ) {j : α} (hj : j ∈ s) :
    (∑ i ∈ s, Y i) * shiftedMultinomial s Y j = Y j * Nat.multinomial s Y := by
  by_cases h0 : Y j = 0
  · rw [shiftedMultinomial_of_eq_zero s h0, h0, mul_zero, zero_mul]
  · rw [shiftedMultinomial_of_ne_zero s h0]
    have hYj : 1 ≤ Y j := Nat.pos_of_ne_zero h0
    set Y' := Function.update Y j (Y j - 1)
    have hsum : ∑ i ∈ s, Y i = ∑ i ∈ s, Y' i + 1 := by
      rw [← Finset.add_sum_erase s Y hj, ← Finset.add_sum_erase s Y' hj]
      have herase : ∑ i ∈ s.erase j, Y' i = ∑ i ∈ s.erase j, Y i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      have hself : Y' j = Y j - 1 := Function.update_self j (Y j - 1) Y
      rw [herase, hself]
      omega
    have hprod : ∏ i ∈ s, (Y i)! = Y j * ∏ i ∈ s, (Y' i)! := by
      rw [← Finset.mul_prod_erase s (fun i ↦ (Y i)!) hj,
        ← Finset.mul_prod_erase s (fun i ↦ (Y' i)!) hj]
      have herase : ∏ i ∈ s.erase j, (Y' i)! = ∏ i ∈ s.erase j, (Y i)! :=
        Finset.prod_congr rfl fun i hi ↦ by
          dsimp only [Y']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hself : Y' j = Y j - 1 := Function.update_self j (Y j - 1) Y
      have hfac : (Y j)! = Y j * (Y j - 1)! := by
        conv_lhs => rw [← Nat.sub_add_cancel hYj, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hYj]
      rw [herase, hself, hfac, mul_assoc]
    have hpos : 0 < ∏ i ∈ s, (Y i)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc
      (∑ i ∈ s, Y i) * Nat.multinomial s Y' * ∏ i ∈ s, (Y i)!
          = Y j * ((∑ i ∈ s, Y i) * ((∏ i ∈ s, (Y' i)!) * Nat.multinomial s Y')) := by
            rw [hprod]; ring
      _ = Y j * ((∑ i ∈ s, Y' i + 1) * (∑ i ∈ s, Y' i)!) := by
            rw [Nat.multinomial_spec, hsum]
      _ = Y j * (∑ i ∈ s, Y i)! := by
            rw [← Nat.factorial_succ, ← hsum]
      _ = Y j * ((∏ i ∈ s, (Y i)!) * Nat.multinomial s Y) := by
            rw [Nat.multinomial_spec]
      _ = Y j * Nat.multinomial s Y * ∏ i ∈ s, (Y i)! := by ring

/-- Summing `shiftedMultinomial s Y j` over `j ∈ s` recovers `Nat.multinomial s Y` whenever
`1 ≤ ∑ i ∈ s, Y i`. -/
theorem sum_shiftedMultinomial_eq_multinomial {α : Type*} [DecidableEq α] {s : Finset α}
    {Y : α → ℕ} (hY : 1 ≤ ∑ i ∈ s, Y i) :
    ∑ j ∈ s, shiftedMultinomial s Y j = Nat.multinomial s Y := by
  refine Nat.eq_of_mul_eq_mul_left hY ?_
  rw [Finset.mul_sum]
  calc
    ∑ j ∈ s, (∑ i ∈ s, Y i) * shiftedMultinomial s Y j
        = ∑ j ∈ s, Y j * Nat.multinomial s Y :=
          Finset.sum_congr rfl fun j hj ↦ sum_mul_shiftedMultinomial Y hj
    _ = (∑ i ∈ s, Y i) * Nat.multinomial s Y :=
          (Finset.sum_mul s Y (Nat.multinomial s Y)).symm

/-- Reindexing `j ↦ n - j` identifies the sum of `shiftedMultinomial (Finset.Icc 1 n) Y (n - j)`
over `j ∈ Finset.range n` with the sum over `j ∈ Finset.Icc 1 n`. -/
theorem sum_range_shiftedMultinomial_sub (n : ℕ) (Y : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, shiftedMultinomial (Finset.Icc 1 n) Y (n - j) =
      ∑ j ∈ Finset.Icc 1 n, shiftedMultinomial (Finset.Icc 1 n) Y j := by
  refine Finset.sum_nbij' (fun j ↦ n - j) (fun k ↦ n - k) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega

/-- Summing `shiftedMultinomial (Finset.Icc 1 n) Y j` over `j ∈ Finset.Icc 1 n` equals
`Nat.multinomial (Finset.Icc 1 n) Y` whenever `1 ≤ ∑ i ∈ Finset.Icc 1 n, Y i`. -/
theorem sum_Icc_shiftedMultinomial_eq_multinomial {n : ℕ} {Y : ℕ → ℕ}
    (hY : 1 ≤ ∑ i ∈ Finset.Icc 1 n, Y i) :
    ∑ j ∈ Finset.Icc 1 n, shiftedMultinomial (Finset.Icc 1 n) Y j =
      Nat.multinomial (Finset.Icc 1 n) Y :=
  sum_shiftedMultinomial_eq_multinomial hY

/-- For any positive integer `n ≥ 1` and partition `p : n.Partition`, summing the shifted
part-multiplicity multinomials over `Finset.Icc 1 n` recovers `partCountMultinomial p`. -/
theorem sum_Icc_shiftedMultinomial_eq_partCountMultinomial {n : ℕ} (hn : 1 ≤ n)
    (p : n.Partition) :
    ∑ j ∈ Finset.Icc 1 n,
        shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) j =
      partCountMultinomial p := by
  have hY : 1 ≤ ∑ i ∈ Finset.Icc 1 n, p.parts.count i := by
    rw [sum_Icc_count p]
    exact card_parts_pos hn p
  exact sum_Icc_shiftedMultinomial_eq_multinomial hY

/-- For any positive integer `n ≥ 1` and partition `p : n.Partition`, summing the reflected shifted
part-multiplicity multinomials at `n - j` over `j ∈ Finset.range n` recovers
`partCountMultinomial p`. -/
theorem sum_range_shiftedMultinomial_eq_partCountMultinomial {n : ℕ} (hn : 1 ≤ n)
    (p : n.Partition) :
    ∑ j ∈ Finset.range n,
        shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) (n - j) =
      partCountMultinomial p := by
  rw [sum_range_shiftedMultinomial_sub,
    sum_Icc_shiftedMultinomial_eq_partCountMultinomial hn p]

/-- Weighted shifted-multinomial identity for any partition `p : n.Partition`, equating
`p.parts.card` times the size-weighted sum of shifted multinomials to
`n * partCountMultinomial p`. -/
theorem card_mul_sum_Icc_mul_shiftedMultinomial (n : ℕ) (p : n.Partition) :
    p.parts.card *
        ∑ l ∈ Finset.Icc 1 n,
          l * shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l =
      n * partCountMultinomial p := by
  rw [← sum_Icc_count p, Finset.mul_sum]
  calc
    ∑ l ∈ Finset.Icc 1 n,
        (∑ i ∈ Finset.Icc 1 n, p.parts.count i) *
          (l * shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l)
        = ∑ l ∈ Finset.Icc 1 n,
            l * ((∑ i ∈ Finset.Icc 1 n, p.parts.count i) *
              shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) l) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ l ∈ Finset.Icc 1 n, l * (p.parts.count l * partCountMultinomial p) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [sum_mul_shiftedMultinomial (fun i ↦ p.parts.count i) hl,
            ← partCountMultinomial_def]
    _ = (∑ l ∈ Finset.Icc 1 n, l * p.parts.count l) * partCountMultinomial p := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    _ = n * partCountMultinomial p := by rw [sum_Icc_mul_count p]

/-! ### Section 4: Bounded `piAntidiag` Multinomial Sum Identity -/

/-- Summing `Nat.multinomial s φ` over all `φ` supported in `s` with
`∑ i ∈ s, φ i = ∑ i ∈ s, Y i - 1` and `∀ i ∈ s, φ i ≤ Y i` yields `Nat.multinomial s Y` whenever
`1 ≤ ∑ i ∈ s, Y i`. -/
theorem sum_piAntidiag_le_multinomial {α : Type*} [DecidableEq α] (s : Finset α) (Y : α → ℕ)
    (hY : 1 ≤ ∑ i ∈ s, Y i) :
    (∑ φ ∈ (s.piAntidiag (∑ i ∈ s, Y i - 1)).filter (fun φ ↦ ∀ i ∈ s, φ i ≤ Y i),
      Nat.multinomial s φ) = Nat.multinomial s Y := by
  let ψ (j : α) : α → ℕ := fun i ↦ if i ∈ s then Function.update Y j (Y j - 1) i else 0
  have hsum_upd : ∀ j ∈ s, Y j ≠ 0 →
      ∑ i ∈ s, Function.update Y j (Y j - 1) i = ∑ i ∈ s, Y i - 1 := by
    intro j hj hne
    have h1 : ∑ i ∈ s, Function.update Y j (Y j - 1) i + 1 = ∑ i ∈ s, Y i := by
      rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s Y hj, Function.update_self]
      have herase :
          ∑ i ∈ s.erase j, Function.update Y j (Y j - 1) i = ∑ i ∈ s.erase j, Y i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [herase]
      omega
    omega
  have hbij :
      (∑ φ ∈ (s.piAntidiag (∑ i ∈ s, Y i - 1)).filter (fun φ ↦ ∀ i ∈ s, φ i ≤ Y i),
        Nat.multinomial s φ) =
      ∑ j ∈ s.filter (fun j ↦ Y j ≠ 0), Nat.multinomial s (ψ j) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ ψ j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      obtain ⟨hjs, hne⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
      · have hcongr : ∑ i ∈ s, ψ j i = ∑ i ∈ s, Function.update Y j (Y j - 1) i :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
        rw [hcongr, hsum_upd j hjs hne]
      · intro i hi
        by_contra hns
        exact hi (ite_eq_right hns)
      · intro i hi
        dsimp only [ψ]
        rw [ite_eq_left hi]
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hij]
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨hjs₁, hne₁⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨hjs₂, _⟩ := Finset.mem_filter.mp hj₂
      by_contra hne_j
      have heval := congrFun heq j₁
      dsimp only [ψ] at heval
      rw [ite_eq_left hjs₁, ite_eq_left hjs₁, Function.update_self,
        Function.update_of_ne hne_j] at heval
      omega
    · intro φ hφ
      obtain ⟨hpi, hle⟩ := Finset.mem_filter.mp hφ
      obtain ⟨hsumφ, hsupp⟩ := Finset.mem_piAntidiag.mp hpi
      have hdiff_sum : ∑ i ∈ s, (Y i - φ i) = 1 := by
        have hadd : ∑ i ∈ s, (Y i - φ i + φ i) = ∑ i ∈ s, Y i :=
          Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hle i hi)
        rw [Finset.sum_add_distrib, hsumφ] at hadd
        omega
      have hex : ∃ j ∈ s, Y j - φ j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i ∈ s, (Y i - φ i) = 0 := Finset.sum_eq_zero hall
        omega
      obtain ⟨j, hjs, hj_ne⟩ := hex
      have hsum_erase : (Y j - φ j) + ∑ i ∈ s.erase j, (Y i - φ i) = 1 := by
        rw [Finset.add_sum_erase s (fun i ↦ Y i - φ i) hjs, hdiff_sum]
      have hdiff_j : Y j - φ j = 1 := by omega
      have hdiff_rest : ∑ i ∈ s.erase j, (Y i - φ i) = 0 := by omega
      have hYj_ne : Y j ≠ 0 := by omega
      refine ⟨j, Finset.mem_filter.mpr ⟨hjs, hYj_ne⟩, funext fun i ↦ ?_⟩
      dsimp only [ψ]
      by_cases his : i ∈ s
      · rw [ite_eq_left his]
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          have := hle i his
          omega
        · rw [Function.update_of_ne hij]
          have hi_er : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, his⟩
          have hi_zero : Y i - φ i = 0 :=
            Finset.sum_eq_zero_iff.mp hdiff_rest i hi_er
          have := hle i his
          omega
      · rw [ite_eq_right his]
        symm
        by_contra hφi
        exact his (hsupp i hφi)
  rw [hbij]
  have hshift :
      ∑ j ∈ s.filter (fun j ↦ Y j ≠ 0), Nat.multinomial s (ψ j) =
        ∑ j ∈ s, shiftedMultinomial s Y j := by
    calc
      ∑ j ∈ s.filter (fun j ↦ Y j ≠ 0), Nat.multinomial s (ψ j)
          = ∑ j ∈ s.filter (fun j ↦ Y j ≠ 0), shiftedMultinomial s Y j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            obtain ⟨_, hne⟩ := Finset.mem_filter.mp hj
            rw [shiftedMultinomial_of_ne_zero s hne]
            exact Nat.multinomial_congr fun i hi ↦ ite_eq_left hi
      _ = ∑ j ∈ s, shiftedMultinomial s Y j := by
            refine Finset.sum_subset (Finset.filter_subset _ s) fun j hjs hjnot ↦ ?_
            simp only [Finset.mem_filter, hjs, true_and, not_not] at hjnot
            exact shiftedMultinomial_of_eq_zero s hjnot
  rw [hshift, sum_shiftedMultinomial_eq_multinomial hY]

/-- Specialization of `sum_piAntidiag_le_multinomial` to `Finset.Icc 1 n`. -/
theorem sum_Icc_piAntidiag_le_multinomial {n : ℕ} {Y : ℕ → ℕ}
    (hY : 1 ≤ ∑ i ∈ Finset.Icc 1 n, Y i) :
    (∑ φ ∈ ((Finset.Icc 1 n).piAntidiag (∑ i ∈ Finset.Icc 1 n, Y i - 1)).filter
        (fun φ ↦ ∀ i ∈ Finset.Icc 1 n, φ i ≤ Y i),
      Nat.multinomial (Finset.Icc 1 n) φ) = Nat.multinomial (Finset.Icc 1 n) Y :=
  sum_piAntidiag_le_multinomial (Finset.Icc 1 n) Y hY

/-! ### Section 5: Single-Part Partition Insertion Reindexing Identity -/

/-- Reindexing identity for inserting a part `a` (`1 ≤ a ≤ n`) into partitions
`q : (n - a).Partition` to form partitions `p : n.Partition` containing `a`, over any commutative
semiring `R`. -/
theorem sum_sub_partition_eq_sum_shiftedMultinomial {R : Type*} [CommSemiring R]
    {n a : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ n) (g : ℕ → R) (w : ℕ → R) :
    (∑ q : (n - a).Partition,
      (partCountMultinomial q : R) * g q.parts.card *
        (w a * ∏ i ∈ Finset.Icc 1 (n - a), w i ^ (q.parts.count i))) =
    ∑ p : n.Partition,
      (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) a : R) *
        g (p.parts.card - 1) *
        ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i) := by
  let F (p : n.Partition) : R :=
    (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) a : R) *
      g (p.parts.card - 1) *
      ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i)
  have hrhs : ∑ p : n.Partition, F p = ∑ p : {p : n.Partition // a ∈ p.parts}, F p.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : n.Partition ↦ a ∈ p.parts) F]
    have hzero : ∑ p : {p : n.Partition // a ∉ p.parts}, F p.1 = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hcnt : p.1.parts.count a = 0 := Multiset.count_eq_zero.mpr p.2
      simp [F, hcnt]
    rw [hzero, add_zero]
  rw [hrhs]
  symm
  refine Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv ha1 ha) _ _ fun p ↦ ?_
  set q := Nat.Partition.partitionWithPartEquiv ha1 ha p
  have hq_parts : q.parts = p.1.parts.erase a :=
    Nat.Partition.partitionWithPartEquiv_apply_parts ha1 ha p
  have ha_pos : 1 ≤ p.1.parts.count a := Multiset.count_pos.mpr p.2
  have hupd : (fun i ↦ q.parts.count i) =
      Function.update (fun i ↦ p.1.parts.count i) a (p.1.parts.count a - 1) := by
    funext i
    rw [hq_parts]
    by_cases hia : i = a
    · subst hia
      rw [Multiset.count_erase_self, Function.update_self]
    · rw [Multiset.count_erase_of_ne hia, Function.update_of_ne hia]
  have hmult :
      shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.1.parts.count i) a =
        partCountMultinomial q := by
    rw [shiftedMultinomial_of_ne_zero _ (by omega), ← hupd,
      partCountMultinomial_eq_of_le (Nat.sub_le n a) q]
  have hcard : p.1.parts.card - 1 = q.parts.card := by
    rw [hq_parts, Multiset.card_erase_of_mem p.2, Nat.pred_eq_sub_one]
  have hprod_ext :
      ∏ i ∈ Finset.Icc 1 (n - a), w i ^ (q.parts.count i) =
        ∏ i ∈ Finset.Icc 1 n, w i ^ (q.parts.count i) := by
    refine Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n a)) fun i hi hni ↦ ?_
    rw [Finset.mem_Icc] at hi hni
    rw [count_parts_eq_zero_of_gt q (by omega), pow_zero]
  have ha_mem : a ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ha1, ha⟩
  have hprod :
      ∏ i ∈ Finset.Icc 1 n, w i ^ (p.1.parts.count i) =
        w a * ∏ i ∈ Finset.Icc 1 (n - a), w i ^ (q.parts.count i) := by
    rw [hprod_ext,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ w i ^ (p.1.parts.count i)) ha_mem,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ w i ^ (q.parts.count i)) ha_mem]
    have herase :
        ∏ i ∈ (Finset.Icc 1 n).erase a, w i ^ (p.1.parts.count i) =
          ∏ i ∈ (Finset.Icc 1 n).erase a, w i ^ (q.parts.count i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hq_parts, Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hi)]
    have hpow_a : w a ^ (p.1.parts.count a) = w a * w a ^ (q.parts.count a) := by
      rw [hq_parts, Multiset.count_erase_self]
      conv_lhs => rw [← Nat.sub_add_cancel ha_pos, _root_.pow_succ']
    rw [herase, hpow_a, mul_assoc]
  dsimp only [F]
  rw [hmult, hcard, hprod]

/-! ### Section 6: Rational Partition Coefficients -/

/-- The rational partition coefficient $c_k = \prod_{i=1}^n \frac{1}{i^{y_i} y_i!}$ (the
reciprocal cycle-index weight of `p : n.Partition`). -/
def coeffC {n : ℕ} (p : n.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((i : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ))

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def {n : ℕ} (p : n.Partition) :
    coeffC p =
      ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((i : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ)) := by
  rfl

/-- The signed rational partition coefficient
$\overline{c}_k = \prod_{i=1}^n \frac{(-1)^{y_i}}{i^{y_i} y_i!}$ of `p : n.Partition`. -/
def coeffCBar {n : ℕ} (p : n.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n,
    (-1 : ℚ) ^ (p.parts.count i) / ((i : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ))

/-- Definitional unfolding of `coeffCBar`. -/
theorem coeffCBar_def {n : ℕ} (p : n.Partition) :
    coeffCBar p =
      ∏ i ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (p.parts.count i) /
          ((i : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ)) := by
  rfl

/-- The rational partition coefficient $p_k = \prod_{i=1}^n \frac{1}{(i!)^{y_i} y_i!}$ of
`p : n.Partition`. -/
def coeffP {n : ℕ} (p : n.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / (((i !) : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ))

/-- Definitional unfolding of `coeffP`. -/
theorem coeffP_def {n : ℕ} (p : n.Partition) :
    coeffP p =
      ∏ i ∈ Finset.Icc 1 n,
        (1 : ℚ) / (((i !) : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ)) := by
  rfl

/-- The signed rational partition coefficient
$\overline{p}_k = \prod_{i=1}^n \frac{(-1)^{y_i}}{(i!)^{y_i} y_i!}$ of `p : n.Partition`. -/
def coeffPBar {n : ℕ} (p : n.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n,
    (-1 : ℚ) ^ (p.parts.count i) / (((i !) : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ))

/-- Definitional unfolding of `coeffPBar`. -/
theorem coeffPBar_def {n : ℕ} (p : n.Partition) :
    coeffPBar p =
      ∏ i ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (p.parts.count i) /
          (((i !) : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ)) := by
  rfl

/-- The rational partition coefficient $q_k = \prod_{i=1}^n \frac{1}{(i!)^{y_i}}$ of
`p : n.Partition`. -/
def coeffQ {n : ℕ} (p : n.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((i !) : ℚ) ^ (p.parts.count i)

/-- Definitional unfolding of `coeffQ`. -/
theorem coeffQ_def {n : ℕ} (p : n.Partition) :
    coeffQ p = ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((i !) : ℚ) ^ (p.parts.count i) := by
  rfl

/-- The signed rational partition coefficient
$\overline{q}_k = \prod_{i=1}^n \frac{(-1)^{y_i}}{(i!)^{y_i}}$ of `p : n.Partition`. -/
def coeffQBar {n : ℕ} (p : n.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (p.parts.count i) / ((i !) : ℚ) ^ (p.parts.count i)

/-- Definitional unfolding of `coeffQBar`. -/
theorem coeffQBar_def {n : ℕ} (p : n.Partition) :
    coeffQBar p =
      ∏ i ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (p.parts.count i) / ((i !) : ℚ) ^ (p.parts.count i) := by
  rfl

private theorem prod_neg_one_pow_count_div {n : ℕ} (p : n.Partition) (d : ℕ → ℚ) :
    (∏ i ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (p.parts.count i) / d i) =
      (-1 : ℚ) ^ p.parts.card * ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / d i := by
  have hsplit :
      (∏ i ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (p.parts.count i) / d i) =
        ∏ i ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (p.parts.count i) * ((1 : ℚ) / d i) :=
    Finset.prod_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _
  rw [hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_Icc_count p]

/-- Sign factorization $\overline{c}_k = (-1)^{|p|} c_k$. -/
theorem coeffCBar_eq_neg_one_pow_mul_coeffC {n : ℕ} (p : n.Partition) :
    coeffCBar p = (-1 : ℚ) ^ p.parts.card * coeffC p :=
  prod_neg_one_pow_count_div p _

/-- Sign factorization $\overline{p}_k = (-1)^{|p|} p_k$. -/
theorem coeffPBar_eq_neg_one_pow_mul_coeffP {n : ℕ} (p : n.Partition) :
    coeffPBar p = (-1 : ℚ) ^ p.parts.card * coeffP p :=
  prod_neg_one_pow_count_div p _

/-- Sign factorization $\overline{q}_k = (-1)^{|p|} q_k$. -/
theorem coeffQBar_eq_neg_one_pow_mul_coeffQ {n : ℕ} (p : n.Partition) :
    coeffQBar p = (-1 : ℚ) ^ p.parts.card * coeffQ p :=
  prod_neg_one_pow_count_div p _

@[scoped simp]
theorem coeffC_zero (p : (0 : ℕ).Partition) : coeffC p = 1 := by simp [coeffC_def]

@[scoped simp]
theorem coeffCBar_zero (p : (0 : ℕ).Partition) : coeffCBar p = 1 := by simp [coeffCBar_def]

@[scoped simp]
theorem coeffP_zero (p : (0 : ℕ).Partition) : coeffP p = 1 := by simp [coeffP_def]

@[scoped simp]
theorem coeffPBar_zero (p : (0 : ℕ).Partition) : coeffPBar p = 1 := by simp [coeffPBar_def]

@[scoped simp]
theorem coeffQ_zero (p : (0 : ℕ).Partition) : coeffQ p = 1 := by simp [coeffQ_def]

@[scoped simp]
theorem coeffQBar_zero (p : (0 : ℕ).Partition) : coeffQBar p = 1 := by simp [coeffQBar_def]

/-- Multinomial-to-factorial identity $\binom{|p|}{y_1, \dots, y_n} q_k = |p|!\, p_k$ in `ℚ`. -/
theorem partCountMultinomial_mul_coeffQ_eq_card_factorial_mul_coeffP {n : ℕ} (p : n.Partition) :
    (partCountMultinomial p : ℚ) * coeffQ p = (p.parts.card ! : ℚ) * coeffP p := by
  have hfac :
      ((p.parts.card ! : ℚ)) =
        (partCountMultinomial p : ℚ) * ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i)! : ℚ) := by
    exact_mod_cast (partCountMultinomial_mul_prod_factorial p).symm
  have hprod :
      (∏ i ∈ Finset.Icc 1 n, ((p.parts.count i)! : ℚ)) * coeffP p = coeffQ p := by
    rw [coeffP_def, coeffQ_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : ((p.parts.count i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_div_assoc, mul_comm (((i !) : ℚ) ^ p.parts.count i),
      mul_div_mul_left (1 : ℚ) _ hne]
  rw [← hprod, ← mul_assoc, ← hfac]

/-- Signed multinomial-to-factorial identity
$\binom{|p|}{y_1, \dots, y_n} \overline{q}_k = |p|!\, \overline{p}_k$ in `ℚ`. -/
theorem partCountMultinomial_mul_coeffQBar_eq_card_factorial_mul_coeffPBar {n : ℕ}
    (p : n.Partition) :
    (partCountMultinomial p : ℚ) * coeffQBar p = (p.parts.card ! : ℚ) * coeffPBar p := by
  rw [coeffQBar_eq_neg_one_pow_mul_coeffQ p, coeffPBar_eq_neg_one_pow_mul_coeffP p,
    ← mul_assoc, mul_comm (partCountMultinomial p : ℚ), mul_assoc,
    partCountMultinomial_mul_coeffQ_eq_card_factorial_mul_coeffP p, ← mul_assoc,
    mul_comm ((-1 : ℚ) ^ p.parts.card), mul_assoc]

/-- Multinomial-to-factorial identity
$\binom{|p|}{y_1, \dots, y_n} \prod_{i=1}^n i^{-y_i} = |p|!\, c_k$ in `ℚ`. -/
theorem partCountMultinomial_mul_prod_inv_pow_eq_card_factorial_mul_coeffC {n : ℕ}
    (p : n.Partition) :
    (partCountMultinomial p : ℚ) *
        (∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) ^ (p.parts.count i)) =
      (p.parts.card ! : ℚ) * coeffC p := by
  have hfac :
      ((p.parts.card ! : ℚ)) =
        (partCountMultinomial p : ℚ) * ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i)! : ℚ) := by
    exact_mod_cast (partCountMultinomial_mul_prod_factorial p).symm
  have hprod :
      (∏ i ∈ Finset.Icc 1 n, ((p.parts.count i)! : ℚ)) * coeffC p =
        ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) ^ (p.parts.count i) := by
    rw [coeffC_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : ((p.parts.count i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_div_assoc, mul_comm ((i : ℚ) ^ p.parts.count i),
      mul_div_mul_left (1 : ℚ) _ hne]
  rw [← hprod, ← mul_assoc, ← hfac]

/-- Concrete benchmark and sharpness check on the partition `{2, 1, 1}` of `4`
(multiplicities $y_1 = 2, y_2 = 1, y_3 = y_4 = 0$): verifies `partCountMultinomial`,
`shiftedMultinomial` at both positive and zero multiplicities (confirming that the `Y j = 0`
guard prevents truncated-subtraction distortion), and the rational coefficients
`coeffC`, `coeffCBar`, `coeffP`, `coeffPBar`, `coeffQ`, `coeffQBar`. -/
theorem partition_two_one_one_witness :
    let p : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 1, 1} rfl
    p.parts.card = 3 ∧
      partCountMultinomial p = 3 ∧
      shiftedMultinomial (Finset.Icc 1 4) (fun i ↦ p.parts.count i) 1 = 2 ∧
      shiftedMultinomial (Finset.Icc 1 4) (fun i ↦ p.parts.count i) 2 = 1 ∧
      shiftedMultinomial (Finset.Icc 1 4) (fun i ↦ p.parts.count i) 3 = 0 ∧
      Nat.multinomial (Finset.Icc 1 4)
        (Function.update (fun i ↦ p.parts.count i) 3 (p.parts.count 3 - 1)) = 3 ∧
      coeffC p = 1 / 4 ∧
      coeffCBar p = -1 / 4 ∧
      coeffP p = 1 / 4 ∧
      coeffPBar p = -1 / 4 ∧
      coeffQ p = 1 / 2 ∧
      coeffQBar p = -1 / 2 := by
  dsimp only
  set p : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 1, 1} rfl
  have hc1 : p.parts.count 1 = 2 := by decide
  have hc2 : p.parts.count 2 = 1 := by decide
  have hc3 : p.parts.count 3 = 0 := by decide
  have hc4 : p.parts.count 4 = 0 := by decide
  have hcard : p.parts.card = 3 := by decide
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hC : coeffC p = 1 / 4 := by
    rw [coeffC_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
    norm_num
  have hP : coeffP p = 1 / 4 := by
    rw [coeffP_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
    norm_num
  have hQ : coeffQ p = 1 / 2 := by
    rw [coeffQ_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
    norm_num
  refine ⟨hcard, by decide, by decide, by decide, by decide, by decide, hC, ?_, hP, ?_, hQ, ?_⟩
  · rw [coeffCBar_eq_neg_one_pow_mul_coeffC p, hcard, hC]; norm_num
  · rw [coeffPBar_eq_neg_one_pow_mul_coeffP p, hcard, hP]; norm_num
  · rw [coeffQBar_eq_neg_one_pow_mul_coeffQ p, hcard, hQ]; norm_num

end Papers.arxiv_2104_07024
