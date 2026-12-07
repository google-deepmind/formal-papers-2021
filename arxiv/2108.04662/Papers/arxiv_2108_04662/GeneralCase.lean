module
/- Source paper attribution (adapted work):
   Author: Michael P. May, "Properties of Higher-Order Prime Number Sequences",
   Missouri J. Math. Sci. 32(2) (2020), DOI: 10.35834/2020/3202158, arXiv:2108.04662 (v2),
   https://arxiv.org/abs/2108.04662v2. Copyright (c) 2020-2021 Michael P. May.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). This Lean 4 file is an AI-generated formalization
   adapted and modified from the source paper; no endorsement by the author is implied. -/

public import Papers.arxiv_2108_04662.AlternatingSum
public import Papers.arxiv_2108_04662.NSieve

/-!
# Higher-Order N-Sieves, Annulus Hierarchy, and the General Partition

This module completes the formalization of Section 3 (three-way synthesis), Section 4 (second half:
higher-order N-sieves and prime-tower decompositions), Section 5 (Venn diagram annuli), and
Section 6 (general self-indexing partition and non-sievability of already sifted classes) of
Michael P. May, *Properties of Higher-Order Prime Number Sequences*, Missouri J. Math. Sci. 32(2)
(2020), `arXiv:2108.04662v2`.

Combining `Papers.arxiv_2108_04662.AlternatingSum` and `Papers.arxiv_2108_04662.NSieve`, we
first record the three equivalent constructions of $\mathbb{P}'$ and $\mathbb{P}''$ via the N-sieve,
bulk alternating set sums, and positive lateral row sums. We then prove that N-sieving the $i$-th
order prime set $P^{(i)}$ ($i \ge 1$) produces the $(i+1)$-st alternating prime class
$\lfloor \underline{P^{(i)}} \rfloor = \mathbb{P}^{(i+1)} = \mathbb{P}_{\dots \mathbb{P}_I}$, derive
the difference and disjoint-union identities relating $P^{(k)}$ and consecutive N-sieved sets,
establish the strict annulus inclusions $P^{(i)} \setminus P^{(i+1)} \subset \mathbb{P}^{(i)}$ and
$\mathbb{P}^{(i+2)} \subset \mathbb{P}^{(i)}$ for Rings No. 1–6, prove the unique self-indexing
partition of $P^{(i)}$ into $\mathbb{P}^{(i)}$ and $\mathbb{P}^{(i+1)}$, and formalize the
disjointness of each class $\mathbb{P}^{(i)}$ from its prime-indexed image and N-sieve.

## Main declarations

* `Nat.nSieve_posNatSet_three_characterizations`, `Nat.nSieve_primeSet_three_characterizations`:
  three-way characterizations of $\mathbb{P}'$ and $\mathbb{P}''$ via N-sieving, bulk alternating
  set sums, and positive lateral row sums.
* `Nat.nSieve_higherOrderPrimeSet`, `Nat.range_nSieveTerm_higherOrderPrimeSet`,
  `Nat.alternatingPrimeClass_succ_eq_iterate_primeSubseq`: general higher-order N-sieve identity
  $\lfloor \underline{P^{(i)}} \rfloor = \mathbb{P}^{(i+1)}$ and iterated `primeSubseq` formula,
  with concrete specializations `Nat.nSieve_higherOrderPrimeSet_two` and
  `Nat.nSieve_higherOrderPrimeSet_three`.
* `Nat.nSieve_higherOrderPrimeSet_succ_eq_sdiff`,
  `Nat.nSieve_higherOrderPrimeSet_succ_eq_sdiff_nSieve`,
  `Nat.higherOrderPrimeSet_one_eq_nSieve_union`, `Nat.higherOrderPrimeSet_succ_eq_nSieve_union`:
  set-difference and disjoint-union decompositions of higher-order prime sets via N-sieved sets.
* `Nat.higherOrderPrimeSet_sdiff_succ_infinite`,
  `Nat.alternatingPrimeClass_eq_sdiff_union_add_two`,
  `Nat.higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass`,
  `Nat.alternatingPrimeClass_add_two_ssubset`, `Nat.annulus_ring_two`–`Nat.annulus_ring_six`:
  infinitude of every prime-order shell and strict annulus inclusions for the Venn diagram.
* `Nat.existsUnique_higherOrderPrimePartition`, `Nat.higherOrderPrimePartition_unique`,
  `Nat.alternatingPrimeClass_eq_higherOrderPrimeSet_sdiff_succ`,
  `Nat.alternatingPrimeClass_succ_eq_higherOrderPrimeSet_sdiff`: general unique self-indexing
  partition of $P^{(i)}$ into $\mathbb{P}^{(i)}$ and $\mathbb{P}^{(i+1)}$.
* `Nat.disjoint_alternatingPrimeClass_primeSubseq`, `Nat.nSieve_alternatingPrimeClass`,
  `Nat.disjoint_alternatingPrimeClass_nSieve`, `Nat.alternatingPrimeClass_sdiff_nSieve`:
  non-sievability of elements out of an already N-sieved class $\mathbb{P}^{(i)}$.

## Source correspondence

* Section 3 (lines 308–321) and Section 4 (line 353), three-way characterizations of $\mathbb{P}'$
  and $\mathbb{P}''$: `Nat.nSieve_posNatSet_three_characterizations`,
  `Nat.nSieve_primeSet_three_characterizations`.
* Section 4, Eqs. (4.1) and (4.2) and higher-order N-sieve identities (lines 359–405):
  `Nat.nSieve_higherOrderPrimeSet`, `Nat.range_nSieveTerm_higherOrderPrimeSet`,
  `Nat.alternatingPrimeClass_succ_eq_iterate_primeSubseq`, `Nat.nSieve_higherOrderPrimeSet_two`,
  `Nat.nSieve_higherOrderPrimeSet_three`, `Nat.nSieve_higherOrderPrimeSet_two_initial`,
  `Nat.nSieve_higherOrderPrimeSet_three_initial`, `Nat.nSieve_higherOrderPrimeSet_succ_eq_sdiff`,
  `Nat.nSieve_higherOrderPrimeSet_succ_eq_sdiff_nSieve`,
  `Nat.nSieve_higherOrderPrimeSet_two_eq_sdiff`, `Nat.nSieve_higherOrderPrimeSet_three_eq_sdiff`,
  `Nat.higherOrderPrimeSet_one_eq_nSieve_union`, `Nat.higherOrderPrimeSet_succ_eq_nSieve_union`,
  `Nat.higherOrderPrimeSet_two_eq_nSieve_union`, `Nat.higherOrderPrimeSet_three_eq_nSieve_union`.
* Section 5, Venn diagram annuli and Rings No. 1–6 (lines 409–440):
  `Nat.higherOrderPrimeSet_sdiff_succ_infinite`, `Nat.alternatingPrimeClass_eq_sdiff_union_add_two`,
  `Nat.disjoint_higherOrderPrimeSet_sdiff_alternatingPrimeClass_add_two`,
  `Nat.higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass`,
  `Nat.alternatingPrimeClass_add_two_ssubset`,
  `Nat.one_mem_posNatSet_sdiff_primeSet_and_notMem_compositeSet`,
  `Nat.posNatSet_sdiff_primeSet_ne_compositeSet`, `Nat.two_le_sdiff_primeSet_eq_compositeSet`,
  `Nat.annulus_ring_two`, `Nat.annulus_ring_three`, `Nat.annulus_ring_four`,
  `Nat.annulus_ring_five`, `Nat.annulus_ring_six`.
* Section 6, Theorem 6.1, Eq. (6.1), and non-sievability of $\mathbb{P}^{(i)}$
  (lines 443–489): `Nat.existsUnique_higherOrderPrimePartition`,
  `Nat.higherOrderPrimePartition_unique`,
  `Nat.alternatingPrimeClass_eq_higherOrderPrimeSet_sdiff_succ`,
  `Nat.alternatingPrimeClass_succ_eq_higherOrderPrimeSet_sdiff`,
  `Nat.least_remaining_higherOrderPrime_mem_alternatingPrimeClass`,
  `Nat.least_remaining_higherOrder_two_step_two_lt`,
  `Nat.disjoint_alternatingPrimeClass_primeSubseq`, `Nat.alternatingPrimeClass_sdiff_primeSubseq`,
  `Nat.nSieve_alternatingPrimeClass`, `Nat.disjoint_alternatingPrimeClass_nSieve`,
  `Nat.alternatingPrimeClass_sdiff_nSieve`, `Nat.primeIndexSet_nonSievable_initial_examples`.

## Formalization notes

* Section 5, Ring No. 1 (`Higher_Order_Prime_Number_Sequences.tex`, `arXiv:2108.04662v2`, line 429)
  writes $\mathbb{N} - \mathbb{P} = \mathbb{C}$. Under the $1$-based natural-number convention
  $\mathbb{N} = \{1, 2, 3, \dots\}$ (`Nat.posNatSet`) used in Section 3, the unit $1$ belongs to
  $\mathbb{N} \setminus \mathbb{P}$ without being composite
  (`Nat.one_mem_posNatSet_sdiff_primeSet_and_notMem_compositeSet`,
  `Nat.posNatSet_sdiff_primeSet_ne_compositeSet`); restricting to integers $\ge 2$ yields the exact
  identity $\{n \in \mathbb{N} \mid 2 \le n\} \setminus \mathbb{P} = \mathbb{C}$
  (`Nat.two_le_sdiff_primeSet_eq_compositeSet`).
* In Section 6, proof of Theorem 6.1 (line 477), the text repeats the minimal-remaining-prime
  argument from Theorem 1.1 verbatim: for $i \ge 2$ one must select the least remaining element
  within $P^{(i)}$ rather than all of $\mathbb{P}$ (for instance $2 \in \mathbb{P} \setminus
  P^{(2)}$, `Nat.two_prime_and_notMem_higherOrderPrimeSet_two`), and the proof again writes that one
  assumed $q > p_{q_n}$, whereas already for $i = 2, n = 2$ we have $q_1 = 3, q_2 = 11 \in
  \mathbb{P}^{(2)}$, $p_3 = 5, p_{11} = 31 \in \mathbb{P}^{(3)}$, and least remaining element
  $q = 17 \in P^{(2)}$ satisfying $17 < 31 = p_{11}$
  (`Nat.least_remaining_higherOrder_two_step_two_lt`). Selecting the least remaining element inside
  $P^{(i)}$ yields $q \in \mathbb{P}^{(i)}$ unconditionally without $q > p_{q_n}$
  (`Nat.least_remaining_higherOrderPrime_mem_alternatingPrimeClass`).
* Formalization note on Section 6 (lines 480–489): the remark that
  $\lfloor \underline{\mathbb{P}'} \rfloor, \lfloor \underline{\mathbb{P}''} \rfloor, \dots$ "do not
  exist" explains that applying elements $q \in \mathbb{P}^{(i)}$ as prime subscripts produces
  $p_q \in \mathbb{P}^{(i+1)}$, none of which belong to $\mathbb{P}^{(i)}$, so no terms can be
  sifted out of $\mathbb{P}^{(i)}$ itself. As a total operator on `Set ℕ`, `Nat.nSieve` satisfies
  $\lfloor \underline{\mathbb{P}^{(i)}} \rfloor = \mathbb{P}^{(i+1)}$ for $i \ge 1$
  (`Nat.nSieve_alternatingPrimeClass`), while
  $\mathbb{P}^{(i)} \cap \lfloor \underline{\mathbb{P}^{(i)}} \rfloor = \emptyset$ and
  $\mathbb{P}^{(i)} \setminus \lfloor \underline{\mathbb{P}^{(i)}} \rfloor = \mathbb{P}^{(i)}$
  (`Nat.disjoint_alternatingPrimeClass_nSieve`, `Nat.alternatingPrimeClass_sdiff_nSieve`).
-/

public section

namespace Papers.arxiv_2108_04662

namespace Nat

/-! ### Three-way characterizations of $\mathbb{P}'$ and $\mathbb{P}''$ -/

/-- Three equivalent constructions of `primeIndexSet` ($\mathbb{P}'$): via the N-sieve on
`posNatSet`, the bulk alternating set sum starting at $P^{(1)}$, and the positive values of the
lateral cross-summation rows starting at $P^{(1)}$. -/
theorem nSieve_posNatSet_three_characterizations :
    nSieve posNatSet = primeIndexSet ∧
    primeIndexSet = Set.alternatingSum higherOrderPrimeSet 1 ∧
    primeIndexSet = {p : ℕ | 0 < p ∧ ∃ r ∈ posNatSet, primeRowAlternatingSum r = (p : ℤ)} :=
  ⟨nSieve_posNatSet, primeIndexSet_eq_alternatingSum, primeIndexSet_eq_pos_primeRowAlternatingSum⟩

/-- Three equivalent constructions of `primeComplementSet` ($\mathbb{P}''$): via the N-sieve on
`primeSet`, the bulk alternating set sum starting at $P^{(2)}$, and the positive values of the
lateral cross-summation rows starting at $P^{(2)}$. -/
theorem nSieve_primeSet_three_characterizations :
    nSieve primeSet = primeComplementSet ∧
    primeComplementSet = Set.alternatingSum higherOrderPrimeSet 2 ∧
    primeComplementSet =
      {p : ℕ | 0 < p ∧ ∃ r ∈ posNatSet, primeRowAlternatingSumFromTwo r = (p : ℤ)} :=
  ⟨nSieve_primeSet, primeComplementSet_eq_alternatingSum,
    primeComplementSet_eq_pos_primeRowAlternatingSumFromTwo⟩

/-! ### Higher-order N-sieves and decompositions of $P^{(k)}$ -/

/-- For every $i \ge 1$, applying the N-sieve to the $i$-th order prime set $P^{(i)}$ yields the
$(i+1)$-st alternating prime class $\mathbb{P}^{(i+1)}$:
$\lfloor \underline{P^{(i)}} \rfloor = \mathbb{P}^{(i+1)}$. -/
theorem nSieve_higherOrderPrimeSet {i : ℕ} (hi : 1 ≤ i) :
    nSieve (higherOrderPrimeSet i) = alternatingPrimeClass (i + 1) := by
  have hU : higherOrderPrimeSet i =
      alternatingPrimeClass i ∪ primeSubseq (alternatingPrimeClass i) := by
    rw [primeSubseq_alternatingPrimeClass hi]
    exact higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi
  have hI : alternatingPrimeClass i ∩ primeSubseq (alternatingPrimeClass i) = ∅ := by
    rw [primeSubseq_alternatingPrimeClass hi]
    exact alternatingPrimeClass_inter_succ i
  rw [← (eq_sdiff_nSieve_of_partition hU hI).2, primeSubseq_alternatingPrimeClass hi]

/-- For every $i \ge 1$, the sequential N-sieve on $P^{(i)}$ enumerates $\mathbb{P}^{(i+1)}$. -/
theorem range_nSieveTerm_higherOrderPrimeSet {i : ℕ} (hi : 1 ≤ i) :
    Set.range (nSieveTerm (higherOrderPrimeSet i) (higherOrderPrimeSet_infinite hi)) =
      alternatingPrimeClass (i + 1) :=
  (range_nSieveTerm_eq_nSieve (higherOrderPrimeSet_subset_posNatSet i)
    (higherOrderPrimeSet_infinite hi)).trans (nSieve_higherOrderPrimeSet hi)

/-- For every $i \ge 1$, the subscripts selected by the sequential N-sieve on $P^{(i)}$ enumerate
$\mathbb{P}^{(i)}$. -/
theorem range_nSieveSubscript_higherOrderPrimeSet {i : ℕ} (hi : 1 ≤ i) :
    Set.range (nSieveSubscript (higherOrderPrimeSet i) (higherOrderPrimeSet_infinite hi)) =
      alternatingPrimeClass i := by
  have hU : higherOrderPrimeSet i =
      alternatingPrimeClass i ∪ primeSubseq (alternatingPrimeClass i) := by
    rw [primeSubseq_alternatingPrimeClass hi]
    exact higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi
  have hI : alternatingPrimeClass i ∩ primeSubseq (alternatingPrimeClass i) = ∅ := by
    rw [primeSubseq_alternatingPrimeClass hi]
    exact alternatingPrimeClass_inter_succ i
  rw [range_nSieveSubscript_eq (higherOrderPrimeSet_subset_posNatSet i)
    (higherOrderPrimeSet_infinite hi), ← (eq_sdiff_nSieve_of_partition hU hI).1]

/-- For every $i \ge 0$, the $(i+1)$-st alternating prime class $\mathbb{P}^{(i+1)}$ is obtained by
iterating `primeSubseq` $i$ times on `primeIndexSet` ($\mathbb{P}_I$ tower). -/
theorem alternatingPrimeClass_succ_eq_iterate_primeSubseq (i : ℕ) :
    alternatingPrimeClass (i + 1) = (primeSubseq^[i]) primeIndexSet := by
  induction i with
  | zero => simp [primeIndexSet_eq_alternatingPrimeClass_one]
  | succ k ih =>
    rw [← primeSubseq_alternatingPrimeClass (by omega : 1 ≤ k + 1), ih,
      Function.iterate_succ_apply']

/-- N-sieving the second-order primes $P^{(2)}$ yields
$\mathbb{P}^{(3)} = \mathbb{P}_{\mathbb{P}_I}$ (OEIS A333243). -/
theorem nSieve_higherOrderPrimeSet_two :
    nSieve (higherOrderPrimeSet 2) = alternatingPrimeClass 3 ∧
    alternatingPrimeClass 3 = primeSubseq (primeSubseq primeIndexSet) :=
  ⟨nSieve_higherOrderPrimeSet (by omega), alternatingPrimeClass_succ_eq_iterate_primeSubseq 2⟩

/-- N-sieving the third-order primes $P^{(3)}$ yields
$\mathbb{P}^{(4)} = \mathbb{P}_{\mathbb{P}_{\mathbb{P}_I}}$ (OEIS A333244). -/
theorem nSieve_higherOrderPrimeSet_three :
    nSieve (higherOrderPrimeSet 3) = alternatingPrimeClass 4 ∧
    alternatingPrimeClass 4 = primeSubseq (primeSubseq (primeSubseq primeIndexSet)) :=
  ⟨nSieve_higherOrderPrimeSet (by omega), alternatingPrimeClass_succ_eq_iterate_primeSubseq 3⟩

private lemma primeOrder_initial_higher :
    primeOrder 5 = 3 ∧ primeOrder 11 = 4 ∧ primeOrder 31 = 5 ∧
    primeOrder 59 = 3 ∧ primeOrder 127 = 6 := by
  have h2 : primeOrder 2 = 1 := by
    rw [← oneIndexedPrime_one, primeOrder_oneIndexedPrime le_rfl,
      primeOrder_of_not_prime Nat.not_prime_one]
  have h3 : primeOrder 3 = 2 := by
    rw [← oneIndexedPrime_two, primeOrder_oneIndexedPrime (by omega), h2]
  have h5 : primeOrder 5 = 3 := by
    rw [← oneIndexedPrime_three, primeOrder_oneIndexedPrime (by omega), h3]
  have h7 : primeOrder 7 = 1 := by
    rw [← oneIndexedPrime_four, primeOrder_oneIndexedPrime (by omega),
      primeOrder_of_not_prime (by decide)]
  have h11 : primeOrder 11 = 4 := by
    rw [← oneIndexedPrime_five, primeOrder_oneIndexedPrime (by omega), h5]
  have h17 : primeOrder 17 = 2 := by
    rw [← oneIndexedPrime_seven, primeOrder_oneIndexedPrime (by omega), h7]
  have h31 : primeOrder 31 = 5 := by
    rw [← oneIndexedPrime_eleven, primeOrder_oneIndexedPrime (by omega), h11]
  have h59 : primeOrder 59 = 3 := by
    rw [← oneIndexedPrime_seventeen, primeOrder_oneIndexedPrime (by omega), h17]
  have h127 : primeOrder 127 = 6 := by
    rw [← oneIndexedPrime_thirtyOne, primeOrder_oneIndexedPrime (by omega), h31]
  exact ⟨h5, h11, h31, h59, h127⟩

/-- Initial circled elements $5, 31, 59 \in \lfloor \underline{P^{(2)}} \rfloor$ (OEIS A333243). -/
theorem nSieve_higherOrderPrimeSet_two_initial :
    5 ∈ nSieve (higherOrderPrimeSet 2) ∧
    31 ∈ nSieve (higherOrderPrimeSet 2) ∧
    59 ∈ nSieve (higherOrderPrimeSet 2) := by
  rcases primeOrder_initial_higher with ⟨h5, -, h31, h59, -⟩
  rw [nSieve_higherOrderPrimeSet (by omega : 1 ≤ 2)]
  simp only [mem_alternatingPrimeClass_iff (by omega : 1 ≤ 3), h5, h31, h59]
  decide

/-- Initial circled elements $11, 127 \in \lfloor \underline{P^{(3)}} \rfloor$ (OEIS A333244). -/
theorem nSieve_higherOrderPrimeSet_three_initial :
    11 ∈ nSieve (higherOrderPrimeSet 3) ∧
    127 ∈ nSieve (higherOrderPrimeSet 3) := by
  rcases primeOrder_initial_higher with ⟨-, h11, -, -, h127⟩
  rw [nSieve_higherOrderPrimeSet (by omega : 1 ≤ 3)]
  simp only [mem_alternatingPrimeClass_iff (by omega : 1 ≤ 4), h11, h127]
  decide

/-- Every alternating prime class $\mathbb{P}^{(i)}$ equals the relative complement
$P^{(i)} \setminus \mathbb{P}^{(i+1)}$. -/
theorem alternatingPrimeClass_eq_higherOrderPrimeSet_sdiff_succ (i : ℕ) :
    alternatingPrimeClass i = higherOrderPrimeSet i \ alternatingPrimeClass (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · ext x
    simp only [Set.mem_sdiff]
    constructor
    · intro hx
      exact ⟨alternatingPrimeClass_subset_higherOrderPrimeSet i hx,
        Set.disjoint_left.mp (disjoint_alternatingPrimeClass_succ i) hx⟩
    · rintro ⟨hxP, hxNot⟩
      rw [higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi, Set.mem_union] at hxP
      exact hxP.resolve_right hxNot

/-- For every $i \ge 1$, $\mathbb{P}^{(i+1)}$ equals the relative complement
$P^{(i)} \setminus \mathbb{P}^{(i)}$. -/
theorem alternatingPrimeClass_succ_eq_higherOrderPrimeSet_sdiff {i : ℕ} (hi : 1 ≤ i) :
    alternatingPrimeClass (i + 1) = higherOrderPrimeSet i \ alternatingPrimeClass i := by
  ext x
  simp only [Set.mem_sdiff]
  constructor
  · intro hx
    exact ⟨higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi ▸ Or.inr hx,
      Set.disjoint_right.mp (disjoint_alternatingPrimeClass_succ i) hx⟩
  · rintro ⟨hxP, hxNot⟩
    rw [higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi, Set.mem_union] at hxP
    exact hxP.resolve_left hxNot

/-- For every $i \ge 0$, the N-sieve of $P^{(i+1)}$ equals
$P^{(i+1)} \setminus \mathbb{P}^{(i+1)}$. -/
theorem nSieve_higherOrderPrimeSet_succ_eq_sdiff (i : ℕ) :
    nSieve (higherOrderPrimeSet (i + 1)) =
      higherOrderPrimeSet (i + 1) \ alternatingPrimeClass (i + 1) := by
  rw [nSieve_higherOrderPrimeSet (Nat.succ_pos i),
    alternatingPrimeClass_succ_eq_higherOrderPrimeSet_sdiff (Nat.succ_pos i)]

/-- For every $i \ge 1$, the N-sieve of $P^{(i+1)}$ equals
$P^{(i+1)} \setminus \lfloor \underline{P^{(i)}} \rfloor$. -/
theorem nSieve_higherOrderPrimeSet_succ_eq_sdiff_nSieve {i : ℕ} (hi : 1 ≤ i) :
    nSieve (higherOrderPrimeSet (i + 1)) =
      higherOrderPrimeSet (i + 1) \ nSieve (higherOrderPrimeSet i) := by
  rw [nSieve_higherOrderPrimeSet hi, nSieve_higherOrderPrimeSet_succ_eq_sdiff i]

/-- Difference representations
$\lfloor \underline{P^{(2)}} \rfloor = P^{(2)} \setminus \mathbb{P}^{(2)} =
P^{(2)} \setminus \lfloor \underline{P^{(1)}} \rfloor$. -/
theorem nSieve_higherOrderPrimeSet_two_eq_sdiff :
    nSieve (higherOrderPrimeSet 2) = higherOrderPrimeSet 2 \ alternatingPrimeClass 2 ∧
    higherOrderPrimeSet 2 \ alternatingPrimeClass 2 =
      higherOrderPrimeSet 2 \ nSieve (higherOrderPrimeSet 1) :=
  ⟨nSieve_higherOrderPrimeSet_succ_eq_sdiff 1,
    by rw [nSieve_higherOrderPrimeSet le_rfl]⟩

/-- Difference representations
$\lfloor \underline{P^{(3)}} \rfloor = P^{(3)} \setminus \mathbb{P}^{(3)} =
P^{(3)} \setminus \lfloor \underline{P^{(2)}} \rfloor$. -/
theorem nSieve_higherOrderPrimeSet_three_eq_sdiff :
    nSieve (higherOrderPrimeSet 3) = higherOrderPrimeSet 3 \ alternatingPrimeClass 3 ∧
    higherOrderPrimeSet 3 \ alternatingPrimeClass 3 =
      higherOrderPrimeSet 3 \ nSieve (higherOrderPrimeSet 2) :=
  ⟨nSieve_higherOrderPrimeSet_succ_eq_sdiff 2,
    by rw [nSieve_higherOrderPrimeSet (by omega : 1 ≤ 2)]⟩

/-- First-order prime decomposition
$P^{(1)} = \lfloor \underline{\mathbb{N}} \rfloor \cup \lfloor \underline{P^{(1)}} \rfloor$ with
disjoint summands. -/
theorem higherOrderPrimeSet_one_eq_nSieve_union :
    higherOrderPrimeSet 1 = nSieve posNatSet ∪ nSieve (higherOrderPrimeSet 1) ∧
    Disjoint (nSieve posNatSet) (nSieve (higherOrderPrimeSet 1)) := by
  rw [nSieve_posNatSet, primeIndexSet_eq_alternatingPrimeClass_one,
    nSieve_higherOrderPrimeSet le_rfl]
  exact ⟨higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ le_rfl,
    disjoint_alternatingPrimeClass_succ 1⟩

/-- For every $i \ge 1$, the $(i+1)$-st order prime set decomposes as the disjoint union
$P^{(i+1)} = \lfloor \underline{P^{(i)}} \rfloor \cup \lfloor \underline{P^{(i+1)}} \rfloor$. -/
theorem higherOrderPrimeSet_succ_eq_nSieve_union {i : ℕ} (hi : 1 ≤ i) :
    higherOrderPrimeSet (i + 1) =
      nSieve (higherOrderPrimeSet i) ∪ nSieve (higherOrderPrimeSet (i + 1)) ∧
    Disjoint (nSieve (higherOrderPrimeSet i)) (nSieve (higherOrderPrimeSet (i + 1))) := by
  rw [nSieve_higherOrderPrimeSet hi, nSieve_higherOrderPrimeSet (Nat.succ_pos i)]
  exact ⟨higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ (Nat.succ_pos i),
    disjoint_alternatingPrimeClass_succ (i + 1)⟩

/-- Second-order prime decomposition
$P^{(2)} = \lfloor \underline{P^{(1)}} \rfloor \cup \lfloor \underline{P^{(2)}} \rfloor$ with
disjoint summands. -/
theorem higherOrderPrimeSet_two_eq_nSieve_union :
    higherOrderPrimeSet 2 =
      nSieve (higherOrderPrimeSet 1) ∪ nSieve (higherOrderPrimeSet 2) ∧
    Disjoint (nSieve (higherOrderPrimeSet 1)) (nSieve (higherOrderPrimeSet 2)) :=
  higherOrderPrimeSet_succ_eq_nSieve_union le_rfl

/-- Third-order prime decomposition
$P^{(3)} = \lfloor \underline{P^{(2)}} \rfloor \cup \lfloor \underline{P^{(3)}} \rfloor$ with
disjoint summands. -/
theorem higherOrderPrimeSet_three_eq_nSieve_union :
    higherOrderPrimeSet 3 =
      nSieve (higherOrderPrimeSet 2) ∪ nSieve (higherOrderPrimeSet 3) ∧
    Disjoint (nSieve (higherOrderPrimeSet 2)) (nSieve (higherOrderPrimeSet 3)) :=
  higherOrderPrimeSet_succ_eq_nSieve_union (by omega : 1 ≤ 2)

/-! ### Venn diagram annuli and Rings No. 1–6 -/

private lemma primeOrder_iterate_oneIndexedPrime (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    primeOrder (oneIndexedPrime^[i] n) = primeOrder n + i := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ oneIndexedPrime^[m] n := by
      have hle := le_iterate_oneIndexedPrime (k := m) hn
      omega
    rw [Function.iterate_succ_apply', primeOrder_oneIndexedPrime hpos, ih, Nat.add_assoc]

/-- The set of composite natural numbers is infinite. -/
theorem compositeSet_infinite : compositeSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * (k + 2))
    (fun a b h ↦ by dsimp at h; omega) fun k ↦ ?_
  rw [mem_compositeSet]
  refine ⟨by omega, fun hp ↦ ?_⟩
  have hdvd : 2 ∣ 2 * (k + 2) := dvd_mul_right 2 (k + 2)
  have heq : 2 = 2 * (k + 2) := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
  omega

/-- Every prime-order shell $P^{(i)} \setminus P^{(i+1)}$ ($i \ge 1$) is infinite. -/
theorem higherOrderPrimeSet_sdiff_succ_infinite {i : ℕ} (hi : 1 ≤ i) :
    (higherOrderPrimeSet i \ higherOrderPrimeSet (i + 1)).Infinite := by
  refine (compositeSet_infinite.image (oneIndexedPrime_injective.iterate i).injOn).mono ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [mem_compositeSet] at hc
  rw [mem_higherOrderPrimeSet_sdiff_succ_iff hi,
    primeOrder_iterate_oneIndexedPrime i (by omega : 1 ≤ c), primeOrder_of_not_prime hc.2,
    Nat.zero_add]

/-- For every $i \ge 1$, the alternating prime class $\mathbb{P}^{(i)}$ decomposes into its outer
annulus $P^{(i)} \setminus P^{(i+1)}$ together with the next same-parity class
$\mathbb{P}^{(i+2)}$. -/
theorem alternatingPrimeClass_eq_sdiff_union_add_two {i : ℕ} (hi : 1 ≤ i) :
    alternatingPrimeClass i =
      (higherOrderPrimeSet i \ higherOrderPrimeSet (i + 1)) ∪ alternatingPrimeClass (i + 2) := by
  ext n
  rw [Set.mem_union, mem_alternatingPrimeClass_iff hi, mem_higherOrderPrimeSet_sdiff_succ_iff hi,
    mem_alternatingPrimeClass_iff (by omega : 1 ≤ i + 2)]
  constructor
  · rintro ⟨hle, ⟨k, hk⟩⟩
    rcases k with _ | m
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, ⟨m, by omega⟩⟩
  · rintro (rfl | ⟨hle, ⟨m, hm⟩⟩)
    · exact ⟨le_rfl, ⟨0, by omega⟩⟩
    · exact ⟨by omega, ⟨m + 1, by omega⟩⟩

/-- Every prime-order shell $P^{(i)} \setminus P^{(i+1)}$ is disjoint from
$\mathbb{P}^{(i+2)}$. -/
theorem disjoint_higherOrderPrimeSet_sdiff_alternatingPrimeClass_add_two (i : ℕ) :
    Disjoint (higherOrderPrimeSet i \ higherOrderPrimeSet (i + 1))
      (alternatingPrimeClass (i + 2)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [Set.disjoint_left]
    intro n hnS hnA
    rw [mem_higherOrderPrimeSet_sdiff_succ_iff hi] at hnS
    rw [mem_alternatingPrimeClass_iff (by omega : 1 ≤ i + 2)] at hnA
    omega

/-- For every $i \ge 1$, the shell $P^{(i)} \setminus P^{(i+1)}$ is a strict subset of
$\mathbb{P}^{(i)}$. -/
theorem higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass {i : ℕ} (hi : 1 ≤ i) :
    higherOrderPrimeSet i \ higherOrderPrimeSet (i + 1) ⊂ alternatingPrimeClass i := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [alternatingPrimeClass_eq_sdiff_union_add_two hi]
    exact Or.inl hx
  · obtain ⟨x, hx⟩ := (alternatingPrimeClass_infinite (by omega : 1 ≤ i + 2)).nonempty
    have hxI : x ∈ alternatingPrimeClass i := by
      rw [alternatingPrimeClass_eq_sdiff_union_add_two hi]
      exact Or.inr hx
    exact Set.disjoint_right.mp
      (disjoint_higherOrderPrimeSet_sdiff_alternatingPrimeClass_add_two i) hx (hsub hxI)

/-- For every $i \ge 1$, $\mathbb{P}^{(i+2)}$ is a strict subset of $\mathbb{P}^{(i)}$. -/
theorem alternatingPrimeClass_add_two_ssubset {i : ℕ} (hi : 1 ≤ i) :
    alternatingPrimeClass (i + 2) ⊂ alternatingPrimeClass i := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [alternatingPrimeClass_eq_sdiff_union_add_two hi]
    exact Or.inr hx
  · obtain ⟨x, hx⟩ := (higherOrderPrimeSet_sdiff_succ_infinite hi).nonempty
    have hxI : x ∈ alternatingPrimeClass i := by
      rw [alternatingPrimeClass_eq_sdiff_union_add_two hi]
      exact Or.inl hx
    exact Set.disjoint_left.mp
      (disjoint_higherOrderPrimeSet_sdiff_alternatingPrimeClass_add_two i) hx (hsub hxI)

/-- Ring No. 1 unit discrepancy: $1$ belongs to `posNatSet \ primeSet` while $1 \notin \mathbb{C}$.
-/
theorem one_mem_posNatSet_sdiff_primeSet_and_notMem_compositeSet :
    1 ∈ posNatSet \ primeSet ∧ 1 ∉ compositeSet :=
  ⟨⟨by simp, one_notMem_primeSet⟩, by simp⟩

/-- Because $1 \in \mathrm{posNatSet} \setminus \mathbb{P}$ and $1 \notin \mathbb{C}$,
`posNatSet \ primeSet` is distinct from `compositeSet`. -/
theorem posNatSet_sdiff_primeSet_ne_compositeSet :
    posNatSet \ primeSet ≠ compositeSet := by
  intro heq
  rcases one_mem_posNatSet_sdiff_primeSet_and_notMem_compositeSet with ⟨hmem, hnot⟩
  exact hnot (heq ▸ hmem)

/-- Restricting Ring No. 1 to integers $\ge 2$ recovers `compositeSet` exactly:
$\{n \in \mathbb{N} \mid 2 \le n\} \setminus \mathbb{P} = \mathbb{C}$. -/
theorem two_le_sdiff_primeSet_eq_compositeSet :
    {n : ℕ | 2 ≤ n} \ primeSet = compositeSet := by
  ext n
  simp [Set.mem_sdiff]

/-- Ring No. 2 strict inclusion: $P^{(1)} \setminus P^{(2)} \subset \mathbb{P}^{(1)}$. -/
theorem annulus_ring_two :
    higherOrderPrimeSet 1 \ higherOrderPrimeSet 2 ⊂ alternatingPrimeClass 1 :=
  higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass le_rfl

/-- Ring No. 3 strict inclusion: $P^{(2)} \setminus P^{(3)} \subset \mathbb{P}^{(2)}$. -/
theorem annulus_ring_three :
    higherOrderPrimeSet 2 \ higherOrderPrimeSet 3 ⊂ alternatingPrimeClass 2 :=
  higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass (by omega : 1 ≤ 2)

/-- Ring No. 4 strict inclusion chain:
$P^{(3)} \setminus P^{(4)} \subset \mathbb{P}^{(3)} \subset \mathbb{P}^{(1)}$. -/
theorem annulus_ring_four :
    higherOrderPrimeSet 3 \ higherOrderPrimeSet 4 ⊂ alternatingPrimeClass 3 ∧
    alternatingPrimeClass 3 ⊂ alternatingPrimeClass 1 :=
  ⟨higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass (by omega : 1 ≤ 3),
    alternatingPrimeClass_add_two_ssubset le_rfl⟩

/-- Ring No. 5 strict inclusion chain:
$P^{(4)} \setminus P^{(5)} \subset \mathbb{P}^{(4)} \subset \mathbb{P}^{(2)}$. -/
theorem annulus_ring_five :
    higherOrderPrimeSet 4 \ higherOrderPrimeSet 5 ⊂ alternatingPrimeClass 4 ∧
    alternatingPrimeClass 4 ⊂ alternatingPrimeClass 2 :=
  ⟨higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass (by omega : 1 ≤ 4),
    alternatingPrimeClass_add_two_ssubset (by omega : 1 ≤ 2)⟩

/-- Ring No. 6 strict inclusion chain:
$P^{(5)} \setminus P^{(6)} \subset \mathbb{P}^{(5)} \subset \mathbb{P}^{(3)} \subset
\mathbb{P}^{(1)}$. -/
theorem annulus_ring_six :
    higherOrderPrimeSet 5 \ higherOrderPrimeSet 6 ⊂ alternatingPrimeClass 5 ∧
    alternatingPrimeClass 5 ⊂ alternatingPrimeClass 3 ∧
    alternatingPrimeClass 3 ⊂ alternatingPrimeClass 1 :=
  ⟨higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass (by omega : 1 ≤ 5),
    alternatingPrimeClass_add_two_ssubset (by omega : 1 ≤ 3),
    alternatingPrimeClass_add_two_ssubset le_rfl⟩

/-! ### General self-indexing partition of $P^{(i)}$ and non-sievability of $\mathbb{P}^{(i)}$ -/

/-- For every $i \ge 1$, there exists a unique subset $J \subseteq P^{(i)}$ partitioning $P^{(i)}$
into $J$ and its prime-indexed image $\mathbb{P}_J$: $P^{(i)} = J \cup \mathbb{P}_J$ and
$J \cap \mathbb{P}_J = \emptyset$. -/
theorem existsUnique_higherOrderPrimePartition {i : ℕ} (hi : 1 ≤ i) :
    ∃! J : Set ℕ, J ⊆ higherOrderPrimeSet i ∧
      higherOrderPrimeSet i = J ∪ primeSubseq J ∧ J ∩ primeSubseq J = ∅ := by
  refine ⟨alternatingPrimeClass i,
    ⟨alternatingPrimeClass_subset_higherOrderPrimeSet i,
      by rw [primeSubseq_alternatingPrimeClass hi]
         exact higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi,
      by rw [primeSubseq_alternatingPrimeClass hi]
         exact alternatingPrimeClass_inter_succ i⟩,
    fun J hJ ↦ ?_⟩
  rw [(eq_sdiff_nSieve_of_partition hJ.2.1 hJ.2.2).1, nSieve_higherOrderPrimeSet hi,
    ← alternatingPrimeClass_eq_higherOrderPrimeSet_sdiff_succ i]

/-- Any subset $J \subseteq P^{(i)}$ ($i \ge 1$) satisfying $P^{(i)} = J \cup \mathbb{P}_J$ and
$J \cap \mathbb{P}_J = \emptyset$ coincides with `alternatingPrimeClass i` ($\mathbb{P}^{(i)}$). -/
theorem higherOrderPrimePartition_unique {i : ℕ} (hi : 1 ≤ i) {J : Set ℕ}
    (hJ : J ⊆ higherOrderPrimeSet i)
    (hU : higherOrderPrimeSet i = J ∪ primeSubseq J)
    (hI : J ∩ primeSubseq J = ∅) :
    J = alternatingPrimeClass i :=
  (existsUnique_higherOrderPrimePartition hi).unique ⟨hJ, hU, hI⟩
    ⟨alternatingPrimeClass_subset_higherOrderPrimeSet i,
      by rw [primeSubseq_alternatingPrimeClass hi]
         exact higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi,
      by rw [primeSubseq_alternatingPrimeClass hi]
         exact alternatingPrimeClass_inter_succ i⟩

/-- Domain note for $i \ge 2$: $2$ is prime yet does not belong to $P^{(2)}$ (hence belongs to
neither $\mathbb{P}^{(2)}$ nor $\mathbb{P}^{(3)}$). -/
theorem two_prime_and_notMem_higherOrderPrimeSet_two :
    Nat.Prime 2 ∧ 2 ∉ higherOrderPrimeSet 2 := by
  refine ⟨Nat.prime_two, ?_⟩
  rw [higherOrderPrimeSet_add_two, higherOrderPrimeSet_one, mem_primeSubseq_iff_primeCounting,
    mem_primeSet, ← oneIndexedPrime_one, primeCounting_oneIndexedPrime, oneIndexedPrime_one]
  exact fun h ↦ Nat.not_prime_one h.2

/-- Repaired minimal-remaining-element step for $P^{(i)}$ ($i \ge 1$): for any subset
$S \subseteq \mathbb{P}^{(i)}$, if $q$ is the least element of $P^{(i)}$ outside
$S \cup \mathbb{P}_S$, then $q \in \mathbb{P}^{(i)}$ without assuming $q > \sup \mathbb{P}_S$. -/
theorem least_remaining_higherOrderPrime_mem_alternatingPrimeClass {i : ℕ} (hi : 1 ≤ i)
    {S : Set ℕ} (hS : S ⊆ alternatingPrimeClass i) {q : ℕ} (hq : q ∈ higherOrderPrimeSet i)
    (hq_notMem : q ∉ S ∪ primeSubseq S)
    (hmin : ∀ r ∈ higherOrderPrimeSet i, r < q → r ∈ S ∪ primeSubseq S) :
    q ∈ alternatingPrimeClass i := by
  by_contra hqI
  have hqSucc : q ∈ primeSubseq (alternatingPrimeClass i) := by
    rw [primeSubseq_alternatingPrimeClass hi]
    rw [higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi, Set.mem_union] at hq
    exact hq.resolve_left hqI
  have hsubPos : alternatingPrimeClass i ⊆ posNatSet :=
    (alternatingPrimeClass_subset_primeSet i).trans primeSet_subset_posNatSet
  obtain ⟨r, hrI, rfl⟩ := (mem_primeSubseq_of_subset_posNatSet hsubPos).mp hqSucc
  have hrP : r ∈ higherOrderPrimeSet i := alternatingPrimeClass_subset_higherOrderPrimeSet i hrI
  have hr1 : 1 ≤ r := mem_posNatSet.mp (hsubPos hrI)
  rcases hmin r hrP (lt_oneIndexedPrime hr1) with hrS | hrPS
  · exact hq_notMem (Or.inr ((oneIndexedPrime_mem_primeSubseq_iff hr1).mpr hrS))
  · have hrSucc : r ∈ alternatingPrimeClass (i + 1) := by
      rw [← primeSubseq_alternatingPrimeClass hi]
      exact primeSubseq_mono hS hrPS
    exact Set.disjoint_left.mp (disjoint_alternatingPrimeClass_succ i) hrI hrSucc

/-- Explicit $i = 2, n = 2$ trace for $\mathbb{P}^{(2)}$ inside $P^{(2)}$: the two smallest elements
of $\mathbb{P}^{(2)}$ are $3$ and $11$, their prime-indexed images in $\mathbb{P}^{(3)}$ are
$p_3 = 5$ and $p_{11} = 31$, the least element of $P^{(2)}$ outside $\{3, 11, 5, 31\}$ is $17$, and
$17 < 31 = p_{11}$. -/
theorem least_remaining_higherOrder_two_step_two_lt :
    alternatingPrimeClass 2 ∩ {n : ℕ | n ≤ 11} = {3, 11} ∧
    primeSubseq {3, 11} = {5, 31} ∧
    oneIndexedPrime 3 = 5 ∧
    oneIndexedPrime 11 = 31 ∧
    17 ∈ higherOrderPrimeSet 2 ∧
    (17 : ℕ) ∉ ({3, 11} ∪ primeSubseq {3, 11} : Set ℕ) ∧
    (∀ r ∈ higherOrderPrimeSet 2, r < 17 → r ∈ ({3, 11} : Set ℕ) ∪ primeSubseq {3, 11}) ∧
    17 < oneIndexedPrime 11 := by
  rcases primeComplementSet_initial_values with ⟨h3C, h11C, h17C⟩
  rcases primeIndexSet_initial_values with ⟨h2I, h5I, h7I, -⟩
  have hInit : alternatingPrimeClass 2 ∩ {n : ℕ | n ≤ 11} = {3, 11} := by
    rw [← primeComplementSet_eq_alternatingPrimeClass_two]
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnC, hn11⟩
      have hnP : n.Prime := mem_primeSet.mp (primeComplementSet_subset_primeSet hnC)
      have hnNotI : n ∉ primeIndexSet :=
        Set.disjoint_right.mp disjoint_primeIndexSet_primeComplementSet hnC
      have hn2 : 2 ≤ n := hnP.two_le
      rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
          n = 10 ∨ n = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnNotI h2I).elim
      · exact Or.inl rfl
      · exact absurd hnP (by decide)
      · exact (hnNotI h5I).elim
      · exact absurd hnP (by decide)
      · exact (hnNotI h7I).elim
      · exact absurd hnP (by decide)
      · exact absurd hnP (by decide)
      · exact absurd hnP (by decide)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h3C, by omega⟩
      · exact ⟨h11C, by omega⟩
  have hPS : primeSubseq {3, 11} = {5, 31} := by
    have hsub : ({3, 11} : Set ℕ) ⊆ posNatSet := by
      rintro n (rfl | rfl) <;> simp
    rw [primeSubseq_eq_image_of_subset_posNatSet hsub, Set.image_insert_eq, Set.image_singleton,
      oneIndexedPrime_three, oneIndexedPrime_eleven]
  have h17P2 : 17 ∈ higherOrderPrimeSet 2 := by
    apply alternatingPrimeClass_subset_higherOrderPrimeSet 2
    rwa [← primeComplementSet_eq_alternatingPrimeClass_two]
  refine ⟨hInit, hPS, oneIndexedPrime_three, oneIndexedPrime_eleven, h17P2, ?_, ?_, ?_⟩
  · rw [hPS]
    decide
  · intro r hrP2 hr17
    rw [hPS]
    rw [higherOrderPrimeSet_add_two, higherOrderPrimeSet_one, mem_primeSubseq_iff_primeCounting,
      mem_primeSet] at hrP2
    rcases hrP2 with ⟨hrPrime, hpcPrime⟩
    have hr2 : 2 ≤ r := hrPrime.two_le
    rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨
        r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← oneIndexedPrime_one, primeCounting_oneIndexedPrime] at hpcPrime
      exact (Nat.not_prime_one hpcPrime).elim
    · simp
    · exact absurd hrPrime (by decide)
    · simp
    · exact absurd hrPrime (by decide)
    · rw [← oneIndexedPrime_four, primeCounting_oneIndexedPrime] at hpcPrime
      exact absurd hpcPrime (by decide)
    · exact absurd hrPrime (by decide)
    · exact absurd hrPrime (by decide)
    · exact absurd hrPrime (by decide)
    · simp
    · exact absurd hrPrime (by decide)
    · rw [← oneIndexedPrime_six, primeCounting_oneIndexedPrime] at hpcPrime
      exact absurd hpcPrime (by decide)
    · exact absurd hrPrime (by decide)
    · exact absurd hrPrime (by decide)
    · exact absurd hrPrime (by decide)
  · rw [oneIndexedPrime_eleven]
    omega

/-- Every alternating prime class $\mathbb{P}^{(i)}$ is disjoint from its prime-indexed image
$\mathbb{P}_{\mathbb{P}^{(i)}}$. -/
theorem disjoint_alternatingPrimeClass_primeSubseq (i : ℕ) :
    Disjoint (alternatingPrimeClass i) (primeSubseq (alternatingPrimeClass i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [primeSubseq_alternatingPrimeClass hi]
    exact disjoint_alternatingPrimeClass_succ i

/-- Removing $\mathbb{P}_{\mathbb{P}^{(i)}}$ from $\mathbb{P}^{(i)}$ leaves $\mathbb{P}^{(i)}$
unchanged. -/
theorem alternatingPrimeClass_sdiff_primeSubseq (i : ℕ) :
    alternatingPrimeClass i \ primeSubseq (alternatingPrimeClass i) = alternatingPrimeClass i :=
  (disjoint_alternatingPrimeClass_primeSubseq i).sdiff_eq_left

/-- For every $i \ge 1$, applying the N-sieve operator to $\mathbb{P}^{(i)}$ yields
$\mathbb{P}^{(i+1)}$. -/
theorem nSieve_alternatingPrimeClass {i : ℕ} (hi : 1 ≤ i) :
    nSieve (alternatingPrimeClass i) = alternatingPrimeClass (i + 1) := by
  symm
  apply nSieve_unique
  rw [← primeSubseq_alternatingPrimeClass hi, alternatingPrimeClass_sdiff_primeSubseq]

/-- Every alternating prime class $\mathbb{P}^{(i)}$ is disjoint from
$\lfloor \underline{\mathbb{P}^{(i)}} \rfloor$: no terms of $\mathbb{P}^{(i)}$ belong to its
N-sieve output. -/
theorem disjoint_alternatingPrimeClass_nSieve (i : ℕ) :
    Disjoint (alternatingPrimeClass i) (nSieve (alternatingPrimeClass i)) :=
  (disjoint_alternatingPrimeClass_primeSubseq i).mono_right (nSieve_subset_primeSubseq _)

/-- Sifting $\mathbb{P}^{(i)}$ by its N-sieve eliminates zero elements from $\mathbb{P}^{(i)}$:
$\mathbb{P}^{(i)} \setminus \lfloor \underline{\mathbb{P}^{(i)}} \rfloor = \mathbb{P}^{(i)}$. -/
theorem alternatingPrimeClass_sdiff_nSieve (i : ℕ) :
    alternatingPrimeClass i \ nSieve (alternatingPrimeClass i) = alternatingPrimeClass i :=
  (disjoint_alternatingPrimeClass_nSieve i).sdiff_eq_left

/-- Explicit initial examples of non-sievability on $\mathbb{P}'$: the first two terms $2, 5 \in
\mathbb{P}'$ index $p_2 = 3 \notin \mathbb{P}'$ and $p_5 = 11 \notin \mathbb{P}'$. -/
theorem primeIndexSet_nonSievable_initial_examples :
    oneIndexedPrime 2 = 3 ∧ 3 ∉ primeIndexSet ∧
    oneIndexedPrime 5 = 11 ∧ 11 ∉ primeIndexSet := by
  rcases primeComplementSet_initial_values with ⟨h3, h11, -⟩
  exact ⟨oneIndexedPrime_two,
    Set.disjoint_right.mp disjoint_primeIndexSet_primeComplementSet h3,
    oneIndexedPrime_five,
    Set.disjoint_right.mp disjoint_primeIndexSet_primeComplementSet h11⟩

end Nat

end Papers.arxiv_2108_04662
