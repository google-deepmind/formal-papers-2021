module
/- Source paper attribution (adapted work):
   Author: Michael P. May, "Properties of Higher-Order Prime Number Sequences",
   Missouri J. Math. Sci. 32(2) (2020), DOI: 10.35834/2020/3202158, arXiv:2108.04662 (v2),
   https://arxiv.org/abs/2108.04662v2. Copyright (c) 2020-2021 Michael P. May.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). This Lean 4 file is an AI-generated formalization
   adapted and modified from the source paper; no endorsement by the author is implied. -/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2108_04662.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Alternating Sums of Higher-Order Prime Sequences

This module formalizes Section 2 (together with the lateral cross-summation identities revisited in
Sections 3 and 4) of Michael P. May, *Properties of Higher-Order Prime Number Sequences*,
Missouri J. Math. Sci. 32(2) (2020), `arXiv:2108.04662v2`.

We first model finite and infinite alternating set sums (`Set.partialAlternatingSum` and
`Set.alternatingSum`), where alternating signs represent set difference `\` and set union `∪`. For
antitone set towers, the even and odd partial sums admit exact shell decompositions, and when the
tower has empty intersection the partial sums stabilize pointwise so that both `Filter.limsup` and
`Filter.liminf` along `Filter.atTop` coincide with `Set.alternatingSum`.

Specializing to the descending tower of higher-order prime sets $P^{(k)}$ (`higherOrderPrimeSet`),
we define the hierarchy of alternating prime classes $\mathbb{P}^{(i)}$
(`Nat.alternatingPrimeClass`), establish their shell union formulas, parity characterizations in
terms of `primeOrder`, index-shift law $\mathbb{P}_{\mathbb{P}^{(i)}} = \mathbb{P}^{(i+1)}$, and
disjoint decompositions $P^{(i)} = \mathbb{P}^{(i)} \cup \mathbb{P}^{(i+1)}$, and prove that
$\mathbb{P}' = \mathbb{P}^{(1)}$ and $\mathbb{P}'' = \mathbb{P}^{(2)}$ equal the alternating set
sums starting at $P^{(1)}$ and $P^{(2)}$. Finally, we formalize the row-by-row cross-summation
table (`Nat.primeTableEntry`, `Nat.primeRowAlternatingSum`, `Nat.primeRowAlternatingSumFromTwo`),
recording both the zero-row discrepancy of the unguarded set-equality formulas and the repaired
positive-value characterizations of $\mathbb{P}'$ and $\mathbb{P}''$.

## Main declarations

* `Set.partialAlternatingSum`, `Set.alternatingSum`: finite partial alternating set sums and
  infinite alternating set sums defined via eventual membership along `Filter.atTop`, with shell
  identities `Set.partialAlternatingSum_two_mul`, `Set.partialAlternatingSum_two_mul_add_one`,
  `Set.alternatingSum_eq_iUnion_sdiff`, and limit identities `Set.limsup_partialAlternatingSum_eq`
  and `Set.liminf_partialAlternatingSum_eq`.
* `Nat.alternatingPrimeClass`: the $i$-th alternating prime class $\mathbb{P}^{(i)}$ ($i \ge 1$,
  guarded by $\mathbb{P}^{(0)} = \emptyset$), together with `Nat.mem_alternatingPrimeClass_iff`,
  `Nat.primeSubseq_alternatingPrimeClass`, and
  `Nat.higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ`.
* `Nat.primeIndexSet_eq_alternatingSum`, `Nat.primeIndexSet_eq_alternatingPrimeClass_one`,
  `Nat.primeIndexSet_eq_iUnion_higherOrderPrimeSet_sdiff`: equivalence of $\mathbb{P}'$ with the
  alternating set sum of higher-order prime sets starting at $P^{(1)}$.
* `Nat.primeComplementSet_eq_alternatingSum`,
  `Nat.primeComplementSet_eq_alternatingPrimeClass_two`,
  `Nat.primeComplementSet_eq_iUnion_higherOrderPrimeSet_sdiff`: equivalence of $\mathbb{P}''$ with
  the alternating set sum of higher-order prime sets starting at $P^{(2)}$.
* `Nat.primeTableEntry`, `Nat.primeRowAlternatingSum`, `Nat.primeRowAlternatingSumFromTwo`: entries
  and convergent alternating row sums of the lateral cross-summation table, together with repaired
  characterizations `Nat.primeIndexSet_eq_pos_primeRowAlternatingSum` and
  `Nat.primeComplementSet_eq_pos_primeRowAlternatingSumFromTwo` and discrepancy witnesses
  `Nat.zero_mem_image_primeRowAlternatingSum`,
  `Nat.zero_mem_image_primeRowAlternatingSumFromTwo`, and
  `Nat.not_summable_alternating_iterate_oneIndexedPrime`.

## Source correspondence

* Section 2, Eqs. (2.1) and (2.2) (lines 146–155): `Set.partialAlternatingSum`,
  `Set.alternatingSum`, `Nat.primeIndexSet_eq_alternatingSum`.
* Section 2, Table 1 (lines 179–218), Section 3 (line 310), and Section 4
  (line 353): `Nat.primeTableEntry`, `Nat.summable_primeTableRow`,
  `Nat.summable_primeTableRowFromTwo`, `Nat.primeRowAlternatingSum`,
  `Nat.primeRowAlternatingSumFromTwo`, `Nat.primeRowAlternatingSum_eq_ite`,
  `Nat.primeRowAlternatingSumFromTwo_eq_ite`, `Nat.primeIndexSet_eq_pos_primeRowAlternatingSum`,
  `Nat.primeComplementSet_eq_pos_primeRowAlternatingSumFromTwo`, `Nat.primeIndexSet_initial_values`.
* Section 2, Eq. (2.8) and alternating-sum representation of $\mathbb{P}''$ and higher classes
  $\mathbb{P}^{(i)}$ (lines 219–240): `Nat.alternatingPrimeClass`,
  `Nat.primeComplementSet_eq_alternatingSum`, `Nat.primeComplementSet_eq_alternatingPrimeClass_two`,
  `Nat.primeComplementSet_initial_values`.
* Section 2, Theorem 2.1 (lines 244–271): `Nat.primeIndexSet_eq_alternatingSum`,
  `Nat.primeIndexSet_eq_alternatingPrimeClass_one`,
  `Nat.primeIndexSet_eq_iUnion_higherOrderPrimeSet_sdiff`.

## Formalization notes

* In Section 2 (Table 1, lines 209–218), Section 3 (line 310), and Section 4
  (line 353), the lateral cross-summation formulas write
  $\mathbb{P}' = \{\sum_{n=1}^\infty (-1)^{n-1} p_r^{(n)}\}_{r=1}^\infty$ and
  $\mathbb{P}'' = \{\sum_{n=2}^\infty (-1)^n p_r^{(n)}\}_{r=1}^\infty$. Under the sequence-index
  reading $p_r^{(n)} = \mathrm{oneIndexedPrime}^{[n]}(r)$, the terms satisfy $r + n \le p_r^{(n)}$
  so the alternating series fails to converge in $\mathbb{Z}$ for every $r \ge 1$
  (`Nat.not_summable_alternating_iterate_oneIndexedPrime`). Under the row-alignment reading shown in
  Table 1 (`Nat.primeTableEntry`), row $r$ places $p_r$ in column $n$ when
  $p_r \in P^{(n)}$ and $0$ otherwise, so every row series has finite support and converges, but
  rows with $p_r \notin \mathbb{P}'$ (such as $r = 2$, $p_2 = 3$, and $r = 5$, $p_5 = 11$, both
  shown with rightmost entry $0$ in Table 1) evaluate to $0 \notin \mathbb{P}'$
  (`Nat.zero_mem_image_primeRowAlternatingSum`), and similarly row $r = 1$ ($p_1 = 2$) evaluates to
  $0 \notin \mathbb{P}''$ in the $n \ge 2$ sum (`Nat.zero_mem_image_primeRowAlternatingSumFromTwo`).
  Filtering to positive row sums recovers $\mathbb{P}'$ and $\mathbb{P}''$ exactly
  (`Nat.primeIndexSet_eq_pos_primeRowAlternatingSum`,
  `Nat.primeComplementSet_eq_pos_primeRowAlternatingSumFromTwo`).
* Formalization note on Theorem 2.1 (lines 251–271): the source proof denotes both the unique
  partition set from Theorem 1.1 and the alternating set sum beginning at $P^{(1)}$ by
  $\mathbb{P}'$. Defining the alternating sums $\mathbb{P}^{(i)}$ independently via
  `Nat.alternatingPrimeClass`, proving $\mathbb{P}_{\mathbb{P}^{(1)}} = \mathbb{P}^{(2)}$,
  $P^{(1)} = \mathbb{P}^{(1)} \cup \mathbb{P}^{(2)}$, and
  $\mathbb{P}^{(1)} \cap \mathbb{P}^{(2)} = \emptyset$, and applying `Nat.primeIndexSet_unique`
  makes the deduction non-circular.
-/

public section

namespace Papers.arxiv_2108_04662

namespace Set

/-! ### Finite and infinite alternating set sums -/

/-- Finite partial alternating set sum starting at index $k$: stage $0$ is $A_k$, even transitions
subtract $A_{k+m+1}$ via set difference, and odd transitions adjoin $A_{k+m+1}$ via set union. -/
def partialAlternatingSum {α : Type*} (A : ℕ → Set α) (k : ℕ) : ℕ → Set α
  | 0 => A k
  | m + 1 =>
    if Even m then partialAlternatingSum A k m \ A (k + m + 1)
    else partialAlternatingSum A k m ∪ A (k + m + 1)

theorem partialAlternatingSum_def {α : Type*} (A : ℕ → Set α) (k m : ℕ) :
    partialAlternatingSum A k m = match m with
      | 0 => A k
      | n + 1 =>
        if Even n then partialAlternatingSum A k n \ A (k + n + 1)
        else partialAlternatingSum A k n ∪ A (k + n + 1) := by
  cases m <;> rfl

@[simp, grind =]
theorem partialAlternatingSum_zero {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    partialAlternatingSum A k 0 = A k := by rfl

theorem partialAlternatingSum_succ {α : Type*} (A : ℕ → Set α) (k m : ℕ) :
    partialAlternatingSum A k (m + 1) =
      if Even m then partialAlternatingSum A k m \ A (k + m + 1)
      else partialAlternatingSum A k m ∪ A (k + m + 1) := by rfl

/-- At an even stage $m$, the next partial alternating set sum subtracts $A_{k+m+1}$. -/
theorem partialAlternatingSum_succ_of_even {α : Type*} (A : ℕ → Set α) (k : ℕ) {m : ℕ}
    (hm : Even m) :
    partialAlternatingSum A k (m + 1) = partialAlternatingSum A k m \ A (k + m + 1) := by
  rw [partialAlternatingSum_succ, ite_eq_left hm]

/-- At an odd stage $m$, the next partial alternating set sum unions with $A_{k+m+1}$. -/
theorem partialAlternatingSum_succ_of_odd {α : Type*} (A : ℕ → Set α) (k : ℕ) {m : ℕ}
    (hm : Odd m) :
    partialAlternatingSum A k (m + 1) = partialAlternatingSum A k m ∪ A (k + m + 1) := by
  rw [partialAlternatingSum_succ, ite_eq_right (Nat.not_even_iff_odd.mpr hm)]

/-- Stage-$1$ expansion of `partialAlternatingSum`: $A_k \setminus A_{k+1}$. -/
theorem partialAlternatingSum_one {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    partialAlternatingSum A k 1 = A k \ A (k + 1) := by
  rw [partialAlternatingSum_succ_of_even A k Even.zero, partialAlternatingSum_zero]
  rfl

/-- Stage-$2$ expansion of `partialAlternatingSum`: $(A_k \setminus A_{k+1}) \cup A_{k+2}$. -/
theorem partialAlternatingSum_two {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    partialAlternatingSum A k 2 = (A k \ A (k + 1)) ∪ A (k + 2) := by
  rw [partialAlternatingSum_succ_of_odd A k (m := 1) ⟨0, rfl⟩, partialAlternatingSum_one]

/-- Stage-$3$ expansion of `partialAlternatingSum`:
$((A_k \setminus A_{k+1}) \cup A_{k+2}) \setminus A_{k+3}$. -/
theorem partialAlternatingSum_three {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    partialAlternatingSum A k 3 = ((A k \ A (k + 1)) ∪ A (k + 2)) \ A (k + 3) := by
  rw [partialAlternatingSum_succ_of_even A k (m := 2) ⟨1, rfl⟩, partialAlternatingSum_two]

/-- Stage-$4$ expansion of `partialAlternatingSum`:
$(((A_k \setminus A_{k+1}) \cup A_{k+2}) \setminus A_{k+3}) \cup A_{k+4}$. -/
theorem partialAlternatingSum_four {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    partialAlternatingSum A k 4 = (((A k \ A (k + 1)) ∪ A (k + 2)) \ A (k + 3)) ∪ A (k + 4) := by
  rw [partialAlternatingSum_succ_of_odd A k (m := 3) ⟨1, rfl⟩, partialAlternatingSum_three]

private lemma subset_of_antitone_from {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) {a b : ℕ} (hab : a ≤ b) :
    A (k + b) ⊆ A (k + a) := by
  induction b, hab using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m _ ih => exact (hA m).trans ih

private lemma partialAlternatingSum_even_and_odd {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (m : ℕ) :
    partialAlternatingSum A k (2 * m) =
      (⋃ j < m, (A (k + 2 * j) \ A (k + 2 * j + 1))) ∪ A (k + 2 * m) ∧
    partialAlternatingSum A k (2 * m + 1) =
      ⋃ j ≤ m, (A (k + 2 * j) \ A (k + 2 * j + 1)) := by
  induction m with
  | zero =>
    constructor
    · simp
    · ext x
      simp [partialAlternatingSum_one]
  | succ m ih =>
    have hodd : partialAlternatingSum A k (2 * m + 1) =
        ⋃ j ≤ m, (A (k + 2 * j) \ A (k + 2 * j + 1)) := ih.2
    have heven_succ : partialAlternatingSum A k (2 * (m + 1)) =
        (⋃ j < m + 1, (A (k + 2 * j) \ A (k + 2 * j + 1))) ∪ A (k + 2 * (m + 1)) := by
      have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hstep, partialAlternatingSum_succ_of_odd A k (m := 2 * m + 1) ⟨m, rfl⟩, hodd]
      have hidx : k + (2 * m + 1) + 1 = k + (2 * m + 1 + 1) := by omega
      rw [hidx]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Nat.lt_succ_iff]
    refine ⟨heven_succ, ?_⟩
    rw [partialAlternatingSum_succ_of_even A k (m := 2 * (m + 1)) ⟨m + 1, by omega⟩, heven_succ]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨(⟨j, hj, hxj⟩ | hxm), hxnot⟩
      · exact ⟨j, by omega, hxj⟩
      · exact ⟨m + 1, le_rfl, hxm, hxnot⟩
    · rintro ⟨j, hj, hxj0, hxj1⟩
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact ⟨Or.inr hxj0, hxj1⟩
      · refine ⟨Or.inl ⟨j, hjlt, hxj0, hxj1⟩, fun hxlast ↦ hxj1 ?_⟩
        have hsub : A (k + (2 * (m + 1) + 1)) ⊆ A (k + (2 * j + 1)) :=
          subset_of_antitone_from hA (by omega)
        have heq1 : k + 2 * (m + 1) + 1 = k + (2 * (m + 1) + 1) := by omega
        have heq2 : k + (2 * j + 1) = k + 2 * j + 1 := by omega
        exact heq2 ▸ hsub (heq1 ▸ hxlast)

/-- For a chain decreasing from index $k$, the odd-stage partial alternating set sum
`partialAlternatingSum A k (2 * m + 1)` decomposes as $\bigcup_{j \le m} (A_{k+2j} \setminus
A_{k+2j+1})$. -/
theorem partialAlternatingSum_two_mul_add_one {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (m : ℕ) :
    partialAlternatingSum A k (2 * m + 1) =
      ⋃ j ≤ m, (A (k + 2 * j) \ A (k + 2 * j + 1)) :=
  (partialAlternatingSum_even_and_odd hA m).2

/-- For a chain decreasing from index $k$, the even-stage partial alternating set sum
`partialAlternatingSum A k (2 * m)` decomposes as
$(\bigcup_{j < m} (A_{k+2j} \setminus A_{k+2j+1})) \cup A_{k+2m}$. -/
theorem partialAlternatingSum_two_mul {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (m : ℕ) :
    partialAlternatingSum A k (2 * m) =
      (⋃ j < m, (A (k + 2 * j) \ A (k + 2 * j + 1))) ∪ A (k + 2 * m) :=
  (partialAlternatingSum_even_and_odd hA m).1

/-- Infinite alternating set sum starting at index $k$, consisting of the elements eventually in
`partialAlternatingSum A k m` for all sufficiently large $m$. -/
def alternatingSum {α : Type*} (A : ℕ → Set α) (k : ℕ) : Set α :=
  {x : α | ∀ᶠ m in Filter.atTop, x ∈ partialAlternatingSum A k m}

theorem alternatingSum_def {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    alternatingSum A k = {x : α | ∀ᶠ m in Filter.atTop, x ∈ partialAlternatingSum A k m} := by rfl

@[simp, grind =]
theorem mem_alternatingSum {α : Type*} {A : ℕ → Set α} {k : ℕ} {x : α} :
    x ∈ alternatingSum A k ↔ ∀ᶠ m in Filter.atTop, x ∈ partialAlternatingSum A k m := by rfl

/-- For any chain decreasing from index $k$, the infinite alternating set sum equals the countable
union of even-step shells $\bigcup_{j=0}^\infty (A_{k+2j} \setminus A_{k+2j+1})$. -/
theorem alternatingSum_eq_iUnion_sdiff {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) :
    alternatingSum A k = ⋃ j : ℕ, (A (k + 2 * j) \ A (k + 2 * j + 1)) := by
  ext x
  rw [mem_alternatingSum, Filter.eventually_atTop, Set.mem_iUnion]
  constructor
  · rintro ⟨N, hN⟩
    have hx : x ∈ partialAlternatingSum A k (2 * N + 1) := hN (2 * N + 1) (by omega)
    rw [partialAlternatingSum_two_mul_add_one hA N, Set.mem_iUnion] at hx
    rcases hx with ⟨j, hx⟩
    rw [Set.mem_iUnion] at hx
    exact ⟨j, hx.2⟩
  · rintro ⟨j, hxj⟩
    refine ⟨2 * j + 1, fun m hm ↦ ?_⟩
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [partialAlternatingSum_two_mul hA r]
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hxj⟩⟩)
    · rw [partialAlternatingSum_two_mul_add_one hA r]
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hxj⟩⟩

/-- Along `Filter.atTop`, the set-theoretic `liminf` of `partialAlternatingSum A k` equals
`alternatingSum A k`. -/
theorem liminf_partialAlternatingSum_eq {α : Type*} (A : ℕ → Set α) (k : ℕ) :
    Filter.liminf (partialAlternatingSum A k) Filter.atTop = alternatingSum A k := by
  ext x
  exact Filter.mem_liminf_iff_eventually_mem

private lemma eventually_mem_partialAlternatingSum_iff_of_vanish {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (hvanish : (⋂ n, A (k + n)) = ∅) (x : α) :
    ∀ᶠ m in Filter.atTop,
      (x ∈ partialAlternatingSum A k m ↔
        x ∈ ⋃ j : ℕ, (A (k + 2 * j) \ A (k + 2 * j + 1))) := by
  have hx_not_inter : x ∉ ⋂ n, A (k + n) := by simp [hvanish]
  rw [Set.mem_iInter, not_forall] at hx_not_inter
  rcases hx_not_inter with ⟨N, hxN⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * N, fun m hm ↦ ?_⟩
  have hnot_ge : ∀ n, N ≤ n → x ∉ A (k + n) :=
    fun n hn hxn ↦ hxN (subset_of_antitone_from hA hn hxn)
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [partialAlternatingSum_two_mul hA r, Set.mem_union, Set.mem_iUnion]
    have hnot_2r : x ∉ A (k + 2 * r) := hnot_ge (2 * r) (by omega)
    constructor
    · rintro (⟨j, hxj⟩ | hx2r)
      · rw [Set.mem_iUnion] at hxj
        exact Set.mem_iUnion.mpr ⟨j, hxj.2⟩
      · exact (hnot_2r hx2r).elim
    · intro hxU
      rw [Set.mem_iUnion] at hxU
      rcases hxU with ⟨j, hxj⟩
      have hjr : j < r := by
        by_contra hge
        exact hnot_ge (2 * j) (by omega) hxj.1
      exact Or.inl ⟨j, Set.mem_iUnion.mpr ⟨hjr, hxj⟩⟩
  · rw [partialAlternatingSum_two_mul_add_one hA r, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hxj⟩
      rw [Set.mem_iUnion] at hxj
      exact ⟨j, hxj.2⟩
    · rintro ⟨j, hxj⟩
      have hjr : j ≤ r := by
        by_contra hgt
        exact hnot_ge (2 * j) (by omega) hxj.1
      exact ⟨j, Set.mem_iUnion.mpr ⟨hjr, hxj⟩⟩

/-- Pointwise stabilization of partial alternating set sums: when $A$ is antitone from $k$ with
empty intersection, every $x$ is either eventually in `partialAlternatingSum A k m` or eventually
outside it. -/
theorem eventually_mem_or_eventually_notMem_partialAlternatingSum {α : Type*} {A : ℕ → Set α}
    {k : ℕ} (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (hvanish : (⋂ n, A (k + n)) = ∅) (x : α) :
    (∀ᶠ m in Filter.atTop, x ∈ partialAlternatingSum A k m) ∨
      (∀ᶠ m in Filter.atTop, x ∉ partialAlternatingSum A k m) := by
  have hev := eventually_mem_partialAlternatingSum_iff_of_vanish hA hvanish x
  by_cases hx : x ∈ ⋃ j : ℕ, (A (k + 2 * j) \ A (k + 2 * j + 1))
  · exact Or.inl (hev.mono fun _ hm ↦ hm.mpr hx)
  · exact Or.inr (hev.mono fun _ hm hxm ↦ hx (hm.mp hxm))

/-- When $A$ is antitone from $k$ with empty intersection, the set-theoretic `limsup` of
`partialAlternatingSum A k` along `Filter.atTop` equals `alternatingSum A k`. -/
theorem limsup_partialAlternatingSum_eq {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (hvanish : (⋂ n, A (k + n)) = ∅) :
    Filter.limsup (partialAlternatingSum A k) Filter.atTop = alternatingSum A k := by
  ext x
  rw [Filter.mem_limsup_iff_frequently_mem, mem_alternatingSum]
  rcases eventually_mem_or_eventually_notMem_partialAlternatingSum hA hvanish x with hev | hnot
  · exact ⟨fun _ ↦ hev, Filter.Eventually.frequently⟩
  · exact ⟨fun hfreq ↦ False.elim ((hfreq.and_eventually hnot).exists.elim fun _ h ↦ h.2 h.1),
      Filter.Eventually.frequently⟩

/-- When $A$ is antitone from $k$ with empty intersection, `Filter.limsup` and `Filter.liminf` of
`partialAlternatingSum A k` along `Filter.atTop` coincide. -/
theorem limsup_partialAlternatingSum_eq_liminf {α : Type*} {A : ℕ → Set α} {k : ℕ}
    (hA : ∀ n, A (k + n + 1) ⊆ A (k + n)) (hvanish : (⋂ n, A (k + n)) = ∅) :
    Filter.limsup (partialAlternatingSum A k) Filter.atTop =
      Filter.liminf (partialAlternatingSum A k) Filter.atTop := by
  rw [limsup_partialAlternatingSum_eq hA hvanish, liminf_partialAlternatingSum_eq]

end Set

namespace Nat

/-! ### Higher alternating prime classes $\mathbb{P}^{(i)}$ and alternating-sum theorems -/

/-- For every $i \ge 1$, the shifted higher-order prime tower $n \mapsto P^{(i+n)}$ has empty
intersection. -/
theorem iInter_higherOrderPrimeSet_add_eq_empty {i : ℕ} (hi : 1 ≤ i) :
    (⋂ n : ℕ, higherOrderPrimeSet (i + n)) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨x + 1, notMem_higherOrderPrimeSet_of_lt (by omega)⟩

/-- The $i$-th alternating prime class $\mathbb{P}^{(i)}$, guarded at $i = 0$ by
$\mathbb{P}^{(0)} = \emptyset$ and defined for $i \ge 1$ as the alternating set sum of
`higherOrderPrimeSet` starting at order $i$. -/
def alternatingPrimeClass (i : ℕ) : Set ℕ :=
  if i = 0 then ∅ else Set.alternatingSum higherOrderPrimeSet i

theorem alternatingPrimeClass_def (i : ℕ) :
    alternatingPrimeClass i =
      if i = 0 then ∅ else Set.alternatingSum higherOrderPrimeSet i := by rfl

@[simp, grind =]
theorem alternatingPrimeClass_zero : alternatingPrimeClass 0 = ∅ := by rfl

/-- For $i \ge 1$, `alternatingPrimeClass i` equals `Set.alternatingSum higherOrderPrimeSet i`. -/
theorem alternatingPrimeClass_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    alternatingPrimeClass i = Set.alternatingSum higherOrderPrimeSet i := by
  rw [alternatingPrimeClass_def, ite_eq_right (by omega)]

/-- For $i \ge 1$, `alternatingPrimeClass i` decomposes as the disjoint union of shells
$\bigcup_{j=0}^\infty (P^{(i+2j)} \setminus P^{(i+2j+1)})$. -/
theorem alternatingPrimeClass_eq_iUnion_sdiff {i : ℕ} (hi : 1 ≤ i) :
    alternatingPrimeClass i =
      ⋃ j : ℕ, (higherOrderPrimeSet (i + 2 * j) \ higherOrderPrimeSet (i + 2 * j + 1)) := by
  rw [alternatingPrimeClass_of_one_le hi]
  exact Set.alternatingSum_eq_iUnion_sdiff fun n ↦ higherOrderPrimeSet_succ_subset (by omega)

/-- For $i \ge 1$, `Filter.limsup` of the finite partial alternating set sums starting at $P^{(i)}$
equals `alternatingPrimeClass i`. -/
theorem limsup_partialAlternatingSum_higherOrderPrimeSet {i : ℕ} (hi : 1 ≤ i) :
    Filter.limsup (Set.partialAlternatingSum higherOrderPrimeSet i) Filter.atTop =
      alternatingPrimeClass i := by
  rw [alternatingPrimeClass_of_one_le hi]
  exact Set.limsup_partialAlternatingSum_eq
    (fun n ↦ higherOrderPrimeSet_succ_subset (by omega))
    (iInter_higherOrderPrimeSet_add_eq_empty hi)

/-- For $i \ge 1$, `Filter.liminf` of the finite partial alternating set sums starting at $P^{(i)}$
equals `alternatingPrimeClass i`. -/
theorem liminf_partialAlternatingSum_higherOrderPrimeSet {i : ℕ} (hi : 1 ≤ i) :
    Filter.liminf (Set.partialAlternatingSum higherOrderPrimeSet i) Filter.atTop =
      alternatingPrimeClass i := by
  rw [alternatingPrimeClass_of_one_le hi]
  exact Set.liminf_partialAlternatingSum_eq higherOrderPrimeSet i

/-- For $i \ge 1$, a natural number $n$ belongs to $\mathbb{P}^{(i)}$ if and only if
$i \le \mathrm{primeOrder}(n)$ and $\mathrm{primeOrder}(n) - i$ is even. -/
theorem mem_alternatingPrimeClass_iff {i n : ℕ} (hi : 1 ≤ i) :
    n ∈ alternatingPrimeClass i ↔ i ≤ primeOrder n ∧ Even (primeOrder n - i) := by
  rw [alternatingPrimeClass_eq_iUnion_sdiff hi, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    rw [mem_higherOrderPrimeSet_sdiff_succ_iff (by omega)] at hj
    exact ⟨by omega, ⟨j, by omega⟩⟩
  · rintro ⟨hle, ⟨j, hj⟩⟩
    refine ⟨j, ?_⟩
    rw [mem_higherOrderPrimeSet_sdiff_succ_iff (by omega)]
    omega

/-- Every alternating prime class $\mathbb{P}^{(i)}$ is contained in $P^{(i)}$. -/
theorem alternatingPrimeClass_subset_higherOrderPrimeSet (i : ℕ) :
    alternatingPrimeClass i ⊆ higherOrderPrimeSet i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · intro n hn
    rw [mem_alternatingPrimeClass_iff hi] at hn
    exact (mem_higherOrderPrimeSet_iff_le_primeOrder hi).mpr hn.1

/-- Every alternating prime class $\mathbb{P}^{(i)}$ consists of prime numbers. -/
theorem alternatingPrimeClass_subset_primeSet (i : ℕ) :
    alternatingPrimeClass i ⊆ primeSet :=
  (alternatingPrimeClass_subset_higherOrderPrimeSet i).trans (higherOrderPrimeSet_subset_primeSet i)

/-- Applying `primeSubseq` shifts the alternating prime class hierarchy by one:
$\mathbb{P}_{\mathbb{P}^{(i)}} = \mathbb{P}^{(i+1)}$ for all $i \ge 1$. -/
theorem primeSubseq_alternatingPrimeClass {i : ℕ} (hi : 1 ≤ i) :
    primeSubseq (alternatingPrimeClass i) = alternatingPrimeClass (i + 1) := by
  rw [alternatingPrimeClass_eq_iUnion_sdiff hi,
    alternatingPrimeClass_eq_iUnion_sdiff (by omega : 1 ≤ i + 1), primeSubseq_iUnion]
  refine Set.iUnion_congr fun j ↦ ?_
  rw [primeSubseq_sdiff, ← higherOrderPrimeSet_succ (by omega : 1 ≤ i + 2 * j),
    ← higherOrderPrimeSet_succ (by omega : 1 ≤ i + 2 * j + 1)]
  have h1 : i + 2 * j + 1 = i + 1 + 2 * j := by omega
  rw [h1]

/-- For every $i \ge 1$, the $i$-th higher-order prime set decomposes as
$P^{(i)} = \mathbb{P}^{(i)} \cup \mathbb{P}^{(i+1)}$. -/
theorem higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ {i : ℕ} (hi : 1 ≤ i) :
    higherOrderPrimeSet i = alternatingPrimeClass i ∪ alternatingPrimeClass (i + 1) := by
  ext n
  rw [Set.mem_union, mem_higherOrderPrimeSet_iff_le_primeOrder hi,
    mem_alternatingPrimeClass_iff hi, mem_alternatingPrimeClass_iff (by omega : 1 ≤ i + 1)]
  constructor
  · intro hle
    rcases Nat.even_or_odd (primeOrder n - i) with hev | ⟨k, hk⟩
    · exact Or.inl ⟨hle, hev⟩
    · exact Or.inr ⟨by omega, ⟨k, by omega⟩⟩
  · rintro (⟨hle, -⟩ | ⟨hle, -⟩) <;> omega

/-- Consecutive alternating prime classes have empty intersection:
$\mathbb{P}^{(i)} \cap \mathbb{P}^{(i+1)} = \emptyset$. -/
theorem alternatingPrimeClass_inter_succ (i : ℕ) :
    alternatingPrimeClass i ∩ alternatingPrimeClass (i + 1) = ∅ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · ext n
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rw [mem_alternatingPrimeClass_iff hi, mem_alternatingPrimeClass_iff (by omega : 1 ≤ i + 1)]
    rintro ⟨_, ⟨a, ha⟩⟩ ⟨hle, ⟨b, hb⟩⟩
    omega

/-- Consecutive alternating prime classes $\mathbb{P}^{(i)}$ and $\mathbb{P}^{(i+1)}$ are
disjoint. -/
theorem disjoint_alternatingPrimeClass_succ (i : ℕ) :
    Disjoint (alternatingPrimeClass i) (alternatingPrimeClass (i + 1)) :=
  Set.disjoint_iff_inter_eq_empty.mpr (alternatingPrimeClass_inter_succ i)

/-- Every alternating prime class $\mathbb{P}^{(i)}$ with $i \ge 1$ is infinite. -/
theorem alternatingPrimeClass_infinite {i : ℕ} (hi : 1 ≤ i) :
    (alternatingPrimeClass i).Infinite := by
  intro hfin
  have hsub : alternatingPrimeClass i ⊆ posNatSet :=
    (alternatingPrimeClass_subset_primeSet i).trans primeSet_subset_posNatSet
  have hsucc_fin : (alternatingPrimeClass (i + 1)).Finite := by
    rw [← primeSubseq_alternatingPrimeClass hi, primeSubseq_eq_image_of_subset_posNatSet hsub]
    exact hfin.image oneIndexedPrime
  have hall_fin : (higherOrderPrimeSet i).Finite := by
    rw [higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ hi]
    exact hfin.union hsucc_fin
  exact higherOrderPrimeSet_infinite hi hall_fin

/-- The unique self-indexing prime subset $\mathbb{P}'$ coincides with the first alternating prime
class $\mathbb{P}^{(1)}$. -/
theorem primeIndexSet_eq_alternatingPrimeClass_one :
    primeIndexSet = alternatingPrimeClass 1 := by
  symm
  refine primeIndexSet_unique (alternatingPrimeClass_subset_primeSet 1) ?_ ?_
  · rw [primeSubseq_alternatingPrimeClass le_rfl, ← higherOrderPrimeSet_one]
    exact higherOrderPrimeSet_eq_alternatingPrimeClass_union_succ le_rfl
  · rw [primeSubseq_alternatingPrimeClass le_rfl]
    exact alternatingPrimeClass_inter_succ 1

/-- The prime index set $\mathbb{P}'$ equals the infinite alternating set sum of higher-order prime
sets $P^{(1)} - P^{(2)} + P^{(3)} - P^{(4)} + \cdots$. -/
theorem primeIndexSet_eq_alternatingSum :
    primeIndexSet = Set.alternatingSum higherOrderPrimeSet 1 := by
  rw [primeIndexSet_eq_alternatingPrimeClass_one, alternatingPrimeClass_of_one_le le_rfl]

/-- Shell-union representation of $\mathbb{P}'$:
$\mathbb{P}' = \bigcup_{j=0}^\infty (P^{(2j+1)} \setminus P^{(2j+2)})$. -/
theorem primeIndexSet_eq_iUnion_higherOrderPrimeSet_sdiff :
    primeIndexSet =
      ⋃ j : ℕ, (higherOrderPrimeSet (2 * j + 1) \ higherOrderPrimeSet (2 * j + 2)) := by
  rw [primeIndexSet_eq_alternatingPrimeClass_one, alternatingPrimeClass_eq_iUnion_sdiff le_rfl]
  refine Set.iUnion_congr fun j ↦ ?_
  have h1 : 1 + 2 * j = 2 * j + 1 := by omega
  rw [h1]

/-- The complement prime set $\mathbb{P}''$ coincides with the second alternating prime class
$\mathbb{P}^{(2)}$. -/
theorem primeComplementSet_eq_alternatingPrimeClass_two :
    primeComplementSet = alternatingPrimeClass 2 := by
  rw [primeComplementSet_def, primeIndexSet_eq_alternatingPrimeClass_one,
    primeSubseq_alternatingPrimeClass le_rfl]

/-- The complement prime set $\mathbb{P}''$ equals the infinite alternating set sum of higher-order
prime sets $P^{(2)} - P^{(3)} + P^{(4)} - P^{(5)} + \cdots$. -/
theorem primeComplementSet_eq_alternatingSum :
    primeComplementSet = Set.alternatingSum higherOrderPrimeSet 2 := by
  rw [primeComplementSet_eq_alternatingPrimeClass_two,
    alternatingPrimeClass_of_one_le (by omega : 1 ≤ 2)]

/-- Shell-union representation of $\mathbb{P}''$:
$\mathbb{P}'' = \bigcup_{j=0}^\infty (P^{(2j+2)} \setminus P^{(2j+3)})$. -/
theorem primeComplementSet_eq_iUnion_higherOrderPrimeSet_sdiff :
    primeComplementSet =
      ⋃ j : ℕ, (higherOrderPrimeSet (2 * j + 2) \ higherOrderPrimeSet (2 * j + 3)) := by
  rw [primeComplementSet_eq_alternatingPrimeClass_two,
    alternatingPrimeClass_eq_iUnion_sdiff (by omega : 1 ≤ 2)]
  refine Set.iUnion_congr fun j ↦ ?_
  have h1 : 2 + 2 * j = 2 * j + 2 := by omega
  rw [h1]

/-! ### Initial OEIS A333242 and A262275 values -/

private lemma primeOrder_small :
    primeOrder 2 = 1 ∧ primeOrder 3 = 2 ∧ primeOrder 5 = 3 ∧ primeOrder 7 = 1 ∧
    primeOrder 11 = 4 ∧ primeOrder 13 = 1 ∧ primeOrder 17 = 2 ∧ primeOrder 19 = 1 ∧
    primeOrder 23 = 1 ∧ primeOrder 29 = 1 ∧ primeOrder 31 = 5 := by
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
  have h13 : primeOrder 13 = 1 := by
    rw [← oneIndexedPrime_six, primeOrder_oneIndexedPrime (by omega),
      primeOrder_of_not_prime (by decide)]
  have h17 : primeOrder 17 = 2 := by
    rw [← oneIndexedPrime_seven, primeOrder_oneIndexedPrime (by omega), h7]
  have h19 : primeOrder 19 = 1 := by
    rw [← oneIndexedPrime_eight, primeOrder_oneIndexedPrime (by omega),
      primeOrder_of_not_prime (by decide)]
  have h23 : primeOrder 23 = 1 := by
    rw [← oneIndexedPrime_nine, primeOrder_oneIndexedPrime (by omega),
      primeOrder_of_not_prime (by decide)]
  have h29 : primeOrder 29 = 1 := by
    rw [← oneIndexedPrime_ten, primeOrder_oneIndexedPrime (by omega),
      primeOrder_of_not_prime (by decide)]
  have h31 : primeOrder 31 = 5 := by
    rw [← oneIndexedPrime_eleven, primeOrder_oneIndexedPrime (by omega), h11]
  exact ⟨h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31⟩

/-- The primes up to $31$ belonging to `primeIndexSet` ($\mathbb{P}'$, OEIS A333242) are
$2, 5, 7, 13, 19, 23, 29, 31$. -/
theorem primeIndexSet_initial_values :
    2 ∈ primeIndexSet ∧ 5 ∈ primeIndexSet ∧ 7 ∈ primeIndexSet ∧ 13 ∈ primeIndexSet ∧
    19 ∈ primeIndexSet ∧ 23 ∈ primeIndexSet ∧ 29 ∈ primeIndexSet ∧ 31 ∈ primeIndexSet := by
  rcases primeOrder_small with ⟨h2, _, h5, h7, _, h13, _, h19, h23, h29, h31⟩
  simp only [mem_primeIndexSet_iff_odd_primeOrder, h2, h5, h7, h13, h19, h23, h29, h31]
  decide

/-- The primes up to $31$ belonging to `primeComplementSet` ($\mathbb{P}''$, OEIS A262275) are
$3, 11, 17$. -/
theorem primeComplementSet_initial_values :
    3 ∈ primeComplementSet ∧ 11 ∈ primeComplementSet ∧ 17 ∈ primeComplementSet := by
  rcases primeOrder_small with ⟨_, h3, _, _, h11, _, h17, _, _, _, _⟩
  simp only [mem_primeComplementSet_iff_even_primeOrder, h3, h11, h17]
  decide

/-! ### Lateral cross-summation table, repaired characterizations, and zero-row witnesses -/

section LateralCrossSummation

attribute [local instance] Classical.propDecidable

/-- Entry in row $r$ and column $n$ of the lateral cross-summation table for higher-order primes:
equal to $(p_r : \mathbb{Z})$ when $p_r \in P^{(n)}$ and $0$ otherwise. -/
noncomputable def primeTableEntry (r n : ℕ) : ℤ :=
  if oneIndexedPrime r ∈ higherOrderPrimeSet n then (oneIndexedPrime r : ℤ) else 0

theorem primeTableEntry_def (r n : ℕ) :
    primeTableEntry r n =
      if oneIndexedPrime r ∈ higherOrderPrimeSet n then (oneIndexedPrime r : ℤ) else 0 := by rfl

@[simp, grind =]
theorem primeTableEntry_zero_left (n : ℕ) : primeTableEntry 0 n = 0 := by
  simp [primeTableEntry_def]

@[simp, grind =]
theorem primeTableEntry_zero_right (r : ℕ) : primeTableEntry r 0 = 0 := by
  simp [primeTableEntry_def]

/-- When $1 \le n \le \mathrm{primeOrder}(p_r)$, the table entry at $(r, n)$ equals $p_r$. -/
theorem primeTableEntry_eq_of_le_primeOrder {r n : ℕ} (hn : 1 ≤ n)
    (h : n ≤ primeOrder (oneIndexedPrime r)) :
    primeTableEntry r n = (oneIndexedPrime r : ℤ) := by
  rw [primeTableEntry_def, ite_eq_left ((mem_higherOrderPrimeSet_iff_le_primeOrder hn).mpr h)]

/-- When $\mathrm{primeOrder}(p_r) < n$, the table entry at $(r, n)$ vanishes. -/
theorem primeTableEntry_eq_zero_of_primeOrder_lt {r n : ℕ}
    (h : primeOrder (oneIndexedPrime r) < n) :
    primeTableEntry r n = 0 := by
  have hn : 1 ≤ n := by omega
  rw [primeTableEntry_def,
    ite_eq_right (fun hm ↦ not_le_of_gt h ((mem_higherOrderPrimeSet_iff_le_primeOrder hn).mp hm))]

private lemma sum_range_neg_one_pow (d : ℕ) :
    (∑ n ∈ Finset.range d, (-1 : ℤ) ^ n) = if Odd d then 1 else 0 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hnot_odd : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
      have hodd_succ : Odd (m + m + 1) := ⟨m, by omega⟩
      have hpow : (-1 : ℤ) ^ (m + m) = 1 := Even.neg_one_pow ⟨m, rfl⟩
      rw [ite_eq_right hnot_odd, ite_eq_left hodd_succ, hpow, zero_add]
    · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have hnot_odd_succ : ¬ Odd (2 * m + 1 + 1) :=
        Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
      have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow hodd
      rw [ite_eq_left hodd, ite_eq_right hnot_odd_succ, hpow, add_neg_cancel]

private lemma hasSum_primeTableRow_aux (r : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℤ) ^ n * primeTableEntry r (n + 1))
      (∑ n ∈ Finset.range (primeOrder (oneIndexedPrime r)),
        (-1 : ℤ) ^ n * primeTableEntry r (n + 1)) := by
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [primeTableEntry_eq_zero_of_primeOrder_lt (by omega), mul_zero]

private lemma hasSum_primeTableRowFromTwo_aux (r : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2))
      (∑ n ∈ Finset.range (primeOrder (oneIndexedPrime r)),
        (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2)) := by
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [primeTableEntry_eq_zero_of_primeOrder_lt (by omega), mul_zero]

/-- For every row $r$, the alternating row series $\sum_{n=0}^\infty (-1)^n \mathrm{entry}(r, n+1)$
is unconditionally summable in $\mathbb{Z}$. -/
theorem summable_primeTableRow (r : ℕ) :
    Summable (fun n : ℕ ↦ (-1 : ℤ) ^ n * primeTableEntry r (n + 1)) :=
  (hasSum_primeTableRow_aux r).summable

/-- For every row $r$, the shifted alternating row series
$\sum_{n=0}^\infty (-1)^{n+2} \mathrm{entry}(r, n+2)$ starting at $P^{(2)}$ is unconditionally
summable in $\mathbb{Z}$. -/
theorem summable_primeTableRowFromTwo (r : ℕ) :
    Summable (fun n : ℕ ↦ (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2)) :=
  (hasSum_primeTableRowFromTwo_aux r).summable

/-- Lateral alternating sum across row $r$ starting at column $n = 1$:
$\sum_{n=1}^\infty (-1)^{n-1} \mathrm{primeTableEntry}(r, n)$. -/
noncomputable def primeRowAlternatingSum (r : ℕ) : ℤ :=
  ∑' n : ℕ, (-1 : ℤ) ^ n * primeTableEntry r (n + 1)

theorem primeRowAlternatingSum_def (r : ℕ) :
    primeRowAlternatingSum r = ∑' n : ℕ, (-1 : ℤ) ^ n * primeTableEntry r (n + 1) := by rfl

/-- Lateral alternating sum across row $r$ starting at column $n = 2$:
$\sum_{n=2}^\infty (-1)^n \mathrm{primeTableEntry}(r, n)$. -/
noncomputable def primeRowAlternatingSumFromTwo (r : ℕ) : ℤ :=
  ∑' n : ℕ, (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2)

theorem primeRowAlternatingSumFromTwo_def (r : ℕ) :
    primeRowAlternatingSumFromTwo r =
      ∑' n : ℕ, (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2) := by rfl

@[simp, grind =]
theorem primeRowAlternatingSum_zero : primeRowAlternatingSum 0 = 0 := by
  simp [primeRowAlternatingSum_def]

@[simp, grind =]
theorem primeRowAlternatingSumFromTwo_zero : primeRowAlternatingSumFromTwo 0 = 0 := by
  simp [primeRowAlternatingSumFromTwo_def]

/-- Closed form for the lateral row sum starting at $P^{(1)}$: for every $r \ge 1$, row $r$ sums to
$p_r$ when $p_r \in \mathbb{P}'$, and to $0$ when $p_r \notin \mathbb{P}'$. -/
theorem primeRowAlternatingSum_eq_ite {r : ℕ} (hr : 1 ≤ r) :
    primeRowAlternatingSum r =
      if oneIndexedPrime r ∈ primeIndexSet then (oneIndexedPrime r : ℤ) else 0 := by
  rw [primeRowAlternatingSum_def, (hasSum_primeTableRow_aux r).tsum_eq,
    primeOrder_oneIndexedPrime hr]
  have hcongr :
      (∑ n ∈ Finset.range (primeOrder r + 1), (-1 : ℤ) ^ n * primeTableEntry r (n + 1)) =
        (∑ n ∈ Finset.range (primeOrder r + 1), (-1 : ℤ) ^ n) * (oneIndexedPrime r : ℤ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [primeTableEntry_eq_of_le_primeOrder (by omega)
      (by rw [primeOrder_oneIndexedPrime hr]; omega)]
  rw [hcongr, sum_range_neg_one_pow, ← primeOrder_oneIndexedPrime hr]
  by_cases hmem : oneIndexedPrime r ∈ primeIndexSet
  · rw [ite_eq_left (mem_primeIndexSet_iff_odd_primeOrder.mp hmem), ite_eq_left hmem, one_mul]
  · rw [ite_eq_right (mt mem_primeIndexSet_iff_odd_primeOrder.mpr hmem), ite_eq_right hmem,
      zero_mul]

/-- Closed form for the lateral row sum starting at $P^{(2)}$: for every $r \ge 1$, row $r$ sums to
$p_r$ when $p_r \in \mathbb{P}''$, and to $0$ when $p_r \notin \mathbb{P}''$. -/
theorem primeRowAlternatingSumFromTwo_eq_ite {r : ℕ} (hr : 1 ≤ r) :
    primeRowAlternatingSumFromTwo r =
      if oneIndexedPrime r ∈ primeComplementSet then (oneIndexedPrime r : ℤ) else 0 := by
  have hsum :
      HasSum (fun n : ℕ ↦ (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2))
        (∑ n ∈ Finset.range (primeOrder r), (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [primeTableEntry_eq_zero_of_primeOrder_lt (by rw [primeOrder_oneIndexedPrime hr]; omega),
      mul_zero]
  rw [primeRowAlternatingSumFromTwo_def, hsum.tsum_eq]
  have hcongr :
      (∑ n ∈ Finset.range (primeOrder r), (-1 : ℤ) ^ (n + 2) * primeTableEntry r (n + 2)) =
        (∑ n ∈ Finset.range (primeOrder r), (-1 : ℤ) ^ n) * (oneIndexedPrime r : ℤ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hpow : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by
      rw [pow_add]
      simp
    rw [hpow, primeTableEntry_eq_of_le_primeOrder (by omega)
      (by rw [primeOrder_oneIndexedPrime hr]; omega)]
  have hiff : Odd (primeOrder r) ↔ oneIndexedPrime r ∈ primeComplementSet := by
    rw [primeComplementSet_def, oneIndexedPrime_mem_primeSubseq_iff hr,
      mem_primeIndexSet_iff_odd_primeOrder]
  rw [hcongr, sum_range_neg_one_pow]
  by_cases hmem : oneIndexedPrime r ∈ primeComplementSet
  · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem, one_mul]
  · rw [ite_eq_right (mt hiff.mp hmem), ite_eq_right hmem, zero_mul]

/-- Explicit values of the first five lateral row sums (`2, 0, 5, 7, 0`). -/
theorem primeRowAlternatingSum_initial_rows :
    primeRowAlternatingSum 1 = 2 ∧
    primeRowAlternatingSum 2 = 0 ∧
    primeRowAlternatingSum 3 = 5 ∧
    primeRowAlternatingSum 4 = 7 ∧
    primeRowAlternatingSum 5 = 0 := by
  rcases primeIndexSet_initial_values with ⟨h2, h5, h7, _⟩
  rcases primeComplementSet_initial_values with ⟨h3, h11, _⟩
  have h3_not : 3 ∉ primeIndexSet :=
    Set.disjoint_right.mp disjoint_primeIndexSet_primeComplementSet h3
  have h11_not : 11 ∉ primeIndexSet :=
    Set.disjoint_right.mp disjoint_primeIndexSet_primeComplementSet h11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [primeRowAlternatingSum_eq_ite le_rfl, oneIndexedPrime_one, ite_eq_left h2]
    rfl
  · rw [primeRowAlternatingSum_eq_ite (by omega), oneIndexedPrime_two, ite_eq_right h3_not]
  · rw [primeRowAlternatingSum_eq_ite (by omega), oneIndexedPrime_three, ite_eq_left h5]
    rfl
  · rw [primeRowAlternatingSum_eq_ite (by omega), oneIndexedPrime_four, ite_eq_left h7]
    rfl
  · rw [primeRowAlternatingSum_eq_ite (by omega), oneIndexedPrime_five, ite_eq_right h11_not]

/-- Repaired lateral cross-summation identity for $\mathbb{P}'$: `primeIndexSet` consists of the
positive natural numbers realized as `primeRowAlternatingSum r` for $r \in \mathrm{posNatSet}$. -/
theorem primeIndexSet_eq_pos_primeRowAlternatingSum :
    primeIndexSet = {p : ℕ | 0 < p ∧ ∃ r ∈ posNatSet, primeRowAlternatingSum r = (p : ℤ)} := by
  ext p
  simp only [Set.mem_ofPred_eq, mem_posNatSet]
  constructor
  · intro hp
    have hprime : p.Prime := mem_primeSet.mp (primeIndexSet_subset_primeSet hp)
    refine ⟨hprime.pos, Nat.primeCounting p, one_le_primeCounting_of_prime hprime, ?_⟩
    rw [primeRowAlternatingSum_eq_ite (one_le_primeCounting_of_prime hprime),
      oneIndexedPrime_primeCounting hprime, ite_eq_left hp]
  · rintro ⟨hp_pos, r, hr, hsum⟩
    rw [primeRowAlternatingSum_eq_ite hr] at hsum
    split_ifs at hsum with hmem
    · have heq : oneIndexedPrime r = p := Int.ofNat.inj hsum
      exact heq ▸ hmem
    · omega

/-- Repaired lateral cross-summation identity for $\mathbb{P}''$: `primeComplementSet` consists of
the positive natural numbers realized as `primeRowAlternatingSumFromTwo r` for
$r \in \mathrm{posNatSet}$. -/
theorem primeComplementSet_eq_pos_primeRowAlternatingSumFromTwo :
    primeComplementSet =
      {p : ℕ | 0 < p ∧ ∃ r ∈ posNatSet, primeRowAlternatingSumFromTwo r = (p : ℤ)} := by
  ext p
  simp only [Set.mem_ofPred_eq, mem_posNatSet]
  constructor
  · intro hp
    have hprime : p.Prime := mem_primeSet.mp (primeComplementSet_subset_primeSet hp)
    refine ⟨hprime.pos, Nat.primeCounting p, one_le_primeCounting_of_prime hprime, ?_⟩
    rw [primeRowAlternatingSumFromTwo_eq_ite (one_le_primeCounting_of_prime hprime),
      oneIndexedPrime_primeCounting hprime, ite_eq_left hp]
  · rintro ⟨hp_pos, r, hr, hsum⟩
    rw [primeRowAlternatingSumFromTwo_eq_ite hr] at hsum
    split_ifs at hsum with hmem
    · have heq : oneIndexedPrime r = p := Int.ofNat.inj hsum
      exact heq ▸ hmem
    · omega

/-- Zero-row witness for the lateral cross-summation starting at $P^{(1)}$: row $r = 2$ ($p_2 = 3$)
produces the sum $0 \in \mathrm{primeRowAlternatingSum} '' \mathrm{posNatSet}$, while
$0 \notin \mathbb{P}'$. -/
theorem zero_mem_image_primeRowAlternatingSum :
    (0 : ℤ) ∈ primeRowAlternatingSum '' posNatSet ∧ (0 : ℕ) ∉ primeIndexSet := by
  refine ⟨⟨2, by simp, primeRowAlternatingSum_initial_rows.2.1⟩, ?_⟩
  intro h0
  exact zero_notMem_primeSet (primeIndexSet_subset_primeSet h0)

/-- Zero-row witness for the lateral cross-summation starting at $P^{(2)}$: row $r = 1$ ($p_1 = 2$)
produces the sum $0 \in \mathrm{primeRowAlternatingSumFromTwo} '' \mathrm{posNatSet}$, while
$0 \notin \mathbb{P}''$. -/
theorem zero_mem_image_primeRowAlternatingSumFromTwo :
    (0 : ℤ) ∈ primeRowAlternatingSumFromTwo '' posNatSet ∧ (0 : ℕ) ∉ primeComplementSet := by
  have h1_not : 2 ∉ primeComplementSet :=
    Set.disjoint_left.mp disjoint_primeIndexSet_primeComplementSet primeIndexSet_initial_values.1
  have hrow1 : primeRowAlternatingSumFromTwo 1 = 0 := by
    rw [primeRowAlternatingSumFromTwo_eq_ite le_rfl, oneIndexedPrime_one, ite_eq_right h1_not]
  refine ⟨⟨1, by simp, hrow1⟩, ?_⟩
  intro h0
  exact zero_notMem_primeSet (primeComplementSet_subset_primeSet h0)

/-- Under the sequence-index reading $p_r^{(n)} = \mathrm{oneIndexedPrime}^{[n]}(r)$, the
alternating series $\sum_{n=0}^\infty (-1)^n p_r^{(n+1)}$ is not summable in $\mathbb{Z}$ for any
$r \ge 1$. -/
theorem not_summable_alternating_iterate_oneIndexedPrime {r : ℕ} (hr : 1 ≤ r) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℤ) ^ n * (oneIndexedPrime^[n + 1] r : ℤ)) := by
  intro hs
  have hfin := Summable.hasFiniteSupport_of_discreteTopology _ hs
  refine Set.infinite_univ (hfin.subset fun n _ ↦ ?_)
  rw [Function.mem_support]
  refine mul_ne_zero (pow_ne_zero n (by decide)) ?_
  have hle : r + (n + 1) ≤ oneIndexedPrime^[n + 1] r := le_iterate_oneIndexedPrime hr
  omega

/-- Row $1$ of the lateral cross-summation table sums to $p_1 = 2$. -/
theorem primeRowAlternatingSum_one : primeRowAlternatingSum 1 = 2 :=
  primeRowAlternatingSum_initial_rows.1

/-- Row $2$ of the lateral cross-summation table ($p_2 = 3 \in \mathbb{P}''$) sums to $0$. -/
theorem primeRowAlternatingSum_two : primeRowAlternatingSum 2 = 0 :=
  primeRowAlternatingSum_initial_rows.2.1

/-- Row $3$ of the lateral cross-summation table sums to $p_3 = 5$. -/
theorem primeRowAlternatingSum_three : primeRowAlternatingSum 3 = 5 :=
  primeRowAlternatingSum_initial_rows.2.2.1

/-- Row $4$ of the lateral cross-summation table sums to $p_4 = 7$. -/
theorem primeRowAlternatingSum_four : primeRowAlternatingSum 4 = 7 :=
  primeRowAlternatingSum_initial_rows.2.2.2.1

/-- Row $5$ of the lateral cross-summation table ($p_5 = 11 \in \mathbb{P}''$) sums to $0$. -/
theorem primeRowAlternatingSum_five : primeRowAlternatingSum 5 = 0 :=
  primeRowAlternatingSum_initial_rows.2.2.2.2

end LateralCrossSummation

end Nat

end Papers.arxiv_2108_04662
