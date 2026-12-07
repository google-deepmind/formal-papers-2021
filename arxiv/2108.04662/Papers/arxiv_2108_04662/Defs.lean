module
/- Source paper attribution (adapted work):
   Author: Michael P. May, "Properties of Higher-Order Prime Number Sequences",
   Missouri J. Math. Sci. 32(2) (2020), DOI: 10.35834/2020/3202158, arXiv:2108.04662 (v2),
   https://arxiv.org/abs/2108.04662v2. Copyright (c) 2020-2021 Michael P. May.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). This Lean 4 file is an AI-generated formalization
   adapted and modified from the source paper; no endorsement by the author is implied. -/

public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeCounting

/-!
# Higher-Order Prime Number Sequences and Self-Indexing Partition

This module formalizes the foundational objects and uniqueness theorem for higher-order prime
number sequences and the self-indexing partition of the prime numbers from Section 1 (together
with the concrete higher-order sequence definitions of Equations (2.3)–(2.7)) of Michael P. May,
*Properties of Higher-Order Prime Number Sequences*, Missouri J. Math. Sci. 32(2) (2020),
`arXiv:2108.04662v2`.

Starting from the $1$-indexed enumeration $n \mapsto p_n$ of the prime numbers (`oneIndexedPrime`,
guarded by $p_0 = 0$), every index set $I \subseteq \mathbb{N}$ determines a prime-indexed subset
$\mathbb{P}_I = \{p_n \mid n \in I,\, 1 \le n\}$ (`primeSubseq`). Iterating this operation from
$P^{(1)} = \mathbb{P}$ produces the descending tower of $k$-th order prime sets $P^{(k)}$
(`higherOrderPrimeSet`) with empty intersection, stratified by the finite primeness depth
`primeOrder` on $\mathbb{N}$. We then establish the existence and uniqueness of a subset
$I \subseteq \mathbb{P}$ partitioning $\mathbb{P}$ into $I$ (`primeIndexSet`, $\mathbb{P}'$) and
its prime-indexed image $\mathbb{P}_I$ (`primeComplementSet`, $\mathbb{P}''$), and characterize
membership in $\mathbb{P}'$ and $\mathbb{P}''$ by the parity of `primeOrder`.

## Main declarations

* `Nat.posNatSet`, `Nat.primeSet`, `Nat.compositeSet`: the sets of positive integers, prime
  numbers $\mathbb{P}$, and composite numbers $\mathbb{C}$.
* `Nat.oneIndexedPrime`: the $1$-indexed prime sequence $p_n$ ($0 \mapsto 0$,
  $k + 1 \mapsto \mathrm{nth}\,\mathrm{Prime}\,k$), inverted on primes by `Nat.primeCounting` via
  `Nat.primeCounting_oneIndexedPrime`, `Nat.oneIndexedPrime_primeCounting`,
  `Nat.one_le_primeCounting_of_prime`, and `Nat.primeCounting_lt_self_of_prime`.
* `Nat.IsPrimeIndexSetOf`, `Nat.primeSubseq`: the index-set relation for prime subsets and the
  prime-indexed subset operator $I \mapsto \mathbb{P}_I$.
* `Nat.higherOrderPrimeSet`, `Nat.primeOrder`: the $k$-th order prime sets $P^{(k)}$ and the
  well-founded primeness depth counting how many sets $P^{(k)}$ contain $n$.
* `Nat.existsUnique_primeIndexPartition`: unique existence of $I \subseteq \mathbb{P}$ satisfying
  $\mathbb{P} = I \cup \mathbb{P}_I$ and $I \cap \mathbb{P}_I = \emptyset$.
* `Nat.primeIndexSet`, `Nat.primeComplementSet`: the canonical partition sets $\mathbb{P}' = I$
  and $\mathbb{P}'' = \mathbb{P}_I$, characterized by odd and positive even `primeOrder`.
* `Nat.least_remaining_prime_step_two_lt`, `Nat.least_remaining_prime_mem_primeIndexSet`:
  explicit $n = 2$ trace and repaired minimal-remaining-prime step for the greedy characterization
  of $\mathbb{P}'$.

## Source correspondence

* Section 1, prime-indexed subsets $A_I$ and $\mathbb{P}_I$ (lines 76–80):
  `Nat.IsPrimeIndexSetOf`, `Nat.primeSubseq`.
* Section 1, recursive definition of $P^{(k)}$ (lines 82–88) and Section 2,
  Eqs. (2.3)–(2.7) (lines 156–177): `Nat.higherOrderPrimeSet`, `Nat.primeOrder`,
  `Nat.iterate_two_oneIndexedPrime_initial`, `Nat.iterate_three_oneIndexedPrime_initial`,
  `Nat.iterate_four_oneIndexedPrime_initial`, `Nat.iterate_five_oneIndexedPrime_initial`.
* Section 1, Theorem 1.1 (lines 108–136): `Nat.existsUnique_primeIndexPartition`,
  `Nat.primeIndexSet`, `Nat.primeComplementSet`.

## Formalization notes

* In the proof of Theorem 1.1 (`Higher_Order_Prime_Number_Sequences.tex`, `arXiv:2108.04662v2`,
  line 135), when $q_1 < \dots < q_n$ denote the $n$ smallest elements of $I$ and $q$ is the least
  prime outside $\{q_1, \dots, q_n, p_{q_1}, \dots, p_{q_n}\}$, the proof writes that one assumed
  $q > p_{q_n}$. Already for $n = 2$ we have $q_1 = 2$, $q_2 = 5$, $p_{q_1} = 3$, $p_{q_2} = 11$,
  and least remaining prime $q = 7 < 11 = p_{q_2}$ (`Nat.least_remaining_prime_step_two_lt`).
  The theorem itself and the step $q \in I$ hold unconditionally without $q > p_{q_n}$: if instead
  $q = p_r$ with $r \in I$, then $r < p_r = q$, $r \notin S$ (since $q \notin \mathbb{P}_S$), and
  $r \notin \mathbb{P}_S \subseteq \mathbb{P}_I$ (since $I \cap \mathbb{P}_I = \emptyset$),
  contradicting minimality of $q$ (`Nat.least_remaining_prime_mem_primeIndexSet`).
-/

public section

namespace Papers.arxiv_2108_04662

namespace Nat

/-! ### Positive integers, primes, and composites -/

/-- The set $\{n \in \mathbb{N} \mid 1 \le n\}$ of positive natural numbers, serving as the index
domain of the $1$-based prime sequence $p_1, p_2, \dots$. -/
def posNatSet : Set ℕ := {n : ℕ | 1 ≤ n}

theorem posNatSet_def : posNatSet = {n : ℕ | 1 ≤ n} := by rfl

@[simp, grind =]
theorem mem_posNatSet {n : ℕ} : n ∈ posNatSet ↔ 1 ≤ n := by rfl

/-- The set of positive natural numbers is infinite. -/
theorem posNatSet_infinite : posNatSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun k ↦ ?_
  simp

/-- The set $\mathbb{P} = \{p \in \mathbb{N} \mid p \text{ is prime}\}$ of all prime numbers. -/
def primeSet : Set ℕ := {p : ℕ | p.Prime}

theorem primeSet_def : primeSet = {p : ℕ | p.Prime} := by rfl

@[simp, grind =]
theorem mem_primeSet {p : ℕ} : p ∈ primeSet ↔ p.Prime := by rfl

/-- Every prime number belongs to `posNatSet`. -/
theorem primeSet_subset_posNatSet : primeSet ⊆ posNatSet :=
  fun _ hp ↦ hp.one_le

/-- The set of prime numbers is infinite. -/
theorem primeSet_infinite : primeSet.Infinite :=
  Nat.infinite_setOfPred_prime

/-- Zero is not an element of `primeSet`. -/
theorem zero_notMem_primeSet : 0 ∉ primeSet :=
  Nat.not_prime_zero

/-- One is not an element of `primeSet`. -/
theorem one_notMem_primeSet : 1 ∉ primeSet :=
  Nat.not_prime_one

/-- The set $\mathbb{C} = \{n \in \mathbb{N} \mid 2 \le n \land \neg\,\mathrm{Prime}(n)\}$ of
composite natural numbers. -/
def compositeSet : Set ℕ := {n : ℕ | 2 ≤ n ∧ ¬ n.Prime}

theorem compositeSet_def : compositeSet = {n : ℕ | 2 ≤ n ∧ ¬ n.Prime} := by rfl

@[simp, grind =]
theorem mem_compositeSet {n : ℕ} : n ∈ compositeSet ↔ 2 ≤ n ∧ ¬ n.Prime := by rfl

/-- Every composite number belongs to `posNatSet`. -/
theorem compositeSet_subset_posNatSet : compositeSet ⊆ posNatSet :=
  fun _ hc ↦ by grind

/-- The sets of prime numbers and composite numbers are disjoint. -/
theorem disjoint_primeSet_compositeSet : Disjoint primeSet compositeSet :=
  Set.disjoint_left.mpr fun _ hp hc ↦ hc.2 hp

/-- Removing the primes from the positive integers yields `1` together with the composites. -/
theorem posNatSet_sdiff_primeSet : posNatSet \ primeSet = insert 1 compositeSet := by
  ext n
  simp only [Set.mem_sdiff, mem_posNatSet, mem_primeSet, Set.mem_insert_iff, mem_compositeSet]
  constructor
  · rintro ⟨hn, hnp⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact Or.inl rfl
    · exact Or.inr ⟨hn2, hnp⟩
  · rintro (rfl | ⟨hn2, hnp⟩)
    · exact ⟨le_rfl, Nat.not_prime_one⟩
    · exact ⟨by omega, hnp⟩

/-! ### The $1$-indexed prime sequence $p_n$ -/

/-- The $1$-indexed prime sequence $p_n$, guarded at $0$ by `oneIndexedPrime 0 = 0` and mapping
$k + 1$ to `Nat.nth Nat.Prime k` (so `oneIndexedPrime 1 = 2`, `oneIndexedPrime 2 = 3`, and so
on). -/
noncomputable def oneIndexedPrime : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.nth Nat.Prime k

theorem oneIndexedPrime_def (n : ℕ) :
    oneIndexedPrime n = match n with
      | 0 => 0
      | k + 1 => Nat.nth Nat.Prime k := by
  cases n <;> rfl

@[simp, grind =]
theorem oneIndexedPrime_zero : oneIndexedPrime 0 = 0 := by rfl

@[simp, grind =]
theorem oneIndexedPrime_succ (k : ℕ) : oneIndexedPrime (k + 1) = Nat.nth Nat.Prime k := by rfl

/-- The $1$-indexed prime sequence `oneIndexedPrime` is strictly increasing on all of `ℕ`. -/
theorem oneIndexedPrime_strictMono : StrictMono oneIndexedPrime := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ k => exact (Nat.prime_nth_prime k).pos
  | succ i =>
    cases b with
    | zero => omega
    | succ j =>
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ_iff.mp hab)

/-- The $1$-indexed prime sequence `oneIndexedPrime` is monotone. -/
theorem oneIndexedPrime_mono : Monotone oneIndexedPrime :=
  oneIndexedPrime_strictMono.monotone

/-- The $1$-indexed prime sequence `oneIndexedPrime` is injective. -/
theorem oneIndexedPrime_injective : Function.Injective oneIndexedPrime :=
  oneIndexedPrime_strictMono.injective

/-- Every positive index is strictly smaller than its corresponding prime: $n < p_n$ for
$n \ge 1$. -/
theorem lt_oneIndexedPrime {n : ℕ} (hn : 1 ≤ n) : n < oneIndexedPrime n := by
  cases n with
  | zero => omega
  | succ k =>
    have hle : k + 2 ≤ Nat.nth Nat.Prime k := Nat.add_two_le_nth_prime k
    rw [oneIndexedPrime_succ]
    omega

@[simp, grind =]
theorem prime_oneIndexedPrime_iff {n : ℕ} : (oneIndexedPrime n).Prime ↔ 1 ≤ n := by
  cases n with
  | zero => simp [Nat.not_prime_zero]
  | succ k => simp [Nat.prime_nth_prime]

/-- For every positive index $n \ge 1$, `oneIndexedPrime n` is prime. -/
theorem prime_oneIndexedPrime {n : ℕ} (hn : 1 ≤ n) : (oneIndexedPrime n).Prime :=
  prime_oneIndexedPrime_iff.mpr hn

/-- At every prime $p$, the prime counting function satisfies $1 \le \pi(p)$. -/
theorem one_le_primeCounting_of_prime {p : ℕ} (hp : p.Prime) : 1 ≤ Nat.primeCounting p := by
  have hne : Nat.primeCounting p ≠ 0 := by
    rw [ne_eq, Nat.primeCounting_eq_zero_iff]
    exact not_le_of_gt hp.one_lt
  omega

@[simp, grind =]
theorem primeCounting_oneIndexedPrime (n : ℕ) : Nat.primeCounting (oneIndexedPrime n) = n := by
  cases n with
  | zero => simp
  | succ k => simp [Nat.primeCounting_nth_prime]

/-- Applying `oneIndexedPrime` to $\pi(p)$ recovers any prime $p$. -/
theorem oneIndexedPrime_primeCounting {p : ℕ} (hp : p.Prime) :
    oneIndexedPrime (Nat.primeCounting p) = p := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  split_ifs
  rw [oneIndexedPrime_succ, Nat.nth_count hp]

/-- Every prime $p$ strictly exceeds its $1$-based prime index $\pi(p)$. -/
theorem primeCounting_lt_self_of_prime {p : ℕ} (hp : p.Prime) : Nat.primeCounting p < p := by
  simpa [oneIndexedPrime_primeCounting hp] using
    lt_oneIndexedPrime (one_le_primeCounting_of_prime hp)

/-- The set of all primes is the image of `posNatSet` under `oneIndexedPrime`. -/
theorem primeSet_eq_image_oneIndexedPrime : primeSet = oneIndexedPrime '' posNatSet := by
  ext p
  simp only [mem_primeSet, Set.mem_image, mem_posNatSet]
  refine ⟨fun hp ↦ ⟨Nat.primeCounting p, one_le_primeCounting_of_prime hp,
    oneIndexedPrime_primeCounting hp⟩, ?_⟩
  rintro ⟨n, hn, rfl⟩
  exact prime_oneIndexedPrime hn

private lemma oneIndexedPrime_eq_of_count {n p : ℕ} (hp : p.Prime)
    (hc : Nat.count Nat.Prime p + 1 = n) : oneIndexedPrime n = p := by
  rw [← hc, oneIndexedPrime_succ, Nat.nth_count hp]

/-- The first prime is $p_1 = 2$. -/
theorem oneIndexedPrime_one : oneIndexedPrime 1 = 2 := by simp

/-- The second prime is $p_2 = 3$. -/
theorem oneIndexedPrime_two : oneIndexedPrime 2 = 3 := by simp

/-- The third prime is $p_3 = 5$. -/
theorem oneIndexedPrime_three : oneIndexedPrime 3 = 5 := by simp

/-- The fourth prime is $p_4 = 7$. -/
theorem oneIndexedPrime_four : oneIndexedPrime 4 = 7 := by simp

/-- The fifth prime is $p_5 = 11$. -/
theorem oneIndexedPrime_five : oneIndexedPrime 5 = 11 := by simp

/-- The sixth prime is $p_6 = 13$. -/
theorem oneIndexedPrime_six : oneIndexedPrime 6 = 13 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The seventh prime is $p_7 = 17$. -/
theorem oneIndexedPrime_seven : oneIndexedPrime 7 = 17 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The eighth prime is $p_8 = 19$. -/
theorem oneIndexedPrime_eight : oneIndexedPrime 8 = 19 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The ninth prime is $p_9 = 23$. -/
theorem oneIndexedPrime_nine : oneIndexedPrime 9 = 23 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The tenth prime is $p_{10} = 29$. -/
theorem oneIndexedPrime_ten : oneIndexedPrime 10 = 29 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The eleventh prime is $p_{11} = 31$. -/
theorem oneIndexedPrime_eleven : oneIndexedPrime 11 = 31 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The seventeenth prime is $p_{17} = 59$. -/
theorem oneIndexedPrime_seventeen : oneIndexedPrime 17 = 59 :=
  oneIndexedPrime_eq_of_count (by decide) (by decide)

/-- The thirty-first prime is $p_{31} = 127$. -/
theorem oneIndexedPrime_thirtyOne : oneIndexedPrime 31 = 127 := by
  refine oneIndexedPrime_eq_of_count (by decide) ?_
  have h1 : Nat.count Nat.Prime 50 = 15 := by decide
  have h2 : Nat.count (fun k ↦ Nat.Prime (50 + k)) 50 = 10 := by decide
  have h3 : Nat.count (fun k ↦ Nat.Prime (100 + k)) 27 = 5 := by decide
  have hsplit : (127 : ℕ) = 50 + 50 + 27 := rfl
  rw [hsplit, Nat.count_add, Nat.count_add, h1, h2, h3]

/-! ### Prime-indexed subsets $A_I$ and $\mathbb{P}_I$ -/

/-- For $I, A \subseteq \mathbb{N}$, `IsPrimeIndexSetOf I A` holds when $A \subseteq \mathbb{P}$
and every $n \in I$ is a positive index with $p_n \in A$. -/
def IsPrimeIndexSetOf (I A : Set ℕ) : Prop :=
  A ⊆ primeSet ∧ ∀ n ∈ I, 1 ≤ n ∧ oneIndexedPrime n ∈ A

theorem isPrimeIndexSetOf_def (I A : Set ℕ) :
    IsPrimeIndexSetOf I A = (A ⊆ primeSet ∧ ∀ n ∈ I, 1 ≤ n ∧ oneIndexedPrime n ∈ A) := by rfl

@[simp, grind =]
theorem isPrimeIndexSetOf_iff {I A : Set ℕ} :
    IsPrimeIndexSetOf I A ↔ A ⊆ primeSet ∧ ∀ n ∈ I, 1 ≤ n ∧ oneIndexedPrime n ∈ A := by rfl

/-- Every index set of a prime subset is contained in `posNatSet`. -/
theorem IsPrimeIndexSetOf.subset_posNatSet {I A : Set ℕ} (h : IsPrimeIndexSetOf I A) :
    I ⊆ posNatSet :=
  fun n hn ↦ (h.2 n hn).1

/-- The prime-indexed subset $\mathbb{P}_I = \{p_n \mid n \in I,\, 1 \le n\}$ associated with an
index set $I \subseteq \mathbb{N}$ (guarded by $1 \le n$ so that $0 \in I$ never contributes
$p_0 = 0$). -/
def primeSubseq (I : Set ℕ) : Set ℕ :=
  {p : ℕ | ∃ n ∈ I, 1 ≤ n ∧ oneIndexedPrime n = p}

theorem primeSubseq_def (I : Set ℕ) :
    primeSubseq I = {p : ℕ | ∃ n ∈ I, 1 ≤ n ∧ oneIndexedPrime n = p} := by rfl

@[simp, grind =]
theorem mem_primeSubseq {I : Set ℕ} {p : ℕ} :
    p ∈ primeSubseq I ↔ ∃ n ∈ I, 1 ≤ n ∧ oneIndexedPrime n = p := by rfl

/-- For every $I \subseteq \mathbb{N}$, all elements of $\mathbb{P}_I$ are prime. -/
theorem primeSubseq_subset_primeSet (I : Set ℕ) : primeSubseq I ⊆ primeSet := by
  rintro p ⟨n, -, hn, rfl⟩
  exact prime_oneIndexedPrime hn

/-- For every $I \subseteq \mathbb{N}$, $\mathbb{P}_I \subseteq \mathrm{posNatSet}$. -/
theorem primeSubseq_subset_posNatSet (I : Set ℕ) : primeSubseq I ⊆ posNatSet :=
  (primeSubseq_subset_primeSet I).trans primeSet_subset_posNatSet

/-- If $I$ is an index set of $A \subseteq \mathbb{P}$, then $\mathbb{P}_I \subseteq A$. -/
theorem primeSubseq_subset_of_isPrimeIndexSetOf {I A : Set ℕ} (h : IsPrimeIndexSetOf I A) :
    primeSubseq I ⊆ A := by
  rintro p ⟨n, hnI, -, rfl⟩
  exact (h.2 n hnI).2

/-- A natural number $p$ belongs to $\mathbb{P}_I$ if and only if $p$ is prime and its prime index
$\pi(p)$ belongs to $I$. -/
theorem mem_primeSubseq_iff_primeCounting {I : Set ℕ} {p : ℕ} :
    p ∈ primeSubseq I ↔ p.Prime ∧ Nat.primeCounting p ∈ I := by
  constructor
  · rintro ⟨n, hnI, hn1, rfl⟩
    exact ⟨prime_oneIndexedPrime hn1, by simpa using hnI⟩
  · rintro ⟨hp, hpc⟩
    exact ⟨Nat.primeCounting p, hpc, one_le_primeCounting_of_prime hp,
      oneIndexedPrime_primeCounting hp⟩

/-- For any positive index $n \ge 1$, the $n$-th prime $p_n$ lies in $\mathbb{P}_I$ if and only if
$n \in I$. -/
theorem oneIndexedPrime_mem_primeSubseq_iff {I : Set ℕ} {n : ℕ} (hn : 1 ≤ n) :
    oneIndexedPrime n ∈ primeSubseq I ↔ n ∈ I := by
  rw [mem_primeSubseq_iff_primeCounting, prime_oneIndexedPrime_iff, primeCounting_oneIndexedPrime]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩

/-- When $I \subseteq \mathrm{posNatSet}$, membership in $\mathbb{P}_I$ drops the guard
$1 \le n$. -/
theorem mem_primeSubseq_of_subset_posNatSet {I : Set ℕ} (hI : I ⊆ posNatSet) {p : ℕ} :
    p ∈ primeSubseq I ↔ ∃ n ∈ I, oneIndexedPrime n = p := by
  rw [mem_primeSubseq]
  exact ⟨fun ⟨n, hn, _, hp⟩ ↦ ⟨n, hn, hp⟩, fun ⟨n, hn, hp⟩ ↦ ⟨n, hn, hI hn, hp⟩⟩

/-- When $I \subseteq \mathbb{P}$, membership in $\mathbb{P}_I$ is simply $p = p_n$ for some
$n \in I$. -/
theorem mem_primeSubseq_of_subset_primeSet {I : Set ℕ} (hI : I ⊆ primeSet) {p : ℕ} :
    p ∈ primeSubseq I ↔ ∃ n ∈ I, oneIndexedPrime n = p :=
  mem_primeSubseq_of_subset_posNatSet (hI.trans primeSet_subset_posNatSet)

/-- When $I \subseteq \mathrm{posNatSet}$, $\mathbb{P}_I$ equals the image
`oneIndexedPrime '' I`. -/
theorem primeSubseq_eq_image_of_subset_posNatSet {I : Set ℕ} (hI : I ⊆ posNatSet) :
    primeSubseq I = oneIndexedPrime '' I := by
  ext p
  exact mem_primeSubseq_of_subset_posNatSet hI

/-- When $I \subseteq \mathbb{P}$, $\mathbb{P}_I$ equals the image `oneIndexedPrime '' I`. -/
theorem primeSubseq_eq_image_of_subset_primeSet {I : Set ℕ} (hI : I ⊆ primeSet) :
    primeSubseq I = oneIndexedPrime '' I :=
  primeSubseq_eq_image_of_subset_posNatSet (hI.trans primeSet_subset_posNatSet)

/-- Every subset $I \subseteq \mathrm{posNatSet}$ is a prime index set of $\mathbb{P}_I$. -/
theorem isPrimeIndexSetOf_primeSubseq {I : Set ℕ} (hI : I ⊆ posNatSet) :
    IsPrimeIndexSetOf I (primeSubseq I) :=
  ⟨primeSubseq_subset_primeSet I,
    fun _ hn ↦ ⟨hI hn, (oneIndexedPrime_mem_primeSubseq_iff (hI hn)).mpr hn⟩⟩

@[simp]
theorem primeSubseq_empty : primeSubseq ∅ = ∅ := by
  ext
  simp

/-- Indexing over all positive natural numbers yields the full set of primes $\mathbb{P}$. -/
theorem primeSubseq_posNatSet : primeSubseq posNatSet = primeSet := by
  ext p
  simp only [mem_primeSubseq_iff_primeCounting, mem_posNatSet, mem_primeSet]
  exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, one_le_primeCounting_of_prime hp⟩⟩

/-- The prime-indexed subset operator $I \mapsto \mathbb{P}_I$ is monotone with respect to
inclusion. -/
theorem primeSubseq_mono : Monotone primeSubseq := by
  intro I J hIJ p hp
  rw [mem_primeSubseq_iff_primeCounting] at hp ⊢
  exact ⟨hp.1, hIJ hp.2⟩

/-- Restricted to subsets of `posNatSet`, the operator `primeSubseq` is injective. -/
theorem primeSubseq_injOn_posNatSet : Set.InjOn primeSubseq {I : Set ℕ | I ⊆ posNatSet} := by
  intro I hI J hJ heq
  ext n
  by_cases hn : 1 ≤ n
  · rw [← oneIndexedPrime_mem_primeSubseq_iff hn, heq, oneIndexedPrime_mem_primeSubseq_iff hn]
  · exact iff_of_false (fun hm ↦ hn (hI hm)) (fun hm ↦ hn (hJ hm))

/-- Restricted to subsets of `primeSet`, the operator `primeSubseq` is injective. -/
theorem primeSubseq_injOn_primeSet : Set.InjOn primeSubseq {I : Set ℕ | I ⊆ primeSet} :=
  primeSubseq_injOn_posNatSet.mono fun _ hI ↦ hI.trans primeSet_subset_posNatSet

/-- `primeSubseq` commutes with binary unions. -/
theorem primeSubseq_union (I J : Set ℕ) : primeSubseq (I ∪ J) = primeSubseq I ∪ primeSubseq J := by
  ext p
  simp only [Set.mem_union, mem_primeSubseq_iff_primeCounting]
  tauto

/-- `primeSubseq` commutes with arbitrary indexed unions. -/
theorem primeSubseq_iUnion {ι : Sort*} (f : ι → Set ℕ) :
    primeSubseq (⋃ i, f i) = ⋃ i, primeSubseq (f i) := by
  ext p
  simp only [Set.mem_iUnion, mem_primeSubseq_iff_primeCounting, exists_and_left]

/-- `primeSubseq` commutes with binary intersections. -/
theorem primeSubseq_inter (I J : Set ℕ) : primeSubseq (I ∩ J) = primeSubseq I ∩ primeSubseq J := by
  ext p
  simp only [Set.mem_inter_iff, mem_primeSubseq_iff_primeCounting]
  tauto

/-- `primeSubseq` commutes with set differences. -/
theorem primeSubseq_sdiff (I J : Set ℕ) : primeSubseq (I \ J) = primeSubseq I \ primeSubseq J := by
  ext p
  simp only [Set.mem_sdiff, mem_primeSubseq_iff_primeCounting]
  tauto

/-- Disjoint index sets induce disjoint prime-indexed subsets. -/
theorem disjoint_primeSubseq {I J : Set ℕ} (h : Disjoint I J) :
    Disjoint (primeSubseq I) (primeSubseq J) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← primeSubseq_inter,
    Set.disjoint_iff_inter_eq_empty.mp h, primeSubseq_empty]

/-- For subsets $I \subseteq \mathrm{posNatSet}$ with $I$ infinite, $\mathbb{P}_I$ is infinite. -/
theorem primeSubseq_infinite_of_infinite {I : Set ℕ} (hI : I ⊆ posNatSet) (hinf : I.Infinite) :
    (primeSubseq I).Infinite := by
  rw [primeSubseq_eq_image_of_subset_posNatSet hI]
  exact hinf.image oneIndexedPrime_injective.injOn

/-! ### Higher-order prime sets $P^{(k)}$ and primeness depth -/

/-- The $k$-th order prime set $P^{(k)}$, guarded at $k = 0$ by $P^{(0)} = \emptyset$, with
$P^{(1)} = \mathbb{P}$ and $P^{(k+1)} = \mathbb{P}_{P^{(k)}}$ for all $k \ge 1$. -/
def higherOrderPrimeSet : ℕ → Set ℕ
  | 0 => ∅
  | 1 => primeSet
  | k + 2 => primeSubseq (higherOrderPrimeSet (k + 1))

theorem higherOrderPrimeSet_def (k : ℕ) :
    higherOrderPrimeSet k = match k with
      | 0 => ∅
      | 1 => primeSet
      | m + 2 => primeSubseq (higherOrderPrimeSet (m + 1)) := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem higherOrderPrimeSet_zero : higherOrderPrimeSet 0 = ∅ := by rfl

@[simp, grind =]
theorem higherOrderPrimeSet_one : higherOrderPrimeSet 1 = primeSet := by rfl

@[simp, grind =]
theorem higherOrderPrimeSet_add_two (k : ℕ) :
    higherOrderPrimeSet (k + 2) = primeSubseq (higherOrderPrimeSet (k + 1)) := by rfl

/-- For every $k \ge 1$, the $(k+1)$-st order prime set satisfies
$P^{(k+1)} = \mathbb{P}_{P^{(k)}}$. -/
theorem higherOrderPrimeSet_succ {k : ℕ} (hk : 1 ≤ k) :
    higherOrderPrimeSet (k + 1) = primeSubseq (higherOrderPrimeSet k) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- Every higher-order prime set $P^{(k)}$ is a subset of $\mathbb{P}$. -/
theorem higherOrderPrimeSet_subset_primeSet (k : ℕ) : higherOrderPrimeSet k ⊆ primeSet := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => exact Set.Subset.rfl
    | succ j => exact primeSubseq_subset_primeSet _

/-- Every higher-order prime set $P^{(k)}$ is a subset of `posNatSet`. -/
theorem higherOrderPrimeSet_subset_posNatSet (k : ℕ) : higherOrderPrimeSet k ⊆ posNatSet :=
  (higherOrderPrimeSet_subset_primeSet k).trans primeSet_subset_posNatSet

/-- Each higher-order prime set $P^{(k+1)}$ ($k \ge 1$) is contained in $P^{(k)}$. -/
theorem higherOrderPrimeSet_succ_subset {k : ℕ} (hk : 1 ≤ k) :
    higherOrderPrimeSet (k + 1) ⊆ higherOrderPrimeSet k := by
  induction k, hk using Nat.le_induction with
  | base => exact primeSubseq_subset_primeSet primeSet
  | succ m hm ih =>
    rw [higherOrderPrimeSet_add_two]
    exact (primeSubseq_mono ih).trans_eq (higherOrderPrimeSet_succ hm).symm

/-- The family $k \mapsto P^{(k)}$ is antitone on `posNatSet`: $P^{(m)} \subseteq P^{(k)}$ whenever
$1 \le k \le m$. -/
theorem higherOrderPrimeSet_antitone : AntitoneOn higherOrderPrimeSet posNatSet := by
  intro k hk m hm hkm
  clear hm
  induction m, hkm using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j hkj ih => exact (higherOrderPrimeSet_succ_subset (hk.trans hkj)).trans ih

/-- For every $k \ge 1$, $P^{(k)}$ serves as a prime index set for itself because
$P^{(k+1)} = \mathbb{P}_{P^{(k)}} \subseteq P^{(k)}$. -/
theorem isPrimeIndexSetOf_higherOrderPrimeSet {k : ℕ} (hk : 1 ≤ k) :
    IsPrimeIndexSetOf (higherOrderPrimeSet k) (higherOrderPrimeSet k) := by
  refine ⟨higherOrderPrimeSet_subset_primeSet k, fun n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := higherOrderPrimeSet_subset_posNatSet k hn
  refine ⟨hn_pos, higherOrderPrimeSet_succ_subset hk ?_⟩
  rw [higherOrderPrimeSet_succ hk]
  exact (oneIndexedPrime_mem_primeSubseq_iff hn_pos).mpr hn

/-- For every $k \ge 1$, the $k$-th order prime set $P^{(k)}$ is the image of `posNatSet` under the
$k$-fold iterate of `oneIndexedPrime`. -/
theorem higherOrderPrimeSet_eq_image_iterate {k : ℕ} (hk : 1 ≤ k) :
    higherOrderPrimeSet k = (oneIndexedPrime^[k]) '' posNatSet := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using primeSet_eq_image_oneIndexedPrime
  | succ m hm ih =>
    rw [higherOrderPrimeSet_succ hm,
      primeSubseq_eq_image_of_subset_posNatSet (higherOrderPrimeSet_subset_posNatSet m), ih,
      ← Set.image_comp, Function.iterate_succ']

/-- Every higher-order prime set $P^{(k)}$ with $k \ge 1$ is infinite. -/
theorem higherOrderPrimeSet_infinite {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderPrimeSet k).Infinite := by
  rw [higherOrderPrimeSet_eq_image_iterate hk]
  exact posNatSet_infinite.image (oneIndexedPrime_injective.iterate k).injOn

/-- Iterating `oneIndexedPrime` $k$ times on a positive integer $n \ge 1$ grows by at least $k$:
$n + k \le p^{(k)}_n$. -/
theorem le_iterate_oneIndexedPrime {k n : ℕ} (hn : 1 ≤ n) :
    n + k ≤ oneIndexedPrime^[k] n := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 1 ≤ oneIndexedPrime^[m] n := by omega
    have hlt : oneIndexedPrime^[m] n < oneIndexedPrime (oneIndexedPrime^[m] n) :=
      lt_oneIndexedPrime hpos
    omega

/-- No natural number $n < k$ can belong to the $k$-th order prime set $P^{(k)}$. -/
theorem notMem_higherOrderPrimeSet_of_lt {n k : ℕ} (h : n < k) :
    n ∉ higherOrderPrimeSet k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · rw [higherOrderPrimeSet_eq_image_iterate hk]
    rintro ⟨m, hm, rfl⟩
    have hle : m + k ≤ oneIndexedPrime^[k] m := le_iterate_oneIndexedPrime hm
    have hm1 : 1 ≤ m := hm
    omega

/-- No natural number belongs to $P^{(k)}$ for every $k \ge 1$:
$\bigcap_{k \ge 1} P^{(k)} = \emptyset$. -/
theorem iInter_higherOrderPrimeSet_eq_empty :
    (⋂ k ∈ posNatSet, higherOrderPrimeSet k) = ∅ := by
  ext n
  simp only [Set.mem_iInter, mem_posNatSet, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨n + 1, by omega, fun h ↦ notMem_higherOrderPrimeSet_of_lt (Nat.lt_succ_self n) h⟩

/-- The primeness order (depth) of $n \in \mathbb{N}$: $0$ when $n$ is not prime, and
$\mathrm{primeOrder}(\pi(n)) + 1$ when $n$ is prime. -/
def primeOrder (n : ℕ) : ℕ :=
  if hp : n.Prime then
    have : Nat.primeCounting n < n := primeCounting_lt_self_of_prime hp
    primeOrder (Nat.primeCounting n) + 1
  else 0
termination_by n

theorem primeOrder_def (n : ℕ) :
    primeOrder n = if n.Prime then primeOrder (Nat.primeCounting n) + 1 else 0 := by
  rw [primeOrder]
  split_ifs <;> rfl

@[simp]
theorem primeOrder_of_not_prime {n : ℕ} (h : ¬ n.Prime) : primeOrder n = 0 := by
  rw [primeOrder_def]
  split_ifs
  rfl

/-- For every prime $p$, `primeOrder p` is one more than `primeOrder (Nat.primeCounting p)`. -/
theorem primeOrder_of_prime {p : ℕ} (hp : p.Prime) :
    primeOrder p = primeOrder (Nat.primeCounting p) + 1 := by
  rw [primeOrder_def]
  split_ifs
  rfl

@[simp]
theorem primeOrder_oneIndexedPrime {n : ℕ} (hn : 1 ≤ n) :
    primeOrder (oneIndexedPrime n) = primeOrder n + 1 := by
  rw [primeOrder_of_prime (prime_oneIndexedPrime hn), primeCounting_oneIndexedPrime]

/-- A natural number has positive `primeOrder` if and only if it is prime. -/
theorem primeOrder_pos_iff_prime {n : ℕ} : 1 ≤ primeOrder n ↔ n.Prime := by
  rw [primeOrder_def]
  split_ifs with hp
  · exact iff_of_true (Nat.succ_pos _) hp
  · exact iff_of_false (by decide) hp

/-- A natural number has `primeOrder` zero if and only if it is not prime. -/
theorem primeOrder_eq_zero_iff {n : ℕ} : primeOrder n = 0 ↔ ¬ n.Prime := by
  by_cases hp : n.Prime
  · simp [primeOrder_of_prime hp, hp]
  · simp [hp]

/-- For every $k \ge 1$, a natural number $n$ belongs to $P^{(k)}$ if and only if
$k \le \mathrm{primeOrder}(n)$. -/
theorem mem_higherOrderPrimeSet_iff_le_primeOrder {k n : ℕ} (hk : 1 ≤ k) :
    n ∈ higherOrderPrimeSet k ↔ k ≤ primeOrder n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    simp [primeOrder_pos_iff_prime]
  | succ m hm ih =>
    rw [higherOrderPrimeSet_succ hm, mem_primeSubseq_iff_primeCounting, ih]
    by_cases hp : n.Prime
    · rw [primeOrder_of_prime hp]
      exact ⟨fun ⟨_, hle⟩ ↦ by omega, fun hle ↦ ⟨hp, by omega⟩⟩
    · rw [primeOrder_of_not_prime hp]
      exact ⟨fun ⟨h, _⟩ ↦ (hp h).elim, fun hle ↦ by omega⟩

/-- For every $k \ge 1$, the shell $P^{(k)} \setminus P^{(k+1)}$ consists precisely of the natural
numbers of primeness depth $k$. -/
theorem mem_higherOrderPrimeSet_sdiff_succ_iff {k n : ℕ} (hk : 1 ≤ k) :
    n ∈ higherOrderPrimeSet k \ higherOrderPrimeSet (k + 1) ↔ primeOrder n = k := by
  rw [Set.mem_sdiff, mem_higherOrderPrimeSet_iff_le_primeOrder hk,
    mem_higherOrderPrimeSet_iff_le_primeOrder (by omega)]
  omega

/-- The first five second-order primes $p_{p_n}$ (OEIS A006450) are $3, 5, 11, 17, 31$. -/
theorem iterate_two_oneIndexedPrime_initial :
    oneIndexedPrime^[2] 1 = 3 ∧
    oneIndexedPrime^[2] 2 = 5 ∧
    oneIndexedPrime^[2] 3 = 11 ∧
    oneIndexedPrime^[2] 4 = 17 ∧
    oneIndexedPrime^[2] 5 = 31 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, oneIndexedPrime_one,
    oneIndexedPrime_two, oneIndexedPrime_three, oneIndexedPrime_four, oneIndexedPrime_five,
    oneIndexedPrime_seven, oneIndexedPrime_eleven]
  decide

/-- The first five third-order primes $p_{p_{p_n}}$ (OEIS A038580) are $5, 11, 31, 59, 127$. -/
theorem iterate_three_oneIndexedPrime_initial :
    oneIndexedPrime^[3] 1 = 5 ∧
    oneIndexedPrime^[3] 2 = 11 ∧
    oneIndexedPrime^[3] 3 = 31 ∧
    oneIndexedPrime^[3] 4 = 59 ∧
    oneIndexedPrime^[3] 5 = 127 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, oneIndexedPrime_one,
    oneIndexedPrime_two, oneIndexedPrime_three, oneIndexedPrime_four, oneIndexedPrime_five,
    oneIndexedPrime_seven, oneIndexedPrime_eleven, oneIndexedPrime_seventeen,
    oneIndexedPrime_thirtyOne]
  decide

/-- The first three fourth-order primes $p_{p_{p_{p_n}}}$ (OEIS A049090) are $11, 31, 127$. -/
theorem iterate_four_oneIndexedPrime_initial :
    oneIndexedPrime^[4] 1 = 11 ∧
    oneIndexedPrime^[4] 2 = 31 ∧
    oneIndexedPrime^[4] 3 = 127 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, oneIndexedPrime_one,
    oneIndexedPrime_two, oneIndexedPrime_three, oneIndexedPrime_five, oneIndexedPrime_eleven,
    oneIndexedPrime_thirtyOne]
  decide

/-- The first two fifth-order primes $p_{p_{p_{p_{p_n}}}}$ (OEIS A049203) are $31, 127$. -/
theorem iterate_five_oneIndexedPrime_initial :
    oneIndexedPrime^[5] 1 = 31 ∧
    oneIndexedPrime^[5] 2 = 127 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, oneIndexedPrime_one,
    oneIndexedPrime_two, oneIndexedPrime_three, oneIndexedPrime_five, oneIndexedPrime_eleven,
    oneIndexedPrime_thirtyOne]
  decide

/-! ### Self-indexing partition of $\mathbb{P}$ into $\mathbb{P}'$ and $\mathbb{P}''$ -/

private lemma mem_iff_odd_primeOrder_of_partition {J : Set ℕ} (hJ : J ⊆ primeSet)
    (hU : primeSet = J ∪ primeSubseq J) (hI : J ∩ primeSubseq J = ∅) (n : ℕ) :
    n ∈ J ↔ Odd (primeOrder n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · have hm_lt : Nat.primeCounting n < n := primeCounting_lt_self_of_prime hp
      have hm_ih : Nat.primeCounting n ∈ J ↔ Odd (primeOrder (Nat.primeCounting n)) :=
        ih (Nat.primeCounting n) hm_lt
      have hn_union : n ∈ J ∨ n ∈ primeSubseq J := by
        have hnP : n ∈ primeSet := hp
        rwa [hU, Set.mem_union] at hnP
      have hn_disj : ¬ (n ∈ J ∧ n ∈ primeSubseq J) := by
        intro hboth
        have hmem : n ∈ (∅ : Set ℕ) := hI ▸ hboth
        exact hmem
      have hn_iff_not_sub : n ∈ J ↔ n ∉ primeSubseq J :=
        ⟨fun h hsub ↦ hn_disj ⟨h, hsub⟩, fun hnsub ↦ hn_union.resolve_right hnsub⟩
      rw [hn_iff_not_sub, mem_primeSubseq_iff_primeCounting, primeOrder_of_prime hp]
      simp only [hp, true_and, hm_ih, Nat.odd_add_one]
    · rw [primeOrder_of_not_prime hp]
      exact iff_of_false (fun hnJ ↦ hp (hJ hnJ)) (by decide)

/-- There exists a unique subset $I \subseteq \mathbb{P}$ partitioning the set of all primes into
$I$ and its prime-indexed subset $\mathbb{P}_I$: $\mathbb{P} = I \cup \mathbb{P}_I$ and
$I \cap \mathbb{P}_I = \emptyset$. -/
theorem existsUnique_primeIndexPartition :
    ∃! I : Set ℕ, I ⊆ primeSet ∧ primeSet = I ∪ primeSubseq I ∧ I ∩ primeSubseq I = ∅ := by
  let I₀ : Set ℕ := {n : ℕ | Odd (primeOrder n)}
  have hsub : I₀ ⊆ primeSet := by
    intro n hn
    rw [mem_primeSet, ← primeOrder_pos_iff_prime]
    rcases hn with ⟨k, hk⟩
    omega
  have hcompl_prime : ∀ {p : ℕ}, p.Prime → (p ∈ primeSubseq I₀ ↔ p ∉ I₀) := by
    intro p hp
    simp only [I₀, mem_primeSubseq_iff_primeCounting, Set.mem_ofPred_eq, primeOrder_of_prime hp,
      hp, true_and, Nat.odd_add_one, not_not]
  have hunion : primeSet = I₀ ∪ primeSubseq I₀ := by
    ext p
    simp only [mem_primeSet, Set.mem_union]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · by_cases hpI : p ∈ I₀
      · exact Or.inl hpI
      · exact Or.inr ((hcompl_prime hp).mpr hpI)
    · rintro (hpI | hpS)
      · exact hsub hpI
      · exact primeSubseq_subset_primeSet I₀ hpS
  have hinter : I₀ ∩ primeSubseq I₀ = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpI hpS
    exact ((hcompl_prime (hsub hpI)).mp hpS) hpI
  refine ⟨I₀, ⟨hsub, hunion, hinter⟩, fun J ⟨hJ, hUJ, hIJ⟩ ↦ ?_⟩
  ext n
  exact mem_iff_odd_primeOrder_of_partition hJ hUJ hIJ n

/-- The unique prime index set $\mathbb{P}' = I \subseteq \mathbb{P}$ satisfying
$\mathbb{P} = I \cup \mathbb{P}_I$ and $I \cap \mathbb{P}_I = \emptyset$ (OEIS A333242). -/
noncomputable def primeIndexSet : Set ℕ :=
  existsUnique_primeIndexPartition.exists.choose

/-- The complement prime set $\mathbb{P}'' = \mathbb{P}_{\mathbb{P}'}$ indexed by `primeIndexSet`
(OEIS A262275). -/
noncomputable def primeComplementSet : Set ℕ :=
  primeSubseq primeIndexSet

theorem primeComplementSet_def : primeComplementSet = primeSubseq primeIndexSet := by rfl

/-- Defining specification of `primeIndexSet`. -/
theorem primeIndexSet_spec :
    primeIndexSet ⊆ primeSet ∧
    primeSet = primeIndexSet ∪ primeSubseq primeIndexSet ∧
    primeIndexSet ∩ primeSubseq primeIndexSet = ∅ :=
  existsUnique_primeIndexPartition.exists.choose_spec

/-- Every element of `primeIndexSet` ($\mathbb{P}'$) is prime. -/
theorem primeIndexSet_subset_primeSet : primeIndexSet ⊆ primeSet :=
  primeIndexSet_spec.1

/-- Every element of `primeComplementSet` ($\mathbb{P}''$) is prime. -/
theorem primeComplementSet_subset_primeSet : primeComplementSet ⊆ primeSet :=
  primeSubseq_subset_primeSet primeIndexSet

/-- The prime numbers decompose as the union $\mathbb{P} = \mathbb{P}' \cup \mathbb{P}''$. -/
theorem primeSet_eq_primeIndexSet_union_primeComplementSet :
    primeSet = primeIndexSet ∪ primeComplementSet :=
  primeIndexSet_spec.2.1

/-- The intersection $\mathbb{P}' \cap \mathbb{P}''$ is empty. -/
theorem primeIndexSet_inter_primeComplementSet :
    primeIndexSet ∩ primeComplementSet = ∅ :=
  primeIndexSet_spec.2.2

/-- The sets `primeIndexSet` ($\mathbb{P}'$) and `primeComplementSet` ($\mathbb{P}''$) are
disjoint. -/
theorem disjoint_primeIndexSet_primeComplementSet :
    Disjoint primeIndexSet primeComplementSet :=
  Set.disjoint_iff_inter_eq_empty.mpr primeIndexSet_inter_primeComplementSet

/-- Any subset $J \subseteq \mathbb{P}$ satisfying $\mathbb{P} = J \cup \mathbb{P}_J$ and
$J \cap \mathbb{P}_J = \emptyset$ coincides with `primeIndexSet`. -/
theorem primeIndexSet_unique {J : Set ℕ} (hJ : J ⊆ primeSet)
    (hU : primeSet = J ∪ primeSubseq J) (hI : J ∩ primeSubseq J = ∅) :
    J = primeIndexSet :=
  existsUnique_primeIndexPartition.unique ⟨hJ, hU, hI⟩ primeIndexSet_spec

/-- The set $\mathbb{P}''$ equals the relative complement $\mathbb{P} \setminus \mathbb{P}'$. -/
theorem primeComplementSet_eq_sdiff : primeComplementSet = primeSet \ primeIndexSet := by
  ext p
  simp only [Set.mem_sdiff]
  constructor
  · intro hpC
    refine ⟨primeComplementSet_subset_primeSet hpC, fun hpI ↦ ?_⟩
    have hmem : p ∈ (∅ : Set ℕ) := primeIndexSet_inter_primeComplementSet ▸ ⟨hpI, hpC⟩
    exact hmem
  · rintro ⟨hp, hpI⟩
    rw [primeSet_eq_primeIndexSet_union_primeComplementSet, Set.mem_union] at hp
    exact hp.resolve_left hpI

/-- The set $\mathbb{P}'$ equals the relative complement $\mathbb{P} \setminus \mathbb{P}''$. -/
theorem primeIndexSet_eq_sdiff : primeIndexSet = primeSet \ primeComplementSet := by
  ext p
  simp only [Set.mem_sdiff]
  constructor
  · intro hpI
    refine ⟨primeIndexSet_subset_primeSet hpI, fun hpC ↦ ?_⟩
    have hmem : p ∈ (∅ : Set ℕ) := primeIndexSet_inter_primeComplementSet ▸ ⟨hpI, hpC⟩
    exact hmem
  · rintro ⟨hp, hpC⟩
    rw [primeSet_eq_primeIndexSet_union_primeComplementSet, Set.mem_union] at hp
    exact hp.resolve_right hpC

/-- Self-referential membership characterization of `primeIndexSet`: $p \in \mathbb{P}'$ if and
only if $p$ is prime and $p \notin \mathbb{P}_{\mathbb{P}'}$. -/
theorem mem_primeIndexSet_iff {p : ℕ} :
    p ∈ primeIndexSet ↔ p.Prime ∧ p ∉ primeSubseq primeIndexSet := by
  rw [← primeComplementSet_def, primeIndexSet_eq_sdiff, Set.mem_sdiff, mem_primeSet]

/-- For every positive index $n \ge 1$, the $n$-th prime $p_n$ belongs to $\mathbb{P}'$ if and only
if its index $n$ does not belong to $\mathbb{P}'$. -/
theorem oneIndexedPrime_mem_primeIndexSet_iff {n : ℕ} (hn : 1 ≤ n) :
    oneIndexedPrime n ∈ primeIndexSet ↔ n ∉ primeIndexSet := by
  rw [mem_primeIndexSet_iff, oneIndexedPrime_mem_primeSubseq_iff hn]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨prime_oneIndexedPrime hn, h⟩⟩

/-- A natural number belongs to `primeIndexSet` ($\mathbb{P}'$) if and only if its primeness depth
`primeOrder n` is odd. -/
theorem mem_primeIndexSet_iff_odd_primeOrder {n : ℕ} :
    n ∈ primeIndexSet ↔ Odd (primeOrder n) :=
  mem_iff_odd_primeOrder_of_partition primeIndexSet_subset_primeSet
    primeIndexSet_spec.2.1 primeIndexSet_spec.2.2 n

/-- A natural number belongs to `primeComplementSet` ($\mathbb{P}''$) if and only if its primeness
depth `primeOrder n` is positive and even. -/
theorem mem_primeComplementSet_iff_even_primeOrder {n : ℕ} :
    n ∈ primeComplementSet ↔ 1 ≤ primeOrder n ∧ Even (primeOrder n) := by
  rw [primeComplementSet_eq_sdiff, Set.mem_sdiff, mem_primeSet, ← primeOrder_pos_iff_prime,
    mem_primeIndexSet_iff_odd_primeOrder, Nat.not_odd_iff_even]

/-- The prime index set $\mathbb{P}'$ is infinite. -/
theorem primeIndexSet_infinite : primeIndexSet.Infinite := by
  intro hfin
  have hcomp_fin : primeComplementSet.Finite := by
    rw [primeComplementSet_def,
      primeSubseq_eq_image_of_subset_primeSet primeIndexSet_subset_primeSet]
    exact hfin.image oneIndexedPrime
  have hall_fin : primeSet.Finite := by
    rw [primeSet_eq_primeIndexSet_union_primeComplementSet]
    exact hfin.union hcomp_fin
  exact primeSet_infinite hall_fin

/-- The complement prime set $\mathbb{P}''$ is infinite. -/
theorem primeComplementSet_infinite : primeComplementSet.Infinite :=
  primeSubseq_infinite_of_infinite
    (primeIndexSet_subset_primeSet.trans primeSet_subset_posNatSet) primeIndexSet_infinite

/-! ### Minimal-remaining-prime step and $n = 2$ trace -/

/-- Repaired minimal-remaining-prime step: for any subset $S \subseteq \mathbb{P}'$, if $q$ is the
least prime outside $S \cup \mathbb{P}_S$, then $q \in \mathbb{P}'$ without assuming that $q$
exceeds $\sup \mathbb{P}_S$. -/
theorem least_remaining_prime_mem_primeIndexSet {S : Set ℕ} (hS : S ⊆ primeIndexSet)
    {q : ℕ} (hq : q.Prime) (hq_notMem : q ∉ S ∪ primeSubseq S)
    (hmin : ∀ r : ℕ, r.Prime → r < q → r ∈ S ∪ primeSubseq S) :
    q ∈ primeIndexSet := by
  by_contra hqI
  have hqC : q ∈ primeSubseq primeIndexSet := by
    have hqP : q ∈ primeSet := hq
    rw [primeSet_eq_primeIndexSet_union_primeComplementSet, primeComplementSet_def,
      Set.mem_union] at hqP
    exact hqP.resolve_left hqI
  obtain ⟨r, hrI, rfl⟩ :=
    (mem_primeSubseq_of_subset_primeSet primeIndexSet_subset_primeSet).mp hqC
  have hr_prime : r.Prime := primeIndexSet_subset_primeSet hrI
  have hr_lt : r < oneIndexedPrime r := lt_oneIndexedPrime hr_prime.one_le
  rcases hmin r hr_prime hr_lt with hrS | hrPS
  · exact hq_notMem (Or.inr ((oneIndexedPrime_mem_primeSubseq_iff hr_prime.one_le).mpr hrS))
  · have hrC : r ∈ primeComplementSet := primeSubseq_mono hS hrPS
    have hmem : r ∈ (∅ : Set ℕ) := primeIndexSet_inter_primeComplementSet ▸ ⟨hrI, hrC⟩
    exact hmem

private lemma primeOrder_two : primeOrder 2 = 1 := by
  rw [← oneIndexedPrime_one, primeOrder_oneIndexedPrime le_rfl,
    primeOrder_of_not_prime Nat.not_prime_one]

private lemma primeOrder_three : primeOrder 3 = 2 := by
  rw [← oneIndexedPrime_two, primeOrder_oneIndexedPrime (by omega), primeOrder_two]

private lemma primeOrder_five : primeOrder 5 = 3 := by
  rw [← oneIndexedPrime_three, primeOrder_oneIndexedPrime (by omega), primeOrder_three]

/-- Explicit $n = 2$ trace for `primeIndexSet`: the two smallest elements of $\mathbb{P}'$ are
$q_1 = 2$ and $q_2 = 5$, their prime-indexed images are $p_2 = 3$ and $p_5 = 11$, the least prime
outside $\{2, 5\} \cup \mathbb{P}_{\{2, 5\}} = \{2, 5, 3, 11\}$ is $q = 7$, and
$7 < 11 = p_5$. -/
theorem least_remaining_prime_step_two_lt :
    primeIndexSet ∩ {p : ℕ | p ≤ 5} = {2, 5} ∧
    primeSubseq {2, 5} = {3, 11} ∧
    Nat.Prime 7 ∧ (7 : ℕ) ∉ ({2, 5} ∪ primeSubseq {2, 5} : Set ℕ) ∧
    (∀ p : ℕ, p.Prime → p < 7 → p ∈ ({2, 5} : Set ℕ) ∪ primeSubseq {2, 5}) ∧
    7 < oneIndexedPrime 5 ∧ oneIndexedPrime 5 = 11 := by
  have hS : primeIndexSet ∩ {p : ℕ | p ≤ 5} = {2, 5} := by
    ext n
    simp only [Set.mem_inter_iff, mem_primeIndexSet_iff_odd_primeOrder, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hodd, hn⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [primeOrder_of_not_prime Nat.not_prime_zero] at hodd
      · simp [primeOrder_of_not_prime Nat.not_prime_one] at hodd
      · exact Or.inl rfl
      · rw [primeOrder_three] at hodd
        exact absurd hodd (by decide)
      · have h4 : ¬ Nat.Prime 4 := by decide
        simp [primeOrder_of_not_prime h4] at hodd
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by rw [primeOrder_two]; decide, by omega⟩
      · exact ⟨by rw [primeOrder_five]; decide, by omega⟩
  have hPS : primeSubseq {2, 5} = {3, 11} := by
    have hsub : ({2, 5} : Set ℕ) ⊆ posNatSet := by
      rintro n (rfl | rfl) <;> simp
    rw [primeSubseq_eq_image_of_subset_posNatSet hsub, Set.image_insert_eq, Set.image_singleton,
      oneIndexedPrime_two, oneIndexedPrime_five]
  refine ⟨hS, hPS, Nat.prime_seven, ?_, ?_, ?_, oneIndexedPrime_five⟩
  · rw [hPS]
    decide
  · intro p hp hp7
    rw [hPS]
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.not_prime_zero hp).elim
    · exact (Nat.not_prime_one hp).elim
    · simp
    · simp
    · exact absurd hp (by decide)
    · simp
    · exact absurd hp (by decide)
  · rw [oneIndexedPrime_five]
    omega

end Nat

end Papers.arxiv_2108_04662
