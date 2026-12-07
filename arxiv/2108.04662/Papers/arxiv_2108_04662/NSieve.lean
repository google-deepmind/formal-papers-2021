module
/- Source paper attribution (adapted work):
   Author: Michael P. May, "Properties of Higher-Order Prime Number Sequences",
   Missouri J. Math. Sci. 32(2) (2020), DOI: 10.35834/2020/3202158, arXiv:2108.04662 (v2),
   https://arxiv.org/abs/2108.04662v2. Copyright (c) 2020-2021 Michael P. May.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). This Lean 4 file is an AI-generated formalization
   adapted and modified from the source paper; no endorsement by the author is implied. -/

public import Papers.arxiv_2108_04662.Defs

/-!
# The N-Sieve on Positive Integers and Prime Subsets

This module formalizes the N-sieve operator $\lfloor \underline{S} \rfloor$, the step-by-step
sequential N-sieve algorithm, the evaluation on the positive integers
$\lfloor \underline{\mathbb{N}} \rfloor = \mathbb{P}'$ (including the complete verification on
$\{1, \dots, 100\}$), and the first extension to the prime numbers
$\lfloor \underline{\mathbb{P}} \rfloor = \mathbb{P}'' = \mathbb{P}_I$ from Section 3 and the
first half of Section 4 of Michael P. May, *Properties of Higher-Order Prime Number Sequences*,
Missouri J. Math. Sci. 32(2) (2020), `arXiv:2108.04662v2`.

For any subset $S \subseteq \mathbb{N}$, the canonical N-sieve set `Nat.nSieve S` consists of the
primes $p$ whose $1$-based prime index $\pi(p)$ belongs to $S$ without itself belonging to
`Nat.nSieve S`, uniquely solving the fixed-point equation $E = \mathbb{P}_{S \setminus E}$
(`Nat.nSieve_unique`). Whenever $\mathbb{P}_S \subseteq S$, `Nat.nSieve S` partitions $S$ into the
retained subscripts $S \setminus \lfloor \underline{S} \rfloor$ and their prime-indexed image
$\lfloor \underline{S} \rfloor$ (`Nat.sdiff_nSieve_partition`, `Nat.eq_sdiff_nSieve_of_partition`).

For any infinite subset $S \subseteq \mathrm{posNatSet}$, we also construct the sequential N-sieve
algorithm (`Nat.nSieveState`, `Nat.nSieveSubscript`, `Nat.nSieveTerm`) that at each step selects
the least element $s_m \in S$ neither previously selected nor previously eliminated, outputs
$p_{s_m}$, and eliminates $p_{s_m}$. We prove that both sequences $m \mapsto s_m$ and
$m \mapsto p_{s_m}$ are strictly increasing and enumerate
$S \setminus \lfloor \underline{S} \rfloor$ and $\lfloor \underline{S} \rfloor$, respectively
(`Nat.range_nSieveSubscript_eq`, `Nat.range_nSieveTerm_eq_nSieve`). Specializing to
$S = \mathrm{posNatSet}$ and $S = \mathbb{P}$ yields $\lfloor \underline{\mathbb{N}} \rfloor =
\mathbb{P}'$, the $19$ circled primes in $\{1, \dots, 100\}$,
$\lfloor \underline{\mathbb{P}} \rfloor = \mathbb{P}''$, and
$\lfloor \underline{\mathbb{N}} \rfloor =
\mathbb{P} \setminus \lfloor \underline{\mathbb{P}} \rfloor$.

## Main declarations

* `Nat.nSieveMem`, `Nat.nSieve`: well-founded N-sieve membership predicate and the N-sieve operator
  $S \mapsto \lfloor \underline{S} \rfloor$.
* `Nat.nSieve_unique`, `Nat.sdiff_nSieve_partition`, `Nat.eq_sdiff_nSieve_of_partition`: unique
  fixed-point characterization
  $E = \mathbb{P}_{S \setminus E} \implies E = \lfloor \underline{S} \rfloor$ and self-indexing
  partition of $S$ when $\mathbb{P}_S \subseteq S$.
* `Nat.nSieveState`, `Nat.nSieveSubscript`, `Nat.nSieveTerm`: step-by-step sequential N-sieve
  state, selected subscript sequence $s_m$, and generated prime sequence $p_{s_m}$.
* `Nat.nSieveSubscript_strictMono`, `Nat.nSieveTerm_strictMono`,
  `Nat.range_nSieveSubscript_eq`, `Nat.range_nSieveTerm_eq_nSieve`: strict monotonicity and exact
  ranges of the sequential N-sieve.
* `Nat.nSieve_posNatSet`, `Nat.range_nSieveTerm_posNatSet`, `Nat.table_nSieve_posNatSet_100`,
  `Nat.table_nSieve_posNatSet_100'`: $\lfloor \underline{\mathbb{N}} \rfloor = \mathbb{P}'$ and
  the circled elements in $\{1, \dots, 100\}$.
* `Nat.nSieve_primeSet`, `Nat.table_nSieve_primeSet_70`,
  `Nat.nSieve_posNatSet_eq_primeSet_sdiff_nSieve_primeSet`:
  $\lfloor \underline{\mathbb{P}} \rfloor = \mathbb{P}''$, its initial circled primes in
  $\{1, \dots, 70\}$, and
  $\lfloor \underline{\mathbb{N}} \rfloor =
  \mathbb{P} \setminus \lfloor \underline{\mathbb{P}} \rfloor$.

## Source correspondence

* Section 3, sequential N-sieve algorithm on $\mathbb{N}$ (lines 275–282): `Nat.nSieveMem`,
  `Nat.nSieve`, `Nat.nSieve_unique`, `Nat.nSieveState`, `Nat.nSieveSubscript`, `Nat.nSieveTerm`,
  `Nat.range_nSieveSubscript_eq`, `Nat.range_nSieveTerm_eq_nSieve`,
  `Nat.nSieveSubscript_posNatSet_zero`, `Nat.nSieveTerm_posNatSet_zero`,
  `Nat.nSieveSubscript_posNatSet_one`, `Nat.nSieveTerm_posNatSet_one`.
* Section 3, Table 2 (lines 283–302): `Nat.table_nSieve_posNatSet_100`,
  `Nat.table_nSieve_posNatSet_100'`.
* Section 3, $\left\lfloor \underline{\mathbb{N}} \right\rfloor = \mathbb{P}'$ (lines 304–321):
  `Nat.nSieve_posNatSet`, `Nat.range_nSieveTerm_posNatSet`.
* Section 4, $\left\lfloor \underline{\mathbb{P}} \right\rfloor = \mathbb{P}'' = \mathbb{P}_I$ and
  $\left\lfloor \underline{\mathbb{N}} \right\rfloor =
  \mathbb{P} - \left\lfloor \underline{\mathbb{P}} \right\rfloor$ (lines 324–358):
  `Nat.nSieve_primeSet`, `Nat.range_nSieveTerm_primeSet`,
  `Nat.nSieveSubscript_primeSet_zero`, `Nat.nSieveTerm_primeSet_zero`,
  `Nat.nSieveSubscript_primeSet_one`, `Nat.nSieveTerm_primeSet_one`,
  `Nat.table_nSieve_primeSet_70`, `Nat.nSieve_posNatSet_eq_primeSet_sdiff_nSieve_primeSet`.
-/

public section

namespace Papers.arxiv_2108_04662

namespace Nat

/-! ### Canonical N-sieve operator $\lfloor \underline{S} \rfloor$ -/

/-- Well-founded membership predicate for the N-sieve $\lfloor \underline{S} \rfloor$ of a subset
$S \subseteq \mathbb{N}$: a natural number $p$ is eliminated by the N-sieve on $S$ when $p$ is
prime and its $1$-based prime index $\pi(p)$ belongs to $S$ without itself being eliminated. -/
def nSieveMem (S : Set ℕ) (p : ℕ) : Prop :=
  if hp : p.Prime then
    have : Nat.primeCounting p < p := primeCounting_lt_self_of_prime hp
    Nat.primeCounting p ∈ S ∧ ¬ nSieveMem S (Nat.primeCounting p)
  else False
termination_by p

theorem nSieveMem_def (S : Set ℕ) (p : ℕ) :
    nSieveMem S p =
      if p.Prime then Nat.primeCounting p ∈ S ∧ ¬ nSieveMem S (Nat.primeCounting p) else False := by
  rw [nSieveMem]
  split_ifs <;> rfl

/-- A natural number $p$ satisfies `nSieveMem S p` if and only if $p$ is prime, $\pi(p) \in S$, and
$\pi(p)$ does not satisfy `nSieveMem S`. -/
theorem nSieveMem_iff {S : Set ℕ} {p : ℕ} :
    nSieveMem S p ↔ p.Prime ∧ Nat.primeCounting p ∈ S ∧ ¬ nSieveMem S (Nat.primeCounting p) := by
  rw [nSieveMem_def]
  split_ifs with hp <;> simp [hp]

/-- The N-sieve $\lfloor \underline{S} \rfloor$ of a subset $S \subseteq \mathbb{N}$: the set of
primes $p$ whose $1$-based prime index $\pi(p)$ belongs to
$S \setminus \lfloor \underline{S} \rfloor$. -/
def nSieve (S : Set ℕ) : Set ℕ :=
  {p : ℕ | nSieveMem S p}

theorem nSieve_def (S : Set ℕ) : nSieve S = {p : ℕ | nSieveMem S p} := by rfl

/-- Membership in `nSieve S` in terms of `Nat.primeCounting`: $p \in \lfloor \underline{S} \rfloor$
if and only if $p$ is prime, $\pi(p) \in S$, and $\pi(p) \notin \lfloor \underline{S} \rfloor$. -/
theorem mem_nSieve_iff_primeCounting {S : Set ℕ} {p : ℕ} :
    p ∈ nSieve S ↔ p.Prime ∧ Nat.primeCounting p ∈ S ∧ Nat.primeCounting p ∉ nSieve S := by
  simp only [nSieve_def, Set.mem_ofPred_eq]
  exact nSieveMem_iff

/-- A natural number belongs to $\lfloor \underline{S} \rfloor$ if and only if it belongs to
$\mathbb{P}_{S \setminus \lfloor \underline{S} \rfloor}$. -/
@[grind =]
theorem mem_nSieve_iff {S : Set ℕ} {p : ℕ} :
    p ∈ nSieve S ↔ p ∈ primeSubseq (S \ nSieve S) := by
  rw [mem_nSieve_iff_primeCounting, mem_primeSubseq_iff_primeCounting, Set.mem_sdiff]

/-- Explicit existential characterization of membership in `nSieve S`:
$p \in \lfloor \underline{S} \rfloor$ if and only if $p = p_n$ for some positive $n \in S$ with
$n \notin \lfloor \underline{S} \rfloor$. -/
theorem mem_nSieve_iff_exists {S : Set ℕ} {p : ℕ} :
    p ∈ nSieve S ↔ ∃ n ∈ S, 1 ≤ n ∧ n ∉ nSieve S ∧ oneIndexedPrime n = p := by
  rw [mem_nSieve_iff, mem_primeSubseq]
  constructor
  · rintro ⟨n, ⟨hnS, hnn⟩, hn1, rfl⟩
    exact ⟨n, hnS, hn1, hnn, rfl⟩
  · rintro ⟨n, hnS, hn1, hnn, rfl⟩
    exact ⟨n, ⟨hnS, hnn⟩, hn1, rfl⟩

/-- Fixed-point equation
$\lfloor \underline{S} \rfloor = \mathbb{P}_{S \setminus \lfloor \underline{S} \rfloor}$ for the
N-sieve operator. -/
theorem nSieve_eq_primeSubseq_sdiff (S : Set ℕ) :
    nSieve S = primeSubseq (S \ nSieve S) := by
  ext p
  exact mem_nSieve_iff

/-- Every element of $\lfloor \underline{S} \rfloor$ belongs to $\mathbb{P}_S$. -/
theorem nSieve_subset_primeSubseq (S : Set ℕ) : nSieve S ⊆ primeSubseq S := by
  rw [nSieve_eq_primeSubseq_sdiff]
  exact primeSubseq_mono Set.sdiff_subset

/-- Every element of $\lfloor \underline{S} \rfloor$ is prime. -/
theorem nSieve_subset_primeSet (S : Set ℕ) : nSieve S ⊆ primeSet :=
  (nSieve_subset_primeSubseq S).trans (primeSubseq_subset_primeSet S)

/-- Every element of $\lfloor \underline{S} \rfloor$ is a positive integer. -/
theorem nSieve_subset_posNatSet (S : Set ℕ) : nSieve S ⊆ posNatSet :=
  (nSieve_subset_primeSet S).trans primeSet_subset_posNatSet

@[simp]
theorem notMem_nSieve_of_not_prime {S : Set ℕ} {n : ℕ} (h : ¬ n.Prime) : n ∉ nSieve S :=
  fun hn ↦ h (mem_primeSet.mp (nSieve_subset_primeSet S hn))

@[simp]
theorem zero_notMem_nSieve (S : Set ℕ) : 0 ∉ nSieve S :=
  notMem_nSieve_of_not_prime Nat.not_prime_zero

@[simp]
theorem one_notMem_nSieve (S : Set ℕ) : 1 ∉ nSieve S :=
  notMem_nSieve_of_not_prime Nat.not_prime_one

@[simp]
theorem nSieve_empty : nSieve ∅ = ∅ := by
  rw [nSieve_eq_primeSubseq_sdiff, Set.empty_sdiff, primeSubseq_empty]

/-- For every positive index $n \ge 1$, the $n$-th prime $p_n$ belongs to
$\lfloor \underline{S} \rfloor$ if and only if $n \in S$ and
$n \notin \lfloor \underline{S} \rfloor$. -/
@[simp, grind =]
theorem oneIndexedPrime_mem_nSieve_iff {S : Set ℕ} {n : ℕ} (hn : 1 ≤ n) :
    oneIndexedPrime n ∈ nSieve S ↔ n ∈ S ∧ n ∉ nSieve S := by
  rw [mem_nSieve_iff, oneIndexedPrime_mem_primeSubseq_iff hn, Set.mem_sdiff]

/-- Uniqueness characterization of the N-sieve: `nSieve S` is the unique set
$E \subseteq \mathbb{N}$ satisfying $E = \mathbb{P}_{S \setminus E}$. -/
theorem nSieve_unique {S E : Set ℕ} (hE : E = primeSubseq (S \ E)) : E = nSieve S := by
  ext p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    have hpE : p ∈ E ↔ p.Prime ∧ Nat.primeCounting p ∈ S ∧ Nat.primeCounting p ∉ E := by
      conv_lhs => rw [hE]
      rw [mem_primeSubseq_iff_primeCounting, Set.mem_sdiff]
    rw [hpE, mem_nSieve_iff_primeCounting]
    by_cases hp : p.Prime
    · have hlt : Nat.primeCounting p < p := primeCounting_lt_self_of_prime hp
      rw [ih (Nat.primeCounting p) hlt]
    · simp [hp]

/-- When $\mathbb{P}_S \subseteq S$, the N-sieve $\lfloor \underline{S} \rfloor$ partitions $S$ into
the retained subscript set $S \setminus \lfloor \underline{S} \rfloor$ and its prime-indexed image
$\lfloor \underline{S} \rfloor = \mathbb{P}_{S \setminus \lfloor \underline{S} \rfloor}$. -/
theorem sdiff_nSieve_partition {S : Set ℕ} (hS : primeSubseq S ⊆ S) :
    S = (S \ nSieve S) ∪ nSieve S ∧
    (S \ nSieve S) ∩ nSieve S = ∅ ∧
    primeSubseq (S \ nSieve S) = nSieve S := by
  have hnS : nSieve S ⊆ S := (nSieve_subset_primeSubseq S).trans hS
  exact ⟨(Set.sdiff_union_of_subset hnS).symm, Set.sdiff_inter_self,
    (nSieve_eq_primeSubseq_sdiff S).symm⟩

/-- Any self-indexing partition $S = J \cup \mathbb{P}_J$ with $J \cap \mathbb{P}_J = \emptyset$ is
uniquely given by $J = S \setminus \lfloor \underline{S} \rfloor$ and
$\mathbb{P}_J = \lfloor \underline{S} \rfloor$. -/
theorem eq_sdiff_nSieve_of_partition {S J : Set ℕ}
    (hU : S = J ∪ primeSubseq J) (hI : J ∩ primeSubseq J = ∅) :
    J = S \ nSieve S ∧ primeSubseq J = nSieve S := by
  have hJsdiff : J = S \ primeSubseq J := by
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · intro hxJ
      refine ⟨hU ▸ Or.inl hxJ, fun hxPJ ↦ ?_⟩
      have hmem : x ∈ (∅ : Set ℕ) := hI ▸ ⟨hxJ, hxPJ⟩
      exact hmem
    · rintro ⟨hxS, hxNotPJ⟩
      rw [hU, Set.mem_union] at hxS
      exact hxS.resolve_right hxNotPJ
  have hPJ : primeSubseq J = nSieve S :=
    nSieve_unique (by conv_lhs => rw [hJsdiff])
  exact ⟨by rwa [hPJ] at hJsdiff, hPJ⟩

/-! ### Computable decidability of N-sieve membership -/

/-- Membership in `posNatSet` is decidable. -/
instance instDecidablePredMemPosNatSet : DecidablePred (· ∈ posNatSet) :=
  fun n ↦ decidable_of_iff' (1 ≤ n) mem_posNatSet

/-- Membership in `primeSet` is decidable. -/
instance instDecidablePredMemPrimeSet : DecidablePred (· ∈ primeSet) :=
  fun p ↦ decidable_of_iff' p.Prime mem_primeSet

/-- Membership in `nSieve S` is decidable whenever membership in $S$ is decidable. -/
instance instDecidablePredMemNSieve (S : Set ℕ) [DecidablePred (· ∈ S)] :
    DecidablePred (· ∈ nSieve S)
  | p =>
    if hp : p.Prime then
      have : Nat.primeCounting p < p := primeCounting_lt_self_of_prime hp
      match instDecidablePredMemNSieve S (Nat.primeCounting p),
          inferInstanceAs (Decidable (Nat.primeCounting p ∈ S)) with
      | isFalse hnot, isTrue hmem =>
        isTrue (mem_nSieve_iff_primeCounting.mpr ⟨hp, hmem, hnot⟩)
      | isTrue hmem', _ =>
        isFalse fun h ↦ (mem_nSieve_iff_primeCounting.mp h).2.2 hmem'
      | _, isFalse hnotS =>
        isFalse fun h ↦ hnotS (mem_nSieve_iff_primeCounting.mp h).2.1
    else
      isFalse (notMem_nSieve_of_not_prime hp)
termination_by p => p

/-! ### Step-by-step sequential N-sieve algorithm -/

private lemma exists_mem_notMem_finset {S : Set ℕ} (hInf : S.Infinite) (used : Finset ℕ) :
    ∃ n : ℕ, n ∈ S ∧ n ∉ used := by
  obtain ⟨n, hnS, hnU⟩ := (hInf.sdiff used.finite_toSet).nonempty
  exact ⟨n, hnS, Finset.mem_coe.not.mp hnU⟩

private noncomputable def leastUnused (S : Set ℕ) (hInf : S.Infinite) (used : Finset ℕ) : ℕ :=
  @Nat.find (fun n ↦ n ∈ S ∧ n ∉ used) (Classical.decPred _) (exists_mem_notMem_finset hInf used)

private lemma leastUnused_spec {S : Set ℕ} (hInf : S.Infinite) (used : Finset ℕ) :
    leastUnused S hInf used ∈ S ∧ leastUnused S hInf used ∉ used :=
  @Nat.find_spec (fun n ↦ n ∈ S ∧ n ∉ used) (Classical.decPred _)
    (exists_mem_notMem_finset hInf used)

private lemma leastUnused_min {S : Set ℕ} (hInf : S.Infinite) (used : Finset ℕ) {k : ℕ}
    (hk : k < leastUnused S hInf used) (hkS : k ∈ S) : k ∈ used := by
  have hnot : ¬ (k ∈ S ∧ k ∉ used) :=
    @Nat.find_min (fun n ↦ n ∈ S ∧ n ∉ used) (Classical.decPred _)
      (exists_mem_notMem_finset hInf used) k hk
  by_contra hku
  exact hnot ⟨hkS, hku⟩

private lemma leastUnused_le {S : Set ℕ} (hInf : S.Infinite) (used : Finset ℕ) {k : ℕ}
    (hkS : k ∈ S) (hku : k ∉ used) : leastUnused S hInf used ≤ k :=
  @Nat.find_min' (fun n ↦ n ∈ S ∧ n ∉ used) (Classical.decPred _)
    (exists_mem_notMem_finset hInf used) k ⟨hkS, hku⟩

/-- Cumulative finite state `(selected, eliminated)` of the sequential N-sieve on an infinite subset
$S \subseteq \mathbb{N}$ after $m$ steps: the first component stores the $m$ subscripts selected so
far, and the second component stores the $m$ prime terms $p_{s_k}$ generated and eliminated so
far. -/
noncomputable def nSieveState (S : Set ℕ) (hInf : S.Infinite) : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | m + 1 =>
    let pair := nSieveState S hInf m
    let s := leastUnused S hInf (pair.1 ∪ pair.2)
    (insert s pair.1, insert (oneIndexedPrime s) pair.2)

/-- The subscript $s_m \in S$ selected at step $m$ of the sequential N-sieve on an infinite subset
$S \subseteq \mathbb{N}$: the least element of $S$ not yet selected or eliminated prior to step
$m$. -/
noncomputable def nSieveSubscript (S : Set ℕ) (hInf : S.Infinite) (m : ℕ) : ℕ :=
  leastUnused S hInf ((nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2)

/-- The prime term $p_{s_m}$ generated and eliminated (circled) at step $m$ of the sequential
N-sieve on an infinite subset $S \subseteq \mathbb{N}$. -/
noncomputable def nSieveTerm (S : Set ℕ) (hInf : S.Infinite) (m : ℕ) : ℕ :=
  oneIndexedPrime (nSieveSubscript S hInf m)

theorem nSieveTerm_def (S : Set ℕ) (hInf : S.Infinite) (m : ℕ) :
    nSieveTerm S hInf m = oneIndexedPrime (nSieveSubscript S hInf m) := by rfl

@[simp, grind =]
theorem nSieveState_zero (S : Set ℕ) (hInf : S.Infinite) :
    nSieveState S hInf 0 = (∅, ∅) := by rfl

@[simp, grind =]
theorem nSieveState_succ (S : Set ℕ) (hInf : S.Infinite) (m : ℕ) :
    nSieveState S hInf (m + 1) =
      (insert (nSieveSubscript S hInf m) (nSieveState S hInf m).1,
       insert (nSieveTerm S hInf m) (nSieveState S hInf m).2) := by rfl

theorem nSieveState_def (S : Set ℕ) (hInf : S.Infinite) (m : ℕ) :
    nSieveState S hInf m = match m with
      | 0 => (∅, ∅)
      | k + 1 =>
        (insert (nSieveSubscript S hInf k) (nSieveState S hInf k).1,
         insert (nSieveTerm S hInf k) (nSieveState S hInf k).2) := by
  cases m <;> rfl

/-- Every subscript selected by the sequential N-sieve belongs to $S$. -/
theorem nSieveSubscript_mem {S : Set ℕ} (hInf : S.Infinite) (m : ℕ) :
    nSieveSubscript S hInf m ∈ S :=
  (leastUnused_spec hInf ((nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2)).1

/-- The subscript selected at step $m$ lies outside the union of previously selected subscripts and
previously eliminated terms. -/
theorem nSieveSubscript_notMem_state {S : Set ℕ} (hInf : S.Infinite) (m : ℕ) :
    nSieveSubscript S hInf m ∉ (nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2 :=
  (leastUnused_spec hInf ((nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2)).2

/-- Every element of $S$ strictly smaller than `nSieveSubscript S hInf m` has already been selected
or eliminated before step $m$. -/
theorem nSieveSubscript_min {S : Set ℕ} (hInf : S.Infinite) (m : ℕ) {k : ℕ}
    (hk : k < nSieveSubscript S hInf m) (hkS : k ∈ S) :
    k ∈ (nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2 :=
  leastUnused_min hInf ((nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2) hk hkS

/-- Defining minimal-unused characterization of `nSieveSubscript S hInf m`. -/
theorem nSieveSubscript_eq_iff {S : Set ℕ} (hInf : S.Infinite) {m s : ℕ} :
    nSieveSubscript S hInf m = s ↔
      s ∈ S ∧
      s ∉ (nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2 ∧
      ∀ k < s, k ∈ S → k ∈ (nSieveState S hInf m).1 ∪ (nSieveState S hInf m).2 := by
  constructor
  · rintro rfl
    exact ⟨nSieveSubscript_mem hInf m, nSieveSubscript_notMem_state hInf m,
      fun _ hk hkS ↦ nSieveSubscript_min hInf m hk hkS⟩
  · rintro ⟨hsS, hsNot, hsMin⟩
    apply le_antisymm
    · exact leastUnused_le hInf _ hsS hsNot
    · by_contra hlt
      exact nSieveSubscript_notMem_state hInf m
        (hsMin _ (Nat.lt_of_not_ge hlt) (nSieveSubscript_mem hInf m))

/-- An element belongs to the selected-subscripts component after $m$ steps if and only if it was
chosen at some step $k < m$. -/
theorem mem_fst_nSieveState_iff {S : Set ℕ} (hInf : S.Infinite) {m x : ℕ} :
    x ∈ (nSieveState S hInf m).1 ↔ ∃ k < m, nSieveSubscript S hInf k = x := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [nSieveState_succ, Finset.mem_insert, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Or.inr rfl, rfl⟩
      · exact ⟨j, Or.inl hj, rfl⟩
    · rintro ⟨j, hj | rfl, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl rfl

/-- An element belongs to the eliminated-terms component after $m$ steps if and only if it was
generated at some step $k < m$. -/
theorem mem_snd_nSieveState_iff {S : Set ℕ} (hInf : S.Infinite) {m x : ℕ} :
    x ∈ (nSieveState S hInf m).2 ↔ ∃ k < m, nSieveTerm S hInf k = x := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [nSieveState_succ, Finset.mem_insert, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Or.inr rfl, rfl⟩
      · exact ⟨j, Or.inl hj, rfl⟩
    · rintro ⟨j, hj | rfl, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl rfl

/-- The sequence of subscripts selected by the sequential N-sieve is strictly increasing. -/
theorem nSieveSubscript_strictMono {S : Set ℕ} (hInf : S.Infinite) :
    StrictMono (nSieveSubscript S hInf) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  by_contra! hle
  have hmem_next : nSieveSubscript S hInf (m + 1) ∈
      (nSieveState S hInf (m + 1)).1 ∪ (nSieveState S hInf (m + 1)).2 := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, nSieveState_succ]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · have hprev := nSieveSubscript_min hInf m hlt (nSieveSubscript_mem hInf (m + 1))
      rw [nSieveState_succ]
      rcases Finset.mem_union.mp hprev with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
  exact nSieveSubscript_notMem_state hInf (m + 1) hmem_next

/-- The sequence of prime terms generated by the sequential N-sieve is strictly increasing. -/
theorem nSieveTerm_strictMono {S : Set ℕ} (hInf : S.Infinite) :
    StrictMono (nSieveTerm S hInf) :=
  oneIndexedPrime_strictMono.comp (nSieveSubscript_strictMono hInf)

/-- When $S \subseteq \mathrm{posNatSet}$, every subscript selected by the sequential N-sieve is at
least $1$. -/
theorem one_le_nSieveSubscript {S : Set ℕ} (hS : S ⊆ posNatSet) (hInf : S.Infinite) (m : ℕ) :
    1 ≤ nSieveSubscript S hInf m :=
  mem_posNatSet.mp (hS (nSieveSubscript_mem hInf m))

/-- When $S \subseteq \mathrm{posNatSet}$, every term generated by the sequential N-sieve is prime.
-/
theorem prime_nSieveTerm {S : Set ℕ} (hS : S ⊆ posNatSet) (hInf : S.Infinite) (m : ℕ) :
    (nSieveTerm S hInf m).Prime :=
  prime_oneIndexedPrime (one_le_nSieveSubscript hS hInf m)

/-- When $S \subseteq \mathrm{posNatSet}$, each selected subscript is strictly smaller than the
prime term it generates: $s_m < p_{s_m}$. -/
theorem nSieveSubscript_lt_nSieveTerm {S : Set ℕ} (hS : S ⊆ posNatSet) (hInf : S.Infinite)
    (m : ℕ) : nSieveSubscript S hInf m < nSieveTerm S hInf m :=
  lt_oneIndexedPrime (one_le_nSieveSubscript hS hInf m)

private lemma subset_range_nSieveSubscript_union_nSieveTerm {S : Set ℕ} (hInf : S.Infinite) :
    S ⊆ Set.range (nSieveSubscript S hInf) ∪ Set.range (nSieveTerm S hInf) := by
  intro x hxS
  have hle : x + 1 ≤ nSieveSubscript S hInf (x + 1) :=
    (nSieveSubscript_strictMono hInf).id_le (x + 1)
  have hlt : x < nSieveSubscript S hInf (x + 1) := by omega
  have hmem := nSieveSubscript_min hInf (x + 1) hlt hxS
  rcases Finset.mem_union.mp hmem with h1 | h2
  · obtain ⟨k, -, rfl⟩ := (mem_fst_nSieveState_iff hInf).mp h1
    exact Or.inl ⟨k, rfl⟩
  · obtain ⟨k, -, rfl⟩ := (mem_snd_nSieveState_iff hInf).mp h2
    exact Or.inr ⟨k, rfl⟩

private lemma disjoint_range_nSieveSubscript_nSieveTerm {S : Set ℕ} (hS : S ⊆ posNatSet)
    (hInf : S.Infinite) :
    Disjoint (Set.range (nSieveSubscript S hInf)) (Set.range (nSieveTerm S hInf)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨m, rfl⟩ ⟨k, hk⟩
  rcases lt_or_ge k m with hkm | hmk
  · have hmem2 : nSieveSubscript S hInf m ∈ (nSieveState S hInf m).2 :=
      (mem_snd_nSieveState_iff hInf).mpr ⟨k, hkm, hk⟩
    exact nSieveSubscript_notMem_state hInf m (Finset.mem_union_right _ hmem2)
  · have hmono : nSieveSubscript S hInf m ≤ nSieveSubscript S hInf k :=
      (nSieveSubscript_strictMono hInf).monotone hmk
    have hlt : nSieveSubscript S hInf k < nSieveTerm S hInf k :=
      nSieveSubscript_lt_nSieveTerm hS hInf k
    omega

private lemma range_nSieveSubscript_eq_sdiff_range_nSieveTerm {S : Set ℕ} (hS : S ⊆ posNatSet)
    (hInf : S.Infinite) :
    Set.range (nSieveSubscript S hInf) = S \ Set.range (nSieveTerm S hInf) := by
  have hdisj := disjoint_range_nSieveSubscript_nSieveTerm hS hInf
  ext x
  simp only [Set.mem_sdiff]
  constructor
  · rintro hxR
    refine ⟨?_, Set.disjoint_left.mp hdisj hxR⟩
    rcases hxR with ⟨m, rfl⟩
    exact nSieveSubscript_mem hInf m
  · rintro ⟨hxS, hxNotT⟩
    exact (subset_range_nSieveSubscript_union_nSieveTerm hInf hxS).resolve_right hxNotT

/-- For any infinite subset $S \subseteq \mathrm{posNatSet}$, the prime terms generated by the
sequential N-sieve enumerate `nSieve S` ($\lfloor \underline{S} \rfloor$). -/
theorem range_nSieveTerm_eq_nSieve {S : Set ℕ} (hS : S ⊆ posNatSet) (hInf : S.Infinite) :
    Set.range (nSieveTerm S hInf) = nSieve S := by
  apply nSieve_unique
  rw [← range_nSieveSubscript_eq_sdiff_range_nSieveTerm hS hInf]
  have hRsub : Set.range (nSieveSubscript S hInf) ⊆ posNatSet := by
    rintro _ ⟨m, rfl⟩
    exact hS (nSieveSubscript_mem hInf m)
  rw [primeSubseq_eq_image_of_subset_posNatSet hRsub, ← Set.range_comp]
  rfl

/-- For any infinite subset $S \subseteq \mathrm{posNatSet}$, the subscripts selected by the
sequential N-sieve enumerate $S \setminus \lfloor \underline{S} \rfloor$. -/
theorem range_nSieveSubscript_eq {S : Set ℕ} (hS : S ⊆ posNatSet) (hInf : S.Infinite) :
    Set.range (nSieveSubscript S hInf) = S \ nSieve S := by
  rw [range_nSieveSubscript_eq_sdiff_range_nSieveTerm hS hInf,
    range_nSieveTerm_eq_nSieve hS hInf]

/-! ### Section 3: $\lfloor \underline{\mathbb{N}} \rfloor = \mathbb{P}'$ and $\{1, \dots, 100\}$ -/

/-- Applying the N-sieve to `posNatSet` produces `primeIndexSet`:
$\lfloor \underline{\mathbb{N}} \rfloor = \mathbb{P}'$. -/
theorem nSieve_posNatSet : nSieve posNatSet = primeIndexSet := by
  symm
  apply nSieve_unique
  ext p
  rw [mem_primeIndexSet_iff, mem_primeSubseq_iff_primeCounting, mem_primeSubseq_iff_primeCounting,
    Set.mem_sdiff, mem_posNatSet]
  by_cases hp : p.Prime
  · simp [hp, one_le_primeCounting_of_prime hp]
  · simp [hp]

/-- Membership in `primeIndexSet` ($\mathbb{P}'$) is decidable. -/
instance instDecidablePredMemPrimeIndexSet : DecidablePred (· ∈ primeIndexSet) :=
  fun n ↦ decidable_of_iff (n ∈ nSieve posNatSet) (by rw [nSieve_posNatSet])

/-- The sequential N-sieve on `posNatSet` enumerates `primeIndexSet` ($\mathbb{P}'$). -/
theorem range_nSieveTerm_posNatSet :
    Set.range (nSieveTerm posNatSet posNatSet_infinite) = primeIndexSet :=
  (range_nSieveTerm_eq_nSieve Set.Subset.rfl posNatSet_infinite).trans nSieve_posNatSet

/-- The subscripts selected by the sequential N-sieve on `posNatSet` enumerate
$\mathrm{posNatSet} \setminus \mathbb{P}'$. -/
theorem range_nSieveSubscript_posNatSet :
    Set.range (nSieveSubscript posNatSet posNatSet_infinite) = posNatSet \ primeIndexSet := by
  rw [range_nSieveSubscript_eq Set.Subset.rfl posNatSet_infinite, nSieve_posNatSet]

/-- At step $0$, the sequential N-sieve on `posNatSet` selects subscript $s_0 = 1$. -/
theorem nSieveSubscript_posNatSet_zero :
    nSieveSubscript posNatSet posNatSet_infinite 0 = 1 := by
  rw [nSieveSubscript_eq_iff]
  refine ⟨by simp, by simp, fun k hk1 hkPos ↦ ?_⟩
  rw [mem_posNatSet] at hkPos
  omega

/-- At step $0$, the sequential N-sieve on `posNatSet` outputs and eliminates $p_1 = 2$. -/
theorem nSieveTerm_posNatSet_zero :
    nSieveTerm posNatSet posNatSet_infinite 0 = 2 := by
  rw [nSieveTerm_def, nSieveSubscript_posNatSet_zero, oneIndexedPrime_one]

/-- At step $1$, because $1$ was selected and $2$ was eliminated at step $0$, the sequential N-sieve
on `posNatSet` advances to subscript $s_1 = 3$. -/
theorem nSieveSubscript_posNatSet_one :
    nSieveSubscript posNatSet posNatSet_infinite 1 = 3 := by
  rw [nSieveSubscript_eq_iff, nSieveState_succ, nSieveState_zero,
    nSieveSubscript_posNatSet_zero, nSieveTerm_posNatSet_zero]
  refine ⟨by simp, by decide, fun k hk3 hkPos ↦ ?_⟩
  rw [mem_posNatSet] at hkPos
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> decide

/-- At step $1$, the sequential N-sieve on `posNatSet` outputs and eliminates $p_3 = 5$. -/
theorem nSieveTerm_posNatSet_one :
    nSieveTerm posNatSet posNatSet_infinite 1 = 5 := by
  rw [nSieveTerm_def, nSieveSubscript_posNatSet_one, oneIndexedPrime_three]

private def isPrime100 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n == 2 || n % 2 != 0) && (n == 3 || n % 3 != 0) &&
    (n == 5 || n % 5 != 0) && (n == 7 || n % 7 != 0)

private lemma isPrime100_eq_true_iff {n : ℕ} (hn : n ≤ 100) :
    isPrime100 n = true ↔ n.Prime := by
  simp only [isPrime100, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨⟨⟨hn2, h2⟩, h3⟩, h5⟩, h7⟩
    by_contra hnp
    have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hp_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hp_ne : n.minFac ≠ n := fun heq ↦ hnp (heq ▸ hp_prime)
    have hp_le : n.minFac ≤ 10 := by
      by_contra! hgt
      have : 11 * 11 ≤ n.minFac ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hgt hgt
      omega
    have hp2 : 2 ≤ n.minFac := hp_prime.two_le
    rcases (by omega : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨
        n.minFac = 6 ∨ n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10) with
      h | h | h | h | h | h | h | h | h
    · rw [h] at hp_dvd hp_ne
      exact h2.elim (fun h' ↦ hp_ne h'.symm) (fun h' ↦ h' hp_dvd)
    · rw [h] at hp_dvd hp_ne
      exact h3.elim (fun h' ↦ hp_ne h'.symm) (fun h' ↦ h' hp_dvd)
    · exact absurd (h ▸ hp_prime : Nat.Prime 4) (by decide)
    · rw [h] at hp_dvd hp_ne
      exact h5.elim (fun h' ↦ hp_ne h'.symm) (fun h' ↦ h' hp_dvd)
    · exact absurd (h ▸ hp_prime : Nat.Prime 6) (by decide)
    · rw [h] at hp_dvd hp_ne
      exact h7.elim (fun h' ↦ hp_ne h'.symm) (fun h' ↦ h' hp_dvd)
    · exact absurd (h ▸ hp_prime : Nat.Prime 8) (by decide)
    · exact absurd (h ▸ hp_prime : Nat.Prime 9) (by decide)
    · exact absurd (h ▸ hp_prime : Nat.Prime 10) (by decide)
  · intro hp
    have check_q : ∀ q : ℕ, q.Prime → n = q ∨ ¬ q ∣ n := fun q hq ↦ by
      by_cases hdvd : q ∣ n
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm
      · exact Or.inr hdvd
    exact ⟨⟨⟨⟨hp.two_le, check_q 2 Nat.prime_two⟩, check_q 3 Nat.prime_three⟩,
      check_q 5 Nat.prime_five⟩, check_q 7 Nat.prime_seven⟩

private def countPrime100 : ℕ → ℕ
  | 0 => 0
  | k + 1 => countPrime100 k + if isPrime100 k then 1 else 0

private lemma countPrime100_eq_count {m : ℕ} (hm : m ≤ 101) :
    countPrime100 m = Nat.count Nat.Prime m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [countPrime100, ih (by omega), Nat.count_succ]
    have hk : isPrime100 k = true ↔ k.Prime := isPrime100_eq_true_iff (by omega)
    by_cases hp : k.Prime
    · simp [hk.mpr hp, hp]
    · have hfalse : isPrime100 k = false := Bool.eq_false_iff.mpr (hk.not.mpr hp)
      simp [hfalse, hp]

private lemma countPrime100_succ_eq_primeCounting {p : ℕ} (hp : p ≤ 100) :
    countPrime100 (p + 1) = Nat.primeCounting p := by
  rw [countPrime100_eq_count (by omega), Nat.primeCounting, Nat.primeCounting']

private def sieve100Fuel : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p => isPrime100 p && !sieve100Fuel fuel (countPrime100 (p + 1))

private lemma sieve100Fuel_eq_true_iff (fuel p : ℕ) (hfuel : p ≤ fuel) (hp100 : p ≤ 100) :
    sieve100Fuel fuel p = true ↔ p ∈ primeIndexSet := by
  rw [← nSieve_posNatSet]
  induction fuel generalizing p with
  | zero =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hfuel
    simp [sieve100Fuel]
  | succ k ih =>
    simp only [sieve100Fuel, Bool.and_eq_true, Bool.not_eq_true']
    rw [isPrime100_eq_true_iff hp100, countPrime100_succ_eq_primeCounting hp100,
      mem_nSieve_iff_primeCounting, mem_posNatSet]
    by_cases hp : p.Prime
    · have hlt : Nat.primeCounting p < p := primeCounting_lt_self_of_prime hp
      have hrec : sieve100Fuel k (Nat.primeCounting p) = false ↔
          Nat.primeCounting p ∉ nSieve posNatSet := by
        rw [← Bool.not_eq_true, ih (Nat.primeCounting p) (by omega) (by omega)]
      have hpos : 1 ≤ Nat.primeCounting p := one_le_primeCounting_of_prime hp
      rw [hrec]
      tauto
    · simp [hp]

/-- The elements of `{1, ..., 100}` belonging to `primeIndexSet` ($\mathbb{P}'$) are precisely the
$19$ circled primes in $\{1, \dots, 100\}$. -/
theorem table_nSieve_posNatSet_100 :
    (Finset.Icc 1 100).filter (fun n ↦ n ∈ primeIndexSet) =
      ({2, 5, 7, 13, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 97} : Finset ℕ) := by
  have hcongr :
      (Finset.Icc 1 100).filter (fun n ↦ n ∈ primeIndexSet) =
        (Finset.Icc 1 100).filter (fun n ↦ sieve100Fuel 100 n = true) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    have hn100 : n ≤ 100 := (Finset.mem_Icc.mp hn).2
    exact (sieve100Fuel_eq_true_iff 100 n hn100 hn100).symm
  rw [hcongr]
  decide

/-- The elements of `{1, ..., 100}` eliminated by the N-sieve on `posNatSet` are the $19$ circled
primes in $\{1, \dots, 100\}$. -/
theorem table_nSieve_posNatSet_100' :
    (Finset.Icc 1 100).filter (fun n ↦ n ∈ nSieve posNatSet) =
      ({2, 5, 7, 13, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 97} : Finset ℕ) := by
  rw [← table_nSieve_posNatSet_100]
  refine Finset.filter_congr fun n _ ↦ ?_
  rw [nSieve_posNatSet]

/-! ### Section 4: $\lfloor \underline{\mathbb{P}} \rfloor = \mathbb{P}''$ -/

/-- Applying the N-sieve to the set of all primes $\mathbb{P}$ produces `primeComplementSet`:
$\lfloor \underline{\mathbb{P}} \rfloor = \mathbb{P}'' = \mathbb{P}_I$. -/
theorem nSieve_primeSet : nSieve primeSet = primeComplementSet := by
  symm
  apply nSieve_unique
  rw [← primeIndexSet_eq_sdiff, primeComplementSet_def]

/-- Membership in `primeComplementSet` ($\mathbb{P}''$) is decidable. -/
instance instDecidablePredMemPrimeComplementSet : DecidablePred (· ∈ primeComplementSet) :=
  fun n ↦ decidable_of_iff (n ∈ nSieve primeSet) (by rw [nSieve_primeSet])

/-- The sequential N-sieve on `primeSet` enumerates `primeComplementSet` ($\mathbb{P}''$). -/
theorem range_nSieveTerm_primeSet :
    Set.range (nSieveTerm primeSet primeSet_infinite) = primeComplementSet :=
  (range_nSieveTerm_eq_nSieve primeSet_subset_posNatSet primeSet_infinite).trans nSieve_primeSet

/-- The subscripts selected by the sequential N-sieve on `primeSet` enumerate `primeIndexSet`
($\mathbb{P}' = \mathbb{P} \setminus \mathbb{P}''$). -/
theorem range_nSieveSubscript_primeSet :
    Set.range (nSieveSubscript primeSet primeSet_infinite) = primeIndexSet := by
  rw [range_nSieveSubscript_eq primeSet_subset_posNatSet primeSet_infinite, nSieve_primeSet,
    ← primeIndexSet_eq_sdiff]

/-- At step $0$, the sequential N-sieve on `primeSet` selects subscript $s_0 = 2$. -/
theorem nSieveSubscript_primeSet_zero :
    nSieveSubscript primeSet primeSet_infinite 0 = 2 := by
  rw [nSieveSubscript_eq_iff]
  refine ⟨mem_primeSet.mpr Nat.prime_two, by simp, fun k hk2 hkPrime ↦ ?_⟩
  have hk_two_le : 2 ≤ k := (mem_primeSet.mp hkPrime).two_le
  omega

/-- At step $0$, the sequential N-sieve on `primeSet` outputs and eliminates $p_2 = 3$. -/
theorem nSieveTerm_primeSet_zero :
    nSieveTerm primeSet primeSet_infinite 0 = 3 := by
  rw [nSieveTerm_def, nSieveSubscript_primeSet_zero, oneIndexedPrime_two]

/-- At step $1$, because $2$ was selected and $3$ was eliminated at step $0$, the sequential N-sieve
on `primeSet` advances to subscript $s_1 = 5$. -/
theorem nSieveSubscript_primeSet_one :
    nSieveSubscript primeSet primeSet_infinite 1 = 5 := by
  rw [nSieveSubscript_eq_iff, nSieveState_succ, nSieveState_zero,
    nSieveSubscript_primeSet_zero, nSieveTerm_primeSet_zero]
  refine ⟨mem_primeSet.mpr Nat.prime_five, by decide, fun k hk5 hkPrime ↦ ?_⟩
  rw [mem_primeSet] at hkPrime
  have hk2 : 2 ≤ k := hkPrime.two_le
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl
  · decide
  · decide
  · exact absurd hkPrime (by decide)

/-- At step $1$, the sequential N-sieve on `primeSet` outputs and eliminates $p_5 = 11$. -/
theorem nSieveTerm_primeSet_one :
    nSieveTerm primeSet primeSet_infinite 1 = 11 := by
  rw [nSieveTerm_def, nSieveSubscript_primeSet_one, oneIndexedPrime_five]

/-- The elements of `{1, ..., 70}` eliminated by the N-sieve on `primeSet` are
`{3, 11, 17, 41, 67}`. -/
theorem table_nSieve_primeSet_70 :
    (Finset.Icc 1 70).filter (fun n ↦ n ∈ nSieve primeSet) =
      ({3, 11, 17, 41, 67} : Finset ℕ) := by
  have hcongr :
      (Finset.Icc 1 70).filter (fun n ↦ n ∈ nSieve primeSet) =
        (Finset.Icc 1 70).filter (fun n ↦ (isPrime100 n && !sieve100Fuel 70 n) = true) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    have hn70 : n ≤ 70 := (Finset.mem_Icc.mp hn).2
    have hn100 : n ≤ 100 := by omega
    rw [nSieve_primeSet, primeComplementSet_eq_sdiff, Set.mem_sdiff, mem_primeSet,
      ← isPrime100_eq_true_iff hn100, ← sieve100Fuel_eq_true_iff 70 n hn70 hn100]
    simp
  rw [hcongr]
  decide

/-- The N-sieve of the positive integers is the complement in $\mathbb{P}$ of the N-sieve of the
primes: $\lfloor \underline{\mathbb{N}} \rfloor =
\mathbb{P} \setminus \lfloor \underline{\mathbb{P}} \rfloor$. -/
theorem nSieve_posNatSet_eq_primeSet_sdiff_nSieve_primeSet :
    nSieve posNatSet = primeSet \ nSieve primeSet := by
  rw [nSieve_posNatSet, nSieve_primeSet, primeIndexSet_eq_sdiff]

end Nat

end Papers.arxiv_2108_04662
