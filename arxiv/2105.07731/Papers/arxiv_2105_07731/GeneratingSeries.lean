module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Kartun-Giles, Kostas Koufos,
   Nicolas Privault, "Connectivity of 1d random geometric graphs", arXiv:2105.07731 (v2),
   https://arxiv.org/abs/2105.07731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Series, Restricted Integer Partitions, and $q$-Binomial Identities

This module formalizes under standard Lean axioms the formal power series machinery, restricted
integer partition generating functions, Gaussian $q$-binomial identities, and negative-binomial
finite product expansions used in the connectivity analysis of one-dimensional random geometric
graphs (`arXiv:2105.07731v2`).

## Main declarations

- `Papers.arxiv_2105_07731.coeffExtract`, `Papers.arxiv_2105_07731.coeffExtract_mk`:
  the linear coefficient extraction operator $[u^n] A(u) = a_n$ on formal power series `R⟦X⟧`.
- `Papers.arxiv_2105_07731.partitionCount`, `Papers.arxiv_2105_07731.partsPartitionCount`,
  `Papers.arxiv_2105_07731.restrictedPartitions`,
  `Papers.arxiv_2105_07731.restrictedPartitionCount`:
  the classical partition function $p(n)$, exact-part partition count $p(n, r)$, finite set of
  $S$-restricted $r$-part partitions of $n$, and $p_S(n, r)$.
- `Papers.arxiv_2105_07731.partsPartitionCount_eq_zero_of_lt`,
  `Papers.arxiv_2105_07731.restrictedPartitionCount_eq_zero_of_gt_max`,
  `Papers.arxiv_2105_07731.partsPartitionCount_eq_restrictedPartitionCount_of_le`:
  structural bounds and exact agreement between $p(n, r)$ and $p_{\{1, \dots, N\}}(n, r)$ for
  $n \le N$.
- `Papers.arxiv_2105_07731.coeff_prod_one_sub_X_pow_invOfUnit`,
  `Papers.arxiv_2105_07731.hasProd_euler_partition_series`,
  `Papers.arxiv_2105_07731.coeffExtract_bivariate_parts_series`,
  `Papers.arxiv_2105_07731.coeff_coeffExtract_bivariate_parts_series`:
  Euler's univariate partition generating series (both finite-product coefficient stabilization and
  infinite product in the coefficient-wise topology) and the bivariate exact-part generating
  series.
- `Papers.arxiv_2105_07731.coeffExtract_restricted_partition_series`,
  `Papers.arxiv_2105_07731.coeffExtract_restricted_partition_series_field`,
  `Papers.arxiv_2105_07731.counterexample_restricted_partition_lower_limit_with_zero`:
  sharp bivariate and specialized restricted partition generating functions summing from $n = 0$
  to $r \max S$, together with a counterexample to starting the sum at $n = r$ when $0 \in S$.
- `Papers.arxiv_2105_07731.qBinom_mul_prod_Icc_eq_prod_range`,
  `Papers.arxiv_2105_07731.qBinom_eq_prod_div_prod`,
  `Papers.arxiv_2105_07731.coeffExtract_prod_one_sub_q_pow_invOfUnit`,
  `Papers.arxiv_2105_07731.coeffExtract_prod_one_sub_q_pow_inv`,
  `Papers.arxiv_2105_07731.qBinom_eq_sum_restrictedPartitionCount`:
  rational product formula for $\binom{m}{r}_q$, Cauchy's $q$-binomial coefficient extraction
  identity, and the restricted-partition expansion of $\binom{m_1 + m_2}{m_1}_q$.
- `Papers.arxiv_2105_07731.geomInvSeries`,
  `Papers.arxiv_2105_07731.coeff_geomInvSeries_pow`,
  `Papers.arxiv_2105_07731.coeff_one_sub_C_mul_X_invOfUnit_pow`,
  `Papers.arxiv_2105_07731.coeff_one_sub_C_mul_X_pow_inv`,
  `Papers.arxiv_2105_07731.instFintypeTupleSum`,
  `Papers.arxiv_2105_07731.coeffExtract_prod_geomInvSeries_poly`,
  `Papers.arxiv_2105_07731.coeffExtract_prod_negBinom_poly`,
  `Papers.arxiv_2105_07731.coeffExtract_prod_negBinom_field`,
  `Papers.arxiv_2105_07731.one_le_constantCoeff_coeffExtract_prod_geomInvSeries_nat`,
  `Papers.arxiv_2105_07731.one_le_constantCoeff_coeffExtract_prod_negBinom_int`:
  semiring and commutative-ring negative-binomial power series expansions, bivariate and
  field-specialized finite product coefficient extraction formulas, and constant-term positivity
  over both `ℕ[X]` and `ℤ[X]` when $S_0 = 0$.

## Source correspondence

- `1d.tex`, Sections 2.2--2.3 (Theorem 2, Eq. (2.7), `1d.tex:242-251`; Corollary 2, Eq. (2.9),
  `1d.tex:263-268`): `coeffExtract_prod_one_sub_q_pow_inv`, `coeffExtract_prod_negBinom_field`.
- `1d.tex`, Section 3.3, Eqs. (3.15)--(3.20) (`1d.tex:428-458`): `coeffExtract`, `coeffExtract_mk`,
  `partitionCount`, `partsPartitionCount`, `restrictedPartitions`, `restrictedPartitionCount`,
  `coeff_prod_one_sub_X_pow_invOfUnit`, `hasProd_euler_partition_series`,
  `coeffExtract_bivariate_parts_series`, `coeff_coeffExtract_bivariate_parts_series`,
  `coeffExtract_restricted_partition_series`, `coeffExtract_restricted_partition_series_field`.
- `1d.tex`, Section 3.3, Eqs. (3.21)--(3.22) (`1d.tex:459-469`):
  `qBinom_mul_prod_Icc_eq_prod_range`, `qBinom_eq_prod_div_prod`,
  `coeffExtract_prod_one_sub_q_pow_invOfUnit`, `qBinom_eq_sum_restrictedPartitionCount`.
- `1d.tex`, Section 4.2, Eqs. (4.10)--(4.12) (`1d.tex:629-643`): `geomInvSeries`,
  `coeff_geomInvSeries_pow`, `coeff_one_sub_C_mul_X_invOfUnit_pow`,
  `coeff_one_sub_C_mul_X_pow_inv`, `coeffExtract_prod_geomInvSeries_poly`,
  `coeffExtract_prod_negBinom_poly`, `coeffExtract_prod_negBinom_field`,
  `one_le_constantCoeff_coeffExtract_prod_geomInvSeries_nat`,
  `one_le_constantCoeff_coeffExtract_prod_negBinom_int`.

## Formalization Notes

- In Section 3.3, Eq. (3.20) (`1d.tex:453-458`) states the inner sum for $p_S(n, r)$ with lower
  index $n = r$. When $0 \in S$ (as occurs immediately in Eq. (3.22) with
  $S = \{0, 1, \dots, m_1\}$ and throughout Section 4.2 where $S_0(\Pi) = 0$), partitions using
  zero parts can have total sum $0 \le n < r$, so the sharp lower index is $n = 0$; see
  `counterexample_restricted_partition_lower_limit_with_zero` and
  `coeffExtract_restricted_partition_series`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2105_07731

/-! ### 1. Coefficient Extraction Operator -/

/-- The linear coefficient extraction operator $[u^n]$ on formal power series `R⟦X⟧`, returning
the degree-`n` coefficient of a series. -/
noncomputable def coeffExtract (R : Type*) [Semiring R] (n : ℕ) : R⟦X⟧ →ₗ[R] R :=
  PowerSeries.coeff n

/-- Explicit unfolding of `coeffExtract` as `PowerSeries.coeff n`. -/
theorem coeffExtract_def (R : Type*) [Semiring R] (n : ℕ) :
    coeffExtract R n = PowerSeries.coeff n := by rfl

/-- Applying `coeffExtract R n` to a formal power series `f` extracts `PowerSeries.coeff n f`. -/
@[simp, grind =]
theorem coeffExtract_apply {R : Type*} [Semiring R] (n : ℕ) (f : R⟦X⟧) :
    coeffExtract R n f = PowerSeries.coeff n f := by rfl

/-- Extracting the $n$-th coefficient of $A(u) = \sum_{k \ge 0} a_k u^k$ returns $a_n$. -/
@[grind =]
theorem coeffExtract_mk {R : Type*} [Semiring R] (n : ℕ) (a : ℕ → R) :
    coeffExtract R n (PowerSeries.mk a) = a n :=
  PowerSeries.coeff_mk n a

/-! ### 2. Integer Partitions and Restricted Integer Partitions -/

/-- The classical partition number $p(n)$, counting integer partitions of $n$ into positive
parts. -/
def partitionCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Explicit definition of `partitionCount` as the cardinality of `Nat.Partition n`. -/
theorem partitionCount_def (n : ℕ) :
    partitionCount n = Fintype.card (Nat.Partition n) := by rfl

/-- Evaluation $p(0) = 1$ (the empty partition of $0$). -/
@[simp, grind =]
theorem partitionCount_zero : partitionCount 0 = 1 :=
  Fintype.card_unique

/-- Evaluation $p(1) = 1$. -/
@[simp, grind =]
theorem partitionCount_one : partitionCount 1 = 1 :=
  Fintype.card_unique

/-- The exact-part partition count $p(n, r)$, counting integer partitions of $n$ into exactly $r$
positive parts. -/
def partsPartitionCount (n r : ℕ) : ℕ :=
  (Finset.univ.filter fun P : Nat.Partition n ↦ P.parts.card = r).card

/-- Explicit definition of `partsPartitionCount` via filtering `Nat.Partition n` by part count. -/
theorem partsPartitionCount_def (n r : ℕ) :
    partsPartitionCount n r =
      (Finset.univ.filter fun P : Nat.Partition n ↦ P.parts.card = r).card := by rfl

/-- Evaluation $p(0, 0) = 1$. -/
@[simp, grind =]
theorem partsPartitionCount_zero_zero : partsPartitionCount 0 0 = 1 := by
  rw [partsPartitionCount_def]
  have h : (Finset.univ.filter fun P : Nat.Partition 0 ↦ P.parts.card = 0) = Finset.univ := by
    ext P
    simp
  rw [h, Finset.card_univ, Fintype.card_unique]

private theorem multiset_card_le_sum_of_pos {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) :
    M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a M)
    have hM : M.card ≤ M.sum := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    omega

/-- Since every part of an integer partition is positive, $p(n, r) = 0$ whenever $n < r$. -/
@[simp, grind =]
theorem partsPartitionCount_eq_zero_of_lt {n r : ℕ} (h : n < r) :
    partsPartitionCount n r = 0 := by
  rw [partsPartitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hcard
  have hle : P.parts.card ≤ P.parts.sum := multiset_card_le_sum_of_pos fun _ hx ↦ P.parts_pos hx
  rw [P.parts_sum, hcard] at hle
  omega

/-- For $n \ge 1$, there is no partition of $n$ into $0$ parts, so $p(n, 0) = 0$. -/
@[simp, grind =]
theorem partsPartitionCount_pos_zero {n : ℕ} (hn : 0 < n) :
    partsPartitionCount n 0 = 0 := by
  rw [partsPartitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hcard
  have h0 : P.parts = 0 := Multiset.card_eq_zero.mp hcard
  have hsum := P.parts_sum
  rw [h0, Multiset.sum_zero] at hsum
  omega

/-- Injection of finitely supported multiplicity functions `ℕ →₀ ℕ` into `Multiset ℕ`. -/
def finsuppToMultisetEmb : (ℕ →₀ ℕ) ↪ Multiset ℕ :=
  ⟨Finsupp.toMultiset, Multiset.toFinsupp.symm.injective⟩

/-- Explicit definition of `finsuppToMultisetEmb`. -/
theorem finsuppToMultisetEmb_def :
    finsuppToMultisetEmb = ⟨Finsupp.toMultiset, Multiset.toFinsupp.symm.injective⟩ := by rfl

/-- Explicit unfolding of `finsuppToMultisetEmb` on `f : ℕ →₀ ℕ`. -/
@[simp, grind =]
theorem finsuppToMultisetEmb_apply (f : ℕ →₀ ℕ) :
    finsuppToMultisetEmb f = f.toMultiset := by rfl

/-- The finite set of $S$-restricted $r$-part partitions of $n$, represented as multisets
$M$ of natural numbers of cardinality $r$, all of whose elements belong to $S$, summing to $n$. -/
def restrictedPartitions (S : Finset ℕ) (n r : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.finsuppAntidiag S r).map finsuppToMultisetEmb).filter fun M ↦ M.sum = n

/-- Explicit definition of `restrictedPartitions` via `Finset.finsuppAntidiag` and
`finsuppToMultisetEmb`. -/
theorem restrictedPartitions_def (S : Finset ℕ) (n r : ℕ) :
    restrictedPartitions S n r =
      ((Finset.finsuppAntidiag S r).map finsuppToMultisetEmb).filter fun M ↦ M.sum = n := by rfl

/-- Membership characterization for `restrictedPartitions S n r`: a multiset $M$ belongs to
`restrictedPartitions S n r` if and only if $M$ has cardinality $r$, every element of $M$ belongs
to $S$, and the sum of $M$ is $n$. -/
@[simp, grind =]
theorem mem_restrictedPartitions {S : Finset ℕ} {n r : ℕ} {M : Multiset ℕ} :
    M ∈ restrictedPartitions S n r ↔ M.card = r ∧ (∀ x ∈ M, x ∈ S) ∧ M.sum = n := by
  rw [restrictedPartitions_def, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hsum⟩
    rw [Finset.mem_finsuppAntidiag'] at hf
    refine ⟨?_, ?_, hsum⟩
    · have hc : f.toMultiset.card = f.sum fun _ x ↦ x := Finsupp.card_toMultiset f
      simpa using hc.trans hf.1
    · intro x hx
      have hx' : x ∈ f.support := by simpa using hx
      exact hf.2 hx'
  · rintro ⟨hcard, hmem, hsum⟩
    refine ⟨⟨M.toFinsupp, ?_, ?_⟩, hsum⟩
    · rw [Finset.mem_finsuppAntidiag']
      refine ⟨?_, ?_⟩
      · have hc : (M.toFinsupp.sum fun _ x ↦ x) = M.card := Multiset.toFinsupp_sum_eq M
        exact hc.trans hcard
      · intro x hx
        rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hx
        exact hmem x hx
    · exact Multiset.toFinsupp_toMultiset M

/-- The restricted partition count $p_S(n, r)$, counting multisets of size $r$ with elements in
$S$ whose sum is $n$. -/
def restrictedPartitionCount (S : Finset ℕ) (n r : ℕ) : ℕ :=
  (restrictedPartitions S n r).card

/-- Explicit definition of `restrictedPartitionCount` as the cardinality of
`restrictedPartitions S n r`. -/
theorem restrictedPartitionCount_def (S : Finset ℕ) (n r : ℕ) :
    restrictedPartitionCount S n r = (restrictedPartitions S n r).card := by rfl

/-- At $r = 0$ parts, $p_S(n, 0)$ is $1$ if $n = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem restrictedPartitionCount_zero_right (S : Finset ℕ) (n : ℕ) :
    restrictedPartitionCount S n 0 = if n = 0 then 1 else 0 := by
  rw [restrictedPartitionCount_def]
  split_ifs with hn
  · subst hn
    have heq : restrictedPartitions S 0 0 = {0} := by
      ext M
      rw [mem_restrictedPartitions, Finset.mem_singleton, Multiset.card_eq_zero]
      exact ⟨fun h ↦ h.1, fun h ↦ by subst h; simp⟩
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro M hM
    rw [mem_restrictedPartitions] at hM
    have h0 : M = 0 := Multiset.card_eq_zero.mp hM.1
    subst h0
    exact hn hM.2.2.symm

/-- For an empty allowed part set $S = \emptyset$ and $r \ge 1$, $p_\emptyset(n, r) = 0$. -/
@[simp, grind =]
theorem restrictedPartitionCount_empty_of_pos (n : ℕ) {r : ℕ} (hr : 0 < r) :
    restrictedPartitionCount ∅ n r = 0 := by
  rw [restrictedPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_restrictedPartitions] at hM
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (hM.1.symm ▸ hr)
  exact Finset.notMem_empty x (hM.2.1 x hx)

private theorem multiset_sum_le_card_mul_of_le {M : Multiset ℕ} {B : ℕ}
    (hB : ∀ x ∈ M, x ≤ B) : M.sum ≤ M.card * B := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, add_mul, one_mul]
    have ha : a ≤ B := hB a (Multiset.mem_cons_self a M)
    have hM : M.sum ≤ M.card * B := ih fun x hx ↦ hB x (Multiset.mem_cons_of_mem hx)
    omega

/-- Upper-sum vanishing of $p_S(n, r)$: if $S$ is nonempty and $r \max S < n$, then
$p_S(n, r) = 0$. -/
theorem restrictedPartitionCount_eq_zero_of_gt_max {S : Finset ℕ} (hS : S.Nonempty) {n r : ℕ}
    (hgt : r * S.max' hS < n) : restrictedPartitionCount S n r = 0 := by
  rw [restrictedPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_restrictedPartitions] at hM
  have hle : M.sum ≤ M.card * S.max' hS :=
    multiset_sum_le_card_mul_of_le fun x hx ↦ Finset.le_max' S x (hM.2.1 x hx)
  rw [hM.1, hM.2.2] at hle
  omega

/-- Lower-sum vanishing of $p_S(n, r)$ when $0 \notin S$: every part is at least $1$, so
$p_S(n, r) = 0$ whenever $n < r$. -/
theorem restrictedPartitionCount_eq_zero_of_lt_of_zero_notMem {S : Finset ℕ} (h0 : 0 ∉ S)
    {n r : ℕ} (hlt : n < r) : restrictedPartitionCount S n r = 0 := by
  rw [restrictedPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_restrictedPartitions] at hM
  have hle : M.card ≤ M.sum := multiset_card_le_sum_of_pos fun x hx ↦
    Nat.pos_of_ne_zero fun hx0 ↦ h0 (hx0 ▸ hM.2.1 x hx)
  rw [hM.1, hM.2.2] at hle
  omega

/-- Equivalence between exact-part integer partitions of $n$ into $r$ parts and
$\{1, \dots, N\}$-restricted $r$-part partitions of $n$ whenever $n \le N$. -/
theorem partsPartitionCount_eq_restrictedPartitionCount_of_le {n N : ℕ} (hN : n ≤ N) (r : ℕ) :
    partsPartitionCount n r = restrictedPartitionCount (Finset.Icc 1 N) n r := by
  rw [partsPartitionCount_def, restrictedPartitionCount_def]
  refine Finset.card_bij (fun (P : Nat.Partition n) _ ↦ P.parts) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP
    rw [mem_restrictedPartitions]
    refine ⟨hP.2, fun x hx ↦ Finset.mem_Icc.mpr ⟨P.parts_pos hx, ?_⟩, P.parts_sum⟩
    exact (Nat.Partition.le_of_mem_parts hx).trans hN
  · intro P₁ _ P₂ _ h
    exact Nat.Partition.ext h
  · intro M hM
    rw [mem_restrictedPartitions] at hM
    refine ⟨⟨M, fun hx ↦ (Finset.mem_Icc.mp (hM.2.1 _ hx)).1, hM.2.2⟩, ?_, rfl⟩
    simp [hM.1]

/-- Exact agreement $p(n, r) = p_{\{1, \dots, n\}}(n, r)$ for all $n, r \in \mathbb{N}$
(in particular for $n \ge 1$). -/
theorem partsPartitionCount_eq_restrictedPartitionCount_Icc_self (n r : ℕ) :
    partsPartitionCount n r = restrictedPartitionCount (Finset.Icc 1 n) n r :=
  partsPartitionCount_eq_restrictedPartitionCount_of_le le_rfl r

/-! ### 3. Univariate & Bivariate Partition Generating Series -/

/-- The formal geometric power series $\sum_{n = 0}^\infty c^n X^n \in R⟦X⟧$, representing
$(1 - c X)^{-1}$ over any semiring `R`. -/
noncomputable def geomInvSeries {R : Type*} [Semiring R] (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ c ^ n

/-- Explicit definition of `geomInvSeries`. -/
theorem geomInvSeries_def {R : Type*} [Semiring R] (c : R) :
    geomInvSeries c = PowerSeries.mk fun n ↦ c ^ n := by rfl

/-- Coefficient extraction from `geomInvSeries c` returns `c ^ n`. -/
@[simp, grind =]
theorem coeff_geomInvSeries {R : Type*} [Semiring R] (c : R) (n : ℕ) :
    PowerSeries.coeff n (geomInvSeries c) = c ^ n :=
  PowerSeries.coeff_mk n _

private theorem constantCoeff_one_sub_C_mul_X {A : Type*} [CommRing A] (a : A) :
    PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧) = 1 := by
  simp

private theorem constantCoeff_one_sub_X_pow {A : Type*} [CommRing A] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : A⟦X⟧) ^ k) = 1 := by
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hk), sub_zero]

/-- Over any commutative ring `A`, `(1 - C a * X).invOfUnit 1` agrees with `geomInvSeries a`. -/
theorem one_sub_C_mul_X_invOfUnit_eq_geomInvSeries {A : Type*} [CommRing A] (a : A) :
    (1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧).invOfUnit 1 = geomInvSeries a := by
  have hgeom : (1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧) * geomInvSeries a = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_geomInvSeries, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one]
    cases k with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k => simp [PowerSeries.coeff_succ_X_mul, pow_succ']
  let u := (1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧).invOfUnit 1
  have hinv : u * ((1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧) * geomInvSeries a) = u * 1 :=
    congrArg (u * ·) hgeom
  rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_one_sub_C_mul_X a), one_mul,
    mul_one] at hinv
  exact hinv.symm

private theorem coeff_one_sub_C_mul_X_invOfUnit {A : Type*} [CommRing A] (a : A) (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧).invOfUnit 1) = a ^ m := by
  rw [one_sub_C_mul_X_invOfUnit_eq_geomInvSeries, coeff_geomInvSeries]

private theorem map_one_sub_C_mul_X_invOfUnit {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A) :
    PowerSeries.map φ ((1 - PowerSeries.C a * PowerSeries.X : A⟦X⟧).invOfUnit 1) =
      (1 - PowerSeries.C (φ a) * PowerSeries.X : B⟦X⟧).invOfUnit 1 := by
  ext m
  rw [PowerSeries.coeff_map, coeff_one_sub_C_mul_X_invOfUnit, coeff_one_sub_C_mul_X_invOfUnit,
    map_pow]

private theorem coeff_one_sub_X_pow_invOfUnit {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) :
    PowerSeries.coeff m ((1 - (PowerSeries.X : R⟦X⟧) ^ k).invOfUnit 1) =
      if k ∣ m then 1 else 0 := by
  let s : R⟦X⟧ := PowerSeries.mk fun j ↦ if k ∣ j then (1 : R) else 0
  have hgeom : (1 - (PowerSeries.X : R⟦X⟧) ^ k) * s = 1 := by
    ext j
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    dsimp only [s]
    rw [PowerSeries.coeff_mk]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left (dvd_zero k), ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
    · rw [ite_eq_right hj0]
      by_cases hkj : k ≤ j
      · rw [ite_eq_left hkj, PowerSeries.coeff_mk]
        by_cases hdiv : k ∣ j
        · obtain ⟨q, rfl⟩ := hdiv
          have hq : 1 ≤ q := by
            rcases eq_or_ne q 0 with rfl | hq0
            · simp at hj0
            · omega
          have hdiv' : k ∣ k * q - k := ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
          rw [ite_eq_left (dvd_mul_right k q), ite_eq_left hdiv', sub_self]
        · have hndiv' : ¬ k ∣ j - k := fun ⟨q, hq⟩ ↦ hdiv ⟨q + 1, by
            rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hkj]⟩
          rw [ite_eq_right hdiv, ite_eq_right hndiv', sub_zero]
      · have hndiv : ¬ k ∣ j := fun hdiv ↦ hkj (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdiv)
        rw [ite_eq_right hkj, ite_eq_right hndiv, sub_zero]
  let u := (1 - (PowerSeries.X : R⟦X⟧) ^ k).invOfUnit 1
  have hinv : u * ((1 - (PowerSeries.X : R⟦X⟧) ^ k) * s) = u * 1 := congrArg (u * ·) hgeom
  rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_one_sub_X_pow hk), one_mul,
    mul_one] at hinv
  change PowerSeries.coeff m u = _
  rw [← hinv, PowerSeries.coeff_mk]

/-- Finite-product stabilization of Euler's univariate partition generating series over any
commutative ring `R`: for $n \le N$, the coefficient of $X^n$ in
$\prod_{k = 1}^N (1 - X^k)^{-1}$ equals $p(n)$. -/
theorem coeff_prod_one_sub_X_pow_invOfUnit {R : Type*} [CommRing R] {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R⟦X⟧) ^ k).invOfUnit 1) =
      (partitionCount n : R) := by
  have hrhs : (partitionCount n : R) =
      ∑ _P ∈ (Finset.univ : Finset (Nat.Partition n)), (1 : R) := by
    simp [partitionCount_def]
  rw [PowerSeries.coeff_prod, hrhs]
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hN
  refine (Finset.sum_of_injOn Nat.Partition.toFinsuppAntidiag
    (Nat.Partition.toFinsuppAntidiag_injective n).injOn ?_ ?_ ?_).symm
  · intro P _
    exact Finset.finsuppAntidiag_mono hsub n P.toFinsuppAntidiag_mem_finsuppAntidiag
  · intro g hg hg_not
    rw [Finset.mem_finsuppAntidiag] at hg
    by_cases hdiv : ∀ k ∈ Finset.Icc 1 N, k ∣ g k
    · exfalso
      apply hg_not
      simp only [Finset.coe_univ, Set.image_univ, Set.mem_range]
      have hsupp : ∀ x, g x ≠ 0 → 1 ≤ x ∧ x ≤ N := fun x hx ↦
        Finset.mem_Icc.mp (hg.2 (Finsupp.mem_support_iff.mpr hx))
      let f : ℕ →₀ ℕ := ⟨g.support, fun i ↦ g i / i, fun i ↦ by
        constructor
        · intro hi
          have hgi : g i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hi_mem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (hsupp i hgi)
          obtain ⟨q, hq⟩ := hdiv i hi_mem
          have hi0 : 0 < i := (hsupp i hgi).1
          have hq0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hq; exact hgi hq
          rw [hq, Nat.mul_div_cancel_left q hi0]
          exact hq0
        · intro hne
          exact Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hne⟩
      have hf_sum : f.toMultiset.sum = n := by
        have h1 : f.toMultiset.sum = ∑ x ∈ g.support, (g x / x) * x := by
          rw [Finsupp.toMultiset_apply, Finsupp.sum, Multiset.sum_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          change ((g x / x) • ({x} : Multiset ℕ)).sum = (g x / x) * x
          rw [Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul]
        have h2 : ∑ x ∈ g.support, (g x / x) * x = ∑ x ∈ g.support, g x :=
          Finset.sum_congr rfl fun x hx ↦ Nat.div_mul_cancel (hdiv x (hg.2 hx))
        have h3 : ∑ x ∈ g.support, g x = ∑ x ∈ Finset.Icc 1 N, g x :=
          Finset.sum_subset hg.2 fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx
        exact h1.trans (h2.trans (h3.trans hg.1))
      refine ⟨⟨f.toMultiset, fun {i} hi ↦ ?_, hf_sum⟩, ?_⟩
      · rw [Finsupp.mem_toMultiset] at hi
        exact (hsupp i (Finsupp.mem_support_iff.mp hi)).1
      · ext m
        simp only [Nat.Partition.toFinsuppAntidiag, Finsupp.coe_mk, Finsupp.count_toMultiset]
        change (g m / m) * m = g m
        by_cases hm : m ∈ g.support
        · exact Nat.div_mul_cancel (hdiv m (hg.2 hm))
        · have hgm : g m = 0 := Finsupp.notMem_support_iff.mp hm
          rw [hgm, Nat.zero_div, zero_mul]
    · push Not at hdiv
      obtain ⟨k, hk, hndiv⟩ := hdiv
      refine Finset.prod_eq_zero hk ?_
      rw [coeff_one_sub_X_pow_invOfUnit (Finset.mem_Icc.mp hk).1, ite_eq_right hndiv]
  · intro P _
    refine (Finset.prod_eq_one fun k hk ↦ ?_).symm
    rw [coeff_one_sub_X_pow_invOfUnit (Finset.mem_Icc.mp hk).1]
    have hdvd : k ∣ P.toFinsuppAntidiag k := ⟨P.parts.count k, mul_comm _ _⟩
    exact ite_eq_left hdvd

section EulerInfiniteProduct

open scoped PowerSeries.WithPiTopology

/-- Infinite-product form of Euler's univariate partition generating series in the coefficient-wise
topology on `R⟦X⟧`:
$\prod_{r = 0}^\infty (1 - X^{r + 1})^{-1} = \sum_{n = 0}^\infty p(n) X^n$. -/
theorem hasProd_euler_partition_series (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    HasProd (fun r : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (r + 1)).invOfUnit 1)
      (PowerSeries.mk fun n ↦ (partitionCount n : R)) := by
  have hconv := Nat.Partition.hasProd_genFun (fun _ _ : ℕ ↦ (1 : R))
  have hgen : Nat.Partition.genFun (fun _ _ : ℕ ↦ (1 : R)) =
      PowerSeries.mk (fun n ↦ (partitionCount n : R)) := by
    ext n
    simp [Nat.Partition.coeff_genFun, Finsupp.prod, partitionCount_def]
  rw [hgen] at hconv
  refine hconv.congr_fun fun r ↦ ?_
  ext m
  have hcont := PowerSeries.WithPiTopology.continuous_coeff R m
  rw [coeff_one_sub_X_pow_invOfUnit (Nat.succ_pos r), map_add, PowerSeries.coeff_one,
    (Nat.Partition.summable_genFun_term (fun _ _ : ℕ ↦ (1 : R)) r).map_tsum _ hcont]
  simp only [one_smul, PowerSeries.coeff_X_pow]
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : (fun j : ℕ ↦ if (0 : ℕ) = (r + 1) * (j + 1) then (1 : R) else 0) =
        fun _ ↦ 0 := by
      funext j
      have hne : (0 : ℕ) ≠ (r + 1) * (j + 1) := by positivity
      exact ite_eq_right hne
    rw [ite_eq_left rfl, ite_eq_left (dvd_zero _), hzero, tsum_zero, add_zero]
  · rw [ite_eq_right hm0, zero_add]
    by_cases hdvd : r + 1 ∣ m
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hm0
        · omega
      rw [ite_eq_left (dvd_mul_right _ _), tsum_eq_single (q - 1)]
      · have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
        rw [hq1, ite_eq_left rfl]
      · intro j hj
        have hne : (r + 1) * q ≠ (r + 1) * (j + 1) := fun heq ↦ by
          have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) heq
          omega
        exact ite_eq_right hne
    · have hzero : (fun j : ℕ ↦ if m = (r + 1) * (j + 1) then (1 : R) else 0) =
          fun _ ↦ 0 := by
        funext j
        exact ite_eq_right fun heq ↦ hdvd ⟨j + 1, heq⟩
      rw [ite_eq_right hdvd, hzero, tsum_zero]

end EulerInfiniteProduct

/-- **Sharp Restricted Integer Partition Generating Function**: over any commutative ring `R` and
any finite set `S : Finset ℕ` of allowed nonnegative part sizes, with
`maxS = S.max'` when `S` is nonempty and `0` otherwise, extracting $[u^r]$ from
$\prod_{k \in S} (1 - q^k u)^{-1} \in (R[X])⟦X⟧$ yields
$\sum_{n = 0}^{r \max S} p_S(n, r) q^n$. -/
theorem coeffExtract_restricted_partition_series (R : Type*) [CommRing R] (S : Finset ℕ) (r : ℕ) :
    let maxS := if h : S.Nonempty then S.max' h else 0
    coeffExtract R[X] r
        (∏ k ∈ S, (1 - PowerSeries.C (Polynomial.X ^ k : R[X]) * PowerSeries.X).invOfUnit 1) =
      ∑ n ∈ Finset.range (r * maxS + 1),
        Polynomial.C (restrictedPartitionCount S n r : R) * Polynomial.X ^ n := by
  intro maxS
  rw [coeffExtract_apply, PowerSeries.coeff_prod]
  simp_rw [coeff_one_sub_C_mul_X_invOfUnit, ← pow_mul]
  have hbij : ∑ l ∈ Finset.finsuppAntidiag S r, ∏ i ∈ S, (Polynomial.X : R[X]) ^ (i * l i) =
      ∑ M ∈ (Finset.finsuppAntidiag S r).map finsuppToMultisetEmb,
        (Polynomial.X : R[X]) ^ M.sum := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_finsuppAntidiag] at hl
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hmsum : (finsuppToMultisetEmb l).sum = ∑ i ∈ l.support, l i * i := by
      rw [finsuppToMultisetEmb_apply, Finsupp.toMultiset_apply, Finsupp.sum, Multiset.sum_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((l i) • ({i} : Multiset ℕ)).sum = l i * i
      rw [Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul]
    rw [hmsum]
    calc
      ∑ i ∈ S, i * l i = ∑ i ∈ l.support, i * l i :=
        (Finset.sum_subset hl.2 fun x _ hx ↦ by
          rw [Finsupp.notMem_support_iff.mp hx, mul_zero]).symm
      _ = ∑ i ∈ l.support, l i * i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hbij]
  have hbound : ∀ M ∈ (Finset.finsuppAntidiag S r).map finsuppToMultisetEmb,
      M.sum ∈ Finset.range (r * maxS + 1) := by
    intro M hM
    rw [Finset.mem_map] at hM
    obtain ⟨l, hl, rfl⟩ := hM
    rw [Finset.mem_finsuppAntidiag'] at hl
    have hcard : (finsuppToMultisetEmb l).card = r := by
      have hc : l.toMultiset.card = l.sum fun _ x ↦ x := Finsupp.card_toMultiset l
      simpa using hc.trans hl.1
    rw [Finset.mem_range]
    by_cases hS : S.Nonempty
    · have hmax : maxS = S.max' hS := dite_eq_left hS
      rw [hmax]
      have hle : (finsuppToMultisetEmb l).sum ≤ (finsuppToMultisetEmb l).card * S.max' hS :=
        multiset_sum_le_card_mul_of_le fun x hx ↦ by
          have hx' : x ∈ l.support := by simpa using hx
          exact Finset.le_max' S x (hl.2 hx')
      rw [hcard] at hle
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hl0 : l.support = ∅ := Finset.subset_empty.mp hl.2
      have hm0 : finsuppToMultisetEmb l = 0 := by
        ext x
        rw [finsuppToMultisetEmb_apply, Finsupp.count_toMultiset, Multiset.count_zero,
          Finsupp.notMem_support_iff.mp (by simp [hl0])]
      rw [hm0]
      simp
  rw [← Finset.sum_fiberwise_of_maps_to hbound]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_congr rfl (fun M hM ↦ by rw [(Finset.mem_filter.mp hM).2]),
    Finset.sum_const, ← restrictedPartitions_def, ← restrictedPartitionCount_def, nsmul_eq_mul,
    ← map_natCast (Polynomial.C : R →+* R[X])]

/-- Field specialization of the sharp restricted integer partition generating function: over any
field `F` and `q : F`, extracting $[u^r]$ from $\prod_{k \in S} (1 - q^k u)^{-1} \in F⟦X⟧$ yields
$\sum_{n = 0}^{r \max S} p_S(n, r) q^n$. -/
theorem coeffExtract_restricted_partition_series_field {F : Type*} [Field F] (S : Finset ℕ)
    (q : F) (r : ℕ) :
    let maxS := if h : S.Nonempty then S.max' h else 0
    coeffExtract F r (∏ k ∈ S, (1 - PowerSeries.C (q ^ k) * PowerSeries.X : F⟦X⟧)⁻¹) =
      ∑ n ∈ Finset.range (r * maxS + 1), (restrictedPartitionCount S n r : F) * q ^ n := by
  intro maxS
  let ev : F[X] →+* F := Polynomial.evalRingHom q
  have hpoly := congrArg ev (coeffExtract_restricted_partition_series F S r)
  rw [coeffExtract_apply, ← PowerSeries.coeff_map, map_prod] at hpoly
  have hprod_eq :
      (∏ x ∈ S, PowerSeries.map ev
        ((1 - PowerSeries.C (Polynomial.X ^ x : F[X]) * PowerSeries.X).invOfUnit 1)) =
      ∏ k ∈ S, (1 - PowerSeries.C (q ^ k) * PowerSeries.X : F⟦X⟧)⁻¹ := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_one_sub_C_mul_X_invOfUnit]
    have hev : ev (Polynomial.X ^ k : F[X]) = q ^ k := by simp [ev]
    rw [hev]
    exact PowerSeries.invOfUnit_eq'
      (1 - PowerSeries.C (q ^ k) * PowerSeries.X : F⟦X⟧) 1
      (constantCoeff_one_sub_C_mul_X (q ^ k))
  rw [hprod_eq] at hpoly
  rw [coeffExtract_apply]
  simpa [ev, maxS] using hpoly

private theorem max'_Icc_one {N : ℕ} (hN : 1 ≤ N) :
    (Finset.Icc 1 N).max' (Finset.nonempty_Icc.mpr hN) = N := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro x hx
    exact (Finset.mem_Icc.mp hx).2
  · exact Finset.le_max' _ N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)

/-- Finite-truncation bivariate exact-part partition generating series over any commutative ring
`R`: extracting $[u^r]$ from $\prod_{k = 1}^N (1 - q^k u)^{-1} \in (R[X])⟦X⟧$ yields
$\sum_{n = r}^{r N} p_{\{1, \dots, N\}}(n, r) q^n$. -/
theorem coeffExtract_bivariate_parts_series (R : Type*) [CommRing R] (N r : ℕ) :
    coeffExtract R[X] r
        (∏ k ∈ Finset.Icc 1 N,
          (1 - PowerSeries.C (Polynomial.X ^ k : R[X]) * PowerSeries.X).invOfUnit 1) =
      ∑ n ∈ Finset.Icc r (r * N),
        Polynomial.C (restrictedPartitionCount (Finset.Icc 1 N) n r : R) * Polynomial.X ^ n := by
  rw [coeffExtract_restricted_partition_series R (Finset.Icc 1 N) r]
  by_cases hN : N = 0
  · subst hN
    have hempIcc : Finset.Icc 1 0 = ∅ := by decide
    have hnot : ¬ (Finset.Icc 1 0).Nonempty := by simp
    rw [dite_eq_right hnot, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hemp : Finset.Icc r 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, hempIcc,
        restrictedPartitionCount_empty_of_pos 0 (Nat.pos_of_ne_zero hr0)]
      simp
  · have hNpos : 1 ≤ N := by omega
    have hne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hNpos
    have hmax : (Finset.Icc 1 N).max' hne = N := max'_Icc_one hNpos
    rw [dite_eq_left hne, hmax]
    have hsub : Finset.Icc r (r * N) ⊆ Finset.range (r * N + 1) := fun n hn ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm
    rw [Finset.mem_range] at hn
    have hlt : n < r := by
      by_contra hge
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h0 : 0 ∉ Finset.Icc 1 N := by simp
    rw [restrictedPartitionCount_eq_zero_of_lt_of_zero_notMem h0 hlt]
    simp

/-- Double coefficient extraction $[q^n][u^r] \prod_{k = 1}^N (1 - q^k u)^{-1} = p(n, r)$ for all
$n \le N$ and $r \in \mathbb{N}$ over any commutative ring `R`. -/
theorem coeff_coeffExtract_bivariate_parts_series (R : Type*) [CommRing R] {n N : ℕ} (hN : n ≤ N)
    (r : ℕ) :
    (coeffExtract R[X] r
        (∏ k ∈ Finset.Icc 1 N,
          (1 - PowerSeries.C (Polynomial.X ^ k : R[X]) * PowerSeries.X).invOfUnit 1)).coeff n =
      (partsPartitionCount n r : R) := by
  rw [coeffExtract_bivariate_parts_series, Polynomial.finsetSum_coeff,
    partsPartitionCount_eq_restrictedPartitionCount_of_le hN r]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  by_cases hmem : n ∈ Finset.Icc r (r * N)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      exact ite_eq_right hmn.symm
    · intro hn'
      exact absurd hmem hn'
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun hnm : n = m ↦ hmem (hnm.symm ▸ hm)]
    have hzero : restrictedPartitionCount (Finset.Icc 1 N) n r = 0 := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt
      · exact restrictedPartitionCount_eq_zero_of_lt_of_zero_notMem (by simp) hlt
      · have hNpos : 1 ≤ N := by omega
        have hne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hNpos
        have hmax : (Finset.Icc 1 N).max' hne = N := max'_Icc_one hNpos
        exact restrictedPartitionCount_eq_zero_of_gt_max hne (hmax.symm ▸ hgt)
    rw [hzero, Nat.cast_zero]

/-- **Counterexample to the unadjusted $n = r$ lower summation bound when $0 \in S$**: for
$S = \{0, 1\}$ and $r = 1$, $p_{\{0, 1\}}(0, 1) = 1$; over $\mathbb{Z}[q]$,
$[u^1] \prod_{k \in \{0, 1\}} (1 - u q^k)^{-1} = 1 + q$ whereas summing from $n = r = 1$ to
$r \max S = 1$ gives $q \ne 1 + q$; and at the interior real parameter $q = 1 / 2 \in (0, 1)$,
the $[u^1]$ coefficient equals $3 / 2$ whereas the unadjusted $n = 1$ sum gives $1 / 2 \ne 3 / 2$.
-/
theorem counterexample_restricted_partition_lower_limit_with_zero :
    restrictedPartitionCount ({0, 1} : Finset ℕ) 0 1 = 1 ∧
      coeffExtract ℤ[X] 1
          (∏ k ∈ ({0, 1} : Finset ℕ),
            (1 - PowerSeries.C (Polynomial.X ^ k : ℤ[X]) * PowerSeries.X).invOfUnit 1) =
        1 + Polynomial.X ∧
      (∑ n ∈ Finset.Icc 1 (1 * 1),
          Polynomial.C (restrictedPartitionCount ({0, 1} : Finset ℕ) n 1 : ℤ) *
            Polynomial.X ^ n) = Polynomial.X ∧
      coeffExtract ℤ[X] 1
          (∏ k ∈ ({0, 1} : Finset ℕ),
            (1 - PowerSeries.C (Polynomial.X ^ k : ℤ[X]) * PowerSeries.X).invOfUnit 1) ≠
        (∑ n ∈ Finset.Icc 1 (1 * 1),
          Polynomial.C (restrictedPartitionCount ({0, 1} : Finset ℕ) n 1 : ℤ) *
            Polynomial.X ^ n) ∧
      coeffExtract ℝ 1
          (∏ k ∈ ({0, 1} : Finset ℕ),
            (1 - PowerSeries.C ((1 / 2 : ℝ) ^ k) * PowerSeries.X : ℝ⟦X⟧)⁻¹) = 3 / 2 ∧
      (∑ n ∈ Finset.Icc 1 (1 * 1),
          (restrictedPartitionCount ({0, 1} : Finset ℕ) n 1 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 / 2 ∧
      coeffExtract ℝ 1
          (∏ k ∈ ({0, 1} : Finset ℕ),
            (1 - PowerSeries.C ((1 / 2 : ℝ) ^ k) * PowerSeries.X : ℝ⟦X⟧)⁻¹) ≠
        ∑ n ∈ Finset.Icc 1 (1 * 1),
          (restrictedPartitionCount ({0, 1} : Finset ℕ) n 1 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hp0 : restrictedPartitionCount ({0, 1} : Finset ℕ) 0 1 = 1 := by
    rw [restrictedPartitionCount_def]
    have heq : restrictedPartitions ({0, 1} : Finset ℕ) 0 1 = {{0}} := by
      ext M
      rw [mem_restrictedPartitions, Finset.mem_singleton]
      refine ⟨fun ⟨hcard, _, hsum⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
      simp only [Multiset.sum_singleton] at hsum
      subst hsum; rfl
    rw [heq, Finset.card_singleton]
  have hp1 : restrictedPartitionCount ({0, 1} : Finset ℕ) 1 1 = 1 := by
    rw [restrictedPartitionCount_def]
    have heq : restrictedPartitions ({0, 1} : Finset ℕ) 1 1 = {{1}} := by
      ext M
      rw [mem_restrictedPartitions, Finset.mem_singleton]
      refine ⟨fun ⟨hcard, _, hsum⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
      simp only [Multiset.sum_singleton] at hsum
      subst hsum; rfl
    rw [heq, Finset.card_singleton]
  have hne : ({0, 1} : Finset ℕ).Nonempty := by simp
  have hmax : ({0, 1} : Finset ℕ).max' hne = 1 := by
    refine le_antisymm (Finset.max'_le_iff _ _ |>.mpr fun x hx ↦ ?_)
      (Finset.le_max' _ 1 (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hlhs_poly : coeffExtract ℤ[X] 1
      (∏ k ∈ ({0, 1} : Finset ℕ),
        (1 - PowerSeries.C (Polynomial.X ^ k : ℤ[X]) * PowerSeries.X).invOfUnit 1) =
      1 + Polynomial.X := by
    have h := coeffExtract_restricted_partition_series ℤ ({0, 1} : Finset ℕ) 1
    dsimp only at h
    rw [dite_eq_left hne, hmax] at h
    rw [h]
    simp [Finset.sum_range_succ, hp0, hp1]
  have hrhs_poly : (∑ n ∈ Finset.Icc 1 (1 * 1),
      Polynomial.C (restrictedPartitionCount ({0, 1} : Finset ℕ) n 1 : ℤ) *
        Polynomial.X ^ n) = Polynomial.X := by
    simp [hp1]
  have hne_poly : (1 + Polynomial.X : ℤ[X]) ≠ Polynomial.X := fun h ↦ by
    have hev := congrArg (Polynomial.eval (0 : ℤ)) h
    simp at hev
  have hlhs_real : coeffExtract ℝ 1
      (∏ k ∈ ({0, 1} : Finset ℕ),
        (1 - PowerSeries.C ((1 / 2 : ℝ) ^ k) * PowerSeries.X : ℝ⟦X⟧)⁻¹) = 3 / 2 := by
    have h := coeffExtract_restricted_partition_series_field ({0, 1} : Finset ℕ) (1 / 2 : ℝ) 1
    dsimp only at h
    rw [dite_eq_left hne, hmax] at h
    rw [h]
    norm_num [Finset.sum_range_succ, hp0, hp1]
  have hrhs_real : (∑ n ∈ Finset.Icc 1 (1 * 1),
      (restrictedPartitionCount ({0, 1} : Finset ℕ) n 1 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 / 2 := by
    norm_num [hp1]
  refine ⟨hp0, hlhs_poly, hrhs_poly, ?_, hlhs_real, hrhs_real, ?_⟩
  · rw [hlhs_poly, hrhs_poly]; exact hne_poly
  · rw [hlhs_real, hrhs_real]; norm_num

/-! ### 4. Gaussian $q$-Binomial Product Formula, Cauchy Identity & Restricted-Partition Sum -/

/-- Denominator-cleared rational product formula for the Gaussian $q$-binomial coefficient over any
commutative ring `R`: for $r \le m$,
$\binom{m}{r}_q \prod_{j = 1}^r (1 - q^j) = \prod_{j = 0}^{r - 1} (1 - q^{m - j})$. -/
theorem qBinom_mul_prod_Icc_eq_prod_range {R : Type*} [CommRing R] (q : R) {m r : ℕ}
    (h : r ≤ m) :
    QAnalogue.qBinom q m r * ∏ j ∈ Finset.Icc 1 r, (1 - q ^ j) =
      ∏ j ∈ Finset.range r, (1 - q ^ (m - j)) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hrm : r ≤ m := Nat.le_of_succ_le_succ h
      have hprod_Icc : ∏ j ∈ Finset.Icc 1 (r + 1), (1 - q ^ j) =
          (∏ j ∈ Finset.Icc 1 r, (1 - q ^ j)) * (1 - q ^ (r + 1)) :=
        Finset.prod_Icc_succ_top (Nat.succ_pos r) (fun j ↦ 1 - q ^ j)
      have hprod_range : ∏ j ∈ Finset.range (r + 1), (1 - q ^ (m + 1 - j)) =
          (1 - q ^ (m + 1)) * ∏ j ∈ Finset.range r, (1 - q ^ (m - j)) := by
        rw [Finset.prod_range_succ']
        simp [mul_comm]
      have habs : QAnalogue.qBinom q (m + 1) (r + 1) * (1 - q ^ (r + 1)) =
          (1 - q ^ (m + 1)) * QAnalogue.qBinom q m r := by
        calc
          QAnalogue.qBinom q (m + 1) (r + 1) * (1 - q ^ (r + 1))
            = QAnalogue.qBinom q (m + 1) (r + 1) * ((1 - q) * QAnalogue.qInt q (r + 1)) := by
              rw [QAnalogue.one_sub_mul_qInt]
          _ = (1 - q) * (QAnalogue.qBinom q (m + 1) (r + 1) * QAnalogue.qInt q (r + 1)) := by ring
          _ = (1 - q) * (QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m r) := by
              rw [QAnalogue.qBinom_succ_mul_qInt]
          _ = ((1 - q) * QAnalogue.qInt q (m + 1)) * QAnalogue.qBinom q m r := by ring
          _ = (1 - q ^ (m + 1)) * QAnalogue.qBinom q m r := by rw [QAnalogue.one_sub_mul_qInt]
      calc
        QAnalogue.qBinom q (m + 1) (r + 1) * ∏ j ∈ Finset.Icc 1 (r + 1), (1 - q ^ j)
          = (QAnalogue.qBinom q (m + 1) (r + 1) * (1 - q ^ (r + 1))) *
              ∏ j ∈ Finset.Icc 1 r, (1 - q ^ j) := by
            rw [hprod_Icc]; ring
        _ = (1 - q ^ (m + 1)) * (QAnalogue.qBinom q m r * ∏ j ∈ Finset.Icc 1 r, (1 - q ^ j)) := by
            rw [habs]; ring
        _ = ∏ j ∈ Finset.range (r + 1), (1 - q ^ (m + 1 - j)) := by
            rw [ih hrm, hprod_range]

/-- Rational product formula for the Gaussian $q$-binomial coefficient over any field `F`: for
$r \le m$, whenever $1 - q^j \ne 0$ for all $1 \le j \le r$,
$\binom{m}{r}_q = \frac{\prod_{j = 0}^{r - 1} (1 - q^{m - j})}{\prod_{j = 1}^r (1 - q^j)}$. -/
theorem qBinom_eq_prod_div_prod {F : Type*} [Field F] (q : F) {m r : ℕ} (h : r ≤ m)
    (hq : ∀ j ∈ Finset.Icc 1 r, 1 - q ^ j ≠ 0) :
    QAnalogue.qBinom q m r =
      (∏ j ∈ Finset.range r, (1 - q ^ (m - j))) / (∏ j ∈ Finset.Icc 1 r, (1 - q ^ j)) := by
  have hden : (∏ j ∈ Finset.Icc 1 r, (1 - q ^ j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq
  rw [eq_div_iff hden]
  exact qBinom_mul_prod_Icc_eq_prod_range q h

/-- **Cauchy $q$-Binomial Coefficient Extraction Identity** over any commutative ring `R`: for all
`q : R` and `m₁ m₂ : ℕ`, extracting $[u^{m_2}]$ from $\prod_{t = 0}^{m_1} (1 - q^t u)^{-1}$ yields
$\binom{m_1 + m_2}{m_1}_q$. -/
theorem coeffExtract_prod_one_sub_q_pow_invOfUnit {R : Type*} [CommRing R] (q : R) (m₁ m₂ : ℕ) :
    coeffExtract R m₂
        (∏ t ∈ Finset.range (m₁ + 1),
          (1 - PowerSeries.C (q ^ t) * PowerSeries.X : R⟦X⟧).invOfUnit 1) =
      QAnalogue.qBinom q (m₁ + m₂) m₁ := by
  induction m₁ generalizing m₂ with
  | zero =>
    rw [coeffExtract_apply, Finset.range_one, Finset.prod_singleton, pow_zero,
      coeff_one_sub_C_mul_X_invOfUnit, one_pow, zero_add, QAnalogue.qBinom_zero_right]
  | succ m₁ ih =>
    induction m₂ with
    | zero =>
      rw [coeffExtract_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod,
        Finset.prod_eq_one fun t _ ↦ by simp, Nat.add_zero, QAnalogue.qBinom_self]
    | succ m₂ ihm₂ =>
      let P : ℕ → R⟦X⟧ := fun k ↦
        ∏ t ∈ Finset.range (k + 1),
          (1 - PowerSeries.C (q ^ t) * PowerSeries.X : R⟦X⟧).invOfUnit 1
      change PowerSeries.coeff (m₂ + 1) (P (m₁ + 1)) =
        QAnalogue.qBinom q (m₁ + 1 + (m₂ + 1)) (m₁ + 1)
      have hrel : (1 - PowerSeries.C (q ^ (m₁ + 1)) * PowerSeries.X : R⟦X⟧) * P (m₁ + 1) =
          P m₁ := by
        dsimp [P]
        rw [Finset.prod_range_succ, mul_comm (∏ t ∈ Finset.range (m₁ + 1), _), ← mul_assoc,
          PowerSeries.mul_invOfUnit _ 1 (constantCoeff_one_sub_C_mul_X _), one_mul]
      have hcoeff := congrArg (PowerSeries.coeff (m₂ + 1)) hrel
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul] at hcoeff
      have hrec : PowerSeries.coeff (m₂ + 1) (P (m₁ + 1)) =
          PowerSeries.coeff (m₂ + 1) (P m₁) +
            q ^ (m₁ + 1) * PowerSeries.coeff m₂ (P (m₁ + 1)) :=
        sub_eq_iff_eq_add.mp hcoeff
      rw [hrec]
      change coeffExtract R (m₂ + 1) (P m₁) + q ^ (m₁ + 1) * coeffExtract R m₂ (P (m₁ + 1)) = _
      have heq1 : m₁ + 1 + (m₂ + 1) = (m₁ + m₂ + 1) + 1 := by omega
      have heq2 : m₁ + (m₂ + 1) = m₁ + m₂ + 1 := by omega
      have heq3 : m₁ + 1 + m₂ = m₁ + m₂ + 1 := by omega
      rw [ih (m₂ + 1), ihm₂, heq1, heq2, heq3,
        QAnalogue.qBinom_succ_succ q (m₁ + m₂ + 1) m₁, add_comm]

/-- **Cauchy $q$-Binomial Coefficient Extraction Identity** over any field `F`: for all `q : F` and
`m₁ m₂ : ℕ`, $[u^{m_2}] \prod_{t = 0}^{m_1} (1 - q^t u)^{-1} = \binom{m_1 + m_2}{m_1}_q$. -/
theorem coeffExtract_prod_one_sub_q_pow_inv {F : Type*} [Field F] (q : F) (m₁ m₂ : ℕ) :
    coeffExtract F m₂
        (∏ t ∈ Finset.range (m₁ + 1),
          (1 - PowerSeries.C (q ^ t) * PowerSeries.X : F⟦X⟧)⁻¹) =
      QAnalogue.qBinom q (m₁ + m₂) m₁ := by
  rw [← coeffExtract_prod_one_sub_q_pow_invOfUnit q m₁ m₂]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  exact (PowerSeries.invOfUnit_eq'
    (1 - PowerSeries.C (q ^ t) * PowerSeries.X : F⟦X⟧) 1
    (constantCoeff_one_sub_C_mul_X (q ^ t))).symm

/-- **Restricted-Partition Expansion of the Gaussian $q$-Binomial Coefficient**: over any
commutative ring `R`,
$\binom{m_1 + m_2}{m_1}_q = \sum_{n = 0}^{m_1 m_2} p_{\{0, 1, \dots, m_1\}}(n, m_2) q^n$. -/
theorem qBinom_eq_sum_restrictedPartitionCount {R : Type*} [CommRing R] (q : R) (m₁ m₂ : ℕ) :
    QAnalogue.qBinom q (m₁ + m₂) m₁ =
      ∑ n ∈ Finset.range (m₁ * m₂ + 1),
        (restrictedPartitionCount (Finset.range (m₁ + 1)) n m₂ : R) * q ^ n := by
  let ev : R[X] →+* R := Polynomial.evalRingHom q
  have hpoly := congrArg ev
    (coeffExtract_restricted_partition_series R (Finset.range (m₁ + 1)) m₂)
  have hne : (Finset.range (m₁ + 1)).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  have hmax : (Finset.range (m₁ + 1)).max' hne = m₁ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      rw [Finset.mem_range] at hx
      omega
    · exact Finset.le_max' _ m₁ (Finset.mem_range.mpr (Nat.lt_succ_self m₁))
  rw [coeffExtract_apply, dite_eq_left hne, hmax, Nat.mul_comm m₂ m₁,
    ← PowerSeries.coeff_map, map_prod] at hpoly
  have hprod_eq :
      (∏ x ∈ Finset.range (m₁ + 1), PowerSeries.map ev
        ((1 - PowerSeries.C (Polynomial.X ^ x : R[X]) * PowerSeries.X).invOfUnit 1)) =
      ∏ t ∈ Finset.range (m₁ + 1),
        (1 - PowerSeries.C (q ^ t) * PowerSeries.X : R⟦X⟧).invOfUnit 1 := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [map_one_sub_C_mul_X_invOfUnit]
    have hev : ev (Polynomial.X ^ t : R[X]) = q ^ t := by simp [ev]
    rw [hev]
  rw [hprod_eq] at hpoly
  rw [← coeffExtract_prod_one_sub_q_pow_invOfUnit q m₁ m₂, coeffExtract_apply]
  simpa [ev] using hpoly

/-! ### 5. Negative-Binomial Power Series & Bivariate Finite Product Expansion -/

private theorem sum_range_choose_add (l m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), Nat.choose (k + l) k = Nat.choose (m + (l + 1)) m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm]
    have h1 : m + 1 + (l + 1) = (m + l + 1) + 1 := by omega
    have h2 : m + (l + 1) = m + l + 1 := by omega
    have h3 : m + 1 + l = m + l + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (m + l + 1) m, add_comm]

/-- Negative-binomial formal power series expansion over any commutative semiring `R`:
$[u^n] \left(\sum_{k \ge 0} c^k u^k\right)^{1 + l} = \binom{n + l}{n} c^n$. -/
theorem coeff_geomInvSeries_pow {R : Type*} [CommSemiring R] (c : R) (l n : ℕ) :
    PowerSeries.coeff n (geomInvSeries c ^ (1 + l)) =
      (Nat.choose (n + l) n : R) * c ^ n := by
  induction l generalizing n with
  | zero =>
    rw [add_zero, pow_one, coeff_geomInvSeries, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
  | succ l ih =>
    rw [show 1 + (l + 1) = (1 + l) + 1 by omega, pow_succ, PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (geomInvSeries c ^ (1 + l)) *
        PowerSeries.coeff p.2 (geomInvSeries c) =
      (∑ p ∈ Finset.antidiagonal n, (Nat.choose (p.1 + l) p.1 : R)) * c ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ih p.1, coeff_geomInvSeries, mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [hsum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k _ ↦ (Nat.choose (k + l) k : R)) n]
    congr 1
    rw [← sum_range_choose_add l n, Nat.cast_sum]

/-- Negative-binomial formal power series expansion over any commutative ring `R`:
$[u^n] (1 - c u)^{-(1 + l)} = \binom{n + l}{n} c^n$. -/
theorem coeff_one_sub_C_mul_X_invOfUnit_pow {R : Type*} [CommRing R] (c : R) (l n : ℕ) :
    PowerSeries.coeff n
        (((1 - PowerSeries.C c * PowerSeries.X : R⟦X⟧).invOfUnit 1) ^ (1 + l)) =
      (Nat.choose (n + l) n : R) * c ^ n := by
  rw [one_sub_C_mul_X_invOfUnit_eq_geomInvSeries, coeff_geomInvSeries_pow]

/-- Negative-binomial formal power series expansion over any field `F`:
$[u^n] \left((1 - c u)^{1 + l}\right)^{-1} = \binom{n + l}{n} c^n$. -/
theorem coeff_one_sub_C_mul_X_pow_inv {F : Type*} [Field F] (c : F) (l n : ℕ) :
    PowerSeries.coeff n (((1 - PowerSeries.C c * PowerSeries.X : F⟦X⟧) ^ (1 + l))⁻¹) =
      (Nat.choose (n + l) n : F) * c ^ n := by
  rw [← PowerSeries.inv_pow,
    ← PowerSeries.invOfUnit_eq' (1 - PowerSeries.C c * PowerSeries.X : F⟦X⟧) 1
      (constantCoeff_one_sub_C_mul_X c),
    coeff_one_sub_C_mul_X_invOfUnit_pow]

/-- Scoped `Fintype` instance on fixed-sum length-`d` natural-number tuples
`{f : Fin d → ℕ // ∑ t : Fin d, f t = N}` via `Finset.finAntidiagonal`. -/
scoped instance instFintypeTupleSum (d N : ℕ) : Fintype {f : Fin d → ℕ // ∑ t : Fin d, f t = N} :=
  Fintype.subtype (Finset.finAntidiagonal d N) fun _ ↦ Finset.mem_finAntidiagonal

/-- **Semiring Bivariate Negative-Binomial Product Coefficient Extraction Identity**: over any
commutative semiring `R` (including `ℕ`), for all `M N : ℕ` and sequences `S c : ℕ → ℕ`,
extracting $[u^N]$ from $\prod_{t = 0}^M (\sum_{k \ge 0} q^{k S_t} u^k)^{1 + c_t} \in (R[X])⟦X⟧$
yields the sum over all tuples $f : \mathrm{Fin}(M + 1) \to \mathbb{N}$ with $\sum_t f_t = N$ of
$\left(\prod_t \binom{f_t + c_t}{f_t}\right) q^{\sum_t S_t f_t}$. -/
theorem coeffExtract_prod_geomInvSeries_poly (R : Type*) [CommSemiring R] (M N : ℕ)
    (S c : ℕ → ℕ) :
    coeffExtract R[X] N
        (∏ t ∈ Finset.range (M + 1),
          (geomInvSeries (Polynomial.X ^ S t : R[X])) ^ (1 + c t)) =
      ∑ f : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N},
        Polynomial.C (∏ t : Fin (M + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : R)) *
          Polynomial.X ^ (∑ t : Fin (M + 1), S t.1 * f.1 t) := by
  rw [coeffExtract_apply, PowerSeries.coeff_prod]
  refine Finset.sum_bij
    (fun (l : ℕ →₀ ℕ) (hl : l ∈ Finset.finsuppAntidiag (Finset.range (M + 1)) N) ↦
      (⟨fun t : Fin (M + 1) ↦ l t.1, by
        rw [Finset.mem_finsuppAntidiag] at hl
        rw [← hl.1, Fin.sum_univ_eq_sum_range (fun i ↦ l i) (M + 1)]⟩ :
        {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N}))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_finsuppAntidiag] at hl₁ hl₂
    have hfun := congrArg Subtype.val heq
    ext i
    by_cases hi : i < M + 1
    · exact congrFun hfun ⟨i, hi⟩
    · have hi1 : i ∉ l₁.support := fun h ↦ hi (Finset.mem_range.mp (hl₁.2 h))
      have hi2 : i ∉ l₂.support := fun h ↦ hi (Finset.mem_range.mp (hl₂.2 h))
      rw [Finsupp.notMem_support_iff.mp hi1, Finsupp.notMem_support_iff.mp hi2]
  · intro f _
    let l : ℕ →₀ ℕ :=
      ⟨(Finset.range (M + 1)).filter (fun i ↦ if h : i < M + 1 then f.1 ⟨i, h⟩ ≠ 0 else False),
        fun i ↦ if h : i < M + 1 then f.1 ⟨i, h⟩ else 0,
        fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_range]
          split_ifs with h <;> simp [h]⟩
    refine ⟨l, ?_, ?_⟩
    · rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, ?_⟩
      · have hsum_l : ∑ i ∈ Finset.range (M + 1), l i = ∑ t : Fin (M + 1), f.1 t := by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦ l i) (M + 1)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          exact dite_eq_left t.2
        exact hsum_l.trans f.2
      · intro i hi
        exact (Finset.mem_filter.mp hi).1
    · apply Subtype.ext
      ext ⟨i, hi⟩
      exact dite_eq_left hi
  · intro l _
    simp_rw [coeff_geomInvSeries_pow, ← pow_mul]
    rw [← Fin.prod_univ_eq_prod_range
      (fun t ↦ (Nat.choose (l t + c t) (l t) : R[X]) * Polynomial.X ^ (S t * l t)) (M + 1)]
    simp_rw [← map_natCast (Polynomial.C : R →+* R[X])]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]

/-- **Bivariate Negative-Binomial Product Coefficient Extraction Identity**: over any commutative
ring `R`, for all `M N : ℕ` and sequences `S c : ℕ → ℕ`, extracting $[u^N]$ from
$\prod_{t = 0}^M (1 - q^{S_t} u)^{-(1 + c_t)} \in (R[X])⟦X⟧$ yields the sum over all tuples
$f : \mathrm{Fin}(M + 1) \to \mathbb{N}$ with $\sum_t f_t = N$ of
$\left(\prod_t \binom{f_t + c_t}{f_t}\right) q^{\sum_t S_t f_t}$. -/
theorem coeffExtract_prod_negBinom_poly (R : Type*) [CommRing R] (M N : ℕ) (S c : ℕ → ℕ) :
    coeffExtract R[X] N
        (∏ t ∈ Finset.range (M + 1),
          (((1 - PowerSeries.C (Polynomial.X ^ S t : R[X]) * PowerSeries.X).invOfUnit 1) ^
            (1 + c t))) =
      ∑ f : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N},
        Polynomial.C (∏ t : Fin (M + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : R)) *
          Polynomial.X ^ (∑ t : Fin (M + 1), S t.1 * f.1 t) := by
  simp_rw [one_sub_C_mul_X_invOfUnit_eq_geomInvSeries]
  exact coeffExtract_prod_geomInvSeries_poly R M N S c

/-- **Field-Specialized Negative-Binomial Product Coefficient Extraction Identity**: over any
field `F` (such as `ℝ`), for all `q : F`, `M N : ℕ`, and sequences `S c : ℕ → ℕ`,
$[u^N] \prod_{t = 0}^M \left((1 - q^{S_t} u)^{1 + c_t}\right)^{-1} =
  \sum_{\sum_t f_t = N} \left(\prod_{t = 0}^M \binom{f_t + c_t}{f_t}\right) q^{\sum_t S_t f_t}$. -/
theorem coeffExtract_prod_negBinom_field {F : Type*} [Field F] (q : F) (M N : ℕ) (S c : ℕ → ℕ) :
    coeffExtract F N
        (∏ t ∈ Finset.range (M + 1),
          (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : F⟦X⟧) ^ (1 + c t))⁻¹)) =
      ∑ f : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N},
        (∏ t : Fin (M + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : F)) *
          q ^ (∑ t : Fin (M + 1), S t.1 * f.1 t) := by
  let ev : F[X] →+* F := Polynomial.evalRingHom q
  have hpoly := congrArg ev (coeffExtract_prod_negBinom_poly F M N S c)
  rw [coeffExtract_apply, ← PowerSeries.coeff_map, map_prod] at hpoly
  have hprod_eq :
      (∏ t ∈ Finset.range (M + 1), PowerSeries.map ev
        (((1 - PowerSeries.C (Polynomial.X ^ S t : F[X]) * PowerSeries.X).invOfUnit 1) ^
          (1 + c t))) =
      ∏ t ∈ Finset.range (M + 1),
        (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : F⟦X⟧) ^ (1 + c t))⁻¹) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [map_pow, ← PowerSeries.inv_pow, map_one_sub_C_mul_X_invOfUnit]
    congr 1
    have hev : ev (Polynomial.X ^ S t : F[X]) = q ^ S t := by simp [ev]
    rw [hev]
    exact PowerSeries.invOfUnit_eq'
      (1 - PowerSeries.C (q ^ S t) * PowerSeries.X : F⟦X⟧) 1
      (constantCoeff_one_sub_C_mul_X (q ^ S t))
  rw [hprod_eq] at hpoly
  rw [coeffExtract_apply, hpoly, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [map_mul, map_pow]
  simp only [ev, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

/-- **Constant-Term Positivity Over `ℕ[X]` When $S_0 = 0$**: for `M N : ℕ` and `S c : ℕ → ℕ` with
`S 0 = 0`, the constant term ($q^0$ coefficient) of
$[u^N] \prod_{t = 0}^M (\sum_{k \ge 0} q^{k S_t} u^k)^{1 + c_t} \in ℕ[X]$ is at least `1`. -/
theorem one_le_constantCoeff_coeffExtract_prod_geomInvSeries_nat (M N : ℕ) (S c : ℕ → ℕ)
    (hS0 : S 0 = 0) :
    1 ≤
      (coeffExtract ℕ[X] N
        (∏ t ∈ Finset.range (M + 1),
          (geomInvSeries (Polynomial.X ^ S t : ℕ[X])) ^ (1 + c t))).coeff 0 := by
  rw [coeffExtract_prod_geomInvSeries_poly ℕ M N S c, Polynomial.finsetSum_coeff]
  let f₀ : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N} :=
    ⟨fun t ↦ if (t : ℕ) = 0 then N else 0, by
      rw [Fin.sum_univ_succ]
      simp⟩
  let term : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N} → ℕ := fun f ↦
    (Polynomial.C (∏ t : Fin (M + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : ℕ)) *
      Polynomial.X ^ (∑ t : Fin (M + 1), S t.1 * f.1 t)).coeff 0
  have hf₀_val : term f₀ = Nat.choose (N + c 0) N := by
    dsimp only [term]
    have hsum0 : ∑ t : Fin (M + 1), S t.1 * f₀.1 t = 0 := by
      rw [Fin.sum_univ_succ]
      simp [f₀, hS0]
    have hprod0 : ∏ t : Fin (M + 1), (Nat.choose (f₀.1 t + c t.1) (f₀.1 t) : ℕ) =
        Nat.choose (N + c 0) N := by
      rw [Fin.prod_univ_succ]
      simp [f₀]
    rw [hsum0, hprod0, pow_zero, mul_one, Polynomial.coeff_C_zero]
  have hpos : 1 ≤ Nat.choose (N + c 0) N := Nat.choose_pos (Nat.le_add_right N (c 0))
  have hle : term f₀ ≤ ∑ f : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N}, term f :=
    Finset.single_le_sum (f := term) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ f₀)
  rw [hf₀_val] at hle
  exact hpos.trans hle

/-- **Constant-Term Positivity Over `ℤ[X]` When $S_0 = 0$**: when `S 0 = 0`, the constant term
($q^0$ coefficient) of $[u^N] \prod_{t = 0}^M (1 - q^{S_t} u)^{-(1 + c_t)} \in ℤ[X]$ is at least
`1`. -/
theorem one_le_constantCoeff_coeffExtract_prod_negBinom_int (M N : ℕ) (S c : ℕ → ℕ)
    (hS0 : S 0 = 0) :
    (1 : ℤ) ≤
      (coeffExtract ℤ[X] N
        (∏ t ∈ Finset.range (M + 1),
          (((1 - PowerSeries.C (Polynomial.X ^ S t : ℤ[X]) * PowerSeries.X).invOfUnit 1) ^
            (1 + c t)))).coeff 0 := by
  rw [coeffExtract_prod_negBinom_poly ℤ M N S c, Polynomial.finsetSum_coeff]
  let f₀ : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N} :=
    ⟨fun t ↦ if (t : ℕ) = 0 then N else 0, by
      rw [Fin.sum_univ_succ]
      simp⟩
  have hnonneg : ∀ f ∈ (Finset.univ : Finset {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N}),
      (0 : ℤ) ≤
        (Polynomial.C (∏ t : Fin (M + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : ℤ)) *
          Polynomial.X ^ (∑ t : Fin (M + 1), S t.1 * f.1 t)).coeff 0 := by
    intro f _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]
      exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · simp
  have hf₀_val :
      (Polynomial.C (∏ t : Fin (M + 1), (Nat.choose (f₀.1 t + c t.1) (f₀.1 t) : ℤ)) *
        Polynomial.X ^ (∑ t : Fin (M + 1), S t.1 * f₀.1 t)).coeff 0 =
      (Nat.choose (N + c 0) N : ℤ) := by
    have hsum0 : ∑ t : Fin (M + 1), S t.1 * f₀.1 t = 0 := by
      rw [Fin.sum_univ_succ]
      simp [f₀, hS0]
    have hprod0 : ∏ t : Fin (M + 1), (Nat.choose (f₀.1 t + c t.1) (f₀.1 t) : ℤ) =
        (Nat.choose (N + c 0) N : ℤ) := by
      rw [Fin.prod_univ_succ]
      simp [f₀]
    rw [hsum0, hprod0, pow_zero, mul_one, Polynomial.coeff_C_zero]
  have hpos : (1 : ℤ) ≤ (Nat.choose (N + c 0) N : ℤ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right N (c 0))
  exact hpos.trans (hf₀_val ▸ Finset.single_le_sum hnonneg (Finset.mem_univ f₀))

end Papers.arxiv_2105_07731
