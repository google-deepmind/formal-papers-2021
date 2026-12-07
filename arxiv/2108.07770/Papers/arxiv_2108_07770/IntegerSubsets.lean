module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad Latifi Jebelli, "Lattice
   models and super telescoping formula", arXiv:2108.07770 (v2),
   https://arxiv.org/abs/2108.07770. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Integer Subsets, Boundaries, Length Classes, and Weights

Formalizes the family of integer subsets $S \subset \mathbb{R}$ consisting of finite unions of
closed intervals $[a_j, b_j]$ with $a_j, b_j \in \mathbb{Z}^+ = \mathbb{N}$
(`main.tex`, Section 1), their boundary $\partial S$, Lebesgue
length $|S|$, component count $L(S)$, length classes $\mathcal{A}_n$ and bounded cutoffs
$\mathcal{A}_{n, M}$, weights $w(S)$ and $w_\beta(S)$, and the classical $n = 1$, $\beta = 1$
telescoping sum.

## Main declarations

* `Papers.arxiv_2108_07770.IsIntegerSubset`, `Papers.arxiv_2108_07770.IntegerSubset`:
  subsets $S \subset \mathbb{R}$ equal to finite disjoint unions of non-degenerate integer-endpoint
  intervals $[a_j, b_j]$ with $0 \le a_1 < b_1 < \dots < a_L < b_L$.
* `Papers.arxiv_2108_07770.IntegerSubset.boundary`,
  `Papers.arxiv_2108_07770.IntegerSubset.ofBoundary`,
  `Papers.arxiv_2108_07770.IntegerSubset.boundaryEquiv`: equivalence between `IntegerSubset`
  and even-cardinality `Finset ℕ` matching topological `frontier S.toSet`.
* `Papers.arxiv_2108_07770.IntegerSubset.length`,
  `Papers.arxiv_2108_07770.IntegerSubset.numComponents`,
  `Papers.arxiv_2108_07770.IntegerSubset.volume_toSet`: length $|S|$ matching Lebesgue measure
  and component count $L(S) = |\partial S| / 2$.
* `Papers.arxiv_2108_07770.lengthClass`, `Papers.arxiv_2108_07770.boundedLengthClass`,
  `Papers.arxiv_2108_07770.boundedSet`: $\mathcal{A}_n$, $\mathcal{A}_{n, M}$, and
  $\{S \in \mathcal{A} : S \subset [0, M]\}$.
* `Papers.arxiv_2108_07770.IntegerSubset.weight`,
  `Papers.arxiv_2108_07770.IntegerSubset.realWeight`,
  `Papers.arxiv_2108_07770.IntegerSubset.paramWeight`,
  `Papers.arxiv_2108_07770.hasSum_weight_lengthClass_one`: subset weights and the classical
  telescoping formula for $n = 1$, $\beta = 1$.

## Source correspondence

* `main.tex:76-85` (§1): `IsIntegerSubset`, `IntegerSubset`, `boundary`, `weight`,
  `hasSum_weight_unitInterval`, `hasSum_weight_lengthClass_one`.
* `main.tex:96-100, 126-128` (§1): `lengthClass`, `paramWeight`, `realWeight`.
* `main.tex:305` (§2.1): `boundedLengthClass`.
* `main.tex:385-390` (§2.2): `IntegerSubset.point_trichotomy`.

## Formalization Notes

None for the definitions in this module. Note that Figure 2 (`set_124568.png`) illustrates a set
in $\mathcal{A}_3$ whose caption writes $[1,2]\cup[4,5]\cup[6,8]$ while the figure plots
$[1,2]\cup[4,5]\cup[6,7]$ (length $3$).
-/

public section

namespace Papers.arxiv_2108_07770

open MeasureTheory Set
open scoped ENNReal

/-- Disjoint union of consecutive closed intervals `[a, b]` from a list of natural endpoints. -/
@[expose] def unionIntervalList : List ℕ → Set ℝ
  | a :: b :: rest => Set.Icc (a : ℝ) (b : ℝ) ∪ unionIntervalList rest
  | _ => ∅

@[simp]
theorem unionIntervalList_nil : unionIntervalList [] = ∅ := rfl

@[simp]
theorem unionIntervalList_singleton (a : ℕ) : unionIntervalList [a] = ∅ := rfl

@[simp]
theorem unionIntervalList_cons_cons (a b : ℕ) (rest : List ℕ) :
    unionIntervalList (a :: b :: rest) = Set.Icc (a : ℝ) (b : ℝ) ∪ unionIntervalList rest :=
  rfl

/-- Total interval length of a list of consecutive endpoint pairs. -/
@[expose] def intervalListLength : List ℕ → ℕ
  | a :: b :: rest => (b - a) + intervalListLength rest
  | _ => 0

@[simp]
theorem intervalListLength_nil : intervalListLength [] = 0 := rfl

@[simp]
theorem intervalListLength_singleton (a : ℕ) : intervalListLength [a] = 0 := rfl

@[simp]
theorem intervalListLength_cons_cons (a b : ℕ) (rest : List ℕ) :
    intervalListLength (a :: b :: rest) = (b - a) + intervalListLength rest := rfl

private lemma unionIntervalList_subset_Ici {l : List ℕ} (hl : l.SortedLT) {a : ℕ}
    (ha : ∀ x ∈ l, a ≤ x) : unionIntervalList l ⊆ Set.Ici (a : ℝ) := by
  match l with
  | [] => simp
  | [x] => simp
  | x :: y :: rest =>
    have hcons := (List.sortedLT_cons.mp hl)
    have hcons2 := (List.sortedLT_cons.mp hcons.2)
    intro t ht
    rw [unionIntervalList_cons_cons, Set.mem_union] at ht
    rcases ht with ⟨hxt, _⟩ | hrest
    · exact le_trans (Nat.cast_le.mpr (ha x (by simp))) hxt
    · exact unionIntervalList_subset_Ici hcons2.2 (fun z hz ↦ ha z (by simp [hz])) hrest

private lemma unionIntervalList_subset_Iic {l : List ℕ} {M : ℕ} (hM : ∀ x ∈ l, x ≤ M) :
    unionIntervalList l ⊆ Set.Iic (M : ℝ) := by
  match l with
  | [] => simp
  | [x] => simp
  | x :: y :: rest =>
    intro t ht
    rw [unionIntervalList_cons_cons, Set.mem_union] at ht
    rcases ht with ⟨_, hty⟩ | hrest
    · exact le_trans hty (Nat.cast_le.mpr (hM y (by simp)))
    · exact unionIntervalList_subset_Iic (fun z hz ↦ hM z (by simp [hz])) hrest

private lemma isClosed_unionIntervalList (l : List ℕ) : IsClosed (unionIntervalList l) := by
  match l with
  | [] => simp
  | [x] => simp
  | _ :: _ :: rest =>
    rw [unionIntervalList_cons_cons]
    exact isClosed_Icc.union (isClosed_unionIntervalList rest)

private lemma disjoint_Icc_unionIntervalList {a b : ℕ} {rest : List ℕ}
    (hl : (a :: b :: rest).SortedLT) :
    Disjoint (Set.Icc (a : ℝ) (b : ℝ)) (unionIntervalList rest) := by
  have hcons := (List.sortedLT_cons.mp hl)
  have hcons2 := (List.sortedLT_cons.mp hcons.2)
  rw [Set.disjoint_iff]
  intro t ⟨⟨_, htb⟩, htrest⟩
  have hsub := unionIntervalList_subset_Ici hcons2.2
    (fun z hz ↦ Nat.succ_le_of_lt (hcons2.1 z hz)) htrest
  have h1 : ((b + 1 : ℕ) : ℝ) ≤ t := hsub
  push_cast at h1
  linarith

private lemma frontier_unionIntervalList_even {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) :
    frontier (unionIntervalList l) = {x : ℝ | ∃ n ∈ l, (n : ℝ) = x} := by
  match l with
  | [] => simp
  | [x] => simp at heven
  | a :: b :: rest =>
    have heven_rest : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    have hcons := (List.sortedLT_cons.mp hl)
    have hcons2 := (List.sortedLT_cons.mp hcons.2)
    have hab : a < b := hcons.1 b (by simp)
    have hclosed1 : IsClosed (Set.Icc (a : ℝ) (b : ℝ)) := isClosed_Icc
    have hclosed2 : IsClosed (unionIntervalList rest) := isClosed_unionIntervalList rest
    have hsep : Disjoint (Set.Icc (a : ℝ) (b : ℝ)) (unionIntervalList rest) :=
      disjoint_Icc_unionIntervalList hl
    have hint_union :
        interior (Set.Icc (a : ℝ) (b : ℝ) ∪ unionIntervalList rest) =
          interior (Set.Icc (a : ℝ) (b : ℝ)) ∪ interior (unionIntervalList rest) := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases mem_interior.mp hx with ⟨U, hUsub, hUopen, hxU⟩
        by_cases hxa : x ≤ (b : ℝ) + (1 / 2 : ℝ)
        · have hUsub1 : U ∩ Set.Iio ((b : ℝ) + 1) ⊆ Set.Icc (a : ℝ) (b : ℝ) := by
            intro y ⟨hyU, hyb⟩
            rcases hUsub hyU with hy1 | hy2
            · exact hy1
            · have hy_ge : ((b + 1 : ℕ) : ℝ) ≤ y :=
                unionIntervalList_subset_Ici hcons2.2
                  (fun z hz ↦ Nat.succ_le_of_lt (hcons2.1 z hz)) hy2
              have hyb' : y < (b : ℝ) + 1 := hyb
              push_cast at hy_ge
              linarith
          left
          exact mem_interior.mpr ⟨U ∩ Set.Iio ((b : ℝ) + 1), hUsub1, hUopen.inter isOpen_Iio,
            ⟨hxU, by change x < (b : ℝ) + 1; linarith⟩⟩
        · have hUsub2 : U ∩ Set.Ioi ((b : ℝ) + (1 / 2 : ℝ)) ⊆ unionIntervalList rest := by
            intro y ⟨hyU, hyb⟩
            rcases hUsub hyU with ⟨_, hyb'⟩ | hy2
            · have hyb_gt : (b : ℝ) + (1 / 2 : ℝ) < y := hyb
              linarith
            · exact hy2
          right
          exact mem_interior.mpr ⟨U ∩ Set.Ioi ((b : ℝ) + (1 / 2 : ℝ)), hUsub2,
            hUopen.inter isOpen_Ioi, ⟨hxU, not_le.mp hxa⟩⟩
      · exact Set.union_subset (interior_mono Set.subset_union_left)
          (interior_mono Set.subset_union_right)
    have hfront_union :
        frontier (Set.Icc (a : ℝ) (b : ℝ) ∪ unionIntervalList rest) =
          frontier (Set.Icc (a : ℝ) (b : ℝ)) ∪ frontier (unionIntervalList rest) := by
      rw [frontier, frontier, frontier, (hclosed1.union hclosed2).closure_eq,
        hclosed1.closure_eq, hclosed2.closure_eq, hint_union]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hnot⟩
        · left; exact ⟨hx1, fun hi ↦ hnot (Or.inl hi)⟩
        · right; exact ⟨hx2, fun hi ↦ hnot (Or.inr hi)⟩
      · rintro (⟨hx1, hnot1⟩ | ⟨hx2, hnot2⟩)
        · refine ⟨Or.inl hx1, ?_⟩
          rintro (hi1 | hi2)
          · exact hnot1 hi1
          · exact hsep.notMem_of_mem_left hx1 (interior_subset hi2)
        · refine ⟨Or.inr hx2, ?_⟩
          rintro (hi1 | hi2)
          · exact hsep.notMem_of_mem_right hx2 (interior_subset hi1)
          · exact hnot2 hi2
    rw [unionIntervalList_cons_cons, hfront_union,
      frontier_Icc (Nat.cast_le.mpr hab.le),
      frontier_unionIntervalList_even hcons2.2 heven_rest]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      List.mem_cons]
    constructor
    · rintro ((rfl | rfl) | ⟨n, hn, rfl⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨n, Or.inr (Or.inr hn), rfl⟩
    · rintro ⟨n, rfl | rfl | hn, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨n, hn, rfl⟩

private lemma interior_unionIntervalList_even {l : List ℕ} (heven : Even l.length) :
    interior (unionIntervalList l) =
      unionIntervalList l \ frontier (unionIntervalList l) := by
  have _ := heven
  rw [frontier, (isClosed_unionIntervalList l).closure_eq]
  ext x
  simp only [Set.mem_sdiff]
  constructor
  · intro hx
    exact ⟨interior_subset hx, fun h ↦ h.2 hx⟩
  · rintro ⟨hx, hnot⟩
    by_contra hxint
    exact hnot ⟨hx, hxint⟩

private lemma volume_unionIntervalList_even {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) :
    volume (unionIntervalList l) = (intervalListLength l : ℝ≥0∞) := by
  match l with
  | [] => simp
  | [x] => simp at heven
  | a :: b :: rest =>
    have heven_rest : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    have hcons := List.sortedLT_cons.mp hl
    have hcons2 := List.sortedLT_cons.mp hcons.2
    have hab : a < b := hcons.1 b (by simp)
    rw [unionIntervalList_cons_cons, intervalListLength_cons_cons, Nat.cast_add,
      measure_union (disjoint_Icc_unionIntervalList hl)
        (isClosed_unionIntervalList rest).measurableSet,
      Real.volume_Icc, volume_unionIntervalList_even hcons2.2 heven_rest]
    have hdiff : ((b : ℝ) - (a : ℝ)) = ((b - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab.le]
    rw [hdiff, ENNReal.ofReal_natCast]

private lemma unionIntervalList_eq_imp_mem_iff {B₁ B₂ : Finset ℕ} (hB₁ : Even B₁.card)
    (hB₂ : Even B₂.card)
    (h : unionIntervalList (B₁.sort (· ≤ ·)) = unionIntervalList (B₂.sort (· ≤ ·))) :
    B₁ = B₂ := by
  have hfr := congrArg frontier h
  rw [frontier_unionIntervalList_even (Finset.sortedLT_sort B₁) (by simpa using hB₁),
    frontier_unionIntervalList_even (Finset.sortedLT_sort B₂) (by simpa using hB₂)] at hfr
  ext i
  have hi := congrArg (fun S : Set ℝ ↦ (i : ℝ) ∈ S) hfr
  simp only [Set.mem_ofPred_eq, Finset.mem_sort, Nat.cast_inj, exists_eq_right] at hi
  exact iff_of_eq hi

/-- Predicate characterizing integer subsets $S \subset \mathbb{R}$ as finite disjoint unions of
closed intervals $[a_j, b_j]$ with $a_j, b_j \in \mathbb{N}$ and $a_1 < b_1 < \dots < a_L < b_L$.
-/
@[expose] def IsIntegerSubset (S : Set ℝ) : Prop :=
  ∃ B : Finset ℕ, Even B.card ∧ S = unionIntervalList (B.sort (· ≤ ·))

/-- Definitional unfolding of `IsIntegerSubset`. -/
theorem isIntegerSubset_def (S : Set ℝ) :
    IsIntegerSubset S =
      (∃ B : Finset ℕ, Even B.card ∧ S = unionIntervalList (B.sort (· ≤ ·))) := rfl

/-- Characterization of `IsIntegerSubset`. -/
theorem isIntegerSubset_iff {S : Set ℝ} :
    IsIntegerSubset S ↔ ∃ B : Finset ℕ, Even B.card ∧ S = unionIntervalList (B.sort (· ≤ ·)) :=
  Iff.rfl

/-- The empty set $\emptyset \subset \mathbb{R}$ is an integer subset. -/
theorem isIntegerSubset_empty : IsIntegerSubset (∅ : Set ℝ) :=
  ⟨∅, by simp, by simp⟩

/-- Any non-degenerate closed interval $[a, b]$ with $a < b$ in $\mathbb{N}$ is an integer subset.
-/
theorem isIntegerSubset_Icc {a b : ℕ} (hab : a < b) :
    IsIntegerSubset (Set.Icc (a : ℝ) (b : ℝ)) := by
  refine ⟨{a, b}, ?_, ?_⟩
  · rw [Finset.card_pair hab.ne]; exact even_two
  · have hsort : ({a, b} : Finset ℕ).sort (· ≤ ·) = [a, b] := by
      have hs := Finset.sortedLT_sort ({a, b} : Finset ℕ)
      have hlen : (({a, b} : Finset ℕ).sort (· ≤ ·)).length = 2 := by
        rw [Finset.length_sort, Finset.card_pair hab.ne]
      match hl : ({a, b} : Finset ℕ).sort (· ≤ ·) with
      | [x, y] =>
        rw [hl] at hs
        have hxy : x < y := (List.sortedLT_cons.mp hs).1 y (by simp)
        have hxmem : x ∈ ({a, b} : Finset ℕ) := by
          rw [← Finset.mem_sort (· ≤ ·), hl]; simp
        have hymem : y ∈ ({a, b} : Finset ℕ) := by
          rw [← Finset.mem_sort (· ≤ ·), hl]; simp
        rcases Finset.mem_insert.mp hxmem with rfl | hx_b
        · rcases Finset.mem_insert.mp hymem with rfl | hy_b
          · exact absurd hxy (lt_irrefl _)
          · rw [Finset.mem_singleton.mp hy_b]
        · have hx_eq := Finset.mem_singleton.mp hx_b
          subst hx_eq
          rcases Finset.mem_insert.mp hymem with rfl | hy_b
          · omega
          · rw [Finset.mem_singleton.mp hy_b] at hxy; exact absurd hxy (lt_irrefl _)
      | [] => simp [hl] at hlen
      | [_] => simp [hl] at hlen
      | _ :: _ :: _ :: _ => simp [hl] at hlen
    rw [hsort, unionIntervalList_cons_cons, unionIntervalList_nil, Set.union_empty]

/-- An integer subset $S \subset \mathbb{R}$ as a genuine subset of $\mathbb{R}$ bundled with
its integer-interval union property. -/
@[ext]
structure IntegerSubset where
  /-- Underlying subset of $\mathbb{R}$. -/
  toSet : Set ℝ
  /-- Proof that `toSet` is a finite union of disjoint non-degenerate integer intervals. -/
  isIntegerSubset' : IsIntegerSubset toSet

namespace IntegerSubset

instance : SetLike IntegerSubset ℝ where
  coe S := S.toSet
  coe_injective _ _ h := IntegerSubset.ext h

noncomputable instance : DecidableEq IntegerSubset := Classical.decEq _

@[simp]
theorem mem_toSet_iff {S : IntegerSubset} {x : ℝ} : x ∈ S.toSet ↔ x ∈ S := Iff.rfl

/-- Construct an `IntegerSubset` from an even-cardinality finite set of boundary integers. -/
@[expose] noncomputable def ofBoundary (B : Finset ℕ) (hB : Even B.card) : IntegerSubset where
  toSet := unionIntervalList (B.sort (· ≤ ·))
  isIntegerSubset' := ⟨B, hB, rfl⟩

/-- Definitional unfolding of `IntegerSubset.ofBoundary`. -/
theorem ofBoundary_def (B : Finset ℕ) (hB : Even B.card) :
    (ofBoundary B hB).toSet = unionIntervalList (B.sort (· ≤ ·)) := rfl

@[simp]
theorem toSet_ofBoundary (B : Finset ℕ) (hB : Even B.card) :
    (ofBoundary B hB).toSet = unionIntervalList (B.sort (· ≤ ·)) := rfl

/-- The finite set $\partial S \subset \mathbb{N}$ of boundary integers of an `IntegerSubset`. -/
noncomputable def boundary (S : IntegerSubset) : Finset ℕ :=
  S.isIntegerSubset'.choose

/-- Definitional characterization of `IntegerSubset.boundary`. -/
theorem boundary_spec (S : IntegerSubset) :
    Even S.boundary.card ∧ S.toSet = unionIntervalList (S.boundary.sort (· ≤ ·)) :=
  S.isIntegerSubset'.choose_spec

/-- The boundary $\partial S$ of an integer subset has even cardinality. -/
theorem even_card_boundary (S : IntegerSubset) : Even S.boundary.card :=
  (S.boundary_spec).1

/-- `S.toSet` is recovered from `S.boundary` via `unionIntervalList`. -/
theorem toSet_eq_unionIntervalList_boundary (S : IntegerSubset) :
    S.toSet = unionIntervalList (S.boundary.sort (· ≤ ·)) :=
  (S.boundary_spec).2

@[simp]
theorem boundary_ofBoundary (B : Finset ℕ) (hB : Even B.card) :
    (ofBoundary B hB).boundary = B := by
  have hs := (ofBoundary B hB).boundary_spec
  exact unionIntervalList_eq_imp_mem_iff hs.1 hB hs.2.symm

@[simp]
theorem ofBoundary_boundary (S : IntegerSubset) :
    ofBoundary S.boundary S.even_card_boundary = S := by
  ext x
  rw [toSet_ofBoundary, ← S.toSet_eq_unionIntervalList_boundary]

/-- Equivalence between `IntegerSubset` and even-cardinality subsets of $\mathbb{N}$. -/
@[expose] noncomputable def boundaryEquiv : IntegerSubset ≃ {B : Finset ℕ // Even B.card} where
  toFun S := ⟨S.boundary, S.even_card_boundary⟩
  invFun B := ofBoundary B.1 B.2
  left_inv S := S.ofBoundary_boundary
  right_inv B := Subtype.ext (boundary_ofBoundary B.1 B.2)

@[simp]
theorem boundaryEquiv_apply (S : IntegerSubset) :
    (boundaryEquiv S).1 = S.boundary := rfl

@[simp]
theorem boundaryEquiv_symm_apply (B : {B : Finset ℕ // Even B.card}) :
    boundaryEquiv.symm B = ofBoundary B.1 B.2 := rfl

instance : Countable IntegerSubset := boundaryEquiv.injective.countable

/-- The empty integer subset $\emptyset \in \mathcal{A}_0$. -/
@[expose] noncomputable def empty : IntegerSubset := ofBoundary ∅ (by simp)

noncomputable instance : EmptyCollection IntegerSubset := ⟨empty⟩

@[simp]
theorem toSet_empty : ((∅ : IntegerSubset).toSet) = ∅ := by
  change empty.toSet = ∅
  rw [empty, toSet_ofBoundary]
  simp

@[simp]
theorem boundary_empty : (∅ : IntegerSubset).boundary = ∅ := by
  change empty.boundary = ∅
  rw [empty, boundary_ofBoundary]

/-- Topological frontier $\partial S$ in $\mathbb{R}$ coincides with `S.boundary` cast to
$\mathbb{R}$. -/
theorem frontier_toSet (S : IntegerSubset) :
    frontier S.toSet = {x : ℝ | ∃ i ∈ S.boundary, (i : ℝ) = x} := by
  rw [S.toSet_eq_unionIntervalList_boundary,
    frontier_unionIntervalList_even (Finset.sortedLT_sort S.boundary)
      (by simpa using S.even_card_boundary)]
  ext x
  simp

@[simp]
theorem mem_boundary_iff_mem_frontier {S : IntegerSubset} {i : ℕ} :
    i ∈ S.boundary ↔ (i : ℝ) ∈ frontier S.toSet := by
  rw [S.frontier_toSet]
  simp

/-- Any integer subset $S \subset \mathbb{R}$ is closed in $\mathbb{R}$. -/
theorem isClosed_toSet (S : IntegerSubset) : IsClosed S.toSet := by
  rw [S.toSet_eq_unionIntervalList_boundary]
  exact isClosed_unionIntervalList _

/-- Any integer subset $S \subset \mathbb{R}$ is compact in $\mathbb{R}$. -/
theorem isCompact_toSet (S : IntegerSubset) : IsCompact S.toSet := by
  let M : ℕ := S.boundary.sup id
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := (M : ℝ)))
    S.isClosed_toSet ?_
  rw [S.toSet_eq_unionIntervalList_boundary, ← Set.Ici_inter_Iic]
  refine Set.subset_inter
    (by
      rw [← Nat.cast_zero]
      exact unionIntervalList_subset_Ici (Finset.sortedLT_sort S.boundary)
        (fun x _ ↦ Nat.zero_le x))
    (unionIntervalList_subset_Iic fun x hx ↦
      Finset.le_sup (f := id) ((Finset.mem_sort _).mp hx))

/-- Every real point belongs to exactly one of $\partial S$, $S^\circ$, or $(S^c)^\circ$. -/
theorem point_trichotomy (S : IntegerSubset) (x : ℝ) :
    (x ∈ frontier S.toSet ∧ x ∉ interior S.toSet ∧ x ∉ interior S.toSetᶜ) ∨
    (x ∉ frontier S.toSet ∧ x ∈ interior S.toSet ∧ x ∉ interior S.toSetᶜ) ∨
    (x ∉ frontier S.toSet ∧ x ∉ interior S.toSet ∧ x ∈ interior S.toSetᶜ) := by
  by_cases hfr : x ∈ frontier S.toSet
  · left
    refine ⟨hfr, hfr.2, ?_⟩
    rw [← frontier_compl] at hfr
    exact hfr.2
  · by_cases hS : x ∈ S.toSet
    · right; left
      have hint : x ∈ interior S.toSet := by
        rw [S.toSet_eq_unionIntervalList_boundary,
          interior_unionIntervalList_even (by simpa using S.even_card_boundary),
          ← S.toSet_eq_unionIntervalList_boundary]
        exact ⟨hS, hfr⟩
      exact ⟨hfr, hint, fun hc ↦ (interior_subset hc) hS⟩
    · right; right
      have hnot_int : x ∉ interior S.toSet := fun h ↦ hS (interior_subset h)
      have hc : x ∈ interior S.toSetᶜ := by
        rw [interior_compl, S.isClosed_toSet.closure_eq]
        exact hS
      exact ⟨hfr, hnot_int, hc⟩

/-- Number of connected interval components $L(S) = |\partial S| / 2$. -/
@[expose] noncomputable def numComponents (S : IntegerSubset) : ℕ := S.boundary.card / 2

/-- Definitional unfolding of `IntegerSubset.numComponents`. -/
theorem numComponents_def (S : IntegerSubset) : S.numComponents = S.boundary.card / 2 := rfl

@[simp]
theorem two_mul_numComponents (S : IntegerSubset) : 2 * S.numComponents = S.boundary.card := by
  rcases S.even_card_boundary with ⟨k, hk⟩
  rw [numComponents_def, hk]
  omega

@[simp]
theorem numComponents_empty : (∅ : IntegerSubset).numComponents = 0 := by
  simp [numComponents_def]

@[simp]
theorem numComponents_eq_zero_iff {S : IntegerSubset} : S.numComponents = 0 ↔ S = ∅ := by
  constructor
  · intro h
    have hcard : S.boundary.card = 0 := by rw [← S.two_mul_numComponents, h, mul_zero]
    rw [Finset.card_eq_zero] at hcard
    ext x
    rw [S.toSet_eq_unionIntervalList_boundary, hcard]
    simp
  · rintro rfl; simp

/-- Total Lebesgue length $|S| = \sum_{j=1}^L (b_j - a_j)$ of an integer subset. -/
@[expose] noncomputable def length (S : IntegerSubset) : ℕ :=
  intervalListLength (S.boundary.sort (· ≤ ·))

/-- Definitional unfolding of `IntegerSubset.length`. -/
theorem length_def (S : IntegerSubset) :
    S.length = intervalListLength (S.boundary.sort (· ≤ ·)) := rfl

@[simp]
theorem length_empty : (∅ : IntegerSubset).length = 0 := by
  simp [length_def]

/-- Total length $|S|$ agrees with the Lebesgue measure `volume S.toSet`. -/
theorem volume_toSet (S : IntegerSubset) :
    volume S.toSet = (S.length : ℝ≥0∞) := by
  rw [S.toSet_eq_unionIntervalList_boundary, S.length_def]
  exact volume_unionIntervalList_even (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary)

theorem intervalListLength_eq_zero_iff {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) :
    intervalListLength l = 0 ↔ l = [] := by
  match l with
  | [] => simp
  | [x] => simp at heven
  | a :: b :: rest =>
    have hab : a < b := (List.sortedLT_cons.mp hl).1 b (by simp)
    rw [intervalListLength_cons_cons]
    constructor
    · intro h; omega
    · intro h; cases h

@[simp]
theorem length_eq_zero_iff {S : IntegerSubset} : S.length = 0 ↔ S = ∅ := by
  rw [length_def, intervalListLength_eq_zero_iff (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary)]
  constructor
  · intro h
    have hcard : S.boundary.card = 0 := by rw [← Finset.length_sort (· ≤ ·), h, List.length_nil]
    rw [Finset.card_eq_zero] at hcard
    ext x; rw [S.toSet_eq_unionIntervalList_boundary, hcard]; simp
  · rintro rfl; simp

/-- An `IntegerSubset` is contained in $[0, M]$ iff all its boundary points are $\le M$. -/
theorem toSet_subset_Icc_iff {S : IntegerSubset} {M : ℕ} :
    S.toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ) ↔ ∀ i ∈ S.boundary, i ≤ M := by
  constructor
  · intro hsub i hi
    have hmem : (i : ℝ) ∈ S.toSet := by
      rw [← S.isClosed_toSet.closure_eq]
      exact frontier_subset_closure (mem_boundary_iff_mem_frontier.mp hi)
    exact Nat.cast_le.mp (hsub hmem).2
  · intro hle
    rw [S.toSet_eq_unionIntervalList_boundary, ← Set.Ici_inter_Iic]
    exact Set.subset_inter
      (by
        rw [← Nat.cast_zero]
        exact unionIntervalList_subset_Ici (Finset.sortedLT_sort S.boundary)
          (fun x _ ↦ Nat.zero_le x))
      (unionIntervalList_subset_Iic fun x hx ↦ hle x ((Finset.mem_sort _).mp hx))

/-- If $S \subset [0, M]$, then $|S| \le M$. -/
theorem length_le_of_subset_Icc {S : IntegerSubset} {M : ℕ}
    (hS : S.toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ)) : S.length ≤ M := by
  have hle : volume S.toSet ≤ volume (Set.Icc (0 : ℝ) (M : ℝ)) := measure_mono hS
  rw [S.volume_toSet, Real.volume_Icc, sub_zero, ENNReal.ofReal_natCast] at hle
  exact_mod_cast hle

/-- Construct a single interval $[a, b]$ as an `IntegerSubset`. -/
@[expose] noncomputable def singleInterval (a b : ℕ) (hab : a < b) : IntegerSubset where
  toSet := Set.Icc (a : ℝ) (b : ℝ)
  isIntegerSubset' := isIntegerSubset_Icc hab

@[simp]
theorem toSet_singleInterval (a b : ℕ) (hab : a < b) :
    (singleInterval a b hab).toSet = Set.Icc (a : ℝ) (b : ℝ) := rfl

@[simp]
theorem boundary_singleInterval (a b : ℕ) (hab : a < b) :
    (singleInterval a b hab).boundary = {a, b} := by
  ext i
  rw [mem_boundary_iff_mem_frontier, toSet_singleInterval, frontier_Icc (Nat.cast_le.mpr hab.le)]
  simp [Nat.cast_inj]

@[simp]
theorem length_singleInterval (a b : ℕ) (hab : a < b) :
    (singleInterval a b hab).length = b - a := by
  have hvol := (singleInterval a b hab).volume_toSet
  rw [toSet_singleInterval, Real.volume_Icc, ← Nat.cast_sub hab.le, ENNReal.ofReal_natCast] at hvol
  exact_mod_cast hvol.symm

/-- The moving unit interval $S_k = [k, k + 1] \in \mathcal{A}_1$ (shifted to $0$-indexed `k`). -/
@[expose] noncomputable def unitInterval (k : ℕ) : IntegerSubset :=
  singleInterval k (k + 1) (Nat.lt_succ_self k)

/-- Definitional unfolding of `IntegerSubset.unitInterval`. -/
theorem unitInterval_def (k : ℕ) :
    unitInterval k = singleInterval k (k + 1) (Nat.lt_succ_self k) := rfl

@[simp]
theorem toSet_unitInterval (k : ℕ) :
    (unitInterval k).toSet = Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := rfl

@[simp]
theorem boundary_unitInterval (k : ℕ) : (unitInterval k).boundary = {k, k + 1} :=
  boundary_singleInterval k (k + 1) (Nat.lt_succ_self k)

@[simp]
theorem length_unitInterval (k : ℕ) : (unitInterval k).length = 1 := by
  simp [unitInterval]

theorem unitInterval_injective : Function.Injective unitInterval := by
  intro k₁ k₂ h
  have hb := congrArg boundary h
  rw [boundary_unitInterval, boundary_unitInterval] at hb
  have hk₁ : k₁ ∈ ({k₂, k₂ + 1} : Finset ℕ) := by rw [← hb]; simp
  have hk₂ : k₂ ∈ ({k₁, k₁ + 1} : Finset ℕ) := by rw [hb]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
  omega

/-- Classical weight $w(S) = \prod_{i \in \partial S} \frac{1}{i + 1}$. -/
@[expose] noncomputable def weight (S : IntegerSubset) : ℝ :=
  ∏ i ∈ S.boundary, ((i : ℝ) + 1)⁻¹

/-- Definitional unfolding of `IntegerSubset.weight`. -/
theorem weight_def (S : IntegerSubset) :
    S.weight = ∏ i ∈ S.boundary, ((i : ℝ) + 1)⁻¹ := rfl

@[simp]
theorem weight_empty : (∅ : IntegerSubset).weight = 1 := by
  simp [weight_def]

/-- Parameterized real weight $w_\beta(S) = \prod_{i \in \partial S} \frac{1}{i\beta + 1}$. -/
@[expose] noncomputable def realWeight (β : ℝ) (S : IntegerSubset) : ℝ :=
  ∏ i ∈ S.boundary, ((i : ℝ) * β + 1)⁻¹

/-- Definitional unfolding of `IntegerSubset.realWeight`. -/
theorem realWeight_def (β : ℝ) (S : IntegerSubset) :
    S.realWeight β = ∏ i ∈ S.boundary, ((i : ℝ) * β + 1)⁻¹ := rfl

@[simp]
theorem realWeight_empty (β : ℝ) : (∅ : IntegerSubset).realWeight β = 1 := by
  simp [realWeight_def]

@[simp]
theorem realWeight_one (S : IntegerSubset) : S.realWeight 1 = S.weight := by
  simp [realWeight_def, weight_def]

/-- Parameterized complex weight $w_\beta(S) = \prod_{i \in \partial S} \frac{1}{i\beta + 1}$. -/
@[expose] noncomputable def paramWeight (β : ℂ) (S : IntegerSubset) : ℂ :=
  ∏ i ∈ S.boundary, ((i : ℂ) * β + 1)⁻¹

/-- Definitional unfolding of `IntegerSubset.paramWeight`. -/
theorem paramWeight_def (β : ℂ) (S : IntegerSubset) :
    S.paramWeight β = ∏ i ∈ S.boundary, ((i : ℂ) * β + 1)⁻¹ := rfl

@[simp]
theorem paramWeight_empty (β : ℂ) : (∅ : IntegerSubset).paramWeight β = 1 := by
  simp [paramWeight_def]

@[simp]
theorem paramWeight_ofReal (β : ℝ) (S : IntegerSubset) :
    S.paramWeight (β : ℂ) = (S.realWeight β : ℂ) := by
  simp only [paramWeight_def, realWeight_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast; rfl

end IntegerSubset

/-- The family $\mathcal{A}_n$ of integer subsets with total length $|S| = n$. -/
@[expose] noncomputable def lengthClass (n : ℕ) : Set IntegerSubset :=
  {S : IntegerSubset | S.length = n}

/-- Definitional unfolding of `lengthClass`. -/
theorem lengthClass_def (n : ℕ) : lengthClass n = {S : IntegerSubset | S.length = n} := rfl

@[simp]
theorem mem_lengthClass_iff {n : ℕ} {S : IntegerSubset} : S ∈ lengthClass n ↔ S.length = n :=
  Iff.rfl

instance (n : ℕ) : Countable (lengthClass n) := Subtype.countable

/-- Boundary finsets inside `[0, M]` of even cardinality and total length `n`. -/
@[expose] def boundedBoundaryFinset (n M : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (M + 1)).powerset.filter fun B ↦
    Even B.card ∧ intervalListLength (B.sort (· ≤ ·)) = n

/-- Definitional unfolding of `boundedBoundaryFinset`. -/
theorem boundedBoundaryFinset_def (n M : ℕ) :
    boundedBoundaryFinset n M =
      (Finset.range (M + 1)).powerset.filter fun B ↦
        Even B.card ∧ intervalListLength (B.sort (· ≤ ·)) = n := rfl

@[simp]
theorem mem_boundedBoundaryFinset_iff {n M : ℕ} {B : Finset ℕ} :
    B ∈ boundedBoundaryFinset n M ↔
      (∀ i ∈ B, i ≤ M) ∧ Even B.card ∧ intervalListLength (B.sort (· ≤ ·)) = n := by
  simp only [boundedBoundaryFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_range, Nat.lt_succ_iff]

/-- The finite cutoff $\mathcal{A}_{n, M} = \{S \in \mathcal{A}_n : S \subset [0, M]\}$. -/
@[expose] noncomputable def boundedLengthClass (n M : ℕ) : Finset IntegerSubset :=
  (boundedBoundaryFinset n M).attach.image fun B ↦
    IntegerSubset.ofBoundary B.1 (Finset.mem_filter.mp B.2).2.1

/-- Definitional unfolding of `boundedLengthClass`. -/
theorem boundedLengthClass_def (n M : ℕ) :
    boundedLengthClass n M =
      (boundedBoundaryFinset n M).attach.image fun B ↦
        IntegerSubset.ofBoundary B.1 (Finset.mem_filter.mp B.2).2.1 := rfl

@[simp]
theorem mem_boundedLengthClass_iff {n M : ℕ} {S : IntegerSubset} :
    S ∈ boundedLengthClass n M ↔ S.length = n ∧ S.toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ) := by
  rw [boundedLengthClass, Finset.mem_image]
  constructor
  · rintro ⟨⟨B, hB⟩, _, rfl⟩
    have hB' := Finset.mem_filter.mp hB
    have hsub := Finset.mem_powerset.mp hB'.1
    refine ⟨?_, ?_⟩
    · rw [IntegerSubset.length_def, IntegerSubset.boundary_ofBoundary]; exact hB'.2.2
    · rw [IntegerSubset.toSet_subset_Icc_iff, IntegerSubset.boundary_ofBoundary]
      intro i hi
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hi))
  · rintro ⟨hlen, hsub⟩
    have hB : S.boundary ∈ boundedBoundaryFinset n M := by
      rw [boundedBoundaryFinset, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun i hi ↦ Finset.mem_range.mpr ?_, S.even_card_boundary, ?_⟩
      · exact Nat.lt_succ_of_le ((IntegerSubset.toSet_subset_Icc_iff.mp hsub) i hi)
      · simpa [IntegerSubset.length_def] using hlen
    exact ⟨⟨S.boundary, hB⟩, Finset.mem_attach _ _, S.ofBoundary_boundary⟩

/-- Even-cardinality boundary finsets inside `[0, M]`. -/
@[expose] def boundedEvenFinset (M : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (M + 1)).powerset.filter fun B : Finset ℕ ↦ B.card % 2 = 0

/-- Definitional unfolding of `boundedEvenFinset`. -/
theorem boundedEvenFinset_def (M : ℕ) :
    boundedEvenFinset M =
      (Finset.range (M + 1)).powerset.filter fun B : Finset ℕ ↦ B.card % 2 = 0 := rfl

@[simp]
theorem mem_boundedEvenFinset_iff {M : ℕ} {B : Finset ℕ} :
    B ∈ boundedEvenFinset M ↔ (∀ i ∈ B, i ≤ M) ∧ Even B.card := by
  simp only [boundedEvenFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_range, Nat.lt_succ_iff, Nat.even_iff]

/-- All integer subsets contained in $[0, M]$, i.e. $\bigcup_{n \le M} \mathcal{A}_{n, M}$. -/
@[expose] noncomputable def boundedSet (M : ℕ) : Finset IntegerSubset :=
  (boundedEvenFinset M).attach.image fun B ↦
    IntegerSubset.ofBoundary B.1 (mem_boundedEvenFinset_iff.mp B.2).2

/-- Definitional unfolding of `boundedSet`. -/
theorem boundedSet_def (M : ℕ) :
    boundedSet M =
      (boundedEvenFinset M).attach.image fun B ↦
        IntegerSubset.ofBoundary B.1 (mem_boundedEvenFinset_iff.mp B.2).2 := rfl

@[simp]
theorem mem_boundedSet_iff {M : ℕ} {S : IntegerSubset} :
    S ∈ boundedSet M ↔ S.toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ) := by
  rw [boundedSet, Finset.mem_image]
  constructor
  · rintro ⟨⟨B, hB⟩, _, rfl⟩
    rw [IntegerSubset.toSet_subset_Icc_iff, IntegerSubset.boundary_ofBoundary]
    exact (mem_boundedEvenFinset_iff.mp hB).1
  · intro hsub
    have hB : S.boundary ∈ boundedEvenFinset M :=
      mem_boundedEvenFinset_iff.mpr ⟨IntegerSubset.toSet_subset_Icc_iff.mp hsub,
        S.even_card_boundary⟩
    exact ⟨⟨S.boundary, hB⟩, Finset.mem_attach _ _, S.ofBoundary_boundary⟩

/-- Equivalence between the length-$1$ class $\mathcal{A}_1$ and $\mathbb{N}$ via
$k \mapsto [k, k + 1]$. -/
@[expose] noncomputable def lengthClassOneEquiv : ℕ ≃ lengthClass 1 where
  toFun k := ⟨IntegerSubset.unitInterval k, IntegerSubset.length_unitInterval k⟩
  invFun S := S.1.boundary.min' (by
    rcases S with ⟨S, hS⟩
    have hne : S ≠ ∅ := fun h ↦ by simp [h] at hS
    have hnc : S.numComponents ≠ 0 := fun h ↦ hne (IntegerSubset.numComponents_eq_zero_iff.mp h)
    have hcard : 0 < S.boundary.card := by
      rw [← S.two_mul_numComponents]; omega
    exact Finset.card_pos.mp hcard)
  left_inv k := by
    simp [IntegerSubset.unitInterval]
  right_inv S := by
    ext x
    rcases S with ⟨S, hS⟩
    have hlen1 : intervalListLength (S.boundary.sort (· ≤ ·)) = 1 := hS
    have hl := Finset.sortedLT_sort S.boundary
    have heven : Even (S.boundary.sort (· ≤ ·)).length := by
      simpa using S.even_card_boundary
    match hsort : S.boundary.sort (· ≤ ·) with
    | [] => simp [hsort] at hlen1
    | [a] => simp [hsort] at heven
    | a :: b :: rest =>
      rw [hsort] at hlen1 hl heven
      have hcons := List.sortedLT_cons.mp hl
      have hcons2 := List.sortedLT_cons.mp hcons.2
      have hab : a < b := hcons.1 b (by simp)
      have heven_rest : Even rest.length := by
        rcases heven with ⟨k, hk⟩
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      have hrest_zero : intervalListLength rest = 0 := by
        rw [intervalListLength_cons_cons] at hlen1
        omega
      have hrest_nil : rest = [] :=
        (IntegerSubset.intervalListLength_eq_zero_iff hcons2.2 heven_rest).mp hrest_zero
      subst hrest_nil
      have hb_eq : b = a + 1 := by
        rw [intervalListLength_cons_cons, intervalListLength_nil, add_zero] at hlen1
        omega
      subst hb_eq
      have hne_b : S.boundary.Nonempty :=
        ⟨a, (Finset.mem_sort (· ≤ ·)).mp (hsort ▸ List.mem_cons_self)⟩
      have hmin : S.boundary.min' hne_b = a := by
        apply le_antisymm
        · apply Finset.min'_le
          rw [← Finset.mem_sort (· ≤ ·), hsort]; simp
        · apply Finset.le_min'
          intro y hy
          rw [← Finset.mem_sort (· ≤ ·), hsort] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> omega
      simp only [IntegerSubset.mem_toSet_iff]
      change x ∈ (IntegerSubset.unitInterval (S.boundary.min' _)).toSet ↔ x ∈ S.toSet
      rw [hmin, IntegerSubset.unitInterval, IntegerSubset.toSet_singleInterval,
        S.toSet_eq_unionIntervalList_boundary, hsort, unionIntervalList_cons_cons,
        unionIntervalList_nil, Set.union_empty]

@[simp]
theorem lengthClassOneEquiv_apply (k : ℕ) :
    (lengthClassOneEquiv k).1 = IntegerSubset.unitInterval k := rfl

/-- Telescoping partial-fraction formula for unit intervals $S_k = [k, k + 1]$ (`main.tex:85`). -/
theorem weight_unitInterval (k : ℕ) :
    (IntegerSubset.unitInterval k).weight = ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
  have hk : k ≠ k + 1 := by omega
  rw [IntegerSubset.weight_def, IntegerSubset.boundary_unitInterval, Finset.prod_pair hk]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]
  ring

/-- Classical telescoping sum $\sum_{k=0}^\infty w([k, k+1]) = 1$ (`main.tex:85, 99-100`). -/
theorem hasSum_weight_unitInterval :
    HasSum (fun k : ℕ ↦ (IntegerSubset.unitInterval k).weight) 1 := by
  simp_rw [weight_unitInterval]
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹))
      Filter.atTop (nhds 1) := by
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) =
        1 - ((N : ℝ) + 1)⁻¹ := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    simp_rw [htele]
    have hzero : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hzero
  have hnn : ∀ k : ℕ, 0 ≤ (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := fun k ↦ by
    rw [← weight_unitInterval, IntegerSubset.weight_def]
    exact Finset.prod_nonneg fun i _ ↦ by positivity
  exact (hasSum_iff_tendsto_nat_of_nonneg hnn _).mpr hlim

/-- Classical $n = 1, \beta = 1$ telescoping sum over $\mathcal{A}_1$:
$\sum_{S \in \mathcal{A}_1} w(S) = 1$. -/
theorem hasSum_weight_lengthClass_one :
    HasSum (fun S : lengthClass 1 ↦ S.1.weight) 1 :=
  (lengthClassOneEquiv.hasSum_iff).mp hasSum_weight_unitInterval

end Papers.arxiv_2108_07770
