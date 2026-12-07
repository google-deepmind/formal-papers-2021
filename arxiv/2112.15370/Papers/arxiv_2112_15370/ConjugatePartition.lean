module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import Papers.arxiv_2112_15370.RootSubresultant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Multiplicity Partitions, Conjugate Tuples, and Lexicographic Order

This module formalizes the combinatorial partition and tuple-conjugation infrastructure for the
parametric multiplicity application in Hoon Hong and Jing Yang, *Subresultant of several
univariate polynomials* (`arXiv:2112.15370v4`), under standard Lean axioms:

- **Multiplicity partition and sorted tuple**: `multPartition` (as a `Nat.Partition H.natDegree`)
  and `multList` (as a decreasingly sorted `List ℕ`), with positivity and sum lemmas.
- **Conjugate of a tuple**: `tupleMax` and `conjugateList`, corresponding to
  $\bar{\delta}_i = \#\{j : \delta_j \ge i\}$ for $1 \le i \le \max \delta$, plus the worked
  example $\overline{(3, 2, 0, 0, 0)} = (2, 2, 1)$.
- **Bridge to `Nat.Partition.conjugate`**: `partitionOfTuple`,
  `partitionOfTuple_conjugate_parts_sort`, `eq_of_antitone_of_conjugateList_eq`,
  `multList_eq_conjugateList_of_card_filter`, and
  `exists_unique_antitone_conjugate_of_multPartition`.
- **Lexicographic order bridge**: `lexLT` and `lexLE` on `Fin t → ℕ`, componentwise
  characterizations, and equivalence with `glexLT`/`glexLE` on tuples of equal sum.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : multiplicity, conjugate, worked example,
  uniqueness of $\delta'$, conjugate-filter identity, and lexicographic comparison.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Multiplicity partition and sorted multiplicity list -/

private lemma sum_rootMultiplicity_eq_card_roots {K : Type*} [Field K] [DecidableEq K]
    (H : K[X]) :
    (H.roots.toFinset.val.map (fun r ↦ H.rootMultiplicity r)).sum = H.roots.card := by
  calc
    (H.roots.toFinset.val.map (fun r ↦ H.rootMultiplicity r)).sum
        = ∑ r ∈ H.roots.toFinset, H.rootMultiplicity r := by
          simp [Finset.sum_eq_multiset_sum]
    _ = ∑ r ∈ H.roots.toFinset, H.roots.count r :=
          Finset.sum_congr rfl fun r _ ↦ (Polynomial.count_roots H).symm
    _ = H.roots.card := Multiset.toFinset_sum_count_eq H.roots

/-- The partition of $\deg H$ given by the positive root multiplicities of a nonzero polynomial
$H$ over an algebraically closed field $K$. -/
noncomputable def multPartition {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (hH : H ≠ 0) : Nat.Partition H.natDegree :=
  let _ := Classical.decEq K
  Nat.Partition.ofSums H.natDegree
    (H.roots.toFinset.val.map (fun r ↦ H.rootMultiplicity r))
    ((sum_rootMultiplicity_eq_card_roots H).trans (by
      have h1 := (IsAlgClosed.splits H).degree_eq_card_roots hH
      rw [Polynomial.degree_eq_natDegree hH] at h1
      exact WithBot.coe_injective h1.symm))

/-- The parts of `multPartition H hH` are the root multiplicities over distinct roots of $H$. -/
@[simp]
theorem multPartition_parts {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (H : K[X]) (hH : H ≠ 0) :
    (multPartition H hH).parts = H.roots.toFinset.val.map (fun r ↦ H.rootMultiplicity r) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq K› (Classical.decEq K)
  unfold multPartition
  rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr]
  intro m hm
  rw [Multiset.mem_map] at hm
  obtain ⟨r, hr, rfl⟩ := hm
  have hr' : r ∈ H.roots := by simpa only [Multiset.mem_toFinset] using (Finset.mem_val.mp hr)
  exact (Polynomial.rootMultiplicity_pos hH).mpr (Polynomial.isRoot_of_mem_roots hr') |>.ne'

/-- The number of parts of `multPartition H hH` equals the number of distinct roots of $H$. -/
theorem multPartition_parts_card {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (H : K[X]) (hH : H ≠ 0) :
    (multPartition H hH).parts.card = H.roots.toFinset.card := by
  rw [multPartition_parts, Multiset.card_map, Finset.card_def]

/-- The decreasingly sorted list of positive root multiplicities of a polynomial $H$ over a
field $K$. -/
noncomputable def multList {K : Type*} [Field K] (H : K[X]) : List ℕ :=
  let _ := Classical.decEq K
  (H.roots.toFinset.val.map (fun r ↦ H.rootMultiplicity r)).sort (· ≥ ·)

/-- Definitional unfolding of `multList`. -/
theorem multList_def {K : Type*} [Field K] [DecidableEq K] (H : K[X]) :
    multList H = (H.roots.toFinset.val.map (fun r ↦ H.rootMultiplicity r)).sort (· ≥ ·) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq K› (Classical.decEq K)
  rfl

/-- For nonzero $H$ over an algebraically closed field, `multList H` agrees with the decreasingly
sorted parts of `multPartition H hH`. -/
theorem multList_eq_sort_parts {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (hH : H ≠ 0) :
    multList H = (multPartition H hH).parts.sort (· ≥ ·) := by
  classical
  rw [multList_def, multPartition_parts]

/-- The entries of `multList H` are weakly decreasing (`List.Pairwise (· ≥ ·)`). -/
theorem multList_pairwise {K : Type*} [Field K] (H : K[X]) :
    (multList H).Pairwise (· ≥ ·) := by
  classical
  rw [multList_def]
  exact Multiset.pairwise_sort _ (· ≥ ·)

/-- The entries of `multList H` satisfy `List.SortedGE`. -/
theorem multList_sortedGE {K : Type*} [Field K] (H : K[X]) :
    (multList H).SortedGE :=
  (multList_pairwise H).sortedGE

/-- Index-wise antitonicity of `multList H`. -/
theorem multList_antitone {K : Type*} [Field K] (H : K[X])
    {i j : ℕ} (hi : i < (multList H).length) (hj : j < (multList H).length) (hij : i ≤ j) :
    (multList H)[j] ≤ (multList H)[i] :=
  (multList_sortedGE H).getElem_ge_getElem_of_le hij

/-- Every entry of `multList H` is strictly positive. -/
theorem multList_pos {K : Type*} [Field K] (H : K[X])
    {μ : ℕ} (hμ : μ ∈ multList H) : 0 < μ := by
  classical
  rw [multList_def, Multiset.mem_sort, Multiset.mem_map] at hμ
  obtain ⟨r, hr, rfl⟩ := hμ
  have hr' : r ∈ H.roots := Multiset.mem_toFinset.mp (Finset.mem_val.mp hr)
  exact (Polynomial.rootMultiplicity_pos (Polynomial.ne_zero_of_mem_roots hr')).mpr
    (Polynomial.isRoot_of_mem_roots hr')

/-- The sum of the entries of `multList H` equals $\deg H$. -/
@[simp]
theorem multList_sum {K : Type*} [Field K] [IsAlgClosed K] (H : K[X]) :
    (multList H).sum = H.natDegree := by
  classical
  rw [multList_def, ← Multiset.sum_coe, Multiset.sort_eq, sum_rootMultiplicity_eq_card_roots,
    IsAlgClosed.card_roots_eq_natDegree]

/-- `multList H` is empty if and only if $\deg H = 0$. -/
@[simp]
theorem multList_eq_nil_iff {K : Type*} [Field K] [IsAlgClosed K] (H : K[X]) :
    multList H = [] ↔ H.natDegree = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs := multList_sum H; rw [h, List.sum_nil] at hs; exact hs.symm
  · classical
    rw [multList_def]
    have hroots : H.roots = 0 := IsAlgClosed.roots_eq_zero_iff_natDegree_eq_zero.mpr h
    simp [hroots]

/-! ### Conjugate of a tuple -/

/-- The maximum entry $s = \max \delta$ of a $t$-tuple $\delta : \mathrm{Fin}\,t \to \mathbb{N}$
(equal to $0$ when $t = 0$). -/
def tupleMax {t : ℕ} (δ : Fin t → ℕ) : ℕ :=
  Finset.univ.sup δ

/-- Definitional unfolding of `tupleMax`. -/
theorem tupleMax_def {t : ℕ} (δ : Fin t → ℕ) :
    tupleMax δ = Finset.univ.sup δ := by
  rfl

/-- Every entry of $\delta$ is bounded above by `tupleMax δ`. -/
theorem le_tupleMax {t : ℕ} (δ : Fin t → ℕ) (j : Fin t) :
    δ j ≤ tupleMax δ := by
  rw [tupleMax_def]; exact Finset.le_sup (Finset.mem_univ j)

/-- Upper-bound characterization of `tupleMax`. -/
theorem tupleMax_le_iff {t : ℕ} (δ : Fin t → ℕ) (m : ℕ) :
    tupleMax δ ≤ m ↔ ∀ j : Fin t, δ j ≤ m := by
  rw [tupleMax_def, Finset.sup_le_iff]; simp

/-- `tupleMax δ = 0` if and only if every entry of $\delta$ is zero. -/
theorem tupleMax_eq_zero_iff {t : ℕ} (δ : Fin t → ℕ) :
    tupleMax δ = 0 ↔ ∀ j : Fin t, δ j = 0 := by
  simp only [← Nat.le_zero, tupleMax_le_iff]

/-- The conjugate list $\bar{\delta} = (\bar{\delta}_1, \dots, \bar{\delta}_s)$ of
$\delta : \mathrm{Fin}\,t \to \mathbb{N}$, where $s = \max \delta$ and
$\bar{\delta}_i = \#\{j : \delta_j \ge i\}$. -/
def conjugateList {t : ℕ} (δ : Fin t → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (tupleMax δ) ↦ (Finset.univ.filter fun j : Fin t ↦ i.1 + 1 ≤ δ j).card

/-- Definitional unfolding of `conjugateList`. -/
theorem conjugateList_def {t : ℕ} (δ : Fin t → ℕ) :
    conjugateList δ =
      List.ofFn fun i : Fin (tupleMax δ) ↦
        (Finset.univ.filter fun j : Fin t ↦ i.1 + 1 ≤ δ j).card := by
  rfl

/-- The length of `conjugateList δ` equals `tupleMax δ`. -/
@[simp]
theorem conjugateList_length {t : ℕ} (δ : Fin t → ℕ) :
    (conjugateList δ).length = tupleMax δ := by
  rw [conjugateList_def, List.length_ofFn]

/-- Entry characterization for `conjugateList δ`. -/
theorem conjugateList_getElem {t : ℕ} (δ : Fin t → ℕ) {i : ℕ} (hi : i < tupleMax δ) :
    (conjugateList δ)[i]'(by simpa using hi) =
      (Finset.univ.filter fun j : Fin t ↦ i + 1 ≤ δ j).card := by
  simp [conjugateList_def]

/-- The entries of `conjugateList δ` are weakly decreasing (`List.Pairwise (· ≥ ·)`). -/
theorem conjugateList_pairwise {t : ℕ} (δ : Fin t → ℕ) :
    (conjugateList δ).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [conjugateList_length] at hi hj
  rw [conjugateList_getElem δ hi, conjugateList_getElem δ hj]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega

/-- The entries of `conjugateList δ` satisfy `List.SortedGE`. -/
theorem conjugateList_sorted {t : ℕ} (δ : Fin t → ℕ) :
    (conjugateList δ).SortedGE :=
  (conjugateList_pairwise δ).sortedGE

/-- Every entry of `conjugateList δ` is strictly positive. -/
theorem conjugateList_pos {t : ℕ} (δ : Fin t → ℕ) {x : ℕ} (hx : x ∈ conjugateList δ) :
    0 < x := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [conjugateList_length] at hi
  rw [conjugateList_getElem δ hi, Finset.card_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle : tupleMax δ ≤ i := by
    rw [tupleMax_le_iff]; intro j; by_contra hgt
    have hj : j ∈ Finset.univ.filter (fun j : Fin t ↦ i + 1 ≤ δ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hemp] at hj; simp at hj
  omega

private lemma card_filter_lt_fin {t m : ℕ} (hm : m ≤ t) :
    (Finset.univ.filter fun i : Fin t ↦ i.1 < m).card = m := by
  refine (Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_).trans (Finset.card_range m)
  rw [Finset.mem_range] at hk
  exact ⟨⟨k, lt_of_lt_of_le hk hm⟩, by simpa using hk, rfl⟩

private lemma card_filter_succ_le_fin {t m : ℕ} (hm : m ≤ t) :
    (Finset.univ.filter fun i : Fin t ↦ i.1 + 1 ≤ m).card = m := by
  have heq : (Finset.univ.filter fun i : Fin t ↦ i.1 + 1 ≤ m) =
      Finset.univ.filter fun i : Fin t ↦ i.1 < m := by ext i; simp
  rw [heq, card_filter_lt_fin hm]

/-- The sum of the entries of `conjugateList δ` equals $\sum_j \delta_j$. -/
@[simp]
theorem conjugateList_sum {t : ℕ} (δ : Fin t → ℕ) :
    (conjugateList δ).sum = ∑ j : Fin t, δ j := by
  rw [conjugateList_def, List.sum_ofFn]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.card_filter, card_filter_succ_le_fin (le_tupleMax δ j)]

/-- `conjugateList δ` is empty if and only if every entry of $\delta$ is zero. -/
@[simp]
theorem conjugateList_eq_nil_iff {t : ℕ} (δ : Fin t → ℕ) :
    conjugateList δ = [] ↔ ∀ j : Fin t, δ j = 0 := by
  rw [← List.length_eq_zero_iff, conjugateList_length, tupleMax_eq_zero_iff]

/-- Worked conjugate example: $\overline{(3, 2, 0, 0, 0)} = (2, 2, 1)$. -/
theorem example_conjugateTuple :
    conjugateList ![3, 2, 0, 0, 0] = [2, 2, 1] := by
  have hmax : tupleMax (![3, 2, 0, 0, 0] : Fin 5 → ℕ) = 3 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![3, 2, 0, 0, 0] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  apply List.ext_getElem
  · rw [conjugateList_length, hmax]; rfl
  · intro i hi₁ hi₂
    rw [conjugateList_length, hmax] at hi₁
    rw [conjugateList_getElem _ (by omega)]
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide

/-! ### Bridge to `Nat.Partition.conjugate` and unique antitone preimage -/

/-- The partition of $n$ formed by the positive entries of a tuple $\delta : \mathrm{Fin}\,t \to
\mathbb{N}$ with $\sum_j \delta_j = n$. -/
def partitionOfTuple {t n : ℕ} (δ : Fin t → ℕ) (hsum : ∑ j : Fin t, δ j = n) :
    Nat.Partition n :=
  Nat.Partition.ofSums n ((Finset.univ.val.map δ).filter (0 < ·)) (by
    have hz : ((Finset.univ.val.map δ).filter (fun x ↦ ¬0 < x)).sum = 0 :=
      Multiset.sum_eq_zero fun x hx ↦ by have hx' := (Multiset.mem_filter.mp hx).2; omega
    have hsplit := congrArg Multiset.sum
      (Multiset.filter_add_not (0 < ·) (Finset.univ.val.map δ))
    rw [Multiset.sum_add, hz, add_zero, ← Finset.sum_eq_multiset_sum] at hsplit
    rw [hsplit]; exact hsum)

/-- The parts of `partitionOfTuple δ hsum` are the strictly positive entries of $\delta$. -/
@[simp]
theorem partitionOfTuple_parts {t n : ℕ} (δ : Fin t → ℕ) (hsum : ∑ j : Fin t, δ j = n) :
    (partitionOfTuple δ hsum).parts = (Finset.univ.val.map δ).filter (0 < ·) := by
  dsimp [partitionOfTuple]
  rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  exact fun x hx ↦ ((Multiset.mem_filter.mp hx).2).ne'

private lemma card_filter_lt_map {α : Type*} (s : Finset α) (f : α → ℕ) (i : ℕ) :
    ((s.val.map f).filter (i < ·)).card = (s.filter fun a ↦ i + 1 ≤ f a).card := by
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_def]
  simp only [Function.comp_apply, Nat.add_one_le_iff]

/-- The decreasingly sorted parts of `(partitionOfTuple δ hsum).conjugate` coincide with
`conjugateList δ`. -/
theorem partitionOfTuple_conjugate_parts_sort {t n : ℕ} (δ : Fin t → ℕ)
    (hsum : ∑ j : Fin t, δ j = n) :
    (partitionOfTuple δ hsum).conjugate.parts.sort (· ≥ ·) = conjugateList δ := by
  set μ := partitionOfTuple δ hsum
  set D := YoungDiagram.ofPartition μ
  have hfilter : ∀ i : ℕ, (μ.parts.filter (i < ·)).card =
      (Finset.univ.filter fun j : Fin t ↦ i + 1 ≤ δ j).card := by
    intro i
    have hsub : μ.parts.filter (i < ·) = (Finset.univ.val.map δ).filter (i < ·) := by
      rw [partitionOfTuple_parts, Multiset.filter_filter]
      exact Multiset.filter_congr fun x _ ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt (Nat.zero_le i) h⟩⟩
    rw [hsub, card_filter_lt_map]
  have hrow0 : D.rowLen 0 = tupleMax δ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hpos : 0 < D.colLen (tupleMax δ) := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_not_ge hgt))
      rw [YoungDiagram.colLen_ofPartition, hfilter, Finset.card_pos] at hpos
      obtain ⟨j, hj⟩ := hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle := le_tupleMax δ j; omega
    · rw [tupleMax_le_iff]; intro j; by_contra hgt
      have hpos : 0 < D.colLen (D.rowLen 0) := by
        rw [YoungDiagram.colLen_ofPartition, hfilter, Finset.card_pos]
        exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      exact absurd (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr hpos)) (lt_irrefl _)
  rw [Nat.Partition.conjugate_parts_sort, YoungDiagram.rowLens, YoungDiagram.colLen_transpose,
    hrow0]
  apply List.ext_getElem
  · simp [conjugateList_length]
  · intro i hi₁ hi₂
    simp only [List.length_map, List.length_range] at hi₁
    rw [List.getElem_map, List.getElem_range, YoungDiagram.rowLen_transpose,
      YoungDiagram.colLen_ofPartition, hfilter, conjugateList_getElem δ hi₁]

private lemma multiset_eq_of_filter_gt_card_eq {m₁ m₂ : Multiset ℕ}
    (h0₁ : m₁.count 0 = 0) (h0₂ : m₂.count 0 = 0)
    (hgt : ∀ i : ℕ, (m₁.filter (i < ·)).card = (m₂.filter (i < ·)).card) :
    m₁ = m₂ := by
  refine Multiset.ext.mpr fun k ↦ ?_
  cases k with
  | zero => exact h0₁.trans h0₂.symm
  | succ i =>
      have hdecomp (m : Multiset ℕ) :
          (m.filter (i < ·)).card = m.count (i + 1) + (m.filter (i + 1 < ·)).card := by
        have hs := congrArg Multiset.card
          (Multiset.filter_add_not (· = i + 1) (m.filter (i < ·)))
        have hleft : (m.filter (i < ·)).filter (· = i + 1) = m.filter (i + 1 = ·) := by
          rw [Multiset.filter_filter]; exact Multiset.filter_congr fun x _ ↦ by omega
        have hright : (m.filter (i < ·)).filter (fun x ↦ ¬x = i + 1) = m.filter (i + 1 < ·) := by
          rw [Multiset.filter_filter]; exact Multiset.filter_congr fun x _ ↦ by omega
        rw [Multiset.card_add, hleft, hright, ← Multiset.count_eq_card_filter_eq] at hs
        exact hs.symm
      have h₁ := hdecomp m₁; have h₂ := hdecomp m₂
      have hi := hgt i; have hi1 := hgt (i + 1); omega

private lemma map_univ_eq_ofFn {α : Type*} {t : ℕ} (f : Fin t → α) :
    Finset.univ.val.map f = (List.ofFn f : Multiset α) := by
  have hfin : (Finset.univ : Finset (Fin t)).val = (List.finRange t : Multiset (Fin t)) := rfl
  rw [hfin, Multiset.map_coe, List.ofFn_eq_map]

private lemma sort_map_univ_of_antitone {t : ℕ} (γ : Fin t → ℕ) (hγ : Antitone γ) :
    (Finset.univ.val.map γ).sort (· ≥ ·) = List.ofFn γ := by
  have hpair : (List.ofFn γ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    rw [List.length_ofFn] at hi hj; rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hγ (Fin.mk_le_mk.mpr hij.le)
  rw [map_univ_eq_ofFn, Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) hpair

/-- Two antitone $t$-tuples with identical conjugate lists are equal. -/
theorem eq_of_antitone_of_conjugateList_eq {t : ℕ} {γ δ : Fin t → ℕ}
    (hγ : Antitone γ) (hδ : Antitone δ) (hconj : conjugateList γ = conjugateList δ) :
    γ = δ := by
  have hsum : ∑ j : Fin t, δ j = ∑ j : Fin t, γ j := by
    rw [← conjugateList_sum δ, ← conjugateList_sum γ, hconj]
  have hpart_conj :
      (partitionOfTuple γ rfl).conjugate = (partitionOfTuple δ hsum).conjugate := by
    apply Nat.Partition.sort_parts_injective; dsimp only
    rw [partitionOfTuple_conjugate_parts_sort, partitionOfTuple_conjugate_parts_sort, hconj]
  have hpart : partitionOfTuple γ rfl = partitionOfTuple δ hsum := by
    simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate hpart_conj
  have hparts_eq :
      (Finset.univ.val.map γ).filter (0 < ·) = (Finset.univ.val.map δ).filter (0 < ·) := by
    simpa [partitionOfTuple_parts] using congrArg Nat.Partition.parts hpart
  have hcount_zero : (Finset.univ.val.map γ).count 0 = (Finset.univ.val.map δ).count 0 := by
    have hsplit (f : Fin t → ℕ) :
        t = ((Finset.univ.val.map f).filter (0 < ·)).card + (Finset.univ.val.map f).count 0 := by
      have hc := congrArg Multiset.card (Multiset.filter_add_not (0 < ·) (Finset.univ.val.map f))
      have hnot : (Finset.univ.val.map f).filter (fun x ↦ ¬0 < x) =
          (Finset.univ.val.map f).filter (0 = ·) := by congr 1; ext x; omega
      rw [Multiset.card_add, hnot, ← Multiset.count_eq_card_filter_eq,
        Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    have h₁ := hsplit γ; have h₂ := hsplit δ; rw [hparts_eq] at h₁; omega
  have hms : Finset.univ.val.map γ = Finset.univ.val.map δ := by
    refine Multiset.ext.mpr fun k ↦ ?_
    cases k with
    | zero => exact hcount_zero
    | succ k =>
        simpa [Multiset.count_filter] using
          congrArg (fun m ↦ Multiset.count (k + 1) m) hparts_eq
  have hlist : List.ofFn γ = List.ofFn δ := by
    rw [← sort_map_univ_of_antitone γ hγ, ← sort_map_univ_of_antitone δ hδ, hms]
  ext i
  have hget := congrArg (fun l ↦ l[i.1]?) hlist
  simp only [List.getElem?_eq_getElem (by simp : i.1 < (List.ofFn γ).length),
    List.getElem?_eq_getElem (by simp : i.1 < (List.ofFn δ).length),
    Option.some.injEq, List.getElem_ofFn, Fin.eta] at hget
  exact hget

/-- If $\delta : \mathrm{Fin}\,t \to \mathbb{N}$ satisfies
$\delta_i = \#\{r \in \mathrm{roots}(H) : \mathrm{mult}(r, H) \ge i + 1\}$ where
$t = \deg H$, then $\delta$ is antitone, sums to $t$, and satisfies
`conjugateList δ = multList H`. -/
theorem multList_eq_conjugateList_of_card_filter {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {t : ℕ} (H : K[X]) (ht : H.natDegree = t) (δ : Fin t → ℕ)
    (hδ : ∀ i : Fin t,
      δ i = (H.roots.toFinset.filter (fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r)).card) :
    Antitone δ ∧ (∑ i : Fin t, δ i = t) ∧ conjugateList δ = multList H := by
  have hanti : Antitone δ := fun i j hij ↦ by
    rw [hδ i, hδ j]
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, le_trans (Nat.succ_le_succ (Fin.mk_le_mk.mp hij)) hr.2⟩
  have hle_deg : ∀ r ∈ H.roots.toFinset, H.rootMultiplicity r ≤ t := fun r _ ↦ by
    rw [← ht, ← IsAlgClosed.card_roots_eq_natDegree (p := H), ← Polynomial.count_roots]
    exact Multiset.count_le_card r H.roots
  have hsum : ∑ i : Fin t, δ i = t := by
    calc
      ∑ i : Fin t, δ i
          = ∑ i : Fin t, (H.roots.toFinset.filter fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r).card :=
            Finset.sum_congr rfl fun i _ ↦ hδ i
      _ = ∑ i : Fin t, ∑ r ∈ H.roots.toFinset,
            (if i.1 + 1 ≤ H.rootMultiplicity r then 1 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
      _ = ∑ r ∈ H.roots.toFinset, ∑ i : Fin t,
            (if i.1 + 1 ≤ H.rootMultiplicity r then 1 else 0) := Finset.sum_comm
      _ = ∑ r ∈ H.roots.toFinset, H.rootMultiplicity r :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [← Finset.card_filter, card_filter_succ_le_fin (hle_deg r hr)]
      _ = H.natDegree := by
            simpa [Finset.sum_eq_multiset_sum] using
              (sum_rootMultiplicity_eq_card_roots H).trans IsAlgClosed.card_roots_eq_natDegree
      _ = t := ht
  have hconj : conjugateList δ = multList H := by
    have hgt : ∀ i : ℕ, ((conjugateList δ : Multiset ℕ).filter (i < ·)).card =
        ((multList H : Multiset ℕ).filter (i < ·)).card := by
      intro i
      have hc : (conjugateList δ : Multiset ℕ) =
          Finset.univ.val.map fun k : Fin (tupleMax δ) ↦ (conjugateList δ)[k.1] := by
        rw [map_univ_eq_ofFn]; congr 1; apply List.ext_getElem <;> simp
      rw [hc, card_filter_lt_map, multList_def, Multiset.sort_eq, card_filter_lt_map]
      by_cases hit : i < t
      · have hiff : ∀ k : Fin (tupleMax δ),
            i + 1 ≤ (conjugateList δ)[k.1] ↔ k.1 + 1 ≤ δ ⟨i, hit⟩ := by
          intro k; rw [conjugateList_getElem δ k.2]
          refine ⟨fun hcard ↦ ?_, fun hle ↦ ?_⟩
          · by_contra hnot
            have hsub : (Finset.univ.filter fun j : Fin t ↦ k.1 + 1 ≤ δ j) ⊆
                Finset.univ.filter fun j : Fin t ↦ j.1 < i := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_contra hij
              have hdj := hanti (show (⟨i, hit⟩ : Fin t) ≤ j from
                Fin.mk_le_mk.mpr (le_of_not_gt hij))
              omega
            have hle_card := (Finset.card_le_card hsub).trans_eq (card_filter_lt_fin hit.le)
            omega
          · have hsub : (Finset.univ.filter fun j : Fin t ↦ j.1 < i + 1) ⊆
                Finset.univ.filter fun j : Fin t ↦ k.1 + 1 ≤ δ j := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact le_trans hle (hanti (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj)))
            exact le_trans (card_filter_lt_fin (Nat.succ_le_of_lt hit)).ge
              (Finset.card_le_card hsub)
        have heq_set :
            (Finset.univ.filter fun k : Fin (tupleMax δ) ↦ i + 1 ≤ (conjugateList δ)[k.1]) =
              Finset.univ.filter fun k : Fin (tupleMax δ) ↦ k.1 + 1 ≤ δ ⟨i, hit⟩ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff k
        rw [heq_set, ← hδ ⟨i, hit⟩, card_filter_succ_le_fin (le_tupleMax δ ⟨i, hit⟩)]
      · have hzero₁ :
            (Finset.univ.filter fun k : Fin (tupleMax δ) ↦
              i + 1 ≤ (conjugateList δ)[k.1]) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _; rw [conjugateList_getElem δ k.2]
          have hcard_le_t : (Finset.univ.filter fun j : Fin t ↦ k.1 + 1 ≤ δ j).card ≤ t :=
            (Finset.card_filter_le _ _).trans_eq (by simp)
          omega
        have hzero₂ : (H.roots.toFinset.filter fun r ↦ i + 1 ≤ H.rootMultiplicity r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro r hr; have hrm := hle_deg r hr; omega
        rw [hzero₁, hzero₂, Finset.card_empty, Finset.card_empty]
    have hms : (conjugateList δ : Multiset ℕ) = (multList H : Multiset ℕ) :=
      multiset_eq_of_filter_gt_card_eq
        (Multiset.count_eq_zero.mpr fun h0 ↦
          Nat.lt_irrefl 0 (conjugateList_pos δ (Multiset.mem_coe.mp h0)))
        (Multiset.count_eq_zero.mpr fun h0 ↦
          Nat.lt_irrefl 0 (multList_pos H (Multiset.mem_coe.mp h0))) hgt
    have hsort₁ : ((conjugateList δ : Multiset ℕ).sort (· ≥ ·)) = conjugateList δ := by
      rw [Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (conjugateList_pairwise δ)
    have hsort₂ : ((multList H : Multiset ℕ).sort (· ≥ ·)) = multList H := by
      rw [Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (multList_pairwise H)
    rw [← hsort₁, ← hsort₂, hms]
  exact ⟨hanti, hsum, hconj⟩

/-- If a tuple $\delta$ sums to $\deg H$ and its conjugate equals `multList H`, then the
conjugate of `partitionOfTuple δ hsum` equals `multPartition H hH`. -/
theorem partitionOfTuple_conjugate_eq_multPartition {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (hH : H ≠ 0) (δ : Fin H.natDegree → ℕ)
    (hsum : ∑ j : Fin H.natDegree, δ j = H.natDegree)
    (hconj : conjugateList δ = multList H) :
    (partitionOfTuple δ hsum).conjugate = multPartition H hH := by
  apply Nat.Partition.sort_parts_injective; dsimp only
  rw [partitionOfTuple_conjugate_parts_sort, hconj, multList_eq_sort_parts H hH]

/-- Existence and uniqueness of an antitone partition $\delta' : \mathrm{Fin}\,(\deg H) \to
\mathbb{N}$ of $\deg H$ whose conjugate equals `multList H`. -/
theorem exists_unique_antitone_conjugate_of_multPartition {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (hH : H ≠ 0) :
    ∃! δ' : Fin H.natDegree → ℕ,
      Antitone δ' ∧ (∑ j : Fin H.natDegree, δ' j = H.natDegree) ∧
        conjugateList δ' = multList H := by
  classical
  let δ₀ : Fin H.natDegree → ℕ :=
    fun i ↦ (H.roots.toFinset.filter (fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r)).card
  have hδ₀ := multList_eq_conjugateList_of_card_filter H rfl δ₀ (fun _ ↦ rfl)
  refine ⟨δ₀, hδ₀, fun δ' ⟨hanti', hsum', hconj'⟩ ↦ ?_⟩
  have hpart := partitionOfTuple_conjugate_eq_multPartition H hH δ' hsum' hconj'
  have heq : (partitionOfTuple δ₀ hδ₀.2.1).conjugate = multPartition H hH :=
    partitionOfTuple_conjugate_eq_multPartition H hH δ₀ hδ₀.2.1 hδ₀.2.2
  rw [← hpart] at heq
  have hsort_eq :=
    congrArg (fun p : Nat.Partition H.natDegree ↦ p.parts.sort (· ≥ ·)) heq.symm
  rw [partitionOfTuple_conjugate_parts_sort, partitionOfTuple_conjugate_parts_sort] at hsort_eq
  exact eq_of_antitone_of_conjugateList_eq hanti' hδ₀.1 hsort_eq

/-! ### Lexicographic order bridge -/

/-- Strict lexicographic order on $t$-tuples in $\mathbb{N}^t$. -/
def lexLT {t : ℕ} (γ δ : Fin t → ℕ) : Prop := toLex γ < toLex δ

/-- Weak lexicographic order on $t$-tuples in $\mathbb{N}^t$. -/
def lexLE {t : ℕ} (γ δ : Fin t → ℕ) : Prop := toLex γ ≤ toLex δ

/-- Definitional unfolding of `lexLT`. -/
theorem lexLT_def {t : ℕ} (γ δ : Fin t → ℕ) : lexLT γ δ ↔ toLex γ < toLex δ := Iff.rfl

/-- Definitional unfolding of `lexLE`. -/
theorem lexLE_def {t : ℕ} (γ δ : Fin t → ℕ) : lexLE γ δ ↔ toLex γ ≤ toLex δ := Iff.rfl

/-- Componentwise characterization of `lexLT`. -/
theorem lexLT_iff {t : ℕ} (γ δ : Fin t → ℕ) :
    lexLT γ δ ↔ ∃ i : Fin t, (∀ j : Fin t, j < i → γ j = δ j) ∧ γ i < δ i := Iff.rfl

/-- Componentwise characterization of `lexLE` in terms of `lexLT`. -/
theorem lexLE_iff {t : ℕ} (γ δ : Fin t → ℕ) : lexLE γ δ ↔ γ = δ ∨ lexLT γ δ := by
  rw [lexLE_def, lexLT_def, le_iff_eq_or_lt, toLex.injective.eq_iff]
  change _ ∨ @LT.lt (Lex (Fin t → ℕ)) _ (toLex γ) (toLex δ) ↔ _
  exact Iff.rfl

/-- On tuples of equal sum, strict graded lexicographic order coincides with `lexLT`. -/
theorem glexLT_iff_lexLT_of_sum_eq {t : ℕ} {γ δ : Fin t → ℕ}
    (hsum : ∑ i : Fin t, γ i = ∑ i : Fin t, δ i) : glexLT γ δ ↔ lexLT γ δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hlt | ⟨_, hlex⟩
    · exact absurd hlt (not_lt_of_ge hsum.ge)
    · exact (lexLT_iff γ δ).mpr hlex
  · exact Or.inr ⟨hsum, (lexLT_iff γ δ).mp h⟩

/-- On tuples of equal sum, weak graded lexicographic order coincides with `lexLE`. -/
theorem glexLE_iff_lexLE_of_sum_eq {t : ℕ} {γ δ : Fin t → ℕ}
    (hsum : ∑ i : Fin t, γ i = ∑ i : Fin t, δ i) : glexLE γ δ ↔ lexLE γ δ := by
  change (γ = δ ∨ glexLT γ δ) ↔ lexLE γ δ
  rw [glexLT_iff_lexLT_of_sum_eq hsum, ← lexLE_iff]

end Papers.arxiv_2112_15370

end
