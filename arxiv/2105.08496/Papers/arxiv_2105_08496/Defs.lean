module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Yuki Kuhara, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda, "Combinatorics of minimal
   absent words for a sliding window", arXiv:2105.08496v3, https://arxiv.org/abs/2105.08496v3, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.002. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.MinimalAbsentWord
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Minimal Absent Words in a Sliding Window

This module defines the sliding-window substrings, local window alphabet counts, extension-step
minimal absent word (MAW) sets (`deletedMaws`, `addedMaws`), the three-way partition
(`addedType1`, `addedType2`, `addedType3`), and the total slide change sum (`totalSlideChanges`)
from Akagi et al., *Combinatorics of minimal absent words for a sliding window*
(`arXiv:2105.08496`).

## Main declarations

* `Papers.arxiv_2105_08496.window`: `0`-based length-`d` sliding window `(T.drop i).take d`.
* `Papers.arxiv_2105_08496.subword`: `1`-based slice `T[i..j]` matching Section 2.1.
* `Papers.arxiv_2105_08496.windowAlphaCard`: number `σ_{i,j}` of distinct characters occurring
  in `T[i..j]`.
* `Papers.arxiv_2105_08496.deletedMaws`, `Papers.arxiv_2105_08496.addedMaws`: deleted and
  added MAWs upon appending a character `a` to `S`.
* `Papers.arxiv_2105_08496.addedType1`, `Papers.arxiv_2105_08496.addedType2`,
  `Papers.arxiv_2105_08496.addedType3`: the three disjoint classes `ℳ₁`, `ℳ₂`, `ℳ₃` of added
  MAWs upon right extension.
* `Papers.arxiv_2105_08496.totalSlideChanges`: total change count `𝒮(T, d)` across all slides
  of a length-`d` window over `T`.

## Source correspondence

Corresponds to `preliminaries.tex` and
`maw.tex` (§2–§3).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2105_08496

section SlidingWindows

variable {α : Type*}

/-- The `0`-based length-`d` sliding window starting at offset `i` of a finite string
`T : List α`. -/
def window (T : List α) (i d : ℕ) : List α :=
  (T.drop i).take d

/-- Definitional unfolding of `window`. -/
theorem window_def (T : List α) (i d : ℕ) : window T i d = (T.drop i).take d := by
  rw [window]

/-- Length of `window T i d`. -/
@[simp, grind =]
theorem length_window (T : List α) (i d : ℕ) :
    (window T i d).length = min d (T.length - i) := by
  simp [window]

/-- When `i + d ≤ T.length`, `window T i d` has exact length `d`. -/
theorem length_window_of_le {T : List α} {i d : ℕ} (h : i + d ≤ T.length) :
    (window T i d).length = d := by
  rw [length_window]
  omega

/-- A window of length `0` is empty. -/
@[simp]
theorem window_zero (T : List α) (i : ℕ) : window T i 0 = [] := by
  simp [window]

/-- Extending a `0`-based window of length `d` at offset `i` by one character on the right appends
`T[i + d]`. -/
theorem window_succ_right {T : List α} {i d : ℕ} (h : i + d < T.length) :
    window T i (d + 1) = window T i d ++ [T[i + d]] := by
  rw [window, window]
  have hlen : d < (T.drop i).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.getElem_drop]

/-- Extending a `0`-based window at offset `i` by one character prepends `T[i]` to the shifted
window at `i + 1`. -/
theorem window_succ_left {T : List α} {i d : ℕ} (h : i < T.length) :
    window T i (d + 1) = T[i] :: window T (i + 1) d := by
  rw [window, window]
  have hcons : T.drop i = T[i] :: T.drop (i + 1) := List.drop_eq_getElem_cons h
  rw [hcons, List.take_succ_cons]

/-- Every `window T i d` is a contiguous infix of `T`. -/
theorem window_isInfix (T : List α) (i d : ℕ) : window T i d <:+: T :=
  (List.take_prefix d (T.drop i)).isInfix.trans (List.drop_suffix i T).isInfix

/-- Distinct letters occurring in `window T i d` form a subset of `T.toFinset`. -/
theorem toFinset_window_subset [DecidableEq α] (T : List α) (i d : ℕ) :
    (window T i d).toFinset ⊆ T.toFinset := by
  intro a ha
  rw [List.mem_toFinset] at ha ⊢
  exact (window_isInfix T i d).subset ha

/-- `1`-based substring `T[i..j]` of `T : List α` (`ε` when `j < i` or `i = 0`). -/
def subword (T : List α) (i j : ℕ) : List α :=
  if 1 ≤ i ∧ i ≤ j then (T.drop (i - 1)).take (j - i + 1) else []

/-- Definitional unfolding of `subword`. -/
theorem subword_def (T : List α) (i j : ℕ) :
    subword T i j = if 1 ≤ i ∧ i ≤ j then (T.drop (i - 1)).take (j - i + 1) else [] := by
  rw [subword]

/-- For `1 ≤ i ≤ j`, `subword T i j` equals `window T (i - 1) (j - i + 1)`. -/
theorem subword_of_le (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    subword T i j = window T (i - 1) (j - i + 1) := by
  rw [subword, ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hij⟩).elim, window]

/-- For `j < i`, `subword T i j` is empty. -/
theorem subword_of_lt (T : List α) {i j : ℕ} (h : j < i) : subword T i j = [] := by
  rw [subword, ite_eq_right_iff.mpr fun h' ↦ by omega]

/-- Length of `subword T i j` when `1 ≤ i ≤ j ≤ T.length`. -/
theorem length_subword {T : List α} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ T.length) :
    (subword T i j).length = j - i + 1 := by
  rw [subword_of_le T hi hij]
  exact length_window_of_le (by omega)

/-- Right extension of `subword T i j` to `subword T i (j + 1)` when `1 ≤ i ≤ j < T.length`. -/
theorem subword_succ_right {T : List α} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j < T.length) :
    subword T i (j + 1) = subword T i j ++ [T[j]] := by
  rw [subword_of_le T hi (by omega), subword_of_le T hi hij]
  have hlen : j - i + 1 + 1 = (j + 1) - i + 1 := by omega
  rw [← hlen, window_succ_right (by omega)]
  have hidx : (i - 1) + (j - i + 1) = j := by omega
  simp only [hidx]

/-- Left extension of `subword T i j` to `subword T (i - 1) j` when `1 < i ≤ j ≤ T.length`. -/
theorem subword_pred_left {T : List α} {i j : ℕ} (hi : 1 < i) (hij : i ≤ j)
    (hj : j ≤ T.length) :
    subword T (i - 1) j = T[i - 2] :: subword T i j := by
  rw [subword_of_le T (by omega) (by omega), subword_of_le T hi.le hij]
  have hlen : j - (i - 1) + 1 = (j - i + 1) + 1 := by omega
  have hidx1 : (i - 1) - 1 = i - 2 := by omega
  have hidx2 : (i - 2) + 1 = i - 1 := by omega
  rw [hlen, hidx1, window_succ_left (by omega), hidx2]

/-- Every `subword T i j` is a contiguous infix of `T`. -/
theorem subword_isInfix (T : List α) (i j : ℕ) : subword T i j <:+: T := by
  rw [subword]
  split_ifs
  · exact window_isInfix T (i - 1) (j - i + 1)
  · exact List.nil_infix

/-- Number `σ_{i,j}` of distinct characters occurring in `subword T i j`. -/
def windowAlphaCard [DecidableEq α] (T : List α) (i j : ℕ) : ℕ :=
  (subword T i j).toFinset.card

/-- Definitional unfolding of `windowAlphaCard`. -/
theorem windowAlphaCard_def [DecidableEq α] (T : List α) (i j : ℕ) :
    windowAlphaCard T i j = (subword T i j).toFinset.card := by
  rw [windowAlphaCard]

/-- `windowAlphaCard T i j` is at most the total alphabet size `Fintype.card α`. -/
theorem windowAlphaCard_le_card [Fintype α] [DecidableEq α] (T : List α) (i j : ℕ) :
    windowAlphaCard T i j ≤ Fintype.card α := by
  rw [windowAlphaCard]
  exact Finset.card_le_univ _

/-- `windowAlphaCard T i j` is at most the length of `subword T i j`. -/
theorem windowAlphaCard_le_length [DecidableEq α] (T : List α) (i j : ℕ) :
    windowAlphaCard T i j ≤ (subword T i j).length := by
  rw [windowAlphaCard]
  exact List.toFinset_card_le _

end SlidingWindows

section ExtensionPartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- MAWs deleted when appending `a` to `S`: `MAW(S) \ MAW(S ++ [a])`. -/
def deletedMaws (S : List α) (a : α) : Finset (List α) :=
  S.minimalAbsentWords \ (S ++ [a]).minimalAbsentWords

/-- Definitional unfolding of `deletedMaws`. -/
theorem deletedMaws_def (S : List α) (a : α) :
    deletedMaws S a = S.minimalAbsentWords \ (S ++ [a]).minimalAbsentWords := by
  rw [deletedMaws]

/-- Membership characterization for `deletedMaws`. -/
@[simp, grind =]
theorem mem_deletedMaws {w S : List α} {a : α} :
    w ∈ deletedMaws S a ↔ w.IsMinimalAbsentWord S ∧ ¬ w.IsMinimalAbsentWord (S ++ [a]) := by
  simp [deletedMaws]

/-- MAWs added when appending `a` to `S`: `MAW(S ++ [a]) \ MAW(S)`. -/
def addedMaws (S : List α) (a : α) : Finset (List α) :=
  (S ++ [a]).minimalAbsentWords \ S.minimalAbsentWords

/-- Definitional unfolding of `addedMaws`. -/
theorem addedMaws_def (S : List α) (a : α) :
    addedMaws S a = (S ++ [a]).minimalAbsentWords \ S.minimalAbsentWords := by
  rw [addedMaws]

/-- Membership characterization for `addedMaws`. -/
@[simp, grind =]
theorem mem_addedMaws {w S : List α} {a : α} :
    w ∈ addedMaws S a ↔ w.IsMinimalAbsentWord (S ++ [a]) ∧ ¬ w.IsMinimalAbsentWord S := by
  simp [addedMaws]

/-- Type 1 added MAWs `ℳ₁`: neither `w.drop 1` nor `w.dropLast` occurs in `S`. -/
def addedType1 (S : List α) (a : α) : Finset (List α) :=
  (addedMaws S a).filter fun w ↦ ¬ w.drop 1 <:+: S ∧ ¬ w.dropLast <:+: S

/-- Definitional unfolding of `addedType1`. -/
theorem addedType1_def (S : List α) (a : α) :
    addedType1 S a = (addedMaws S a).filter fun w ↦ ¬ w.drop 1 <:+: S ∧ ¬ w.dropLast <:+: S := by
  rw [addedType1]

/-- Membership characterization for `addedType1`. -/
@[simp, grind =]
theorem mem_addedType1 {w S : List α} {a : α} :
    w ∈ addedType1 S a ↔
      w ∈ addedMaws S a ∧ ¬ w.drop 1 <:+: S ∧ ¬ w.dropLast <:+: S := by
  simp [addedType1]

/-- Type 2 added MAWs `ℳ₂`: `w.drop 1` occurs in `S` while `w.dropLast` does not occur in `S`. -/
def addedType2 (S : List α) (a : α) : Finset (List α) :=
  (addedMaws S a).filter fun w ↦ w.drop 1 <:+: S ∧ ¬ w.dropLast <:+: S

/-- Definitional unfolding of `addedType2`. -/
theorem addedType2_def (S : List α) (a : α) :
    addedType2 S a = (addedMaws S a).filter fun w ↦ w.drop 1 <:+: S ∧ ¬ w.dropLast <:+: S := by
  rw [addedType2]

/-- Membership characterization for `addedType2`. -/
@[simp, grind =]
theorem mem_addedType2 {w S : List α} {a : α} :
    w ∈ addedType2 S a ↔
      w ∈ addedMaws S a ∧ w.drop 1 <:+: S ∧ ¬ w.dropLast <:+: S := by
  simp [addedType2]

/-- Type 3 added MAWs `ℳ₃`: `w.drop 1` does not occur in `S` while `w.dropLast` occurs in `S`. -/
def addedType3 (S : List α) (a : α) : Finset (List α) :=
  (addedMaws S a).filter fun w ↦ ¬ w.drop 1 <:+: S ∧ w.dropLast <:+: S

/-- Definitional unfolding of `addedType3`. -/
theorem addedType3_def (S : List α) (a : α) :
    addedType3 S a = (addedMaws S a).filter fun w ↦ ¬ w.drop 1 <:+: S ∧ w.dropLast <:+: S := by
  rw [addedType3]

/-- Membership characterization for `addedType3`. -/
@[simp, grind =]
theorem mem_addedType3 {w S : List α} {a : α} :
    w ∈ addedType3 S a ↔
      w ∈ addedMaws S a ∧ ¬ w.drop 1 <:+: S ∧ w.dropLast <:+: S := by
  simp [addedType3]

/-- `addedType1` and `addedType2` are disjoint. -/
theorem disjoint_addedType1_addedType2 (S : List α) (a : α) :
    Disjoint (addedType1 S a) (addedType2 S a) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [mem_addedType1] at h1
  rw [mem_addedType2] at h2
  exact h1.2.1 h2.2.1

/-- `addedType1` and `addedType3` are disjoint. -/
theorem disjoint_addedType1_addedType3 (S : List α) (a : α) :
    Disjoint (addedType1 S a) (addedType3 S a) := by
  rw [Finset.disjoint_left]
  intro w h1 h3
  rw [mem_addedType1] at h1
  rw [mem_addedType3] at h3
  exact h1.2.2 h3.2.2

/-- `addedType2` and `addedType3` are disjoint. -/
theorem disjoint_addedType2_addedType3 (S : List α) (a : α) :
    Disjoint (addedType2 S a) (addedType3 S a) := by
  rw [Finset.disjoint_left]
  intro w h2 h3
  rw [mem_addedType2] at h2
  rw [mem_addedType3] at h3
  exact h3.2.1 h2.2.1

/-- Every added MAW in `addedMaws S a` has length at least `2`. -/
theorem two_le_length_of_mem_addedMaws {w S : List α} {a : α} (hw : w ∈ addedMaws S a) :
    2 ≤ w.length := by
  rw [mem_addedMaws] at hw
  have hpos := hw.1.length_pos
  by_contra hlt
  have hlen : w.length = 1 := by omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [List.isMinimalAbsentWord_singleton_iff] at hw
  exact hw.2 fun hc ↦ hw.1 (List.mem_append_left [a] hc)

/-- `addedMaws S a` is partitioned into `addedType1 S a`, `addedType2 S a`, and `addedType3 S a`.
-/
theorem addedMaws_eq_union (S : List α) (a : α) :
    addedMaws S a = addedType1 S a ∪ addedType2 S a ∪ addedType3 S a := by
  ext w
  simp only [Finset.mem_union, mem_addedType1, mem_addedType2, mem_addedType3]
  constructor
  · intro hw
    have hw' := mem_addedMaws.mp hw
    have hnotin_S : ¬ w <:+: S :=
      fun h ↦ hw'.1.not_infix (h.trans (List.prefix_append S [a]).isInfix)
    have hnot_both : ¬ (w.drop 1 <:+: S ∧ w.dropLast <:+: S) := by
      rintro ⟨hd, hdl⟩
      exact hw'.2 (List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hnotin_S, hd, hdl⟩)
    by_cases hd : w.drop 1 <:+: S <;> by_cases hdl : w.dropLast <:+: S
    · exact (hnot_both ⟨hd, hdl⟩).elim
    · exact Or.inl (Or.inr ⟨hw, hd, hdl⟩)
    · exact Or.inr ⟨hw, hd, hdl⟩
    · exact Or.inl (Or.inl ⟨hw, hd, hdl⟩)
  · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw

/-- Cardinality partition for added MAWs:
`#(addedMaws S a) = #(addedType1 S a) + #(addedType2 S a) + #(addedType3 S a)`. -/
theorem card_addedMaws_eq_sum (S : List α) (a : α) :
    (addedMaws S a).card =
      (addedType1 S a).card + (addedType2 S a).card + (addedType3 S a).card := by
  have h12 : Disjoint (addedType1 S a) (addedType2 S a) := disjoint_addedType1_addedType2 S a
  have h123 : Disjoint (addedType1 S a ∪ addedType2 S a) (addedType3 S a) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_addedType1_addedType3 S a, disjoint_addedType2_addedType3 S a⟩
  rw [addedMaws_eq_union, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

/-- Symmetric-difference cardinality splits as deleted plus added MAWs. -/
theorem card_symmDiff_append_eq (S : List α) (a : α) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card =
      (deletedMaws S a).card + (addedMaws S a).card := by
  rw [Finset.symmDiff_def, deletedMaws_def, addedMaws_def, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [Finset.mem_sdiff] at h1 h2
  exact h1.2 h2.1

private theorem card_symmDiff_triangle {β : Type*} [DecidableEq β] (A B C : Finset β) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
    by_cases hxB : x ∈ B <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Triangle inequality for symmetric-difference cardinalities of minimal absent word sets. -/
theorem card_symmDiff_minimalAbsentWords_triangle (S₁ S₂ S₃ : List α) :
    (S₁.minimalAbsentWords ∆ S₃.minimalAbsentWords).card ≤
      (S₁.minimalAbsentWords ∆ S₂.minimalAbsentWords).card +
        (S₂.minimalAbsentWords ∆ S₃.minimalAbsentWords).card :=
  card_symmDiff_triangle _ _ _

/-- Total MAW symmetric difference `𝒮(T, d)` accumulated across all single-step shifts of a
length-`d` sliding window over `T`. -/
def totalSlideChanges (T : List α) (d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (T.length - d),
    ((window T i d).minimalAbsentWords ∆ (window T (i + 1) d).minimalAbsentWords).card

/-- Definitional unfolding of `totalSlideChanges`. -/
theorem totalSlideChanges_def (T : List α) (d : ℕ) :
    totalSlideChanges T d =
      ∑ i ∈ Finset.range (T.length - d),
        ((window T i d).minimalAbsentWords ∆ (window T (i + 1) d).minimalAbsentWords).card := by
  rw [totalSlideChanges]

/-- Equivalence between `totalSlideChanges T d` and the `1`-based sum
`∑ i ∈ Finset.Icc 1 (T.length - d), #(MAW(T[i..i+d-1]) ∆ MAW(T[i+1..i+d]))` when `1 ≤ d`. -/
theorem totalSlideChanges_eq_sum_Icc (T : List α) {d : ℕ} (hd : 1 ≤ d) :
    totalSlideChanges T d =
      ∑ i ∈ Finset.Icc 1 (T.length - d),
        ((subword T i (i + d - 1)).minimalAbsentWords ∆
          (subword T (i + 1) (i + d)).minimalAbsentWords).card := by
  rw [totalSlideChanges_def]
  have hbij :
      (∑ i ∈ Finset.range (T.length - d),
        ((window T i d).minimalAbsentWords ∆ (window T (i + 1) d).minimalAbsentWords).card) =
      (∑ i ∈ Finset.Icc 1 (T.length - d),
        ((window T (i - 1) d).minimalAbsentWords ∆ (window T i d).minimalAbsentWords).card) := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      dsimp only at h
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]
        omega
      · dsimp only
        omega
    · intro i _
      rfl
  rw [hbij]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [subword_of_le T hi.1 (by omega), subword_of_le T (by omega) (by omega)]
  have h1 : (i + d - 1) - i + 1 = d := by omega
  have h2 : (i + d) - (i + 1) + 1 = d := by omega
  have h3 : i + 1 - 1 = i := by omega
  rw [h1, h2, h3]

/-- Decomposing each slide `window T i d → window T (i + 1) d` through the intermediate
length-`(d + 1)` window `window T i (d + 1)` yields the extension-plus-reduction upper bound on
`totalSlideChanges`. -/
theorem totalSlideChanges_le_sum_ext_red (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤
      (∑ i ∈ Finset.range (T.length - d),
        ((window T i d).minimalAbsentWords ∆ (window T i (d + 1)).minimalAbsentWords).card) +
      (∑ i ∈ Finset.range (T.length - d),
        ((window T i (d + 1)).minimalAbsentWords ∆
          (window T (i + 1) d).minimalAbsentWords).card) := by
  rw [totalSlideChanges_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact card_symmDiff_triangle _ _ _

end ExtensionPartition

end Papers.arxiv_2105_08496
