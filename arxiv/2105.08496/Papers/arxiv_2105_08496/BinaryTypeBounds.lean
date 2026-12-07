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

public import Papers.arxiv_2105_08496.ExtensionBounds

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Short Binary Windows, Unary Reductions, and Binary Type-1/2/3 Bounds

This module formalizes the preparatory lemmas and individual Type-1, Type-2, and Type-3 added
minimal absent word (MAW) bounds of Section 4 of Akagi et al., *Combinatorics of minimal absent
words for a sliding window* (`arXiv:2105.08496`), under standard Lean axioms:

1. **Short binary windows (Lemma 10, Lemma 11)**: exact MAW symmetric
   differences and `≤ 3` bounds for lengths `1` and `2`, attaining `3` on `[1]` and `[1, 1]`.
2. **Unary strings and `0`-reduction (Lemma 12)**: cardinality `2` for
   `a^d → a^{d+1}` and `0^d → 0^{d+1}`, added-MAW set `{[0, 0], [0, 1]}` and cardinality `3` for
   `1^d → 1^d 0` (`d ≥ 1`), and `S = 0 1^{d-1}` attaining cardinality `≥ d` (`d ≥ 3`).
3. **Binary Type-1, Type-2, and Type-3 bounds (Lemma 13, Corollary 3, Lemma 14)**:
   `1 ≤ addedType3EndPos`, Type-3 bound `d - 2`, Type-1 + Type-2 bound `2` (`a ∈ S`), and slice
   character-count bounds.

## Main declarations

* `Papers.arxiv_2105_08496.symmDiff_binary_zero`, `card_symmDiff_binary_zero`,
  `symmDiff_binary_one`, `card_symmDiff_binary_one`, `card_symmDiff_binary_length_one`,
  `symmDiff_binary_zero_zero`, `symmDiff_binary_zero_one`, `symmDiff_binary_one_zero`,
  `symmDiff_binary_one_one`, `card_symmDiff_binary_one_one`, and
  `card_symmDiff_binary_length_two`
* `Papers.arxiv_2105_08496.card_symmDiff_replicate_self`, `card_symmDiff_binary_replicate_zero`,
  `addedMaws_binary_replicate_one`, `card_symmDiff_binary_replicate_one`, and
  `exists_binary_mem_zero_ge_replicate_one`
* `Papers.arxiv_2105_08496.one_le_addedType3EndPos_binary`, `card_addedType3_binary_le`, and
  `card_addedType1_add_addedType2_binary_le`
* `Papers.arxiv_2105_08496.card_addedType2_binary_le_count_zero`,
  `card_addedType3_binary_le_count_one`, and `card_addedType2_and_addedType3_binary_le_subword`

## Source correspondence

Corresponds to `binary_maw.tex` (§4, lines 19–263):
Lemma 10 (lines 23–38), Lemma 11 (lines 40–56), unary `0^d` and
Lemma 12 (lines 61–91), Lemma 13 (lines 114–152),
Corollary 3 (lines 172–175), and Lemma 14 (lines 201–263,
incorporating the section's standing occurrence hypothesis `(0 : Fin 2) ∈ S` from lines 93–98
for Type 2 while proving Type 3 unconditionally).
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section CombinatorialHelpers

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem count_le_of_infix {α : Type*} [BEq α] {u v : List α}
    (h : u <:+: v) (x : α) : u.count x ≤ v.count x := by
  obtain ⟨l, r, rfl⟩ := h; simp only [List.count_append]; omega

private theorem not_concat_infix_append_of_ne {α : Type*} {u S : List α} {a b : α}
    (hba : b ≠ a) (hnot : ¬ (u ++ [b]) <:+: S) : ¬ (u ++ [b]) <:+: S ++ [a] := by
  rintro ⟨l, r, hlr⟩
  cases r using List.reverseRecOn with
  | nil =>
    have h1 : (l ++ u) ++ [b] = S ++ [a] := by simpa [List.append_assoc] using hlr
    exact hba (by simpa using List.append_inj_right' h1 rfl)
  | append_singleton r' c =>
    have h1 : (l ++ (u ++ [b]) ++ r') ++ [c] = S ++ [a] := by simpa [List.append_assoc] using hlr
    exact hnot ⟨l, r', List.append_inj_left' h1 rfl⟩

private theorem dropLast_suffix_and_getLast_of_suffix_append' {α : Type*}
    {u S : List α} {a : α} (hne : u ≠ []) (huf : u <:+ S ++ [a]) :
    u.dropLast <:+ S ∧ u.getLast hne = a := by
  obtain ⟨l, hl⟩ := huf
  cases u using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton u' b =>
    have h1 : (l ++ u') ++ [b] = S ++ [a] := by simpa [List.append_assoc] using hl
    rw [List.dropLast_concat, List.getLast_append_singleton]
    exact ⟨⟨l, List.append_inj_left' h1 rfl⟩, by simpa using List.append_inj_right' h1 rfl⟩

private theorem card_filter_range_getElem?_eq_count_take {α : Type*} [DecidableEq α]
    (L : List α) : ∀ (m : ℕ) (x : α),
      ((Finset.range m).filter (fun p ↦ L[p]? = some x)).card = (L.take m).count x
  | 0, _ => by simp
  | m + 1, x => by
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hm : m < L.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.count_append,
        List.count_singleton]
      by_cases hx : L[m] = x
      · subst hx; simp only [↓reduceIte, beq_self_eq_true]
        rw [Finset.card_insert_of_notMem (by simp), card_filter_range_getElem?_eq_count_take L m]
      · simp only [show ¬ (some L[m] = some x) by simp [hx], ↓reduceIte,
          show ¬ (L[m] == x) = true by simp [hx]]
        exact card_filter_range_getElem?_eq_count_take L m x
    · have hnone : L[m]? = none := List.getElem?_eq_none (by omega)
      have htake : L.take (m + 1) = L.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp only [hnone, reduceCtorEq, ↓reduceIte, htake]
      exact card_filter_range_getElem?_eq_count_take L m x

private theorem eq_of_infix_zero_replicate_one_zero_of_count {m : ℕ} {u : List (Fin 2)}
    (hu : u <:+: (0 : Fin 2) :: (List.replicate m 1 ++ [0])) (hc : 2 ≤ u.count 0) :
    u = 0 :: (List.replicate m 1 ++ [0]) := by
  obtain ⟨l, r, hlr⟩ := hu
  have hcnt := congrArg (List.count 0) hlr
  simp only [List.count_append, List.count_cons, List.count_replicate, List.count_nil,
    beq_self_eq_true, ↓reduceIte, show ((1 : Fin 2) == 0) = false by decide,
    Bool.false_eq_true] at hcnt
  have hl_nil : l = [] := by
    rcases l with _ | ⟨c, cs⟩; · rfl
    obtain ⟨rfl, _⟩ : c = 0 ∧ _ := by simpa using hlr
    simp at hcnt; omega
  have hr_nil : r = [] := by
    cases r using List.reverseRecOn with
    | nil => rfl
    | append_singleton r' c =>
      have h1 : (l ++ u ++ r') ++ [c] = (0 :: List.replicate m 1) ++ [0] := by
        simpa [List.append_assoc] using hlr
      obtain rfl : c = 0 := by simpa using List.append_inj_right' h1 rfl
      simp at hcnt; omega
  subst hl_nil hr_nil; simpa using hlr

private theorem not_one_zero_infix_zero_cons_replicate_one (m : ℕ) :
    ¬ ([1, 0] : List (Fin 2)) <:+: (0 : Fin 2) :: List.replicate m 1 := by
  rintro ⟨_ | ⟨c, cs⟩, r, hlr⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hlr
    exact absurd hlr.1 (by decide)
  · simp only [List.cons_append, List.cons.injEq] at hlr
    have hmem : (0 : Fin 2) ∈ List.replicate m (1 : Fin 2) := by rw [← hlr.2]; simp
    exact absurd (List.eq_of_mem_replicate hmem) (by decide)

end CombinatorialHelpers

section SmallBinaryLengths

/-! ### Section 4 warm-up: binary windows of lengths `1` and `2` -/

private def isInfixBool2 (w S : List (Fin 2)) : Bool := S.tails.any (w.isPrefixOf ·)

private theorem isInfixBool2_eq_true {w S : List (Fin 2)} :
    isInfixBool2 w S = true ↔ w <:+: S := by
  simp only [isInfixBool2, List.any_eq_true, List.mem_tails, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨t, ht, hwt⟩ ↦ hwt.isInfix.trans ht.isInfix,
    fun ⟨l, r, hlr⟩ ↦ ⟨w ++ r, ⟨l, by simpa [List.append_assoc] using hlr⟩, ⟨r, rfl⟩⟩⟩

private def isMawBool2 (S w : List (Fin 2)) : Bool :=
  !isInfixBool2 w S && isInfixBool2 (w.drop 1) S && isInfixBool2 w.dropLast S

private theorem isMawBool2_eq_true {S w : List (Fin 2)} :
    isMawBool2 S w = true ↔ List.IsMinimalAbsentWord w S := by
  rw [List.isMinimalAbsentWord_iff_drop_dropLast]
  simp only [isMawBool2, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    isInfixBool2_eq_true, ne_eq, and_assoc]

private def mawList2 (S : List (Fin 2)) : List (List (Fin 2)) :=
  ([([0] : List (Fin 2)), [1]] ++
    ((S.tails.flatMap List.inits).filter (!·.isEmpty)).flatMap
      fun v ↦ [v ++ [0], v ++ [1]]).filter (isMawBool2 S)

private theorem mem_mawList2_iff (S w : List (Fin 2)) :
    w ∈ mawList2 S ↔ List.IsMinimalAbsentWord w S := by
  simp only [mawList2, List.mem_filter, isMawBool2_eq_true, and_iff_right_iff_imp]
  intro hw; rw [List.mem_append]
  by_cases hlen : w.length ≤ 1
  · left; have hpos := hw.length_pos
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : w.length = 1)
    rcases fin2_cases a with rfl | rfl <;> simp
  · right; obtain ⟨a, b, u, rfl, _, hau⟩ := hw.exists_cons_append_of_two_le (by omega)
    rw [List.mem_flatMap]
    refine ⟨a :: u, ?_, by rcases fin2_cases b with rfl | rfl <;> simp⟩
    simp only [List.mem_filter, ← List.infixList_def, List.mem_infixList, Bool.not_eq_true']
    exact ⟨hau, by simp⟩

private def listToFinsetInsert {α : Type*} [DecidableEq α] : List α → Finset α
  | [] => ∅
  | [x] => {x}
  | x :: y :: xs => insert x (listToFinsetInsert (y :: xs))

private theorem mem_listToFinsetInsert {α : Type*} [DecidableEq α] {w : α} :
    ∀ {L : List α}, w ∈ listToFinsetInsert L ↔ w ∈ L
  | [] => by simp [listToFinsetInsert]
  | [x] => by simp [listToFinsetInsert]
  | x :: y :: xs => by simp [listToFinsetInsert, mem_listToFinsetInsert (L := y :: xs)]

private def symmDiffMawFinset2 (S₁ S₂ : List (Fin 2)) : Finset (List (Fin 2)) :=
  listToFinsetInsert ((mawList2 S₁ ++ mawList2 S₂).filter
    fun w ↦ isMawBool2 S₁ w != isMawBool2 S₂ w)

private theorem symmDiff_eq_symmDiffMawFinset2 (S₁ S₂ : List (Fin 2)) :
    S₁.minimalAbsentWords ∆ S₂.minimalAbsentWords = symmDiffMawFinset2 S₁ S₂ := by
  ext w
  rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
    symmDiffMawFinset2, mem_listToFinsetInsert, List.mem_filter, List.mem_append,
    mem_mawList2_iff, mem_mawList2_iff, ← isMawBool2_eq_true, ← isMawBool2_eq_true]
  cases isMawBool2 S₁ w <;> cases isMawBool2 S₂ w <;> simp

/-- Exact MAW symmetric difference between `[0]` and `[0, 0]` over `Fin 2`. -/
theorem symmDiff_binary_zero :
    (([0] : List (Fin 2)).minimalAbsentWords ∆ ([0, 0] : List (Fin 2)).minimalAbsentWords) =
      {[0, 0], [0, 0, 0]} := by rw [symmDiff_eq_symmDiffMawFinset2]; decide

/-- Cardinality of `MAW([0]) ∆ MAW([0, 0])` over `Fin 2`. -/
theorem card_symmDiff_binary_zero :
    (([0] : List (Fin 2)).minimalAbsentWords ∆ ([0, 0] : List (Fin 2)).minimalAbsentWords).card =
      2 := by rw [symmDiff_binary_zero]; decide

/-- Exact MAW symmetric difference between `[1]` and `[1, 0]` over `Fin 2`. -/
theorem symmDiff_binary_one :
    (([1] : List (Fin 2)).minimalAbsentWords ∆ ([1, 0] : List (Fin 2)).minimalAbsentWords) =
      {[0], [0, 0], [0, 1]} := by rw [symmDiff_eq_symmDiffMawFinset2]; decide

/-- Cardinality of `MAW([1]) ∆ MAW([1, 0])` over `Fin 2`, witnessing tightness for `d = 1`. -/
theorem card_symmDiff_binary_one :
    (([1] : List (Fin 2)).minimalAbsentWords ∆ ([1, 0] : List (Fin 2)).minimalAbsentWords).card =
      3 := by rw [symmDiff_binary_one]; decide

/-- Lemma 10 (`binary_maw.tex:23–26`): for any binary word `S` of length `1`, appending `0` changes
at most `3` minimal absent words. -/
theorem card_symmDiff_binary_length_one {S : List (Fin 2)} (hS : S.length = 1) :
    (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card ≤ 3 := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hS
  rcases fin2_cases x with rfl | rfl
  · exact card_symmDiff_binary_zero.le.trans (by omega)
  · exact card_symmDiff_binary_one.le

/-- Exact MAW symmetric difference between `[0, 0]` and `[0, 0, 0]` over `Fin 2`. -/
theorem symmDiff_binary_zero_zero :
    (([0, 0] : List (Fin 2)).minimalAbsentWords ∆ ([0, 0, 0] : List (Fin 2)).minimalAbsentWords) =
      {[0, 0, 0], [0, 0, 0, 0]} := by rw [symmDiff_eq_symmDiffMawFinset2]; decide

/-- Exact MAW symmetric difference between `[0, 1]` and `[0, 1, 0]` over `Fin 2`. -/
theorem symmDiff_binary_zero_one :
    (([0, 1] : List (Fin 2)).minimalAbsentWords ∆ ([0, 1, 0] : List (Fin 2)).minimalAbsentWords) =
      {[1, 0], [1, 0, 1]} := by rw [symmDiff_eq_symmDiffMawFinset2]; decide

/-- Exact MAW symmetric difference between `[1, 0]` and `[1, 0, 0]` over `Fin 2`. -/
theorem symmDiff_binary_one_zero :
    (([1, 0] : List (Fin 2)).minimalAbsentWords ∆ ([1, 0, 0] : List (Fin 2)).minimalAbsentWords) =
      {[0, 0], [0, 0, 0]} := by rw [symmDiff_eq_symmDiffMawFinset2]; decide

/-- Exact MAW symmetric difference between `[1, 1]` and `[1, 1, 0]` over `Fin 2`. -/
theorem symmDiff_binary_one_one :
    (([1, 1] : List (Fin 2)).minimalAbsentWords ∆ ([1, 1, 0] : List (Fin 2)).minimalAbsentWords) =
      {[0], [0, 0], [0, 1]} := by rw [symmDiff_eq_symmDiffMawFinset2]; decide

/-- Cardinality of `MAW([1, 1]) ∆ MAW([1, 1, 0])` over `Fin 2`, witnessing tightness for `d = 2`.
-/
theorem card_symmDiff_binary_one_one :
    (([1, 1] : List (Fin 2)).minimalAbsentWords ∆
      ([1, 1, 0] : List (Fin 2)).minimalAbsentWords).card = 3 := by
  rw [symmDiff_binary_one_one]; decide

/-- Lemma 11 (`binary_maw.tex:40–43`): for any binary word `S` of length `2`, appending `0` changes
at most `3` minimal absent words. -/
theorem card_symmDiff_binary_length_two {S : List (Fin 2)} (hS : S.length = 2) :
    (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card ≤ 3 := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hS
  rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
  · change ([0, 0].minimalAbsentWords ∆ [0, 0, 0].minimalAbsentWords).card ≤ 3
    rw [symmDiff_binary_zero_zero]; decide
  · change ([0, 1].minimalAbsentWords ∆ [0, 1, 0].minimalAbsentWords).card ≤ 3
    rw [symmDiff_binary_zero_one]; decide
  · change ([1, 0].minimalAbsentWords ∆ [1, 0, 0].minimalAbsentWords).card ≤ 3
    rw [symmDiff_binary_one_zero]; decide
  · exact card_symmDiff_binary_one_one.le

end SmallBinaryLengths

section UnaryAndZeroReduction

/-! ### Unary strings and Lemma 12 (`binary_maw.tex:65–70`) -/

/-- Extending any unary string `a^d` by `a` over a finite alphabet `α` changes `2` MAWs. -/
theorem card_symmDiff_replicate_self {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (a : α) :
    ((List.replicate d a).minimalAbsentWords ∆
      (List.replicate d a ++ [a]).minimalAbsentWords).card = 2 := by
  let U := List.replicate d a
  have hrep : U ++ [a] = List.replicate (d + 1) a := by
    simpa [U] using (List.replicate_succ' (n := d) (a := a)).symm
  have hadd_sub : addedMaws U a ⊆ {List.replicate (d + 2) a} := fun w hw ↦ by
    have htwo := two_le_length_of_mem_addedMaws hw
    rw [mem_addedMaws] at hw
    have hmem_a : ∀ x ∈ w, x = a := fun x hx ↦ by
      have hx_in := hw.1.mem_of_mem_of_two_le htwo hx
      rw [hrep, List.mem_replicate] at hx_in; exact hx_in.2
    have hlen_gt : d + 1 < w.length := by
      by_contra hle
      have hw_eq : w = List.replicate w.length a := List.eq_replicate_iff.mpr ⟨rfl, hmem_a⟩
      have hrw : List.replicate w.length a ++ List.replicate (d + 1 - w.length) a =
          List.replicate (d + 1) a := by rw [← List.replicate_add, Nat.add_sub_cancel' (by omega)]
      exact hw.1.not_infix (by rw [hw_eq, hrep]; exact ⟨[], _, by rw [List.nil_append, hrw]⟩)
    have hlen_le : w.length ≤ d + 2 := by simpa [hrep] using hw.1.length_le_succ
    exact Finset.mem_singleton.mpr (List.eq_replicate_iff.mpr ⟨by omega, hmem_a⟩)
  have hadd_mem : List.replicate (d + 2) a ∈ addedMaws U a := by
    rw [mem_addedMaws, List.isMinimalAbsentWord_iff_drop_dropLast,
      List.isMinimalAbsentWord_iff_drop_dropLast]
    refine ⟨⟨fun hin ↦ by have h := hin.length_le; simp [hrep] at h,
      by simp [hrep, List.drop_replicate], by simp [hrep, List.dropLast_replicate]⟩,
      fun ⟨_, hdrop, _⟩ ↦ by have h := hdrop.length_le; simp [U, List.drop_replicate] at h⟩
  have hadd_eq : addedMaws U a = {List.replicate (d + 2) a} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hadd_mem)
      ((Finset.card_le_card hadd_sub).trans (by simp))).symm
  rw [card_symmDiff_append_eq, card_deletedMaws_eq_one, hadd_eq, Finset.card_singleton]

/-- Extending the unary all-zeros string `0^d` to `0^{d+1}` over `Fin 2` changes `2` MAWs. -/
theorem card_symmDiff_binary_replicate_zero (d : ℕ) :
    ((List.replicate d (0 : Fin 2)).minimalAbsentWords ∆
      (List.replicate (d + 1) (0 : Fin 2)).minimalAbsentWords).card = 2 := by
  rw [List.replicate_succ']; exact card_symmDiff_replicate_self d 0

/-- Appending `0` to the all-ones binary string `1^d` (`d ≥ 1`) adds `{[0, 0], [0, 1]}`. -/
theorem addedMaws_binary_replicate_one {d : ℕ} (hd : 1 ≤ d) :
    addedMaws (List.replicate d (1 : Fin 2)) 0 = {[0, 0], [0, 1]} := by
  let V := List.replicate d (1 : Fin 2)
  have htype3 : addedType3 V 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    have hlen := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
    have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
    have hlast := getLast?_eq_some_of_mem_addedType3 hw
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have hw_eq : w = w.dropLast ++ [0] :=
      (List.dropLast_append_getLast hne).symm.trans (by rw [Option.some.inj hlast])
    have hdl_in : w.dropLast <:+: V := (mem_addedType3.mp hw).2.2
    have hdl_le : w.dropLast.length ≤ d := by simpa [V] using hdl_in.length_le
    have hdl_rep : w.dropLast = List.replicate w.dropLast.length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hdl_in.subset hx)⟩
    have hrep : List.replicate (d - w.dropLast.length) (1 : Fin 2) ++
        List.replicate w.dropLast.length 1 = V := by
      rw [← List.replicate_add, Nat.sub_add_cancel hdl_le]
    exact (mem_addedMaws.mp (mem_addedType3.mp hw).1).1.not_infix
      (by rw [hw_eq, hdl_rep]; exact ⟨_, [], by rw [List.append_nil, ← List.append_assoc, hrep]⟩)
  have hfin_le : V.toFinset.card ≤ 1 :=
    (Finset.card_le_card fun x hx ↦ Finset.mem_singleton.mpr
      (List.eq_of_mem_replicate (List.mem_toFinset.mp hx))).trans (by simp)
  have hcard_le : (addedMaws V 0).card ≤ 2 := by
    rw [card_addedMaws_eq_sum, htype3, Finset.card_empty, add_zero]
    have h1 := card_addedType1_le_one V 0
    have h2 := (card_addedType2_le V 0).trans hfin_le; omega
  have h0_in_V0 : ([0] : List (Fin 2)) <:+: V ++ [0] := (List.suffix_append V [0]).isInfix
  have h0_notin_V : ¬ ([0] : List (Fin 2)) <:+: V := by
    rw [List.singleton_infix_iff, List.mem_replicate]; rintro ⟨_, h⟩; exact absurd h (by decide)
  have h1_in_V : ([1] : List (Fin 2)) <:+: V :=
    (List.singleton_infix_iff 1 V).mpr (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  have h00 : ([0, 0] : List (Fin 2)) ∈ addedMaws V 0 := by
    rw [mem_addedMaws, List.isMinimalAbsentWord_iff_drop_dropLast,
      List.isMinimalAbsentWord_iff_drop_dropLast]
    refine ⟨⟨fun hin ↦ ?_, h0_in_V0, h0_in_V0⟩, fun h ↦ h0_notin_V h.2.1⟩
    have hc := count_le_of_infix hin 0; simp [V, List.count_replicate] at hc
  have h01 : ([0, 1] : List (Fin 2)) ∈ addedMaws V 0 := by
    rw [mem_addedMaws, List.isMinimalAbsentWord_iff_drop_dropLast,
      List.isMinimalAbsentWord_iff_drop_dropLast]
    refine ⟨⟨not_concat_infix_append_of_ne (u := [0]) (by decide) fun hin ↦
        h0_notin_V ((List.prefix_append [0] [1]).isInfix.trans hin),
      h1_in_V.trans (List.prefix_append V [0]).isInfix, h0_in_V0⟩, fun h ↦ h0_notin_V h.2.2⟩
  have hsub : ({[0, 0], [0, 1]} : Finset (List (Fin 2))) ⊆ addedMaws V 0 := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard2 : ({[0, 0], [0, 1]} : Finset (List (Fin 2))).card = 2 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub (hcard_le.trans_eq hcard2.symm)).symm

/-- Appending `0` to the all-ones binary string `1^d` (`d ≥ 1`) changes `3` MAWs. -/
theorem card_symmDiff_binary_replicate_one {d : ℕ} (hd : 1 ≤ d) :
    ((List.replicate d (1 : Fin 2)).minimalAbsentWords ∆
      (List.replicate d (1 : Fin 2) ++ [0]).minimalAbsentWords).card = 3 := by
  rw [card_symmDiff_append_eq, card_deletedMaws_eq_one, addedMaws_binary_replicate_one hd]; decide

/-- Explicit witness for Lemma 12 (`binary_maw.tex:65–70`): for every `d ≥ 3`, appending `0` to
`0 :: List.replicate (d - 1) 1` changes at least `d` minimal absent words. -/
theorem card_symmDiff_zero_cons_replicate_one_ge {d : ℕ} (hd : 3 ≤ d) :
    d ≤ (((0 : Fin 2) :: List.replicate (d - 1) 1).minimalAbsentWords ∆
      (((0 : Fin 2) :: List.replicate (d - 1) 1) ++ [0]).minimalAbsentWords).card := by
  let S : List (Fin 2) := 0 :: List.replicate (d - 1) 1
  have hnot_10 : ¬ ([1, 0] : List (Fin 2)) <:+: S :=
    not_one_zero_infix_zero_cons_replicate_one (d - 1)
  have h10_in_S0 : ([1, 0] : List (Fin 2)) <:+: S ++ [0] := by
    have hrep : List.replicate (d - 1) (1 : Fin 2) = List.replicate (d - 2) 1 ++ [1] := by
      rw [show d - 1 = (d - 2) + 1 by omega, List.replicate_add, List.replicate_one]
    exact ⟨0 :: List.replicate (d - 2) 1, [], by simp [S, hrep, List.append_assoc]⟩
  have h101_t2 : ([1, 0, 1] : List (Fin 2)) ∈ addedType2 S 0 := by
    have h01_in : ([0, 1] : List (Fin 2)) <:+: S := by
      have hrep : List.replicate (d - 1) (1 : Fin 2) = 1 :: List.replicate (d - 2) 1 := by
        rw [show d - 1 = (d - 2) + 1 by omega, List.replicate_succ]
      exact ⟨[], List.replicate (d - 2) 1, by simp [S, hrep]⟩
    rw [mem_addedType2, mem_addedMaws]
    refine ⟨⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_,
      h01_in.trans (List.prefix_append S [0]).isInfix, h10_in_S0⟩,
      fun h ↦ hnot_10 (List.isMinimalAbsentWord_iff_drop_dropLast.mp h).2.2⟩, h01_in, hnot_10⟩
    exact not_concat_infix_append_of_ne (u := [1, 0]) (by decide) fun hin ↦
      hnot_10 ((List.prefix_append [1, 0] [1]).isInfix.trans hin)
  let u : ℕ → List (Fin 2) := fun k ↦ 0 :: (List.replicate k 1 ++ [0])
  have hu_t3 : (Finset.Icc 1 (d - 2)).image u ⊆ addedType3 S 0 := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.mem_Icc] at hk
    have hnot_drop : ¬ (u k).drop 1 <:+: S := fun hdrop ↦ by
      have hba : ([1, 0] : List (Fin 2)) <:+: (u k).drop 1 := ⟨List.replicate (k - 1) 1, [], by
        simp only [u, List.drop_succ_cons, List.drop_zero]
        conv_rhs => rw [show k = (k - 1) + 1 by omega, List.replicate_add, List.replicate_one]
        simp [List.append_assoc]⟩
      exact hnot_10 (hba.trans hdrop)
    have hdl_in : (u k).dropLast <:+: S := by
      have hdl : (u k).dropLast = 0 :: List.replicate k 1 := by
        dsimp only [u]; rw [← List.cons_append, List.dropLast_concat]
      have hrep : List.replicate (d - 1) (1 : Fin 2) =
          List.replicate k 1 ++ List.replicate (d - 1 - k) 1 := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hdl]; exact ⟨[], List.replicate (d - 1 - k) 1, by dsimp only [S]; rw [hrep]; simp⟩
    rw [mem_addedType3, mem_addedMaws]
    refine ⟨⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨fun hin ↦ ?_, ?_,
      hdl_in.trans (List.prefix_append S [0]).isInfix⟩,
      fun h ↦ hnot_drop (List.isMinimalAbsentWord_iff_drop_dropLast.mp h).2.1⟩, hnot_drop, hdl_in⟩
    · have heq := eq_of_infix_zero_replicate_one_zero_of_count (m := d - 1) hin
        (by simp [u, List.count_replicate])
      have hlen := congrArg List.length heq
      simp only [u, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil] at hlen; omega
    · have hrep : List.replicate (d - 1) (1 : Fin 2) =
          List.replicate (d - 1 - k) 1 ++ List.replicate k 1 := by
        rw [← List.replicate_add]; congr 1; omega
      refine ⟨0 :: List.replicate (d - 1 - k) 1, [], ?_⟩
      dsimp only [u, S]; rw [hrep]
      simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.append_nil,
        List.append_assoc]
  have hcard_t2 : 1 ≤ (addedType2 S 0).card := Finset.card_pos.mpr ⟨[1, 0, 1], h101_t2⟩
  have hcard_t3 : d - 2 ≤ (addedType3 S 0).card := by
    have hc := Finset.card_le_card hu_t3
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
      simpa [u] using congrArg List.length h), Nat.card_Icc] at hc; omega
  have htot := card_symmDiff_append_eq S 0
  have hsum := card_addedMaws_eq_sum S 0
  have hdel := card_deletedMaws_eq_one S 0
  dsimp only [S] at htot hsum hdel hcard_t2 hcard_t3; omega

/-- Lemma 12 (`binary_maw.tex:65–70`): for any `d ≥ 3`, letting `V = List.replicate d 1`,
there exists a binary string `S` of length `d` containing `0` (`S[k..k] = [0]` for some
`1 ≤ k ≤ d`) such that `#(MAW(V) ∆ MAW(V ++ [0])) ≤ #(MAW(S) ∆ MAW(S ++ [0]))`. -/
theorem exists_binary_mem_zero_ge_replicate_one {d : ℕ} (hd : 3 ≤ d) :
    let V := List.replicate d (1 : Fin 2)
    ∃ S : List (Fin 2), S.length = d ∧ (0 : Fin 2) ∈ S ∧
      (∃ k, 1 ≤ k ∧ k ≤ d ∧ subword S k k = [0]) ∧
      (V.minimalAbsentWords ∆ (V ++ [0]).minimalAbsentWords).card ≤
        (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card := by
  intro V
  let S : List (Fin 2) := 0 :: List.replicate (d - 1) 1
  refine ⟨S, by simp [S]; omega, by simp [S], ⟨1, le_refl 1, by omega, ?_⟩, ?_⟩
  · rw [subword_of_le S (le_refl 1) (le_refl 1), window_def]; simp [S]
  · rw [card_symmDiff_binary_replicate_one (by omega)]
    exact hd.trans (card_symmDiff_zero_cons_replicate_one_ge hd)

end UnaryAndZeroReduction

section BinaryType123Bounds

/-! ### Binary Type-1, Type-2, and Type-3 upper bounds -/

private theorem one_zero_infix_one_cons_append_zero :
    ∀ xs : List (Fin 2), ([1, 0] : List (Fin 2)) <:+: ((1 : Fin 2) :: xs) ++ [0]
  | [] => List.infix_refl [1, 0]
  | y :: ys => by
    rcases fin2_cases y with rfl | rfl
    · exact ⟨[], ys ++ [0], rfl⟩
    · exact (one_zero_infix_one_cons_append_zero ys).trans (List.suffix_cons 1 _).isInfix

/-- For any binary string `S : List (Fin 2)` and any `w ∈ addedType3 S 0`, the leftmost occurrence
of `w.dropLast` in `S` cannot end at index `0`: `1 ≤ addedType3EndPos S w`. -/
theorem one_le_addedType3EndPos_binary (S : List (Fin 2)) {w : List (Fin 2)}
    (hw : w ∈ addedType3 S 0) : 1 ≤ addedType3EndPos S w := by
  by_contra hlt
  have hp0 : addedType3EndPos S w = 0 := by omega
  rcases S with _ | ⟨x, xs⟩
  · simp at hw
  · have hdl_suf : w.dropLast <:+ [x] := by
      simpa [hp0] using dropLast_suffix_take_addedType3EndPos hw
    have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
    have hdl_len : w.dropLast.length = 1 := by
      have hle := hdl_suf.length_le
      simp only [List.length_dropLast, List.length_singleton] at hle ⊢; omega
    have hdl_eq : w.dropLast = [x] := by
      rw [List.suffix_iff_eq_drop] at hdl_suf; simpa [hdl_len] using hdl_suf
    have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
    have hlast := getLast?_eq_some_of_mem_addedType3 hw
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have hw_eq : w = [x, 0] :=
      (List.dropLast_append_getLast hne).symm.trans (by rw [hdl_eq, Option.some.inj hlast]; rfl)
    have hmaw := mem_addedMaws.mp (mem_addedType3.mp hw).1
    rw [hw_eq] at hmaw
    rcases fin2_cases x with rfl | rfl
    · apply hmaw.2; rw [List.isMinimalAbsentWord_iff_drop_dropLast]
      have h0_in : ([0] : List (Fin 2)) <:+: 0 :: xs :=
        (List.singleton_infix_iff 0 (0 :: xs)).mpr (by simp)
      exact ⟨fun hin ↦ hmaw.1.not_infix (hin.trans (List.prefix_append _ [0]).isInfix),
        h0_in, h0_in⟩
    · exact hmaw.1.not_infix (one_zero_infix_one_cons_append_zero xs)

/-- Lemma 13 (`binary_maw.tex:114–117`): for any binary word `S : List (Fin 2)`, appending `0` adds
at most `S.length - 2` Type-3 minimal absent words. -/
theorem card_addedType3_binary_le (S : List (Fin 2)) :
    (addedType3 S 0).card ≤ S.length - 2 := by
  have hmaps : Set.MapsTo (addedType3EndPos S) (addedType3 S 0)
      (Finset.Ico 1 (S.length - 1)) := fun _ hw ↦
    Finset.mem_coe.mpr (Finset.mem_Ico.mpr
      ⟨one_le_addedType3EndPos_binary S hw, addedType3EndPos_lt hw⟩)
  have hcard := Finset.card_le_card_of_injOn (addedType3EndPos S) hmaps
    (injOn_addedType3EndPos S 0)
  rw [Nat.card_Ico] at hcard; omega

/-- Corollary 3 (`binary_maw.tex:172–175`): on any binary string `S : List (Fin 2)`, when
`a ∈ S`, the combined number of Type-1 and Type-2 added MAWs is at most `2`. -/
theorem card_addedType1_add_addedType2_binary_le {S : List (Fin 2)} {a : Fin 2} (ha : a ∈ S) :
    (addedType1 S a).card + (addedType2 S a).card ≤ 2 :=
  (card_addedType1_add_addedType2_le_of_mem ha).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 2))

/-- Type-2 half of Lemma 14: under the section's standing occurrence
hypothesis `(0 : Fin 2) ∈ S` (`binary_maw.tex:93–98`),
`#(addedType2 S 0) ≤ (S.take (S.length - 1)).count 0`. -/
theorem card_addedType2_binary_le_count_zero {S : List (Fin 2)} (h0 : (0 : Fin 2) ∈ S) :
    (addedType2 S 0).card ≤ (S.take (S.length - 1)).count 0 := by
  classical
  have hex : ∀ w ∈ addedType2 S 0, ∃ p < S.length - 1,
      S[p]? = some 0 ∧ S[p + 1]? = some ((w.getLast?).getD 0) := fun w hw ↦ by
    have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType2.mp hw).1
    have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
    have hdl_ne : w.dropLast ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp at this; omega
    obtain ⟨_, hv_last⟩ := dropLast_suffix_and_getLast_of_suffix_append' hdl_ne
      (dropLast_suffix_append_of_mem_addedType2 hw)
    let v := w.dropLast.dropLast
    have hdl_eq : w.dropLast = v ++ [0] :=
      (List.dropLast_append_getLast hdl_ne).symm.trans (by rw [hv_last])
    have hv_ne : v ≠ [] := fun hv0 ↦ by
      rw [hv0, List.nil_append] at hdl_eq
      exact (mem_addedType2.mp hw).2.2 (hdl_eq ▸ (List.singleton_infix_iff 0 S).mpr h0)
    let b := (w.getLast?).getD 0
    have hw_eq : w = v ++ [0, b] :=
      (List.dropLast_append_getLast hne).symm.trans
        (by simp [hdl_eq, b, List.getLast?_eq_some_getLast hne])
    obtain ⟨c, cs, hv_cons⟩ := List.exists_cons_of_ne_nil hv_ne
    have hdrop_eq : w.drop 1 = v.drop 1 ++ [0, b] := by rw [hw_eq, hv_cons]; rfl
    have h0b_in : [0, b] <:+: S := (List.suffix_append (v.drop 1) [0, b]).isInfix.trans
      (by simpa [hdrop_eq] using (mem_addedType2.mp hw).2.1)
    obtain ⟨l, r, hlr⟩ := h0b_in
    have hlen_lr : l.length + 2 + r.length = S.length := by
      have := congrArg List.length hlr; simp at this; omega
    refine ⟨l.length, by omega, ?_, ?_⟩
    · rw [← hlr, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    · have hle1 : l.length ≤ l.length + 1 := by omega
      rw [← hlr, List.append_assoc, List.getElem?_append_right hle1,
        show l.length + 1 - l.length = 1 by omega]; rfl
  let idx : List (Fin 2) → ℕ := fun w ↦
    if hw : w ∈ addedType2 S 0 then Classical.choose (hex w hw) else 0
  let F := (Finset.range (S.length - 1)).filter (fun p ↦ S[p]? = some (0 : Fin 2))
  have hmaps : Set.MapsTo idx (addedType2 S 0) F := fun w hw ↦ by
    have hw' : w ∈ addedType2 S 0 := Finset.mem_coe.mp hw
    have hspec := Classical.choose_spec (hex w hw')
    simp only [idx, hw', ↓reduceDIte, F, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hspec.1, hspec.2.1⟩
  have hinj : Set.InjOn idx (addedType2 S 0) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have hw₁' : w₁ ∈ addedType2 S 0 := Finset.mem_coe.mp hw₁
    have hw₂' : w₂ ∈ addedType2 S 0 := Finset.mem_coe.mp hw₂
    simp only [idx, hw₁', hw₂', ↓reduceDIte] at heq
    have hs₁ := (Classical.choose_spec (hex w₁ hw₁')).2.2
    have hs₂ := (Classical.choose_spec (hex w₂ hw₂')).2.2
    rw [heq] at hs₁
    exact injOn_getLast_addedType2 S 0 hw₁ hw₂ (Option.some.inj (hs₁.symm.trans hs₂))
  rw [← card_filter_range_getElem?_eq_count_take S (S.length - 1) 0]
  exact Finset.card_le_card_of_injOn idx hmaps hinj

/-- Unconditional Type-3 half of Lemma 14: for every binary string
`S : List (Fin 2)`, `#(addedType3 S 0) ≤ (S.drop 2).count 1`. -/
theorem card_addedType3_binary_le_count_one (S : List (Fin 2)) :
    (addedType3 S 0).card ≤ (S.drop 2).count 1 := by
  let f : List (Fin 2) → ℕ := fun w ↦ addedType3EndPos S w - 1
  let F := (Finset.range (S.drop 2).length).filter (fun q ↦ (S.drop 2)[q]? = some (1 : Fin 2))
  have hmaps : Set.MapsTo f (addedType3 S 0) F := fun w hw ↦ by
    have hp1 : 1 ≤ addedType3EndPos S w := one_le_addedType3EndPos_binary S hw
    have hplt : addedType3EndPos S w < S.length - 1 := addedType3EndPos_lt hw
    have hp_len : addedType3EndPos S w + 1 < S.length := by omega
    have hnot0 : S[addedType3EndPos S w + 1] ≠ 0 := fun h0 ↦ by
      have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
      have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
      have hlast := getLast?_eq_some_of_mem_addedType3 hw
      rw [List.getLast?_eq_some_getLast hne] at hlast
      have hw_eq : w = w.dropLast ++ [0] :=
        (List.dropLast_append_getLast hne).symm.trans (by rw [Option.some.inj hlast])
      obtain ⟨l, hl⟩ := dropLast_suffix_take_addedType3EndPos hw
      have htake2 : S.take (addedType3EndPos S w + 2) = l ++ w := by
        rw [List.take_add_one, List.getElem?_eq_getElem hp_len, Option.toList_some, h0, ← hl,
          List.append_assoc, ← hw_eq]
      have hw_suf : w <:+ S.take (addedType3EndPos S w + 2) := ⟨l, htake2.symm⟩
      have hw_in : w <:+: S ++ [0] := hw_suf.isInfix.trans
        ((List.take_prefix _ S).isInfix.trans (List.prefix_append S [0]).isInfix)
      exact (mem_addedMaws.mp (mem_addedType3.mp hw).1).1.not_infix hw_in
    have hs1 : S[addedType3EndPos S w + 1] = 1 :=
      (fin2_cases S[addedType3EndPos S w + 1]).resolve_left hnot0
    simp only [F, f, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_drop]
    have hidx : 2 + (addedType3EndPos S w - 1) = addedType3EndPos S w + 1 := by omega
    exact ⟨by omega, by rw [List.getElem?_drop, hidx, List.getElem?_eq_getElem hp_len, hs1]⟩
  have hinj : Set.InjOn f (addedType3 S 0) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := one_le_addedType3EndPos_binary S hw₁
    have h2 := one_le_addedType3EndPos_binary S hw₂
    simp only [f] at heq
    exact injOn_addedType3EndPos S 0 hw₁ hw₂ (by omega)
  have hcount : F.card = (S.drop 2).count 1 := by
    rw [card_filter_range_getElem?_eq_count_take (S.drop 2) (S.drop 2).length 1, List.take_length]
  exact hcount ▸ Finset.card_le_card_of_injOn f hmaps hinj

/-- Slice formulation of Lemma 14: for `3 ≤ S.length` under the
section's standing occurrence hypothesis `(0 : Fin 2) ∈ S` (`binary_maw.tex:93–98`),
`#(addedType2 S 0) ≤ (subword S 1 (S.length - 1)).count 0` and
`#(addedType3 S 0) ≤ (subword S 3 S.length).count 1`. -/
theorem card_addedType2_and_addedType3_binary_le_subword {S : List (Fin 2)}
    (hS : 3 ≤ S.length) (h0 : (0 : Fin 2) ∈ S) :
    (addedType2 S 0).card ≤ (subword S 1 (S.length - 1)).count 0 ∧
      (addedType3 S 0).card ≤ (subword S 3 S.length).count 1 := by
  have hsub1 : subword S 1 (S.length - 1) = S.take (S.length - 1) := by
    rw [subword_of_le S (le_refl 1) (by omega), window_def, List.drop_zero]; congr 1; omega
  have hsub2 : subword S 3 S.length = S.drop 2 := by
    rw [subword_of_le S (by decide) hS, window_def]; exact List.take_of_length_le (by simp; omega)
  rw [hsub1, hsub2]
  exact ⟨card_addedType2_binary_le_count_zero h0, card_addedType3_binary_le_count_one S⟩

end BinaryType123Bounds

end Papers.arxiv_2105_08496
