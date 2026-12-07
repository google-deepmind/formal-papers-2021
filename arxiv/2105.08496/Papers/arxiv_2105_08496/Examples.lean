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

public import Papers.arxiv_2105_08496.Defs

/-!
# Concrete Minimal Absent Word and Sliding-Window Examples

This module verifies the concrete worked examples of minimal absent word (MAW) sets, extension-step
changes, three-way added-MAW partitions, and sliding-window symmetric differences from Akagi et
al., *Combinatorics of minimal absent words for a sliding window* (`arXiv:2105.08496`).

## Main declarations

* `Papers.arxiv_2105_08496.minimalAbsentWords_abaab`: MAWs for `abaab` (`Fin 3`).
* `Papers.arxiv_2105_08496.minimalAbsentWords_cbaaaa`: MAWs for `cbaaaa` (`Fin 4`).
* `Papers.arxiv_2105_08496.minimalAbsentWords_cbaaaac`,
  `Papers.arxiv_2105_08496.deletedMaws_cbaaaa_c`,
  `Papers.arxiv_2105_08496.addedMaws_cbaaaa_c`,
  `Papers.arxiv_2105_08496.symmDiff_cbaaaa_cbaaaac`,
  `Papers.arxiv_2105_08496.card_symmDiff_cbaaaa_cbaaaac`: extension from `cbaaaa` to `cbaaaac`.
* `Papers.arxiv_2105_08496.deletedMaws_abcddd_e`,
  `Papers.arxiv_2105_08496.addedType1_abcddd_e`,
  `Papers.arxiv_2105_08496.addedType2_abcddd_e`,
  `Papers.arxiv_2105_08496.addedType3_abcddd_e`,
  `Papers.arxiv_2105_08496.addedMaws_abcddd_e`,
  `Papers.arxiv_2105_08496.card_symmDiff_abcddd_abcddde`: right-extension tightness witness
  appending `e` (`4`) to `abcddd` over `Fin 5`.
* `Papers.arxiv_2105_08496.deletedMaws_abcdddd_e`,
  `Papers.arxiv_2105_08496.addedType1_abcdddd_e`,
  `Papers.arxiv_2105_08496.addedType2_abcdddd_e`,
  `Papers.arxiv_2105_08496.addedType3_abcdddd_e`,
  `Papers.arxiv_2105_08496.card_symmDiff_abcdddd_abcdddde`: right-extension tightness witness
  appending `e` (`4`) to `abcdddd` over `Fin 5` (`img/max_boundexample.pdf`, `d = 7`, `12`
  changed MAWs).
* `Papers.arxiv_2105_08496.minimalAbsentWords_acaaadaaa`,
  `Papers.arxiv_2105_08496.minimalAbsentWords_caaadaaab`,
  `Papers.arxiv_2105_08496.symmDiff_acaaadaaa_caaadaaab`,
  `Papers.arxiv_2105_08496.card_symmDiff_acaaadaaa_caaadaaab`,
  `Papers.arxiv_2105_08496.card_symmDiff_subword_baaacaaadaaabaaac`: adjacent length-`9`
  sliding windows `T[4..12] = acaaadaaa` and `T[5..13] = caaadaaab` with `16` changed MAWs.

## Source correspondence

* `arxiv.tex` (abstract) and
  `introduction.tex` (§1): `abaab` example.
* `preliminaries.tex` (§2): Example 1 (`cbaaaa`) and Example 2
  (`cbaaaa` → `cbaaaac`).
* `maw.tex` (§3.1, §3.3),
  `img/max_boundexample.pdf`, and
  `img/MAW_total.pdf`: Example 3 (`abcddd` + `e`), right-extension
  figure (`abcdddd` + `e`), and Figure 4 (`W = acaaadaaa`, `W' = caaadaaab`).
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section DecisionHelpers

private def isInfixBool {α : Type*} [BEq α] (w S : List α) : Bool :=
  S.tails.any (w.isPrefixOf ·)

private theorem isInfixBool_eq_true {α : Type*} [BEq α] [LawfulBEq α] {w S : List α} :
    isInfixBool w S = true ↔ w <:+: S := by
  simp only [isInfixBool, List.any_eq_true, List.mem_tails, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht, hwt⟩
    exact hwt.isInfix.trans ht.isInfix
  · rintro ⟨l, r, rfl⟩
    refine ⟨w ++ r, ⟨l, by simp [List.append_assoc]⟩, ⟨r, rfl⟩⟩

private def isMawBool {α : Type*} [BEq α] (S w : List α) : Bool :=
  !isInfixBool w S && isInfixBool (w.drop 1) S && isInfixBool w.dropLast S

private theorem isMawBool_eq_true {α : Type*} [BEq α] [LawfulBEq α] {S w : List α} :
    isMawBool S w = true ↔ List.IsMinimalAbsentWord w S := by
  rw [List.isMinimalAbsentWord_iff_drop_dropLast]
  simp only [isMawBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    isInfixBool_eq_true, ne_eq, and_assoc]

private def mawCandidates {α : Type*} [DecidableEq α] (alphaList S : List α) :
    List (List α) :=
  alphaList.map ([·]) ++
    ((S.tails.flatMap List.inits).dedup.filter (!·.isEmpty)).flatMap
      fun v ↦ S.dedup.map (v ++ [·])

private def mawList {α : Type*} [DecidableEq α] [BEq α] (alphaList S : List α) :
    List (List α) :=
  (mawCandidates alphaList S).filter (isMawBool S)

private theorem mem_mawList_iff {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {alphaList : List α} (halpha : ∀ a : α, a ∈ alphaList) (S w : List α) :
    w ∈ mawList alphaList S ↔ List.IsMinimalAbsentWord w S := by
  simp only [mawList, List.mem_filter, isMawBool_eq_true, and_iff_right_iff_imp]
  intro hw
  rw [mawCandidates, List.mem_append]
  by_cases hlen : w.length ≤ 1
  · left
    have hpos := hw.length_pos
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : w.length = 1)
    exact List.mem_map.mpr ⟨a, halpha a, rfl⟩
  · right
    have htwo : 2 ≤ w.length := by omega
    obtain ⟨a, b, u, rfl, hub, hau⟩ := hw.exists_cons_append_of_two_le htwo
    rw [List.mem_flatMap]
    refine ⟨a :: u, ?_, List.mem_map.mpr ⟨b, List.mem_dedup.mpr (hub.subset (by simp)), rfl⟩⟩
    simp only [List.mem_filter, List.mem_dedup, ← List.infixList_def, List.mem_infixList,
      Bool.not_eq_true']
    exact ⟨hau, by simp⟩

private theorem minimalAbsentWords_eq_toFinset_of_bool {α : Type*} [Fintype α] [DecidableEq α]
    [BEq α] [LawfulBEq α] {alphaList : List α} (halpha : ∀ a : α, a ∈ alphaList)
    (S : List α) (L : List (List α))
    (h1 : (mawList alphaList S).all (L.contains ·) = true)
    (h2 : L.all (isMawBool S) = true) :
    S.minimalAbsentWords = L.toFinset := by
  ext w
  rw [List.mem_minimalAbsentWords, List.mem_toFinset]
  constructor
  · intro hw
    exact List.contains_iff_mem.mp
      ((List.all_eq_true.mp h1) w ((mem_mawList_iff halpha S w).mpr hw))
  · intro hw
    exact isMawBool_eq_true.mp ((List.all_eq_true.mp h2) w hw)

private theorem sdiff_toFinset_eq_of_bool {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {A B : Finset α} (L₁ L₂ L₃ : List α) (hA : A = L₁.toFinset) (hB : B = L₂.toFinset)
    (h1 : L₁.all (fun x ↦ L₂.contains x || L₃.contains x) = true)
    (h3 : L₃.all (fun x ↦ L₁.contains x && !L₂.contains x) = true) :
    A \ B = L₃.toFinset := by
  rw [hA, hB]
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨hx1, hx2⟩
    have h := (List.all_eq_true.mp h1) x hx1
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.resolve_left hx2
  · intro hx3
    have h := (List.all_eq_true.mp h3) x hx3
    simpa only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem] using h

private theorem symmDiff_toFinset_eq_of_bool {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {A B : Finset α} (L₁ L₂ L₃ : List α) (hA : A = L₁.toFinset) (hB : B = L₂.toFinset)
    (h1 : L₁.all (fun x ↦ L₂.contains x || L₃.contains x) = true)
    (h2 : L₂.all (fun x ↦ L₁.contains x || L₃.contains x) = true)
    (h3 : L₃.all (fun x ↦ L₁.contains x != L₂.contains x) = true) :
    A ∆ B = L₃.toFinset := by
  rw [hA, hB]
  ext x
  simp only [Finset.mem_symmDiff, List.mem_toFinset]
  constructor
  · rintro (⟨hx1, hx2⟩ | ⟨hx2, hx1⟩)
    · have h := (List.all_eq_true.mp h1) x hx1
      simp only [Bool.or_eq_true, List.contains_iff_mem] at h
      exact h.resolve_left hx2
    · have h := (List.all_eq_true.mp h2) x hx2
      simp only [Bool.or_eq_true, List.contains_iff_mem] at h
      exact h.resolve_left hx1
  · intro hx3
    have h := (List.all_eq_true.mp h3) x hx3
    simp only [bne_iff_ne, ne_eq, List.contains_eq_mem] at h
    by_cases hx1 : x ∈ L₁ <;> by_cases hx2 : x ∈ L₂ <;> simp_all

private theorem filter_toFinset_eq_of_bool {α : Type*} [DecidableEq α]
    {A : Finset α} (L L' : List α) (hA : A = L.toFinset)
    {p : α → Prop} [DecidablePred p] (q : α → Bool)
    (hpq : ∀ x, q x = true ↔ p x) (hfilt : L.filter q = L') :
    A.filter p = L'.toFinset := by
  rw [hA, ← hfilt]
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, hpq]

end DecisionHelpers

section AbstractAndPreliminaries

private lemma minimalAbsentWords_abaab_toFinset :
    ([0, 1, 0, 0, 1] : List (Fin 3)).minimalAbsentWords =
      ([[0, 0, 0], [0, 0, 1, 0], [1, 0, 1], [1, 1], [2]] : List (List (Fin 3))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

/-- Over a three-letter alphabet (`0 = a`, `1 = b`, `2 = c`), the minimal absent words for
`abaab` (`[0, 1, 0, 0, 1]`) are `{aaa, aaba, bab, bb, c}`. -/
theorem minimalAbsentWords_abaab :
    ([0, 1, 0, 0, 1] : List (Fin 3)).minimalAbsentWords =
      {[0, 0, 0], [0, 0, 1, 0], [1, 0, 1], [1, 1], [2]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    minimalAbsentWords_abaab_toFinset

private lemma minimalAbsentWords_cbaaaa_toFinset :
    ([2, 1, 0, 0, 0, 0] : List (Fin 4)).minimalAbsentWords =
      ([[2, 2], [1, 1], [0, 0, 0, 0, 0], [1, 2], [0, 1], [2, 0], [0, 2], [3]] :
        List (List (Fin 4))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

/-- Over a four-letter alphabet (`0 = a`, `1 = b`, `2 = c`, `3 = d`), the minimal absent words
for `cbaaaa` (`[2, 1, 0, 0, 0, 0]`) are `{cc, bb, aaaaa, bc, ab, ca, ac, d}`. -/
theorem minimalAbsentWords_cbaaaa :
    ([2, 1, 0, 0, 0, 0] : List (Fin 4)).minimalAbsentWords =
      {[2, 2], [1, 1], [0, 0, 0, 0, 0], [1, 2], [0, 1], [2, 0], [0, 2], [3]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    minimalAbsentWords_cbaaaa_toFinset

private lemma minimalAbsentWords_cbaaaac_toFinset :
    ([2, 1, 0, 0, 0, 0, 2] : List (Fin 4)).minimalAbsentWords =
      ([[2, 2], [1, 1], [0, 0, 0, 0, 0], [1, 2], [0, 1], [2, 0], [0, 2, 1], [1, 0, 2],
        [1, 0, 0, 2], [1, 0, 0, 0, 2], [3]] : List (List (Fin 4))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

/-- Over a four-letter alphabet (`0 = a`, `1 = b`, `2 = c`, `3 = d`), the minimal absent words
for `cbaaaac` (`[2, 1, 0, 0, 0, 0, 2]`) are
`{cc, bb, aaaaa, bc, ab, ca, acb, bac, baac, baaac, d}`. -/
theorem minimalAbsentWords_cbaaaac :
    ([2, 1, 0, 0, 0, 0, 2] : List (Fin 4)).minimalAbsentWords =
      {[2, 2], [1, 1], [0, 0, 0, 0, 0], [1, 2], [0, 1], [2, 0],
        [0, 2, 1], [1, 0, 2], [1, 0, 0, 2], [1, 0, 0, 0, 2], [3]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    minimalAbsentWords_cbaaaac_toFinset

/-- Appending `c` (`2`) to `cbaaaa` deletes `ac` (`[0, 2]`) from the set of minimal absent words.
-/
theorem deletedMaws_cbaaaa_c :
    deletedMaws ([2, 1, 0, 0, 0, 0] : List (Fin 4)) 2 = {[0, 2]} := by
  have hcat : ([2, 1, 0, 0, 0, 0] : List (Fin 4)) ++ [2] = [2, 1, 0, 0, 0, 0, 2] := rfl
  rw [deletedMaws_def, hcat]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    sdiff_toFinset_eq_of_bool _ _ [[0, 2]]
      minimalAbsentWords_cbaaaa_toFinset minimalAbsentWords_cbaaaac_toFinset rfl rfl

/-- Appending `c` (`2`) to `cbaaaa` adds `{acb, bac, baac, baaac}` to the set of minimal absent
words. -/
theorem addedMaws_cbaaaa_c :
    addedMaws ([2, 1, 0, 0, 0, 0] : List (Fin 4)) 2 =
      {[0, 2, 1], [1, 0, 2], [1, 0, 0, 2], [1, 0, 0, 0, 2]} := by
  have hcat : ([2, 1, 0, 0, 0, 0] : List (Fin 4)) ++ [2] = [2, 1, 0, 0, 0, 0, 2] := rfl
  rw [addedMaws_def, hcat]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    sdiff_toFinset_eq_of_bool _ _ [[0, 2, 1], [1, 0, 2], [1, 0, 0, 2], [1, 0, 0, 0, 2]]
      minimalAbsentWords_cbaaaac_toFinset minimalAbsentWords_cbaaaa_toFinset rfl rfl

private lemma symmDiff_cbaaaa_cbaaaac_toFinset :
    ([2, 1, 0, 0, 0, 0] : List (Fin 4)).minimalAbsentWords ∆
        ([2, 1, 0, 0, 0, 0, 2] : List (Fin 4)).minimalAbsentWords =
      ([[0, 2], [0, 2, 1], [1, 0, 2], [1, 0, 0, 2], [1, 0, 0, 0, 2]] :
        List (List (Fin 4))).toFinset :=
  symmDiff_toFinset_eq_of_bool _ _ _
    minimalAbsentWords_cbaaaa_toFinset minimalAbsentWords_cbaaaac_toFinset rfl rfl rfl

/-- Symmetric difference between the minimal absent word sets of `cbaaaa` and `cbaaaac` is
`{ac, acb, bac, baac, baaac}`. -/
theorem symmDiff_cbaaaa_cbaaaac :
    ([2, 1, 0, 0, 0, 0] : List (Fin 4)).minimalAbsentWords ∆
        ([2, 1, 0, 0, 0, 0, 2] : List (Fin 4)).minimalAbsentWords =
      {[0, 2], [0, 2, 1], [1, 0, 2], [1, 0, 0, 2], [1, 0, 0, 0, 2]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    symmDiff_cbaaaa_cbaaaac_toFinset

/-- The symmetric difference between the minimal absent word sets of `cbaaaa` and `cbaaaac` has
cardinality `5`. -/
theorem card_symmDiff_cbaaaa_cbaaaac :
    (([2, 1, 0, 0, 0, 0] : List (Fin 4)).minimalAbsentWords ∆
      ([2, 1, 0, 0, 0, 0, 2] : List (Fin 4)).minimalAbsentWords).card = 5 := by
  rw [symmDiff_cbaaaa_cbaaaac_toFinset, List.card_toFinset]
  rfl

end AbstractAndPreliminaries

section ExtensionTightnessExample

private lemma minimalAbsentWords_abcddd_toFinset :
    ([0, 1, 2, 3, 3, 3] : List (Fin 5)).minimalAbsentWords =
      ([[0, 0], [0, 2], [0, 3], [1, 0], [1, 1], [1, 3], [2, 0], [2, 1], [2, 2],
        [3, 0], [3, 1], [3, 2], [3, 3, 3, 3], [4]] : List (List (Fin 5))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

private lemma minimalAbsentWords_abcddde_toFinset :
    (([0, 1, 2, 3, 3, 3] : List (Fin 5)) ++ [4]).minimalAbsentWords =
      ([[0, 0], [0, 2], [0, 3], [1, 0], [1, 1], [1, 3], [2, 0], [2, 1], [2, 2],
        [3, 0], [3, 1], [3, 2], [3, 3, 3, 3], [4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
        [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4]] : List (List (Fin 5))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

private lemma addedMaws_abcddd_e_toFinset :
    addedMaws ([0, 1, 2, 3, 3, 3] : List (Fin 5)) 4 =
      ([[4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
        [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4]] : List (List (Fin 5))).toFinset := by
  rw [addedMaws_def]
  exact sdiff_toFinset_eq_of_bool _ _ _
    minimalAbsentWords_abcddde_toFinset minimalAbsentWords_abcddd_toFinset rfl rfl

/-- Appending `e` (`4`) to `abcddd` (`[0, 1, 2, 3, 3, 3]`) over `Fin 5` deletes only `{e}` from
the set of minimal absent words. -/
theorem deletedMaws_abcddd_e :
    deletedMaws ([0, 1, 2, 3, 3, 3] : List (Fin 5)) 4 = {[4]} := by
  rw [deletedMaws_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    sdiff_toFinset_eq_of_bool _ _ [[4]]
      minimalAbsentWords_abcddd_toFinset minimalAbsentWords_abcddde_toFinset rfl rfl

/-- Appending `e` (`4`) to `abcddd` yields `{ee}` (`{[4, 4]}`) as the Type 1 added minimal absent
words. -/
theorem addedType1_abcddd_e :
    addedType1 ([0, 1, 2, 3, 3, 3] : List (Fin 5)) 4 = {[4, 4]} := by
  rw [addedType1_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    filter_toFinset_eq_of_bool _ [[4, 4]] addedMaws_abcddd_e_toFinset
      (fun w ↦ !isInfixBool (w.drop 1) [0, 1, 2, 3, 3, 3] &&
        !isInfixBool w.dropLast [0, 1, 2, 3, 3, 3])
      (fun w ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isInfixBool_eq_true])
      rfl

/-- Appending `e` (`4`) to `abcddd` yields `{ea, eb, ec, ed}` as the Type 2 added minimal absent
words. -/
theorem addedType2_abcddd_e :
    addedType2 ([0, 1, 2, 3, 3, 3] : List (Fin 5)) 4 =
      {[4, 0], [4, 1], [4, 2], [4, 3]} := by
  rw [addedType2_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    filter_toFinset_eq_of_bool _ [[4, 0], [4, 1], [4, 2], [4, 3]] addedMaws_abcddd_e_toFinset
      (fun w ↦ isInfixBool (w.drop 1) [0, 1, 2, 3, 3, 3] &&
        !isInfixBool w.dropLast [0, 1, 2, 3, 3, 3])
      (fun w ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isInfixBool_eq_true])
      rfl

/-- Appending `e` (`4`) to `abcddd` yields `{ae, be, ce, cde, cdde}` as the Type 3 added minimal
absent words. -/
theorem addedType3_abcddd_e :
    addedType3 ([0, 1, 2, 3, 3, 3] : List (Fin 5)) 4 =
      {[0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4]} := by
  rw [addedType3_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    filter_toFinset_eq_of_bool _
      [[0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4]] addedMaws_abcddd_e_toFinset
      (fun w ↦ !isInfixBool (w.drop 1) [0, 1, 2, 3, 3, 3] &&
        isInfixBool w.dropLast [0, 1, 2, 3, 3, 3])
      (fun w ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isInfixBool_eq_true])
      rfl

/-- Appending `e` (`4`) to `abcddd` yields the ten added minimal absent words
`{ee, ea, eb, ec, ed, ae, be, ce, cde, cdde}`. -/
theorem addedMaws_abcddd_e :
    addedMaws ([0, 1, 2, 3, 3, 3] : List (Fin 5)) 4 =
      {[4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
        [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    addedMaws_abcddd_e_toFinset

/-- Extending `abcddd` (`[0, 1, 2, 3, 3, 3]`) by `e` (`4`) over `Fin 5` changes `11` minimal
absent words, matching `σ_{1,6} + d + 1 = 4 + 6 + 1 = 11`. -/
theorem card_symmDiff_abcddd_abcddde :
    (([0, 1, 2, 3, 3, 3] : List (Fin 5)).minimalAbsentWords ∆
      (([0, 1, 2, 3, 3, 3] : List (Fin 5)) ++ [4]).minimalAbsentWords).card = 11 := by
  have hsymm :
      ([0, 1, 2, 3, 3, 3] : List (Fin 5)).minimalAbsentWords ∆
          (([0, 1, 2, 3, 3, 3] : List (Fin 5)) ++ [4]).minimalAbsentWords =
        ([[4], [4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
          [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4]] : List (List (Fin 5))).toFinset :=
    symmDiff_toFinset_eq_of_bool _ _ _
      minimalAbsentWords_abcddd_toFinset minimalAbsentWords_abcddde_toFinset rfl rfl rfl
  rw [hsymm, List.card_toFinset]
  rfl

private lemma minimalAbsentWords_abcdddd_toFinset :
    ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)).minimalAbsentWords =
      ([[0, 0], [0, 2], [0, 3], [1, 0], [1, 1], [1, 3], [2, 0], [2, 1], [2, 2],
        [3, 0], [3, 1], [3, 2], [3, 3, 3, 3, 3], [4]] : List (List (Fin 5))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

private lemma minimalAbsentWords_abcdddde_toFinset :
    (([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) ++ [4]).minimalAbsentWords =
      ([[0, 0], [0, 2], [0, 3], [1, 0], [1, 1], [1, 3], [2, 0], [2, 1], [2, 2],
        [3, 0], [3, 1], [3, 2], [3, 3, 3, 3, 3], [4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
        [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4], [2, 3, 3, 3, 4]] :
        List (List (Fin 5))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

private lemma addedMaws_abcdddd_e_toFinset :
    addedMaws ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) 4 =
      ([[4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
        [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4], [2, 3, 3, 3, 4]] :
        List (List (Fin 5))).toFinset := by
  rw [addedMaws_def]
  exact sdiff_toFinset_eq_of_bool _ _ _
    minimalAbsentWords_abcdddde_toFinset minimalAbsentWords_abcdddd_toFinset rfl rfl

/-- Appending `e` (`4`) to `abcdddd` (`[0, 1, 2, 3, 3, 3, 3]`) over `Fin 5` deletes only `{e}`
from the set of minimal absent words. -/
theorem deletedMaws_abcdddd_e :
    deletedMaws ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) 4 = {[4]} := by
  rw [deletedMaws_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    sdiff_toFinset_eq_of_bool _ _ [[4]]
      minimalAbsentWords_abcdddd_toFinset minimalAbsentWords_abcdddde_toFinset rfl rfl

/-- Appending `e` (`4`) to `abcdddd` yields `{ee}` (`{[4, 4]}`) as the Type 1 added minimal absent
words. -/
theorem addedType1_abcdddd_e :
    addedType1 ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) 4 = {[4, 4]} := by
  rw [addedType1_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    filter_toFinset_eq_of_bool _ [[4, 4]] addedMaws_abcdddd_e_toFinset
      (fun w ↦ !isInfixBool (w.drop 1) [0, 1, 2, 3, 3, 3, 3] &&
        !isInfixBool w.dropLast [0, 1, 2, 3, 3, 3, 3])
      (fun w ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isInfixBool_eq_true])
      rfl

/-- Appending `e` (`4`) to `abcdddd` yields `{ea, eb, ec, ed}` as the Type 2 added minimal absent
words. -/
theorem addedType2_abcdddd_e :
    addedType2 ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) 4 =
      {[4, 0], [4, 1], [4, 2], [4, 3]} := by
  rw [addedType2_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    filter_toFinset_eq_of_bool _ [[4, 0], [4, 1], [4, 2], [4, 3]] addedMaws_abcdddd_e_toFinset
      (fun w ↦ isInfixBool (w.drop 1) [0, 1, 2, 3, 3, 3, 3] &&
        !isInfixBool w.dropLast [0, 1, 2, 3, 3, 3, 3])
      (fun w ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isInfixBool_eq_true])
      rfl

/-- Appending `e` (`4`) to `abcdddd` yields `{ae, be, ce, cde, cdde, cddde}` as the Type 3 added
minimal absent words. -/
theorem addedType3_abcdddd_e :
    addedType3 ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) 4 =
      {[0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4], [2, 3, 3, 3, 4]} := by
  rw [addedType3_def]
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    filter_toFinset_eq_of_bool _
      [[0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4], [2, 3, 3, 3, 4]]
      addedMaws_abcdddd_e_toFinset
      (fun w ↦ !isInfixBool (w.drop 1) [0, 1, 2, 3, 3, 3, 3] &&
        isInfixBool w.dropLast [0, 1, 2, 3, 3, 3, 3])
      (fun w ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isInfixBool_eq_true])
      rfl

/-- Extending `abcdddd` (`[0, 1, 2, 3, 3, 3, 3]`) by `e` (`4`) over `Fin 5` changes `12` minimal
absent words, matching `σ_{1,7} + d + 1 = 4 + 7 + 1 = 12` (`img/max_boundexample.pdf`). -/
theorem card_symmDiff_abcdddd_abcdddde :
    (([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)).minimalAbsentWords ∆
      (([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) ++ [4]).minimalAbsentWords).card = 12 := by
  have hsymm :
      ([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)).minimalAbsentWords ∆
          (([0, 1, 2, 3, 3, 3, 3] : List (Fin 5)) ++ [4]).minimalAbsentWords =
        ([[4], [4, 4], [4, 0], [4, 1], [4, 2], [4, 3],
          [0, 4], [1, 4], [2, 4], [2, 3, 4], [2, 3, 3, 4], [2, 3, 3, 3, 4]] :
          List (List (Fin 5))).toFinset :=
    symmDiff_toFinset_eq_of_bool _ _ _
      minimalAbsentWords_abcdddd_toFinset minimalAbsentWords_abcdddde_toFinset rfl rfl rfl
  rw [hsymm, List.card_toFinset]
  rfl

end ExtensionTightnessExample

section SlidingWindowFigureExample

private lemma minimalAbsentWords_acaaadaaa_toFinset :
    ([0, 2, 0, 0, 0, 3, 0, 0, 0] : List (Fin 4)).minimalAbsentWords =
      ([[0, 0, 0, 0], [2, 2], [2, 3], [2, 0, 3], [2, 0, 0, 3], [3, 3], [3, 0, 3],
        [3, 0, 0, 3], [3, 0, 0, 0, 3], [3, 2], [1], [0, 0, 2], [2, 0, 2], [3, 0, 2]] :
        List (List (Fin 4))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

private lemma minimalAbsentWords_caaadaaab_toFinset :
    ([2, 0, 0, 0, 3, 0, 0, 0, 1] : List (Fin 4)).minimalAbsentWords =
      ([[0, 0, 0, 0], [2, 2], [2, 3], [2, 0, 3], [2, 0, 0, 3], [3, 3], [3, 0, 3],
        [3, 0, 0, 3], [3, 0, 0, 0, 3], [3, 2], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3],
        [2, 1], [2, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 1], [3, 1], [3, 0, 1], [3, 0, 0, 1]] :
        List (List (Fin 4))).toFinset :=
  minimalAbsentWords_eq_toFinset_of_bool List.mem_finRange _ _ rfl rfl

/-- The minimal absent words for `acaaadaaa` (`[0, 2, 0, 0, 0, 3, 0, 0, 0]`) over `Fin 4` are
`{aaaa, cc, cd, cad, caad, dd, dad, daad, daaad, dc, b, aac, cac, dac}`. -/
theorem minimalAbsentWords_acaaadaaa :
    ([0, 2, 0, 0, 0, 3, 0, 0, 0] : List (Fin 4)).minimalAbsentWords =
      {[0, 0, 0, 0], [2, 2], [2, 3], [2, 0, 3], [2, 0, 0, 3], [3, 3], [3, 0, 3],
        [3, 0, 0, 3], [3, 0, 0, 0, 3], [3, 2], [1], [0, 0, 2], [2, 0, 2], [3, 0, 2]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    minimalAbsentWords_acaaadaaa_toFinset

/-- The minimal absent words for `caaadaaab` (`[2, 0, 0, 0, 3, 0, 0, 0, 1]`) over `Fin 4` are
`{aaaa, cc, cd, cad, caad, dd, dad, daad, daaad, dc, ac, ba, bb, bc, bd, cb, cab, caab, caaab,
db, dab, daab}`. -/
theorem minimalAbsentWords_caaadaaab :
    ([2, 0, 0, 0, 3, 0, 0, 0, 1] : List (Fin 4)).minimalAbsentWords =
      {[0, 0, 0, 0], [2, 2], [2, 3], [2, 0, 3], [2, 0, 0, 3], [3, 3], [3, 0, 3],
        [3, 0, 0, 3], [3, 0, 0, 0, 3], [3, 2], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3],
        [2, 1], [2, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 1], [3, 1], [3, 0, 1], [3, 0, 0, 1]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    minimalAbsentWords_caaadaaab_toFinset

private lemma symmDiff_acaaadaaa_caaadaaab_toFinset :
    ([0, 2, 0, 0, 0, 3, 0, 0, 0] : List (Fin 4)).minimalAbsentWords ∆
        ([2, 0, 0, 0, 3, 0, 0, 0, 1] : List (Fin 4)).minimalAbsentWords =
      ([[1], [0, 0, 2], [2, 0, 2], [3, 0, 2], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3],
        [2, 1], [2, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 1], [3, 1], [3, 0, 1], [3, 0, 0, 1]] :
        List (List (Fin 4))).toFinset :=
  symmDiff_toFinset_eq_of_bool _ _ _
    minimalAbsentWords_acaaadaaa_toFinset minimalAbsentWords_caaadaaab_toFinset rfl rfl rfl

/-- The symmetric difference between the minimal absent words of `acaaadaaa` and `caaadaaab` is
`{b, aac, cac, dac, ac, ba, bb, bc, bd, cb, cab, caab, caaab, db, dab, daab}`. -/
theorem symmDiff_acaaadaaa_caaadaaab :
    ([0, 2, 0, 0, 0, 3, 0, 0, 0] : List (Fin 4)).minimalAbsentWords ∆
        ([2, 0, 0, 0, 3, 0, 0, 0, 1] : List (Fin 4)).minimalAbsentWords =
      {[1], [0, 0, 2], [2, 0, 2], [3, 0, 2], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3],
        [2, 1], [2, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 1], [3, 1], [3, 0, 1], [3, 0, 0, 1]} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    symmDiff_acaaadaaa_caaadaaab_toFinset

/-- The symmetric difference between the minimal absent words of `acaaadaaa` and `caaadaaab` has
cardinality `16`. -/
theorem card_symmDiff_acaaadaaa_caaadaaab :
    (([0, 2, 0, 0, 0, 3, 0, 0, 0] : List (Fin 4)).minimalAbsentWords ∆
      ([2, 0, 0, 0, 3, 0, 0, 0, 1] : List (Fin 4)).minimalAbsentWords).card = 16 := by
  rw [symmDiff_acaaadaaa_caaadaaab_toFinset, List.card_toFinset]
  rfl

/-- Shifting a length-`9` window from position `4` (`acaaadaaa`) to position `5` (`caaadaaab`) in
`baaacaaadaaabaaac` produces a minimal absent word symmetric difference of cardinality `16`. -/
theorem card_symmDiff_subword_baaacaaadaaabaaac :
    let T : List (Fin 4) := [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 2]
    ((subword T 4 12).minimalAbsentWords ∆ (subword T 5 13).minimalAbsentWords).card = 16 := by
  intro T
  have hW : subword T 4 12 = [0, 2, 0, 0, 0, 3, 0, 0, 0] := by
    rw [subword_def]
    rfl
  have hW' : subword T 5 13 = [2, 0, 0, 0, 3, 0, 0, 0, 1] := by
    rw [subword_def]
    rfl
  rw [hW, hW']
  exact card_symmDiff_acaaadaaa_caaadaaab

end SlidingWindowFigureExample

end Papers.arxiv_2105_08496
